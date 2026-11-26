use anyhow::{Context as _, Result, bail};
use buffer_diff::BufferDiff;
use collections::HashMap;
use editor::{
    Editor, EditorEvent, EditorSettings, HiddenDiffHunkRenderer, MultiBuffer, SplittableEditor,
    multibuffer_context_lines,
};
use gpui::{
    App, AppContext as _, AsyncApp, Context, Entity, EventEmitter, FocusHandle, Focusable,
    IntoElement, Render, SharedString, Subscription, Task, WeakEntity, Window, actions, div,
};
use language::{Buffer, Capability, OffsetRangeExt as _, Point};
use multi_buffer::PathKey;
use project::Project;
use settings::Settings;
use std::{
    any::{Any, TypeId},
    ops::Range,
    path::Path,
    sync::Arc,
};
use ui::{DiffStat, prelude::*};
use util::{ResultExt as _, paths::PathStyle, rel_path::RelPath};
use workspace::{
    Item, ItemHandle as _, ItemNavHistory, ToolbarItemLocation, Workspace, item::ItemEvent,
    notifications::NotifyTaskExt, searchable::SearchableItemHandle,
};

actions!(smart_review, [DeploySmartReviewFixture]);

#[derive(Clone, Debug)]
pub struct SmartReviewPayload {
    pub stack_number: u64,
    pub remote: String,
    /// Ref intended for the future git loader. This slice does not resolve it.
    pub base: String,
    /// Ref intended for the future git loader. This slice does not resolve it.
    pub head: String,
    pub pull_request: SmartReviewPullRequest,
}

#[derive(Clone, Debug)]
pub struct SmartReviewPullRequest {
    pub number: u64,
    pub title: String,
    pub overview: String,
    pub files: Vec<SmartReviewFile>,
}

#[derive(Clone, Debug)]
pub struct SmartReviewFile {
    pub path: String,
    pub status: SmartReviewFileStatus,
    pub overview: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SmartReviewFileStatus {
    Added,
    Modified,
    Deleted,
}

/// Fixture-provided base and head text for the paths named by a
/// [`SmartReviewPayload`]. This slice does not resolve the payload refs; a later
/// git loader will supply the same shape from commits.
#[derive(Clone, Debug, Default)]
pub struct SmartReviewContent {
    pub files: Vec<SmartReviewFileContent>,
}

#[derive(Clone, Debug)]
pub struct SmartReviewFileContent {
    pub path: String,
    pub base_text: String,
    pub head_text: String,
}

struct LoadedFile {
    file: SmartReviewFile,
    path_key: PathKey,
    head_buffer: Entity<Buffer>,
    diff: Entity<BufferDiff>,
    excerpt_ranges: Vec<Range<Point>>,
    additions: u32,
    deletions: u32,
}

struct SmartReviewFileView {
    path: String,
    status: SmartReviewFileStatus,
    overview: String,
    additions: u32,
    deletions: u32,
}

/// Read-only review for a single PR, backed by fixture-provided revision text.
/// Excerpts are keyed by repo path, so a future multi-PR payload must namespace
/// paths per PR before sharing one diff view.
pub struct SmartReview {
    stack_number: u64,
    pull_request_number: u64,
    pull_request_title: String,
    pull_request_overview: String,
    files: Vec<SmartReviewFileView>,
    editor: Entity<SplittableEditor>,
    _editor_event_subscription: Subscription,
}

impl SmartReview {
    pub(crate) fn register(workspace: &mut Workspace) {
        workspace.register_action(|workspace, _: &DeploySmartReviewFixture, window, cx| {
            Self::deploy_fixture(workspace, window, cx);
        });
    }

    fn deploy_fixture(workspace: &mut Workspace, window: &mut Window, cx: &mut Context<Workspace>) {
        let (payload, content) = Self::fixture();
        Self::open(payload, content, workspace.weak_handle(), window, cx).detach_and_notify_err(
            workspace.weak_handle(),
            window,
            cx,
        );
    }

    /// Opens a single-PR review. This slice takes fixture-provided revision text;
    /// excerpts are keyed by repo path only, so a future multi-PR payload must
    /// namespace paths per PR before sharing one diff view.
    pub fn open(
        payload: SmartReviewPayload,
        content: SmartReviewContent,
        workspace: WeakEntity<Workspace>,
        window: &mut Window,
        cx: &mut App,
    ) -> Task<Result<Entity<Self>>> {
        window.spawn(cx, async move |cx| {
            let project = workspace.update(cx, |workspace, _| workspace.project().clone())?;
            let context_lines = cx.update(|_window, cx| multibuffer_context_lines(cx))?;
            let loaded = Self::load_fixture_content(&payload, &content, &project, cx).await?;
            let files = loaded.iter().map(file_view).collect::<Vec<_>>();

            let review =
                workspace.update_in(cx, |workspace, window, cx| -> Result<Entity<Self>> {
                    let workspace_entity = cx.entity();
                    let review = cx
                        .new(|cx| Self::new(payload, files, project, workspace_entity, window, cx));
                    review.update(cx, |review, cx| review.add_files(loaded, context_lines, cx))?;

                    workspace.active_pane().update(cx, |pane, cx| {
                        pane.add_item(Box::new(review.clone()), true, true, None, window, cx);
                    });

                    Ok(review)
                })??;

            Ok(review)
        })
    }

    async fn load_fixture_content(
        payload: &SmartReviewPayload,
        content: &SmartReviewContent,
        project: &Entity<Project>,
        cx: &mut AsyncApp,
    ) -> Result<Vec<LoadedFile>> {
        if payload.stack_number == 0 {
            bail!("Smart Review payload has no stack number");
        }
        if payload.remote.trim().is_empty() {
            bail!("Smart Review payload has no remote");
        }
        if payload.base.trim().is_empty() || payload.head.trim().is_empty() {
            bail!("Smart Review payload has an empty base or head ref");
        }
        if payload.pull_request.overview.trim().is_empty() {
            bail!("Smart Review PR is missing an overview");
        }
        if payload.pull_request.files.is_empty() {
            bail!("Smart Review PR has no files");
        }

        let mut content_by_path: HashMap<&str, &SmartReviewFileContent> = HashMap::default();
        for file in &content.files {
            if content_by_path.insert(file.path.as_str(), file).is_some() {
                bail!("duplicate Smart Review content for path {}", file.path);
            }
        }

        let language_registry = project.read_with(cx, |project, _| project.languages().clone());
        let mut loaded = Vec::with_capacity(payload.pull_request.files.len());

        for (index, file) in payload.pull_request.files.iter().enumerate() {
            if file.overview.trim().is_empty() {
                bail!("Smart Review file {} is missing an overview", file.path);
            }
            let file_content = content_by_path
                .remove(file.path.as_str())
                .with_context(|| format!("missing Smart Review content for path {}", file.path))?;
            let path = RelPath::new(Path::new(&file.path), PathStyle::Unix)
                .with_context(|| format!("invalid Smart Review path {}", file.path))?;
            let path_key = PathKey::with_sort_prefix(index as u64, path.into_owned().into());

            let language = language_registry
                .load_language_for_file_path(Path::new(&file.path))
                .await
                .log_err();

            let base_buffer = cx.new(|cx| {
                let mut buffer = Buffer::local(file_content.base_text.as_str(), cx);
                buffer.set_capability(Capability::ReadOnly, cx);
                buffer.set_language(language.clone(), cx);
                buffer
            });
            let head_buffer = cx.new(|cx| {
                let mut buffer = Buffer::local(file_content.head_text.as_str(), cx);
                buffer.set_capability(Capability::ReadOnly, cx);
                buffer.set_language(language, cx);
                buffer
            });

            let diff = build_fixture_diff(&base_buffer, &head_buffer, cx).await?;
            let (additions, deletions) = diff.read_with(cx, |diff, _| diff.changed_row_counts());

            let head_snapshot = head_buffer.read_with(cx, |buffer, _| buffer.snapshot());
            let mut excerpt_ranges = diff.read_with(cx, |diff, cx| {
                diff.snapshot(cx)
                    .hunks(&head_snapshot)
                    .map(|hunk| hunk.buffer_range.to_point(&head_snapshot))
                    .collect::<Vec<_>>()
            });
            if excerpt_ranges.is_empty() {
                excerpt_ranges.push(Point::zero()..head_snapshot.max_point());
            }

            loaded.push(LoadedFile {
                file: file.clone(),
                path_key,
                head_buffer,
                diff,
                excerpt_ranges,
                additions,
                deletions,
            });
        }

        if let Some(path) = content_by_path.keys().next() {
            bail!("Smart Review content for unknown path {path}");
        }

        Ok(loaded)
    }

    fn new(
        payload: SmartReviewPayload,
        files: Vec<SmartReviewFileView>,
        project: Entity<Project>,
        workspace: Entity<Workspace>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Self {
        let multibuffer = cx.new(|cx| {
            let mut multibuffer = MultiBuffer::new(Capability::ReadOnly);
            multibuffer.set_all_diff_hunks_expanded(cx);
            multibuffer
        });

        let editor = cx.new(|cx| {
            let editor = SplittableEditor::new(
                EditorSettings::get_global(cx).diff_view_style,
                multibuffer,
                project,
                workspace,
                window,
                cx,
            );
            editor.set_diff_hunk_renderer(Some(Arc::new(HiddenDiffHunkRenderer)), cx);
            editor.rhs_editor().update(cx, |editor, _| {
                editor.set_read_only(true);
            });
            editor
        });

        let editor_event_subscription = cx.subscribe(&editor, |_, _, event: &EditorEvent, cx| {
            cx.emit(event.clone());
        });

        let SmartReviewPayload {
            stack_number,
            pull_request,
            ..
        } = payload;
        let SmartReviewPullRequest {
            number,
            title,
            overview,
            ..
        } = pull_request;

        Self {
            stack_number,
            pull_request_number: number,
            pull_request_title: title,
            pull_request_overview: overview,
            files,
            editor,
            _editor_event_subscription: editor_event_subscription,
        }
    }

    fn add_files(
        &mut self,
        loaded: Vec<LoadedFile>,
        context_lines: u32,
        cx: &mut Context<Self>,
    ) -> Result<()> {
        for file in loaded {
            let path = file.path_key.path.as_unix_str().to_string();
            let buffer_id = file.head_buffer.read(cx).remote_id();

            // `update_excerpts_for_path` reports whether a new excerpt was added,
            // not whether the path is displayed. This is a one-shot insert, so
            // check for the excerpt afterwards instead of treating the bool as success.
            self.editor.update(cx, |editor, cx| {
                editor.update_excerpts_for_path(
                    file.path_key,
                    file.head_buffer,
                    file.excerpt_ranges,
                    context_lines,
                    file.diff,
                    cx,
                );
            });

            let displayed = self
                .editor
                .read(cx)
                .rhs_editor()
                .read(cx)
                .buffer()
                .read(cx)
                .snapshot(cx)
                .excerpts_for_buffer(buffer_id)
                .next()
                .is_some();
            if !displayed {
                bail!("Smart Review could not show a diff for {path}");
            }
        }
        Ok(())
    }

    /// In-memory fixture content for the single-PR slice. The payload refs are
    /// not resolved; base and head text are supplied directly by
    /// [`SmartReviewContent`].
    pub fn fixture() -> (SmartReviewPayload, SmartReviewContent) {
        let base_text = "\
use std::time::Duration;

pub struct Transport {
    retries: u32,
}

impl Transport {
    pub fn new() -> Self {
        Self { retries: 1 }
    }

    pub fn retry_delay(&self) -> Duration {
        Duration::from_millis(100)
    }
}
";
        let head_text = "\
use std::time::Duration;

pub struct Transport {
    retries: u32,
    backoff: Duration,
}

impl Transport {
    pub fn new() -> Self {
        Self {
            retries: 3,
            backoff: Duration::from_millis(100),
        }
    }

    pub fn with_retries(mut self, retries: u32) -> Self {
        self.retries = retries;
        self
    }

    pub fn retry_delay(&self, attempt: u32) -> Duration {
        self.backoff * 2u32.saturating_pow(attempt)
    }
}
";

        let payload = SmartReviewPayload {
            stack_number: 137,
            remote: "github.com/zed-industries/zed".into(),
            base: "main".into(),
            head: "feature/retry-backoff".into(),
            pull_request: SmartReviewPullRequest {
                number: 4821,
                title: "Add exponential backoff to transport retries".into(),
                overview: "This PR replaces the fixed retry delay with an exponential backoff and makes the retry count configurable. The public constructor keeps working for existing callers.".into(),
                files: vec![SmartReviewFile {
                    path: "crates/replay/src/transport.rs".into(),
                    status: SmartReviewFileStatus::Modified,
                    overview: "The retry delay is now computed from the attempt number, and Transport exposes with_retries for callers that need a different budget.".into(),
                }],
            },
        };

        let content = SmartReviewContent {
            files: vec![SmartReviewFileContent {
                path: "crates/replay/src/transport.rs".into(),
                base_text: base_text.into(),
                head_text: head_text.into(),
            }],
        };

        (payload, content)
    }
}

async fn build_fixture_diff(
    base_buffer: &Entity<Buffer>,
    head_buffer: &Entity<Buffer>,
    cx: &mut AsyncApp,
) -> Result<Entity<BufferDiff>> {
    let base_text: Arc<str> = base_buffer
        .read_with(cx, |buffer, _| buffer.snapshot().text())
        .into();
    let head_snapshot = head_buffer.read_with(cx, |buffer, _| buffer.snapshot());
    let language = head_snapshot.language().cloned();
    let language_registry = head_buffer.read_with(cx, |buffer, _| buffer.language_registry());

    let diff = cx.new(|cx| BufferDiff::new(&head_snapshot.text, language, language_registry, cx));
    diff.update(cx, |diff, cx| {
        diff.set_base_text(Some(base_text), head_snapshot.text.clone(), cx)
    })
    .await;

    Ok(diff)
}

fn file_view(loaded: &LoadedFile) -> SmartReviewFileView {
    SmartReviewFileView {
        path: loaded.file.path.clone(),
        status: loaded.file.status,
        overview: loaded.file.overview.clone(),
        additions: loaded.additions,
        deletions: loaded.deletions,
    }
}

impl EventEmitter<EditorEvent> for SmartReview {}

impl Focusable for SmartReview {
    fn focus_handle(&self, cx: &App) -> FocusHandle {
        self.editor.focus_handle(cx)
    }
}

impl Item for SmartReview {
    type Event = EditorEvent;

    fn tab_icon(&self, _window: &Window, _cx: &App) -> Option<Icon> {
        Some(Icon::new(IconName::Diff).color(Color::Muted))
    }

    fn to_item_events(event: &EditorEvent, f: &mut dyn FnMut(ItemEvent)) {
        Editor::to_item_events(event, f);
    }

    fn telemetry_event_text(&self) -> Option<&'static str> {
        Some("Smart Review Opened")
    }

    fn tab_content_text(&self, _detail: usize, _cx: &App) -> SharedString {
        format!("PR #{}", self.pull_request_number).into()
    }

    fn tab_tooltip_text(&self, _cx: &App) -> Option<SharedString> {
        Some(
            format!(
                "{} · PR #{}",
                self.pull_request_title, self.pull_request_number
            )
            .into(),
        )
    }

    fn deactivated(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        self.editor
            .update(cx, |editor, cx| editor.deactivated(window, cx));
    }

    fn navigate(
        &mut self,
        data: Arc<dyn Any + Send>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        self.editor
            .update(cx, |editor, cx| editor.navigate(data, window, cx))
    }

    fn set_nav_history(
        &mut self,
        nav_history: ItemNavHistory,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.editor.update(cx, |editor, cx| {
            editor.rhs_editor().update(cx, |editor, _| {
                editor.set_nav_history(Some(nav_history));
            });
        });
    }

    fn act_as_type<'a>(
        &'a self,
        type_id: TypeId,
        self_handle: &'a Entity<Self>,
        cx: &'a App,
    ) -> Option<gpui::AnyEntity> {
        if type_id == TypeId::of::<Self>() {
            Some(self_handle.clone().into())
        } else {
            self.editor.act_as_type(type_id, cx)
        }
    }

    fn as_searchable(&self, _: &Entity<Self>, _: &App) -> Option<Box<dyn SearchableItemHandle>> {
        Some(Box::new(self.editor.clone()))
    }

    fn breadcrumbs(
        &self,
        cx: &App,
    ) -> Option<(Vec<language::HighlightedText>, Option<gpui::Font>)> {
        self.editor.breadcrumbs(cx)
    }

    fn breadcrumb_location(&self, _: &App) -> ToolbarItemLocation {
        ToolbarItemLocation::PrimaryLeft
    }

    fn capability(&self, _: &App) -> Capability {
        Capability::ReadOnly
    }

    fn added_to_workspace(
        &mut self,
        workspace: &mut Workspace,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        self.editor.update(cx, |editor, cx| {
            editor.added_to_workspace(workspace, window, cx)
        });
    }
}

impl Render for SmartReview {
    fn render(&mut self, _window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        v_flex()
            .size_full()
            .bg(cx.theme().colors().editor_background)
            .child(
                v_flex()
                    .flex_none()
                    .px_3()
                    .py_2()
                    .gap_1()
                    .border_b_1()
                    .border_color(cx.theme().colors().border_variant)
                    .child(
                        h_flex()
                            .gap_2()
                            .child(
                                Label::new(format!(
                                    "Stack #{} · PR #{}",
                                    self.stack_number, self.pull_request_number
                                ))
                                .weight(gpui::FontWeight::SEMIBOLD),
                            )
                            .child(
                                Label::new(self.pull_request_title.clone())
                                    .flex_1()
                                    .truncate()
                                    .color(Color::Muted),
                            )
                            .child(
                                Label::new("fixture content · refs not resolved")
                                    .size(LabelSize::Small)
                                    .color(Color::Muted),
                            ),
                    )
                    .child(
                        Label::new(self.pull_request_overview.clone())
                            .size(LabelSize::Small)
                            .color(Color::Muted)
                            .render_code_spans(),
                    ),
            )
            .child(
                v_flex()
                    .flex_none()
                    .px_3()
                    .py_2()
                    .gap_2()
                    .border_b_1()
                    .border_color(cx.theme().colors().border_variant)
                    .children(self.files.iter().enumerate().map(|(index, file)| {
                        v_flex()
                            .gap_1()
                            .child(
                                h_flex()
                                    .gap_2()
                                    .child(
                                        Label::new(file.path.clone())
                                            .flex_1()
                                            .truncate()
                                            .size(LabelSize::Small)
                                            .color(status_color(file.status)),
                                    )
                                    .child(DiffStat::new(
                                        ("smart-review-file-stat", index),
                                        file.additions as usize,
                                        file.deletions as usize,
                                    )),
                            )
                            .child(
                                Label::new(file.overview.clone())
                                    .size(LabelSize::Small)
                                    .color(Color::Muted)
                                    .render_code_spans(),
                            )
                    })),
            )
            .child(div().flex_1().min_h_0().child(self.editor.clone()))
    }
}

fn status_color(status: SmartReviewFileStatus) -> Color {
    match status {
        SmartReviewFileStatus::Added => Color::VersionControlAdded,
        SmartReviewFileStatus::Modified => Color::Default,
        SmartReviewFileStatus::Deleted => Color::VersionControlDeleted,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use assets::Assets;
    use gpui::{
        AnyWindowHandle, BorrowAppContext, HeadlessAppContext, TestAppContext, VisualTestContext,
        px, size,
    };
    use gpui_wgpu::CosmicTextSystem;
    use project::{FakeFs, LocalProjectFlags};
    use serde_json::json;
    use settings::{DiffViewStyle, SettingsStore};
    use std::cell::RefCell;
    use std::path::PathBuf;
    use std::rc::Rc;
    use util::path;
    use workspace::{AppState, MultiWorkspace};

    fn init_test(cx: &mut TestAppContext, diff_view_style: DiffViewStyle) {
        cx.update(|cx| {
            let settings_store = SettingsStore::test(cx);
            cx.set_global(settings_store);
            cx.update_global::<SettingsStore, _>(|store, cx| {
                store.update_user_settings(cx, |settings| {
                    settings.editor.diff_view_style = Some(diff_view_style);
                });
            });
            theme_settings::init(theme::LoadThemes::JustBase, cx);
        });
    }

    async fn test_project(cx: &mut TestAppContext) -> Entity<Project> {
        let fs = FakeFs::new(cx.executor());
        fs.insert_tree(
            path!("/test"),
            json!({ "README.md": "Smart Review fixture" }),
        )
        .await;
        Project::test(fs, [path!("/test").as_ref()], cx).await
    }

    async fn open_fixture(
        cx: &mut TestAppContext,
        payload: SmartReviewPayload,
        content: SmartReviewContent,
    ) -> (Entity<SmartReview>, AnyWindowHandle) {
        let project = test_project(cx).await;
        let (multi_workspace, cx) =
            cx.add_window_view(|window, cx| MultiWorkspace::test_new(project, window, cx));
        let window = cx.windows()[0];
        let workspace =
            multi_workspace.read_with(cx, |multi_workspace, _| multi_workspace.workspace().clone());

        let review = workspace
            .update_in(cx, |workspace, window, cx| {
                SmartReview::open(payload, content, workspace.weak_handle(), window, cx)
            })
            .await
            .expect("Smart Review fixture should open");

        (review, window)
    }

    #[gpui::test]
    async fn test_open_fixture_builds_read_only_diff(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        let (payload, content) = SmartReview::fixture();
        let expected_base = content.files[0].base_text.clone();
        let expected_head = content.files[0].head_text.clone();
        let review = open_fixture(cx, payload, content).await.0;
        cx.run_until_parked();

        assert_eq!(
            review.read_with(cx, |review, cx| review.tab_content_text(0, cx)),
            SharedString::from("PR #4821")
        );

        let (base_text, head_text, additions, deletions, read_only, operations_are_none) = review
            .read_with(cx, |review, cx| {
                let rhs_editor = review.editor.read(cx).rhs_editor();
                let read_only = rhs_editor.read(cx).read_only(cx);
                let multibuffer = rhs_editor.read(cx).buffer();
                let buffers = multibuffer.read(cx).all_buffers();
                assert_eq!(buffers.len(), 1);
                let head_buffer = buffers.into_iter().next().unwrap();
                let diff = multibuffer
                    .read(cx)
                    .diff_for(head_buffer.read(cx).remote_id())
                    .unwrap();
                let base_text = diff.read(cx).base_text_string(cx).unwrap();
                let head_text = head_buffer.read(cx).snapshot().text();
                let (additions, deletions) = diff.read(cx).changed_row_counts();
                (
                    base_text,
                    head_text,
                    additions,
                    deletions,
                    read_only,
                    diff.read(cx).operations().is_none(),
                )
            });

        assert!(read_only);
        assert!(operations_are_none);
        assert_eq!(base_text, expected_base);
        assert_eq!(head_text, expected_head);
        assert_eq!((additions, deletions), (12, 3));
        assert_eq!(
            review.read_with(cx, |review, _| {
                review
                    .files
                    .first()
                    .map(|file| (file.additions, file.deletions))
            }),
            Some((12, 3))
        );
    }

    #[gpui::test]
    async fn test_read_only_review_rejects_mutations(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        let (payload, content) = SmartReview::fixture();
        let expected_base = content.files[0].base_text.clone();
        let expected_head = content.files[0].head_text.clone();
        let (review, window) = open_fixture(cx, payload, content).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        cx.run_until_parked();

        let rhs_editor = review.read_with(&mut cx, |review, cx| {
            review.editor.read(cx).rhs_editor().clone()
        });
        let hunks = rhs_editor.read_with(&mut cx, |editor, cx| {
            let snapshot = editor.buffer().read(cx).snapshot(cx);
            editor
                .diff_hunks_in_ranges(&[editor::Anchor::Min..editor::Anchor::Max], &snapshot)
                .collect::<Vec<_>>()
        });
        assert!(!hunks.is_empty());

        rhs_editor.update_in(&mut cx, |editor, window, cx| {
            editor.insert("MUTATION", window, cx);
            editor.git_restore(&git::Restore, window, cx);
            editor.apply_stage_or_unstage(true, hunks, window, cx);
        });
        cx.run_until_parked();

        let (base_text, head_text, stats, operations_are_none) =
            review.read_with(&mut cx, |review, cx| {
                let rhs_editor = review.editor.read(cx).rhs_editor();
                let multibuffer = rhs_editor.read(cx).buffer().read(cx);
                let head_buffer = multibuffer.all_buffers().into_iter().next().unwrap();
                let diff = multibuffer
                    .diff_for(head_buffer.read(cx).remote_id())
                    .unwrap();
                (
                    diff.read(cx).base_text_string(cx).unwrap(),
                    head_buffer.read(cx).snapshot().text(),
                    diff.read(cx).changed_row_counts(),
                    diff.read(cx).operations().is_none(),
                )
            });

        assert_eq!(base_text, expected_base);
        assert_eq!(head_text, expected_head);
        assert_eq!(stats, (12, 3));
        assert!(operations_are_none);
    }

    #[gpui::test]
    async fn test_deleted_file_keeps_visible_diff(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        let (mut payload, mut content) = SmartReview::fixture();
        payload.pull_request.files = vec![SmartReviewFile {
            path: "crates/replay/src/transport.rs".into(),
            status: SmartReviewFileStatus::Deleted,
            overview: "The transport helper is removed.".into(),
        }];
        content.files = vec![SmartReviewFileContent {
            path: "crates/replay/src/transport.rs".into(),
            base_text: "pub fn removed() {}\n".into(),
            head_text: String::new(),
        }];

        let review = open_fixture(cx, payload, content).await.0;
        cx.run_until_parked();

        let (base_text, stats, excerpt_count, all_expanded, operations_are_none) = review
            .read_with(cx, |review, cx| {
                let rhs_editor = review.editor.read(cx).rhs_editor();
                let multibuffer = rhs_editor.read(cx).buffer().read(cx);
                let buffers = multibuffer.all_buffers();
                assert_eq!(buffers.len(), 1);
                let head_buffer = buffers.into_iter().next().unwrap();
                let head_buffer_id = head_buffer.read(cx).remote_id();
                let diff = multibuffer.diff_for(head_buffer_id).unwrap();
                (
                    diff.read(cx).base_text_string(cx).unwrap(),
                    diff.read(cx).changed_row_counts(),
                    multibuffer
                        .snapshot(cx)
                        .excerpts_for_buffer(head_buffer_id)
                        .count(),
                    multibuffer.snapshot(cx).all_diff_hunks_expanded(),
                    diff.read(cx).operations().is_none(),
                )
            });
        let display_rows = review
            .read_with(cx, |review, cx| review.editor.read(cx).rhs_editor().clone())
            .update(cx, |editor, cx| {
                editor.display_snapshot(cx).max_point().row().0
            });

        assert_eq!(base_text, "pub fn removed() {}\n");
        assert_eq!(stats, (0, 1));
        assert!(excerpt_count > 0, "deleted file must have an excerpt");
        assert!(display_rows > 0, "deleted hunk must be visible");
        assert!(all_expanded);
        assert!(operations_are_none);
    }

    #[gpui::test]
    async fn test_split_view_uses_fixture_base_and_head_text(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Split);
        let (payload, content) = SmartReview::fixture();
        let expected_base = content.files[0].base_text.clone();
        let expected_head = content.files[0].head_text.clone();
        let review = open_fixture(cx, payload, content).await.0;
        cx.run_until_parked();

        let (is_split, lhs_read_only, rhs_read_only, lhs_text, rhs_text) =
            review.read_with(cx, |review, cx| {
                let splittable = review.editor.read(cx);
                let is_split = splittable.is_split();
                let lhs_editor = splittable.lhs_editor().unwrap();
                let rhs_editor = splittable.rhs_editor();
                let lhs_text = lhs_editor
                    .read(cx)
                    .buffer()
                    .read(cx)
                    .all_buffers()
                    .into_iter()
                    .next()
                    .unwrap()
                    .read(cx)
                    .snapshot()
                    .text();
                let rhs_text = rhs_editor
                    .read(cx)
                    .buffer()
                    .read(cx)
                    .all_buffers()
                    .into_iter()
                    .next()
                    .unwrap()
                    .read(cx)
                    .snapshot()
                    .text();
                (
                    is_split,
                    lhs_editor.read(cx).read_only(cx),
                    rhs_editor.read(cx).read_only(cx),
                    lhs_text,
                    rhs_text,
                )
            });

        assert!(is_split);
        assert!(lhs_read_only);
        assert!(rhs_read_only);
        assert_eq!(lhs_text, expected_base);
        assert_eq!(rhs_text, expected_head);
    }

    #[gpui::test]
    async fn test_multiple_files_share_one_diff_view(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        let (mut payload, mut content) = SmartReview::fixture();
        let expected_head = content.files[0].head_text.clone();
        payload.pull_request.files.push(SmartReviewFile {
            path: "crates/replay/src/config.rs".into(),
            status: SmartReviewFileStatus::Added,
            overview: "Adds the default retry budget for the replay crate.".into(),
        });
        content.files.push(SmartReviewFileContent {
            path: "crates/replay/src/config.rs".into(),
            base_text: String::new(),
            head_text: "pub const DEFAULT_RETRIES: u32 = 3;\n".into(),
        });

        let review = open_fixture(cx, payload, content).await.0;
        cx.run_until_parked();

        let rhs_editor =
            review.read_with(cx, |review, cx| review.editor.read(cx).rhs_editor().clone());
        let display_rows = rhs_editor.update(cx, |editor, cx| {
            editor.display_snapshot(cx).max_point().row().0
        });

        review.read_with(cx, |review, cx| {
            let multibuffer = rhs_editor.read(cx).buffer().read(cx);
            let snapshot = multibuffer.snapshot(cx);
            let mut files = multibuffer
                .all_buffers()
                .into_iter()
                .map(|buffer| {
                    let buffer_id = buffer.read(cx).remote_id();
                    let path = snapshot
                        .path_for_buffer(buffer_id)
                        .unwrap()
                        .path
                        .as_unix_str()
                        .to_string();
                    let diff = multibuffer.diff_for(buffer_id).unwrap();
                    (
                        path,
                        buffer.read(cx).snapshot().text(),
                        snapshot.excerpts_for_buffer(buffer_id).count(),
                        diff.read(cx).changed_row_counts(),
                    )
                })
                .collect::<Vec<_>>();
            files.sort_by(|left, right| left.0.cmp(&right.0));

            assert_eq!(files.len(), 2);
            assert_eq!(files[0].0, "crates/replay/src/config.rs");
            assert_eq!(files[0].1, "pub const DEFAULT_RETRIES: u32 = 3;\n");
            assert!(files[0].2 > 0);
            assert_eq!(files[0].3, (1, 0));
            assert_eq!(files[1].0, "crates/replay/src/transport.rs");
            assert_eq!(files[1].1, expected_head);
            assert!(files[1].2 > 0);
            assert_eq!(files[1].3, (12, 3));

            assert_eq!(
                review
                    .files
                    .iter()
                    .map(|file| (file.path.as_str(), file.additions, file.deletions))
                    .collect::<Vec<_>>(),
                vec![
                    ("crates/replay/src/transport.rs", 12, 3),
                    ("crates/replay/src/config.rs", 1, 0),
                ]
            );
            assert!(snapshot.all_diff_hunks_expanded());
            assert!(display_rows > 0);
        });
    }

    #[gpui::test]
    async fn test_open_rejects_payload_without_content(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        let project = test_project(cx).await;
        let (multi_workspace, cx) =
            cx.add_window_view(|window, cx| MultiWorkspace::test_new(project, window, cx));
        let workspace =
            multi_workspace.read_with(cx, |multi_workspace, _| multi_workspace.workspace().clone());

        let (payload, _content) = SmartReview::fixture();
        let result = workspace
            .update_in(cx, |workspace, window, cx| {
                SmartReview::open(
                    payload,
                    SmartReviewContent::default(),
                    workspace.weak_handle(),
                    window,
                    cx,
                )
            })
            .await;

        assert!(result.is_err());
        assert!(
            workspace
                .read_with(cx, |workspace, cx| {
                    workspace.active_item_as::<SmartReview>(cx)
                })
                .is_none()
        );
    }

    #[test]
    #[ignore = "renders a PNG through the headless wgpu renderer; run explicitly"]
    fn render_smart_review_headless() {
        let text_system = Arc::new(CosmicTextSystem::new("sans"));
        let mut headless = HeadlessAppContext::with_platform(text_system, Arc::new(Assets), || {
            gpui_platform::current_headless_renderer()
        });

        let app_state = headless.update(|cx| AppState::test(cx));
        let project = headless.update(|cx| {
            Project::local(
                app_state.client.clone(),
                app_state.node_runtime.clone(),
                app_state.user_store.clone(),
                app_state.languages.clone(),
                app_state.fs.clone(),
                None,
                LocalProjectFlags {
                    init_worktree_trust: false,
                    ..Default::default()
                },
                cx,
            )
        });
        let window = headless
            .open_window(size(px(1280.0), px(800.0)), |window, cx| {
                cx.new(|cx| Workspace::new(None, project, app_state.clone(), window, cx))
            })
            .expect("headless window");
        headless.run_until_parked();

        let workspace = window.root(&mut headless).expect("window root");
        let window_handle: AnyWindowHandle = window.into();

        let (payload, content) = SmartReview::fixture();
        let review_slot = Rc::new(RefCell::new(None));
        headless
            .update_window(window_handle, |_, window, cx| {
                let task = workspace.update(cx, |workspace, cx| {
                    SmartReview::open(payload, content, workspace.weak_handle(), window, cx)
                });
                let review_slot = review_slot.clone();
                cx.spawn(async move |_cx| {
                    if let Ok(review) = task.await {
                        *review_slot.borrow_mut() = Some(review);
                    }
                })
                .detach();
            })
            .expect("open Smart Review update");
        headless.run_until_parked();

        let review = review_slot
            .borrow()
            .clone()
            .expect("Smart Review should open headlessly");
        assert!(headless.update(|cx| {
            workspace
                .read(cx)
                .active_item_as::<SmartReview>(cx)
                .is_some_and(|active| active == review)
        }));

        headless
            .update_window(window_handle, |_, window, cx| {
                drop(window.draw(cx));
            })
            .expect("draw Smart Review");
        headless.run_until_parked();

        let image = headless
            .capture_screenshot(window_handle)
            .expect("headless screenshot");
        let opaque_black = image
            .pixels()
            .filter(|pixel| pixel.0[0] == 0 && pixel.0[1] == 0 && pixel.0[2] == 0)
            .count();

        let content_left = 0;
        let content_right = image.width() * 3 / 5;
        let content_top = image.height() / 4;
        let content_bottom = image.height() * 3 / 4;
        let mut content_colors = std::collections::HashMap::new();
        for y in content_top..content_bottom {
            for x in content_left..content_right {
                let [red, green, blue, _] = image.get_pixel(x, y).0;
                *content_colors.entry((red, green, blue)).or_insert(0usize) += 1;
            }
        }
        let background = content_colors
            .iter()
            .max_by_key(|(_, count)| **count)
            .map(|(color, _)| *color)
            .expect("content region has pixels");
        let meaningful = content_colors
            .iter()
            .filter(|(color, _)| **color != background)
            .map(|(_, count)| *count)
            .sum::<usize>();
        let content_unique_colors = content_colors.len();
        println!(
            "headless SmartReview screenshot: {}x{}, opaque_black={opaque_black}, content_region={}x{}, meaningful={meaningful}, content_unique_colors={content_unique_colors}",
            image.width(),
            image.height(),
            content_right - content_left,
            content_bottom - content_top
        );
        assert!(
            meaningful > 20_000,
            "expected SmartReview editor content to paint pixels"
        );
        assert!(
            content_unique_colors > 100,
            "expected SmartReview editor content, not a blank region"
        );

        let path = std::env::var_os("SMART_REVIEW_HEADLESS_SCREENSHOT")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("target/smart-review-headless.png"));
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).expect("create screenshot dir");
        }
        image.save(&path).expect("save headless screenshot");
        println!(
            "saved headless SmartReview screenshot to {}",
            path.display()
        );
    }
}
