use anyhow::{Context as _, Result, bail};
use buffer_diff::BufferDiff;
use collections::HashMap;
use editor::{
    Editor, EditorEvent, EditorSettings, HiddenDiffHunkRenderer, MultiBuffer, SplittableEditor,
    multibuffer_context_lines,
};
use git_ui_core::file_diff_view::build_buffer_diff;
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
    pub base: String,
    pub head: String,
    pub pull_request: SmartReviewPullRequest,
}

#[derive(Clone, Debug)]
pub struct SmartReviewPullRequest {
    pub number: u64,
    pub title: String,
    pub head: String,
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

/// Revision contents for the paths named by a [`SmartReviewPayload`]. The payload
/// carries prose and identity only; a loader supplies the base and head text.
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
    path_key: PathKey,
    head_buffer: Entity<Buffer>,
    diff: Entity<BufferDiff>,
    excerpt_ranges: Vec<Range<Point>>,
    additions: u32,
    deletions: u32,
}

pub struct SmartReview {
    payload: SmartReviewPayload,
    editor: Entity<SplittableEditor>,
    stats: Vec<(u32, u32)>,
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
        let task = Self::open(payload, content, workspace.weak_handle(), window, cx);
        task.detach_and_notify_err(workspace.weak_handle(), window, cx);
    }

    pub fn open(
        payload: SmartReviewPayload,
        content: SmartReviewContent,
        workspace: WeakEntity<Workspace>,
        window: &mut Window,
        cx: &mut App,
    ) -> Task<Result<Entity<Self>>> {
        window.spawn(cx, async move |cx| {
            let project = workspace.update(cx, |workspace, _| workspace.project().clone())?;
            let context_lines = cx.update(|cx| multibuffer_context_lines(cx));
            let loaded = Self::load(&payload, &content, &project, cx).await?;

            workspace.update_in(cx, |workspace, window, cx| {
                let workspace_entity = cx.entity();
                let review = cx.new(|cx| {
                    Self::new(
                        payload,
                        loaded,
                        project,
                        workspace_entity,
                        context_lines,
                        window,
                        cx,
                    )
                });

                workspace.active_pane().update(cx, |pane, cx| {
                    pane.add_item(Box::new(review.clone()), true, true, None, window, cx);
                });

                review
            })
        })
    }

    async fn load(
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

            let diff = build_buffer_diff(&base_buffer, &head_buffer, cx).await?;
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
        loaded: Vec<LoadedFile>,
        project: Entity<Project>,
        workspace: Entity<Workspace>,
        context_lines: u32,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Self {
        let stats = loaded
            .iter()
            .map(|file| (file.additions, file.deletions))
            .collect::<Vec<_>>();

        let multibuffer = cx.new(|cx| {
            let mut multibuffer = MultiBuffer::new(Capability::ReadOnly);
            for file in &loaded {
                multibuffer.set_excerpts_for_path(
                    file.path_key.clone(),
                    file.head_buffer.clone(),
                    file.excerpt_ranges.clone(),
                    context_lines,
                    cx,
                );
                multibuffer.add_diff(file.diff.clone(), cx);
            }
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

        Self {
            payload,
            editor,
            stats,
            _editor_event_subscription: editor_event_subscription,
        }
    }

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
                head: "feature/retry-backoff".into(),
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
        format!("PR #{}", self.payload.pull_request.number).into()
    }

    fn tab_tooltip_text(&self, _cx: &App) -> Option<SharedString> {
        Some(
            format!(
                "{} · PR #{}",
                self.payload.pull_request.title, self.payload.pull_request.number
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
        let pull_request = &self.payload.pull_request;
        let base = &self.payload.base;
        let head = &self.payload.head;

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
                                Label::new(format!("PR #{}", pull_request.number))
                                    .weight(gpui::FontWeight::SEMIBOLD),
                            )
                            .child(
                                Label::new(pull_request.title.clone())
                                    .flex_1()
                                    .truncate()
                                    .color(Color::Muted),
                            )
                            .child(
                                Label::new(format!("{base}..{head}"))
                                    .size(LabelSize::Small)
                                    .color(Color::Placeholder),
                            ),
                    )
                    .child(
                        Label::new(pull_request.overview.clone())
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
                    .children(self.payload.pull_request.files.iter().enumerate().map(
                        |(index, file)| {
                            let (additions, deletions) =
                                self.stats.get(index).copied().unwrap_or((0, 0));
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
                                            additions as usize,
                                            deletions as usize,
                                        )),
                                )
                                .child(
                                    Label::new(file.overview.clone())
                                        .size(LabelSize::Small)
                                        .color(Color::Muted)
                                        .render_code_spans(),
                                )
                        },
                    )),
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
    use gpui::{BorrowAppContext, TestAppContext};
    use project::FakeFs;
    use serde_json::json;
    use settings::{DiffViewStyle, SettingsStore};
    use util::path;
    use workspace::MultiWorkspace;

    fn init_test(cx: &mut TestAppContext) {
        cx.update(|cx| {
            let settings_store = SettingsStore::test(cx);
            cx.set_global(settings_store);
            cx.update_global::<SettingsStore, _>(|store, cx| {
                store.update_user_settings(cx, |settings| {
                    settings.editor.diff_view_style = Some(DiffViewStyle::Unified);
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

    #[gpui::test]
    async fn test_open_fixture_builds_read_only_historical_diff(cx: &mut TestAppContext) {
        init_test(cx);
        let project = test_project(cx).await;
        let (multi_workspace, cx) =
            cx.add_window_view(|window, cx| MultiWorkspace::test_new(project, window, cx));
        let workspace =
            multi_workspace.read_with(cx, |multi_workspace, _| multi_workspace.workspace().clone());

        let (payload, content) = SmartReview::fixture();
        let expected_base = content.files[0].base_text.clone();
        let expected_head = content.files[0].head_text.clone();

        let review = workspace
            .update_in(cx, |workspace, window, cx| {
                SmartReview::open(payload, content, workspace.downgrade(), window, cx)
            })
            .await
            .expect("fixture should open");
        cx.run_until_parked();

        assert_eq!(
            workspace.read_with(cx, |workspace, cx| {
                workspace.active_item_as::<SmartReview>(cx)
            }),
            Some(review.clone())
        );
        assert_eq!(
            review.read_with(cx, |review, cx| review.tab_content_text(0, cx)),
            SharedString::from("PR #4821")
        );

        let (base_text, head_text, additions, deletions, read_only) =
            review.read_with(cx, |review, cx| {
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
                (base_text, head_text, additions, deletions, read_only)
            });

        assert!(read_only);
        assert_eq!(base_text, expected_base);
        assert_eq!(head_text, expected_head);
        assert!(additions > 0);
        assert!(deletions > 0);
        assert_eq!(
            review.read_with(cx, |review, _| review.stats.first().copied()),
            Some((additions, deletions))
        );
    }

    #[gpui::test]
    async fn test_open_rejects_payload_without_content(cx: &mut TestAppContext) {
        init_test(cx);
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
                    workspace.downgrade(),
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

    #[gpui::test]
    async fn test_multiple_files_share_one_diff_view(cx: &mut TestAppContext) {
        init_test(cx);
        let project = test_project(cx).await;
        let (multi_workspace, cx) =
            cx.add_window_view(|window, cx| MultiWorkspace::test_new(project, window, cx));
        let workspace =
            multi_workspace.read_with(cx, |multi_workspace, _| multi_workspace.workspace().clone());

        let (mut payload, mut content) = SmartReview::fixture();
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

        let review = workspace
            .update_in(cx, |workspace, window, cx| {
                SmartReview::open(payload, content, workspace.downgrade(), window, cx)
            })
            .await
            .expect("two-file fixture should open");

        review.read_with(cx, |review, cx| {
            let rhs_editor = review.editor.read(cx).rhs_editor();
            let multibuffer = rhs_editor.read(cx).buffer().read(cx);
            assert_eq!(multibuffer.all_buffers().len(), 2);
            assert_eq!(review.stats.len(), 2);
        });
    }
}
