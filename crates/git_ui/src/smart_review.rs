use anyhow::{Context as _, Result, bail};
use buffer_diff::BufferDiff;
use collections::HashMap;
use editor::{
    Editor, EditorEvent, EditorSettings, HiddenDiffHunkRenderer, MultiBuffer, SplittableEditor,
    multibuffer_context_lines,
};
use git::{
    repository::RepoPath,
    status::{DiffTreeType, TreeDiffStatus},
};
use gpui::{
    App, AppContext as _, AsyncApp, Context, Entity, EventEmitter, FocusHandle, Focusable,
    IntoElement, Render, SharedString, Subscription, Task, WeakEntity, Window, actions, div,
};
use language::{Buffer, Capability, OffsetRangeExt as _, Point};
use multi_buffer::PathKey;
use project::{Project, git_store::Repository};
use settings::Settings;
use stack_review::{FileStatus as StackFileStatus, SmartReview as StackReviewModel};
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
    pub pull_request: SmartReviewPullRequest,
    pub provenance: SmartReviewProvenance,
}

/// Where the revision text in a [`SmartReviewPayload`] comes from.
#[derive(Clone, Debug)]
pub enum SmartReviewProvenance {
    Fixture {
        base_ref: String,
        head_ref: String,
    },
    Git {
        base_sha: String,
        reviewed_sha: String,
    },
}

#[derive(Clone, Debug)]
pub struct SmartReviewPullRequest {
    /// Stable PR key from the validated stack review.
    pub id: String,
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
/// [`SmartReviewPayload`]. The fixture path uses this content directly;
/// [`SmartReview::open_review`] reads from exact Git commits instead.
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

/// Read-only review for a single PR. Revision text comes either from fixture
/// content or from exact Git commits, never from the worktree.
pub struct SmartReview {
    stack_number: u64,
    pull_request_number: u64,
    pull_request_title: String,
    pull_request_overview: String,
    provenance: SmartReviewProvenance,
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

    /// Opens a single-PR review from fixture-provided revision text.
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
            Self::open_loaded(payload, loaded, project, workspace, context_lines, cx).await
        })
    }

    /// Opens one explicitly selected PR from a validated stack review, loading
    /// revision text from the PR's exact base and reviewed commits.
    ///
    /// The caller selects the `repository` containing the payload's `base_sha`
    /// and `reviewed_sha`. Smart Review only supports added, modified, and
    /// deleted text files; type changes, submodules, and binary files are
    /// rejected.
    pub fn open_review(
        repository: Entity<Repository>,
        review: StackReviewModel,
        pull_request_id: impl Into<String>,
        workspace: WeakEntity<Workspace>,
        window: &mut Window,
        cx: &mut App,
    ) -> Task<Result<Entity<Self>>> {
        let pull_request_id = pull_request_id.into();
        window.spawn(cx, async move |cx| {
            let payload = Self::payload_from_review(&review, &pull_request_id)?;
            let project = workspace.update(cx, |workspace, _| workspace.project().clone())?;
            let context_lines = cx.update(|_window, cx| multibuffer_context_lines(cx))?;
            let loaded = Self::load_git_content(&payload, &repository, &project, cx).await?;
            Self::open_loaded(payload, loaded, project, workspace, context_lines, cx).await
        })
    }

    async fn open_loaded(
        payload: SmartReviewPayload,
        loaded: Vec<LoadedFile>,
        project: Entity<Project>,
        workspace: WeakEntity<Workspace>,
        context_lines: u32,
        cx: &mut AsyncApp,
    ) -> Result<Entity<Self>> {
        let files = loaded.iter().map(file_view).collect::<Vec<_>>();
        let review =
            workspace.update_in(cx, |workspace, window, cx| -> Result<Entity<Self>> {
                let workspace_entity = cx.entity();
                let review =
                    cx.new(|cx| Self::new(payload, files, project, workspace_entity, window, cx));
                review.update(cx, |review, cx| review.add_files(loaded, context_lines, cx))?;

                workspace.active_pane().update(cx, |pane, cx| {
                    pane.add_item(Box::new(review.clone()), true, true, None, window, cx);
                });

                Ok(review)
            })??;
        Ok(review)
    }

    fn payload_from_review(
        review: &StackReviewModel,
        pull_request_id: &str,
    ) -> Result<SmartReviewPayload> {
        if pull_request_id.trim().is_empty() {
            bail!("Smart Review requires a PR id");
        }

        let stack_review = review.review();
        let stack = stack_review.stack();
        let pull_request = stack_review
            .pull_request(pull_request_id)
            .with_context(|| {
                format!(
                    "Smart Review stack #{} has no PR `{pull_request_id}`",
                    stack.number
                )
            })?;
        if pull_request.files.is_empty() {
            bail!("Smart Review PR #{} has no files", pull_request.number);
        }

        Ok(SmartReviewPayload {
            stack_number: stack.number,
            remote: stack.remote.clone(),
            pull_request: SmartReviewPullRequest {
                id: pull_request.id.clone(),
                number: pull_request.number,
                title: pull_request.title.clone(),
                overview: pull_request.overview.clone(),
                files: pull_request
                    .files
                    .iter()
                    .map(|file| SmartReviewFile {
                        path: file.path.as_str().to_owned(),
                        status: match file.status {
                            StackFileStatus::Added => SmartReviewFileStatus::Added,
                            StackFileStatus::Modified => SmartReviewFileStatus::Modified,
                            StackFileStatus::Deleted => SmartReviewFileStatus::Deleted,
                        },
                        overview: file.overview.clone(),
                    })
                    .collect(),
            },
            provenance: SmartReviewProvenance::Git {
                base_sha: pull_request.base_sha.clone(),
                reviewed_sha: pull_request.reviewed_sha.clone(),
            },
        })
    }

    async fn load_fixture_content(
        payload: &SmartReviewPayload,
        content: &SmartReviewContent,
        project: &Entity<Project>,
        cx: &mut AsyncApp,
    ) -> Result<Vec<LoadedFile>> {
        if !matches!(payload.provenance, SmartReviewProvenance::Fixture { .. }) {
            bail!("Smart Review fixture loader was given Git provenance");
        }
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

        for file in &payload.pull_request.files {
            if file.overview.trim().is_empty() {
                bail!("Smart Review file {} is missing an overview", file.path);
            }
            let file_content = content_by_path
                .remove(file.path.as_str())
                .with_context(|| format!("missing Smart Review content for path {}", file.path))?;
            loaded.push(
                Self::build_loaded_file(
                    file,
                    payload.pull_request.number,
                    Some(file_content.base_text.clone()),
                    Some(file_content.head_text.clone()),
                    &language_registry,
                    cx,
                )
                .await?,
            );
        }

        if let Some(path) = content_by_path.keys().next() {
            bail!("Smart Review content for unknown path {path}");
        }

        Ok(loaded)
    }

    async fn load_git_content(
        payload: &SmartReviewPayload,
        repository: &Entity<Repository>,
        project: &Entity<Project>,
        cx: &mut AsyncApp,
    ) -> Result<Vec<LoadedFile>> {
        let SmartReviewProvenance::Git {
            base_sha,
            reviewed_sha,
        } = &payload.provenance
        else {
            bail!("Smart Review Git loader was given fixture provenance");
        };

        let tree_diff = repository
            .update(cx, |repository, cx| {
                repository.diff_tree(
                    DiffTreeType::Since {
                        base: base_sha.clone().into(),
                        head: reviewed_sha.clone().into(),
                    },
                    cx,
                )
            })
            .await
            .with_context(|| format!("failed to diff {base_sha}..{reviewed_sha}"))??;

        let language_registry = project.read_with(cx, |project, _| project.languages().clone());
        let mut loaded = Vec::with_capacity(payload.pull_request.files.len());
        let mut listed_paths = std::collections::HashSet::<RepoPath>::default();

        for file in &payload.pull_request.files {
            let repo_path = RepoPath::new(&file.path)
                .with_context(|| format!("invalid Smart Review path {}", file.path))?;
            if !listed_paths.insert(repo_path.clone()) {
                bail!("Smart Review PR lists file {} more than once", file.path);
            }
            let status = tree_diff.entries.get(&repo_path).with_context(|| {
                format!(
                    "PR #{} path `{}` is not an added, modified, or deleted text file between {base_sha} and {reviewed_sha}; Smart Review does not support type changes or submodules",
                    payload.pull_request.number, file.path
                )
            })?;
            validate_tree_status(file, status, base_sha, reviewed_sha)?;

            let (base_text, head_text) = match file.status {
                SmartReviewFileStatus::Added => (
                    None,
                    Some(load_revision_text(repository, &repo_path, reviewed_sha, cx).await?),
                ),
                SmartReviewFileStatus::Modified => {
                    let base_text =
                        load_revision_text(repository, &repo_path, base_sha, cx).await?;
                    let head_text =
                        load_revision_text(repository, &repo_path, reviewed_sha, cx).await?;
                    (Some(base_text), Some(head_text))
                }
                SmartReviewFileStatus::Deleted => {
                    let base_text =
                        load_revision_text(repository, &repo_path, base_sha, cx).await?;
                    (Some(base_text), None)
                }
            };

            loaded.push(
                Self::build_loaded_file(
                    file,
                    payload.pull_request.number,
                    base_text,
                    head_text,
                    &language_registry,
                    cx,
                )
                .await?,
            );
        }

        if let Some((path, _)) = tree_diff
            .entries
            .iter()
            .find(|(path, _)| !listed_paths.contains(*path))
        {
            bail!(
                "PR #{} does not list changed path `{}` between {base_sha} and {reviewed_sha}; Smart Review only supports added, modified, and deleted text files",
                payload.pull_request.number,
                path.as_unix_str()
            );
        }

        Ok(loaded)
    }

    async fn build_loaded_file(
        file: &SmartReviewFile,
        pull_request_number: u64,
        base_text: Option<String>,
        head_text: Option<String>,
        language_registry: &Arc<language::LanguageRegistry>,
        cx: &mut AsyncApp,
    ) -> Result<LoadedFile> {
        let path = RelPath::new(Path::new(&file.path), PathStyle::Unix)
            .with_context(|| format!("invalid Smart Review path {}", file.path))?;
        // PR numbers are unique within a validated stack review, so using one as
        // the sort prefix keeps the same path distinct across PRs.
        let path_key = PathKey::with_sort_prefix(pull_request_number, path.into_owned().into());
        let language = language_registry
            .load_language_for_file_path(Path::new(&file.path))
            .await
            .log_err();

        let head_buffer = cx.new(|cx| {
            let mut buffer = Buffer::local(head_text.as_deref().unwrap_or_default(), cx);
            buffer.set_capability(Capability::ReadOnly, cx);
            buffer.set_language(language, cx);
            buffer
        });

        let diff = build_diff(base_text, &head_buffer, cx).await?;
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

        Ok(LoadedFile {
            file: file.clone(),
            path_key,
            head_buffer,
            diff,
            excerpt_ranges,
            additions,
            deletions,
        })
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
            provenance,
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
            provenance,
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

    fn provenance_label(&self) -> String {
        match &self.provenance {
            SmartReviewProvenance::Fixture { .. } => "fixture content · refs not resolved".into(),
            SmartReviewProvenance::Git {
                base_sha,
                reviewed_sha,
            } => format!(
                "Git content · base {} → reviewed {}",
                short_sha(base_sha),
                short_sha(reviewed_sha)
            ),
        }
    }

    /// In-memory fixture content for the single-PR fixture. The fixture path does
    /// not resolve payload refs; base and head text come directly from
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
            provenance: SmartReviewProvenance::Fixture {
                base_ref: "main".into(),
                head_ref: "feature/retry-backoff".into(),
            },
            pull_request: SmartReviewPullRequest {
                id: "fixture-pr".into(),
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

fn validate_tree_status(
    file: &SmartReviewFile,
    status: &TreeDiffStatus,
    base_sha: &str,
    reviewed_sha: &str,
) -> Result<()> {
    let matches = matches!(
        (file.status, status),
        (SmartReviewFileStatus::Added, TreeDiffStatus::Added)
            | (
                SmartReviewFileStatus::Modified,
                TreeDiffStatus::Modified { .. }
            )
            | (
                SmartReviewFileStatus::Deleted,
                TreeDiffStatus::Deleted { .. }
            )
    );
    if matches {
        Ok(())
    } else {
        bail!(
            "Smart Review file {} is {} in the PR but changed between {base_sha} and {reviewed_sha} as {status:?}",
            file.path,
            status_name(file.status),
        )
    }
}

fn status_name(status: SmartReviewFileStatus) -> &'static str {
    match status {
        SmartReviewFileStatus::Added => "added",
        SmartReviewFileStatus::Modified => "modified",
        SmartReviewFileStatus::Deleted => "deleted",
    }
}

async fn load_revision_text(
    repository: &Entity<Repository>,
    path: &RepoPath,
    revision: &str,
    cx: &mut AsyncApp,
) -> Result<String> {
    let context = format!(
        "failed to load `{}` at revision {revision}",
        path.as_unix_str()
    );
    let revision = revision.to_owned();
    repository
        .update(cx, |repository, cx| {
            repository.load_revision_text(path.clone(), revision, cx)
        })
        .await
        .context(context)
}

async fn build_diff(
    base_text: Option<String>,
    head_buffer: &Entity<Buffer>,
    cx: &mut AsyncApp,
) -> Result<Entity<BufferDiff>> {
    let head_snapshot = head_buffer.read_with(cx, |buffer, _| buffer.snapshot());
    let language = head_snapshot.language().cloned();
    let language_registry = head_buffer.read_with(cx, |buffer, _| buffer.language_registry());

    let diff = cx.new(|cx| BufferDiff::new(&head_snapshot.text, language, language_registry, cx));
    diff.update(cx, |diff, cx| {
        diff.set_base_text(base_text.map(Arc::from), head_snapshot.text.clone(), cx)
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
                                Label::new(self.provenance_label())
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

fn short_sha(sha: &str) -> &str {
    sha.get(..git::SHORT_SHA_LENGTH).unwrap_or(sha)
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
    use indoc::indoc;
    use project::{FakeFs, LocalProjectFlags};
    use serde_json::json;
    use settings::{DiffViewStyle, SettingsStore};
    use std::cell::RefCell;
    use std::path::{Path, PathBuf};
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

    #[allow(clippy::disallowed_methods)]
    fn git(root: &Path, args: &[&str]) -> String {
        let output = std::process::Command::new("git")
            .args(args)
            .current_dir(root)
            .env("GIT_CONFIG_GLOBAL", "")
            .env("GIT_CONFIG_SYSTEM", "")
            .env("GIT_AUTHOR_NAME", "test")
            .env("GIT_AUTHOR_EMAIL", "test@zed.dev")
            .env("GIT_COMMITTER_NAME", "test")
            .env("GIT_COMMITTER_EMAIL", "test@zed.dev")
            .output()
            .expect("run git");
        assert!(
            output.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout)
            .expect("git output")
            .trim()
            .to_owned()
    }

    fn write_worktree_file(root: &Path, path: &str, contents: &str) {
        let path = root.join(path);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).expect("create parent directory");
        }
        std::fs::write(path, contents).expect("write worktree file");
    }

    fn changed_file(path: &str, status: stack_review::FileStatus) -> stack_review::FileChange {
        stack_review::FileChange {
            path: stack_review::RelPath::parse(path).expect("valid test path"),
            status,
            overview: format!("Overview for {path}."),
        }
    }

    fn pull_request(
        id: &str,
        number: u64,
        base_sha: &str,
        reviewed_sha: &str,
        files: Vec<stack_review::FileChange>,
    ) -> stack_review::PullRequest {
        stack_review::PullRequest {
            id: id.into(),
            number,
            title: format!("PR {number}"),
            base_ref: "main".into(),
            base_sha: base_sha.into(),
            head_ref: format!("pr-{number}"),
            reviewed_sha: reviewed_sha.into(),
            overview: format!("Overview for PR {number}."),
            dir_overviews: Default::default(),
            files,
        }
    }

    fn review_model(pull_requests: Vec<stack_review::PullRequest>) -> stack_review::SmartReview {
        let stack = stack_review::Stack {
            number: 42,
            remote: "github.com/zed-industries/zed".into(),
            base_ref: "main".into(),
            head_ref: "stack".into(),
        };
        let review =
            stack_review::StackReview::new(stack, pull_requests).expect("valid stack review");
        let tour = stack_review::StackTour::new(
            42,
            vec![stack_review::TourStep {
                id: "overview".into(),
                group: "Review".into(),
                label: "Overview".into(),
                title: "Overview".into(),
                minutes: 1,
                pr: None,
                prose: vec!["Review the stack.".into()],
                look_for: Vec::new(),
                files: Vec::new(),
                questions: Vec::new(),
            }],
        )
        .expect("valid stack tour");
        stack_review::SmartReview::new(review, tour).expect("valid smart review")
    }

    async fn real_workspace(
        cx: &mut TestAppContext,
        root: &Path,
    ) -> (Entity<Repository>, Entity<Workspace>, AnyWindowHandle) {
        let real_fs: Arc<dyn fs::Fs> = fs::RealFs::new(None, cx.executor());
        cx.update(|cx| <dyn fs::Fs>::set_global(real_fs.clone(), cx));
        let project = Project::test(real_fs, [root], cx).await;
        project
            .update(cx, |project, cx| project.git_scans_complete(cx))
            .await;
        let repository = project.read_with(cx, |project, cx| {
            project
                .active_repository(cx)
                .expect("real Git repository should be active")
        });
        let (multi_workspace, cx) =
            cx.add_window_view(|window, cx| MultiWorkspace::test_new(project, window, cx));
        let window = cx.windows()[0];
        let workspace =
            multi_workspace.read_with(cx, |multi_workspace, _| multi_workspace.workspace().clone());
        (repository, workspace, window)
    }

    async fn open_review_in(
        cx: &mut VisualTestContext,
        repository: &Entity<Repository>,
        workspace: &Entity<Workspace>,
        review: stack_review::SmartReview,
        pull_request_id: &str,
    ) -> Result<Entity<SmartReview>> {
        workspace
            .update_in(cx, |workspace, window, cx| {
                SmartReview::open_review(
                    repository.clone(),
                    review,
                    pull_request_id,
                    workspace.weak_handle(),
                    window,
                    cx,
                )
            })
            .await
    }

    fn review_file_texts(
        review: &Entity<SmartReview>,
        cx: &mut VisualTestContext,
    ) -> Vec<(String, String, String)> {
        review.read_with(cx, |review, cx| {
            let rhs_editor = review.editor.read(cx).rhs_editor();
            let multibuffer = rhs_editor.read(cx).buffer().read(cx);
            let snapshot = multibuffer.snapshot(cx);
            let mut files = multibuffer
                .all_buffers()
                .into_iter()
                .map(|buffer| {
                    let buffer_id = buffer.read(cx).remote_id();
                    let path = snapshot
                        .path_for_buffer(buffer_id)
                        .expect("buffer has a path")
                        .path
                        .as_unix_str()
                        .to_owned();
                    let diff = multibuffer.diff_for(buffer_id).expect("buffer has a diff");
                    (
                        path,
                        diff.read(cx).base_text_string(cx).unwrap_or_default(),
                        buffer.read(cx).snapshot().text(),
                    )
                })
                .collect::<Vec<_>>();
            files.sort_by(|left, right| left.0.cmp(&right.0));
            files
        })
    }

    fn review_file_base_exists(
        review: &Entity<SmartReview>,
        cx: &mut VisualTestContext,
    ) -> Vec<(String, bool)> {
        review.read_with(cx, |review, cx| {
            let rhs_editor = review.editor.read(cx).rhs_editor();
            let multibuffer = rhs_editor.read(cx).buffer().read(cx);
            let snapshot = multibuffer.snapshot(cx);
            let mut files = multibuffer
                .all_buffers()
                .into_iter()
                .map(|buffer| {
                    let buffer_id = buffer.read(cx).remote_id();
                    let path = snapshot
                        .path_for_buffer(buffer_id)
                        .expect("buffer has a path")
                        .path
                        .as_unix_str()
                        .to_owned();
                    let diff = multibuffer.diff_for(buffer_id).expect("buffer has a diff");
                    (path, diff.read(cx).base_text_exists())
                })
                .collect::<Vec<_>>();
            files.sort_by(|left, right| left.0.cmp(&right.0));
            files
        })
    }

    fn review_file_sort_prefix(
        review: &Entity<SmartReview>,
        cx: &mut VisualTestContext,
    ) -> Option<u64> {
        review.read_with(cx, |review, cx| {
            let rhs_editor = review.editor.read(cx).rhs_editor();
            let multibuffer = rhs_editor.read(cx).buffer().read(cx);
            let snapshot = multibuffer.snapshot(cx);
            let buffer = multibuffer.all_buffers().into_iter().next()?;
            snapshot
                .path_for_buffer(buffer.read(cx).remote_id())
                .and_then(|path| path.sort_prefix)
        })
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
        assert_eq!(
            workspace.read_with(cx, |workspace, cx| {
                workspace.items_of_type::<SmartReview>(cx).count()
            }),
            0
        );
    }

    #[gpui::test]
    async fn test_git_review_loads_exact_commit_content_for_added_modified_and_deleted_files(
        cx: &mut TestAppContext,
    ) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let tree = util::test::TempTree::new(json!({
            "project": {
                ".git": {},
                "deleted.txt": "deleted\n",
                "empty-deleted.txt": "",
                "modified.txt": "base\n",
            }
        }));
        let root = tree.path().join("project");
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "base"]);
        let base_sha = git(&root, &["rev-parse", "HEAD"]);

        write_worktree_file(&root, "modified.txt", "reviewed\n");
        write_worktree_file(&root, "added.txt", "added\n");
        write_worktree_file(&root, "empty-added.txt", "");
        git(&root, &["rm", "deleted.txt", "empty-deleted.txt"]);
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "reviewed"]);
        let reviewed_sha = git(&root, &["rev-parse", "HEAD"]);

        let review = review_model(vec![pull_request(
            "p1",
            101,
            &base_sha,
            &reviewed_sha,
            vec![
                changed_file("added.txt", stack_review::FileStatus::Added),
                changed_file("deleted.txt", stack_review::FileStatus::Deleted),
                changed_file("empty-added.txt", stack_review::FileStatus::Added),
                changed_file("empty-deleted.txt", stack_review::FileStatus::Deleted),
                changed_file("modified.txt", stack_review::FileStatus::Modified),
            ],
        )]);

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review = open_review_in(&mut cx, &repository, &workspace, review, "p1")
            .await
            .expect("open Git-backed Smart Review");
        cx.run_until_parked();

        assert_eq!(
            review_file_texts(&smart_review, &mut cx),
            vec![
                ("added.txt".into(), String::new(), "added\n".into()),
                ("deleted.txt".into(), "deleted\n".into(), String::new()),
                ("empty-added.txt".into(), String::new(), String::new()),
                ("empty-deleted.txt".into(), String::new(), String::new()),
                ("modified.txt".into(), "base\n".into(), "reviewed\n".into()),
            ]
        );
        assert_eq!(
            review_file_base_exists(&smart_review, &mut cx),
            vec![
                ("added.txt".into(), false),
                ("deleted.txt".into(), true),
                ("empty-added.txt".into(), false),
                ("empty-deleted.txt".into(), true),
                ("modified.txt".into(), true),
            ]
        );
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| {
                review
                    .files
                    .iter()
                    .map(|file| {
                        (
                            file.path.clone(),
                            file.status,
                            file.additions,
                            file.deletions,
                        )
                    })
                    .collect::<Vec<_>>()
            }),
            vec![
                ("added.txt".into(), SmartReviewFileStatus::Added, 1, 0),
                ("deleted.txt".into(), SmartReviewFileStatus::Deleted, 0, 1),
                ("empty-added.txt".into(), SmartReviewFileStatus::Added, 0, 0),
                (
                    "empty-deleted.txt".into(),
                    SmartReviewFileStatus::Deleted,
                    0,
                    0
                ),
                ("modified.txt".into(), SmartReviewFileStatus::Modified, 1, 1),
            ]
        );
        assert!(smart_review.read_with(&mut cx, |review, cx| {
            review.editor.read(cx).rhs_editor().read(cx).read_only(cx)
        }));
    }

    #[gpui::test]
    async fn test_git_review_ignores_dirty_worktree(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let tree = util::test::TempTree::new(json!({
            "project": {
                ".git": {},
                "modified.txt": "base\n",
            }
        }));
        let root = tree.path().join("project");
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "base"]);
        let base_sha = git(&root, &["rev-parse", "HEAD"]);

        write_worktree_file(&root, "modified.txt", "reviewed\n");
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "reviewed"]);
        let reviewed_sha = git(&root, &["rev-parse", "HEAD"]);

        write_worktree_file(&root, "modified.txt", "dirty worktree\n");
        write_worktree_file(&root, "untracked.txt", "not part of the review\n");

        let review = review_model(vec![pull_request(
            "p1",
            101,
            &base_sha,
            &reviewed_sha,
            vec![changed_file(
                "modified.txt",
                stack_review::FileStatus::Modified,
            )],
        )]);

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review = open_review_in(&mut cx, &repository, &workspace, review, "p1")
            .await
            .expect("open Git-backed Smart Review");
        cx.run_until_parked();

        assert_eq!(
            review_file_texts(&smart_review, &mut cx),
            vec![("modified.txt".into(), "base\n".into(), "reviewed\n".into())]
        );
    }

    #[gpui::test]
    async fn test_git_review_uses_reviewed_sha_below_metadata_commit(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let tree = util::test::TempTree::new(json!({
            "project": {
                ".git": {},
                "modified.txt": "base\n",
            }
        }));
        let root = tree.path().join("project");
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "base"]);
        let base_sha = git(&root, &["rev-parse", "HEAD"]);

        write_worktree_file(&root, "modified.txt", "reviewed\n");
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "reviewed"]);
        let reviewed_sha = git(&root, &["rev-parse", "HEAD"]);

        write_worktree_file(&root, "modified.txt", "metadata commit\n");
        write_worktree_file(&root, "stack.review.json", "{}\n");
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "metadata"]);
        let metadata_sha = git(&root, &["rev-parse", "HEAD"]);
        assert_ne!(metadata_sha, reviewed_sha);

        let review = review_model(vec![pull_request(
            "p1",
            101,
            &base_sha,
            &reviewed_sha,
            vec![changed_file(
                "modified.txt",
                stack_review::FileStatus::Modified,
            )],
        )]);

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review = open_review_in(&mut cx, &repository, &workspace, review, "p1")
            .await
            .expect("open Git-backed Smart Review");
        cx.run_until_parked();

        assert_eq!(
            review_file_texts(&smart_review, &mut cx),
            vec![("modified.txt".into(), "base\n".into(), "reviewed\n".into())]
        );
        let label = smart_review.read_with(&mut cx, |review, _| review.provenance_label());
        assert!(label.contains(short_sha(&base_sha)));
        assert!(label.contains(short_sha(&reviewed_sha)));
        assert!(!label.contains(short_sha(&metadata_sha)));
    }

    #[gpui::test]
    async fn test_git_review_rejects_unknown_or_empty_pr_id(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let tree = util::test::TempTree::new(json!({
            "project": {
                ".git": {},
                "modified.txt": "base\n",
            }
        }));
        let root = tree.path().join("project");
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "base"]);
        let base_sha = git(&root, &["rev-parse", "HEAD"]);

        write_worktree_file(&root, "modified.txt", "reviewed\n");
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "reviewed"]);
        let reviewed_sha = git(&root, &["rev-parse", "HEAD"]);

        let review = review_model(vec![pull_request(
            "p1",
            101,
            &base_sha,
            &reviewed_sha,
            vec![changed_file(
                "modified.txt",
                stack_review::FileStatus::Modified,
            )],
        )]);

        let fileless_review = review_model(vec![pull_request(
            "empty",
            202,
            &base_sha,
            &reviewed_sha,
            vec![],
        )]);

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);

        for pull_request_id in ["missing", ""] {
            let result = open_review_in(
                &mut cx,
                &repository,
                &workspace,
                review.clone(),
                pull_request_id,
            )
            .await;
            assert!(
                result.is_err(),
                "PR id {pull_request_id:?} should be rejected"
            );
            assert_eq!(
                workspace.read_with(&mut cx, |workspace, cx| {
                    workspace.items_of_type::<SmartReview>(cx).count()
                }),
                0
            );
        }

        let result =
            open_review_in(&mut cx, &repository, &workspace, fileless_review, "empty").await;
        assert!(result.is_err(), "a fileless PR should be rejected");
        assert_eq!(
            workspace.read_with(&mut cx, |workspace, cx| {
                workspace.items_of_type::<SmartReview>(cx).count()
            }),
            0
        );
    }

    #[gpui::test]
    async fn test_git_review_rejects_incomplete_or_mismatched_file_content(
        cx: &mut TestAppContext,
    ) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let tree = util::test::TempTree::new(json!({
            "project": {
                ".git": {},
                "modified.txt": "base\n",
            }
        }));
        let root = tree.path().join("project");
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "base"]);
        let base_sha = git(&root, &["rev-parse", "HEAD"]);

        write_worktree_file(&root, "modified.txt", "reviewed\n");
        write_worktree_file(&root, "added.txt", "added\n");
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "reviewed"]);
        let reviewed_sha = git(&root, &["rev-parse", "HEAD"]);

        let incomplete = review_model(vec![pull_request(
            "p1",
            101,
            &base_sha,
            &reviewed_sha,
            vec![changed_file(
                "modified.txt",
                stack_review::FileStatus::Modified,
            )],
        )]);
        let mismatched = review_model(vec![pull_request(
            "p1",
            101,
            &base_sha,
            &reviewed_sha,
            vec![changed_file(
                "added.txt",
                stack_review::FileStatus::Modified,
            )],
        )]);

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);

        for (review, description) in [
            (incomplete, "unlisted changed path"),
            (mismatched, "mismatched file status"),
        ] {
            let result = open_review_in(&mut cx, &repository, &workspace, review, "p1").await;
            assert!(result.is_err(), "{description} should be rejected");
            assert_eq!(
                workspace.read_with(&mut cx, |workspace, cx| {
                    workspace.items_of_type::<SmartReview>(cx).count()
                }),
                0
            );
        }
    }

    #[gpui::test]
    async fn test_git_review_keeps_same_path_identity_across_prs(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let tree = util::test::TempTree::new(json!({
            "project": {
                ".git": {},
                "shared.txt": "base\n",
            }
        }));
        let root = tree.path().join("project");
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "base"]);
        let base_sha = git(&root, &["rev-parse", "HEAD"]);

        write_worktree_file(&root, "shared.txt", "one\n");
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "one"]);
        let one_sha = git(&root, &["rev-parse", "HEAD"]);

        write_worktree_file(&root, "shared.txt", "two\n");
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "two"]);
        let two_sha = git(&root, &["rev-parse", "HEAD"]);

        let review = review_model(vec![
            pull_request(
                "p1",
                101,
                &base_sha,
                &one_sha,
                vec![changed_file(
                    "shared.txt",
                    stack_review::FileStatus::Modified,
                )],
            ),
            pull_request(
                "p2",
                202,
                &one_sha,
                &two_sha,
                vec![changed_file(
                    "shared.txt",
                    stack_review::FileStatus::Modified,
                )],
            ),
        ]);

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let first = open_review_in(&mut cx, &repository, &workspace, review.clone(), "p1")
            .await
            .expect("open first PR");
        cx.run_until_parked();
        let second = open_review_in(&mut cx, &repository, &workspace, review, "p2")
            .await
            .expect("open second PR");
        cx.run_until_parked();

        assert_eq!(
            review_file_texts(&first, &mut cx),
            vec![("shared.txt".into(), "base\n".into(), "one\n".into())]
        );
        assert_eq!(
            review_file_texts(&second, &mut cx),
            vec![("shared.txt".into(), "one\n".into(), "two\n".into())]
        );
        assert_eq!(review_file_sort_prefix(&first, &mut cx), Some(101));
        assert_eq!(review_file_sort_prefix(&second, &mut cx), Some(202));
        assert_eq!(
            workspace.read_with(&mut cx, |workspace, cx| {
                workspace.items_of_type::<SmartReview>(cx).count()
            }),
            2
        );
    }

    fn capture_and_assert_smart_review(
        headless: &mut HeadlessAppContext,
        window_handle: AnyWindowHandle,
        path: &Path,
    ) {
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

        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).expect("create screenshot dir");
        }
        image.save(path).expect("save headless screenshot");
        println!(
            "saved headless SmartReview screenshot to {}",
            path.display()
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

        let path = std::env::var_os("SMART_REVIEW_HEADLESS_SCREENSHOT")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("target/smart-review-headless.png"));
        capture_and_assert_smart_review(&mut headless, window_handle, &path);
    }

    fn headless_real_fs_app_state(cx: &mut App) -> Arc<AppState> {
        let test_state = AppState::test(cx);
        let real_fs: Arc<dyn fs::Fs> = fs::RealFs::new(None, cx.background_executor().clone());
        <dyn fs::Fs>::set_global(real_fs.clone(), cx);
        Arc::new(AppState {
            languages: test_state.languages.clone(),
            client: test_state.client.clone(),
            user_store: test_state.user_store.clone(),
            workspace_store: test_state.workspace_store.clone(),
            fs: real_fs,
            build_window_options: test_state.build_window_options,
            node_runtime: test_state.node_runtime.clone(),
            session: test_state.session.clone(),
        })
    }

    #[test]
    #[ignore = "renders a PNG through the headless wgpu renderer; run explicitly"]
    fn render_git_backed_smart_review_headless() {
        let base_text = indoc! {r#"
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
        "#};
        let reviewed_text = indoc! {r#"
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
        "#};
        let added_text = "pub const DEFAULT_RETRIES: u32 = 3;\n";

        let tree = util::test::TempTree::new(json!({
            "project": {
                ".git": {},
                "transport.rs": base_text,
            }
        }));
        let root = tree.path().join("project");
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "base"]);
        let base_sha = git(&root, &["rev-parse", "HEAD"]);

        write_worktree_file(&root, "transport.rs", reviewed_text);
        write_worktree_file(&root, "config.rs", added_text);
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "reviewed"]);
        let reviewed_sha = git(&root, &["rev-parse", "HEAD"]);

        let text_system = Arc::new(CosmicTextSystem::new("sans"));
        let mut headless = HeadlessAppContext::with_platform(text_system, Arc::new(Assets), || {
            gpui_platform::current_headless_renderer()
        });
        headless.allow_parking();

        let app_state = headless.update(headless_real_fs_app_state);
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
                cx.new(|cx| Workspace::new(None, project.clone(), app_state.clone(), window, cx))
            })
            .expect("headless window");
        headless.run_until_parked();

        let workspace = window.root(&mut headless).expect("window root");
        let window_handle: AnyWindowHandle = window.into();

        let setup_done = Rc::new(RefCell::new(false));
        headless.update(|cx| {
            let project = project.clone();
            let root = root.clone();
            let setup_done = setup_done.clone();
            cx.spawn(async move |cx| {
                project
                    .update(cx, |project, cx| project.create_worktree(&root, true, cx))
                    .await
                    .expect("create real Git worktree");
                project
                    .update(cx, |project, cx| project.git_scans_complete(cx))
                    .await;
                *setup_done.borrow_mut() = true;
            })
            .detach();
        });
        for _ in 0..500 {
            headless.run_until_parked();
            if *setup_done.borrow() {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        assert!(
            *setup_done.borrow(),
            "real Git project setup should complete"
        );
        let repository = headless.update(|cx| {
            project.read_with(cx, |project, cx| {
                project
                    .active_repository(cx)
                    .expect("real Git repository should be active")
            })
        });

        let review = review_model(vec![pull_request(
            "p1",
            101,
            &base_sha,
            &reviewed_sha,
            vec![
                changed_file("config.rs", stack_review::FileStatus::Added),
                changed_file("transport.rs", stack_review::FileStatus::Modified),
            ],
        )]);
        let review_slot = Rc::new(RefCell::new(None));
        headless
            .update_window(window_handle, |_, window, cx| {
                let task = workspace.update(cx, |workspace, cx| {
                    SmartReview::open_review(
                        repository.clone(),
                        review,
                        "p1",
                        workspace.weak_handle(),
                        window,
                        cx,
                    )
                });
                let review_slot = review_slot.clone();
                cx.spawn(async move |_cx| {
                    let result = task.await.map_err(|error| format!("{error:#}"));
                    *review_slot.borrow_mut() = Some(result);
                })
                .detach();
            })
            .expect("open Git-backed Smart Review update");
        for _ in 0..500 {
            headless.run_until_parked();
            if review_slot.borrow().is_some() {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        }

        let review_result = review_slot.borrow();
        let review = review_result
            .as_ref()
            .expect("Git-backed Smart Review should open headlessly")
            .as_ref()
            .unwrap_or_else(|error| panic!("Git-backed Smart Review failed: {error}"))
            .clone();
        assert!(headless.update(|cx| {
            workspace
                .read(cx)
                .active_item_as::<SmartReview>(cx)
                .is_some_and(|active| active == review)
        }));

        let (label, files) = headless.update(|cx| {
            review.read_with(cx, |review, cx| {
                let rhs_editor = review.editor.read(cx).rhs_editor();
                let multibuffer = rhs_editor.read(cx).buffer().read(cx);
                let snapshot = multibuffer.snapshot(cx);
                let mut files = multibuffer
                    .all_buffers()
                    .into_iter()
                    .map(|buffer| {
                        let buffer_id = buffer.read(cx).remote_id();
                        let path = snapshot
                            .path_for_buffer(buffer_id)
                            .expect("buffer has a path")
                            .path
                            .as_unix_str()
                            .to_owned();
                        let diff = multibuffer.diff_for(buffer_id).expect("buffer has a diff");
                        (
                            path,
                            diff.read(cx).base_text_string(cx).unwrap_or_default(),
                            buffer.read(cx).snapshot().text(),
                        )
                    })
                    .collect::<Vec<_>>();
                files.sort_by(|left, right| left.0.cmp(&right.0));
                (review.provenance_label(), files)
            })
        });
        assert!(label.contains(short_sha(&base_sha)), "{label}");
        assert!(label.contains(short_sha(&reviewed_sha)), "{label}");
        assert_eq!(
            files,
            vec![
                ("config.rs".into(), String::new(), added_text.into()),
                (
                    "transport.rs".into(),
                    base_text.into(),
                    reviewed_text.into()
                ),
            ]
        );

        capture_and_assert_smart_review(
            &mut headless,
            window_handle,
            Path::new("/workspace/opendesign-review/git-backed-smart-review-gpui.png"),
        );
    }
}
