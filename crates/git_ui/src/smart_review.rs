use crate::commit_view::{GitBlob, build_buffer, worktree_id_for_repo_path};
use anyhow::{Context as _, Result, bail};
use buffer_diff::BufferDiff;
use collections::HashMap;
use editor::{
    Editor, EditorEvent, EditorSettings, HiddenDiffHunkRenderer, MultiBuffer, SplittableEditor,
    ToggleSplitDiff, multibuffer_context_lines,
};
use git::{
    repository::RepoPath,
    status::{DiffTreeType, TreeDiffStatus},
};
use gpui::{
    AnyElement, App, AppContext as _, AsyncApp, AsyncWindowContext, Bounds, Context,
    DefiniteLength, Entity, EventEmitter, FocusHandle, Focusable, IntoElement, Render, Role,
    ScrollHandle, SharedString, Subscription, Task, WeakEntity, Window, actions, div, point, px,
};
use language::{Buffer, Capability, OffsetRangeExt as _, Point};
use multi_buffer::PathKey;
use project::{Project, git_store::Repository};
use serde::Deserialize;
use settings::{DiffViewStyle, Settings};
use stack_review::{
    DirectoryEntry, FileStatus as StackFileStatus, PullRequest as StackPullRequest,
    SmartReview as StackReviewModel, StackReview, StackTour, TourStep as StackTourStep,
};
use std::{
    any::{Any, TypeId},
    cell::RefCell,
    collections::{BTreeMap, BTreeSet, HashMap as StdHashMap, HashSet},
    ops::Range,
    path::Path,
    rc::Rc,
    sync::Arc,
};
use ui::{DiffStat, Tooltip, prelude::*};
use util::{ResultExt as _, paths::PathStyle, rel_path::RelPath};
use workspace::{
    Item, ItemHandle as _, ItemNavHistory, ToolbarItemLocation, Workspace, item::ItemEvent,
    notifications::NotifyTaskExt, searchable::SearchableItemHandle,
};

actions!(
    smart_review,
    [
        /// Opens the stack review sidecars for the current branch.
        DeploySmartReview,
        /// Deploys the in-memory Smart Review fixture. Development only.
        DeploySmartReviewFixture,
        /// Switches Smart Review to the tree reading.
        ShowTree,
        /// Switches Smart Review to the tour reading.
        ShowTour,
        /// Selects the previous tour step.
        PreviousTourStep,
        /// Selects the next tour step.
        NextTourStep,
        /// Leaves the tour and opens the stack in the tree reading.
        OpenTourInTree,
    ]
);

/// Expanded file cards create one editor each. The cap keeps an expanded stack
/// from holding an editor for every file until viewport virtualization exists.
const MAX_EXPANDED_FILE_EDITORS: usize = 12;
const FILE_EDITOR_HEIGHT: f32 = 320.0;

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
    Sidecar {
        metadata_ref: String,
        metadata_sha: String,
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
/// [`SmartReview::open_review`] and [`SmartReview::open_stack`] read from exact
/// Git commits instead.
#[derive(Clone, Debug, Default)]
pub struct SmartReviewContent {
    pub files: Vec<SmartReviewFileContent>,
    /// Explicit prose for every directory implied by a fixture file path.
    pub dir_overviews: BTreeMap<String, String>,
}

#[derive(Clone, Debug)]
pub struct SmartReviewFileContent {
    pub path: String,
    pub base_text: String,
    pub head_text: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum SmartReviewNodeId {
    PullRequest(String),
    Directory {
        pull_request_id: String,
        path: String,
    },
    File {
        pull_request_id: String,
        path: String,
    },
    TourFile {
        step_id: String,
        pull_request_id: String,
        path: String,
    },
}

impl SmartReviewNodeId {
    fn pull_request(id: &str) -> Self {
        Self::PullRequest(id.to_owned())
    }

    fn directory(id: &str, path: &str) -> Self {
        Self::Directory {
            pull_request_id: id.to_owned(),
            path: path.to_owned(),
        }
    }

    fn file(id: &str, path: &str) -> Self {
        Self::File {
            pull_request_id: id.to_owned(),
            path: path.to_owned(),
        }
    }

    fn tour_file(step_id: &str, pull_request_id: &str, path: &str) -> Self {
        Self::TourFile {
            step_id: step_id.to_owned(),
            pull_request_id: pull_request_id.to_owned(),
            path: path.to_owned(),
        }
    }

    fn element_id(&self) -> String {
        format!("{self:?}")
    }

    fn is_tour_file(&self) -> bool {
        matches!(self, Self::TourFile { .. })
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum SmartReviewMode {
    #[default]
    Tree,
    Tour,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SmartReviewCrumbTarget {
    Stack,
    PullRequest(String),
    Directory {
        pull_request_id: String,
        path: String,
    },
    File {
        pull_request_id: String,
        path: String,
    },
    TourStep(usize),
}

impl SmartReviewCrumbTarget {
    fn element_id(&self) -> String {
        match self {
            SmartReviewCrumbTarget::Stack => "stack".into(),
            SmartReviewCrumbTarget::PullRequest(id) => format!("pr-{id}"),
            SmartReviewCrumbTarget::Directory {
                pull_request_id,
                path,
            } => format!("dir-{pull_request_id}-{path}"),
            SmartReviewCrumbTarget::File {
                pull_request_id,
                path,
            } => format!("file-{pull_request_id}-{path}"),
            SmartReviewCrumbTarget::TourStep(index) => format!("tour-step-{index}"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SmartReviewCrumbSeparator {
    Chevron,
    Slash,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct SmartReviewCrumb {
    label: String,
    target: SmartReviewCrumbTarget,
    separator: Option<SmartReviewCrumbSeparator>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SmartReviewTourNext {
    NextStep,
    OpenTree,
    None,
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

struct LoadedPullRequest {
    id: String,
    view: SmartReviewPullRequestView,
    files: Vec<LoadedFile>,
    base_sha: String,
    reviewed_sha: String,
}

struct SidecarMetadata {
    reference: String,
    sha: String,
}

struct LoadedSidecars {
    review: StackReview,
    tour: Option<StackTour>,
    metadata: SidecarMetadata,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct PullRequestTreeDocument {
    schema_version: u32,
    stack: stack_review::Stack,
    pr: StackPullRequest,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct PullRequestTourDocument {
    schema_version: u32,
    stack: stack_review::Stack,
    steps: Vec<StackTourStep>,
}

struct SmartReviewFileEditor {
    editor: Entity<SplittableEditor>,
    _editor_event_subscription: Subscription,
}

#[derive(Clone, Debug)]
struct SmartReviewFileView {
    path: String,
    status: SmartReviewFileStatus,
    overview: String,
    additions: u32,
    deletions: u32,
}

#[derive(Clone, Debug)]
struct SmartReviewDirectoryView {
    path: String,
    overview: String,
    entries: Vec<SmartReviewTreeEntry>,
    additions: u32,
    deletions: u32,
    tally: SmartReviewTally,
}

#[derive(Clone, Debug)]
enum SmartReviewTreeEntry {
    Directory(Box<SmartReviewDirectoryView>),
    File(usize),
}

#[derive(Clone, Debug)]
struct SmartReviewPullRequestView {
    id: String,
    number: u64,
    title: String,
    overview: String,
    files: Vec<SmartReviewFileView>,
    entries: Vec<SmartReviewTreeEntry>,
    additions: u32,
    deletions: u32,
    tally: SmartReviewTally,
}

#[derive(Clone, Debug, Default)]
struct SmartReviewTourView {
    steps: Vec<SmartReviewTourStepView>,
}

impl SmartReviewTourView {
    fn step(&self, index: usize) -> Option<&SmartReviewTourStepView> {
        self.steps.get(index)
    }

    fn is_empty(&self) -> bool {
        self.steps.is_empty()
    }
}

#[derive(Clone, Debug)]
struct SmartReviewTourStepView {
    id: String,
    group: String,
    label: String,
    title: String,
    minutes: u32,
    pull_request: Option<SmartReviewTourPullRequestView>,
    prose: Vec<String>,
    look_for: Vec<String>,
    citations: Vec<SmartReviewTourCitationView>,
    questions: Vec<SmartReviewTourQuestionView>,
}

#[derive(Clone, Debug)]
struct SmartReviewTourPullRequestView {
    number: u64,
}

#[derive(Clone, Debug)]
struct SmartReviewTourCitationView {
    pull_request_id: String,
    path: String,
    note: String,
    status: SmartReviewFileStatus,
    additions: u32,
    deletions: u32,
}

#[derive(Clone, Debug)]
struct SmartReviewTourQuestionView {
    question: String,
    source: String,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct SmartReviewTally {
    added: usize,
    modified: usize,
    removed: usize,
}

impl SmartReviewTally {
    fn add_status(&mut self, status: SmartReviewFileStatus) {
        match status {
            SmartReviewFileStatus::Added => self.added += 1,
            SmartReviewFileStatus::Modified => self.modified += 1,
            SmartReviewFileStatus::Deleted => self.removed += 1,
        }
    }

    fn merge(&mut self, other: Self) {
        self.added += other.added;
        self.modified += other.modified;
        self.removed += other.removed;
    }

    fn label(&self) -> String {
        let mut parts = Vec::new();
        if self.added > 0 {
            parts.push(format!("{} added", self.added));
        }
        if self.modified > 0 {
            parts.push(format!("{} modified", self.modified));
        }
        if self.removed > 0 {
            parts.push(format!("{} removed", self.removed));
        }
        if parts.is_empty() {
            "no file changes".to_owned()
        } else {
            parts.join(" · ")
        }
    }
}

fn pull_request_node_id(id: &str) -> SmartReviewNodeId {
    SmartReviewNodeId::pull_request(id)
}

fn directory_node_id(id: &str, path: &str) -> SmartReviewNodeId {
    SmartReviewNodeId::directory(id, path)
}

fn file_node_id(id: &str, path: &str) -> SmartReviewNodeId {
    SmartReviewNodeId::file(id, path)
}

fn tour_file_node_id(step_id: &str, pull_request_id: &str, path: &str) -> SmartReviewNodeId {
    SmartReviewNodeId::tour_file(step_id, pull_request_id, path)
}

/// Read-only stacked review tree. Every PR, directory, and file card keeps the
/// same header -> overview -> contents shape; folding hides children or the
/// diff but never the overview.
///
/// Revision text for every file is loaded up front for validation and stats.
/// File editors are separate from that content and exist only while a file is
/// visible and expanded.
pub struct SmartReview {
    stack_number: u64,
    remote: String,
    provenance: SmartReviewProvenance,
    pull_requests: Vec<SmartReviewPullRequestView>,
    loaded_files: StdHashMap<SmartReviewNodeId, LoadedFile>,
    expanded_nodes: HashSet<SmartReviewNodeId>,
    tour: Option<SmartReviewTourView>,
    mode: SmartReviewMode,
    tour_step_index: usize,
    visited_tour_steps: HashSet<String>,
    tour_expanded_files: HashSet<SmartReviewNodeId>,
    focused_node: Option<SmartReviewNodeId>,
    diff_view_style: DiffViewStyle,
    file_editors: HashMap<SmartReviewNodeId, SmartReviewFileEditor>,
    context_lines: u32,
    project: Entity<Project>,
    workspace: WeakEntity<Workspace>,
    focus_handle: FocusHandle,
    component_focus_handles: RefCell<StdHashMap<String, FocusHandle>>,
    node_bounds: Rc<RefCell<StdHashMap<SmartReviewNodeId, Bounds<gpui::Pixels>>>>,
    tree_scroll_handle: ScrollHandle,
    tour_scroll_handle: ScrollHandle,
}

impl SmartReview {
    pub(crate) fn register(workspace: &mut Workspace) {
        workspace.register_action(|workspace, _: &DeploySmartReview, window, cx| {
            Self::deploy_from_single_local_repository(workspace, window, cx);
        });
        workspace.register_action(|workspace, _: &DeploySmartReviewFixture, window, cx| {
            Self::deploy_fixture(workspace, window, cx);
        });
    }

    fn deploy_from_single_local_repository(
        workspace: &mut Workspace,
        window: &mut Window,
        cx: &mut Context<Workspace>,
    ) {
        let project = workspace.project();
        let target = {
            let project = project.read(cx);
            Self::deployment_target(project, cx)
        };
        let (repository, metadata_ref) = match target {
            Ok(target) => target,
            Err(error) => {
                workspace.show_error(format!("{error}"), cx);
                return;
            }
        };
        Self::open_stack_at_revision(
            repository,
            metadata_ref,
            workspace.weak_handle(),
            window,
            cx,
        )
        .detach_and_notify_err(workspace.weak_handle(), window, cx);
    }

    fn deployment_target(project: &Project, cx: &App) -> Result<(Entity<Repository>, String)> {
        let is_local = project.git_store().read(cx).is_local();
        let repositories = project
            .repositories(cx)
            .values()
            .cloned()
            .collect::<Vec<_>>();
        let repository = Self::select_deployment_repository(is_local, &repositories)?;
        let branch = repository
            .read(cx)
            .snapshot()
            .branch
            .context("Smart Review requires a checked-out branch; HEAD is detached")?;
        let metadata_ref = branch.ref_name.to_string();
        full_branch_name(&metadata_ref)?;
        Ok((repository, metadata_ref))
    }

    fn select_deployment_repository(
        is_local: bool,
        repositories: &[Entity<Repository>],
    ) -> Result<Entity<Repository>> {
        if !is_local {
            bail!("Smart Review only supports local repositories");
        }
        match repositories {
            [] => bail!("Smart Review requires an open Git repository"),
            [repository] => Ok(repository.clone()),
            repositories => bail!(
                "Smart Review requires exactly one Git repository in the workspace; found {}",
                repositories.len()
            ),
        }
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
            let loaded = vec![Self::load_fixture_content(&payload, &content, &project, cx).await?];
            let stack_number = payload.stack_number;
            let remote = payload.remote.clone();
            let provenance = payload.provenance.clone();
            Self::open_loaded(
                stack_number,
                remote,
                provenance,
                loaded,
                true,
                None,
                project,
                workspace,
                context_lines,
                cx,
            )
            .await
        })
    }

    /// Opens every PR in a validated stack, base-most first, loading revision
    /// text from each PR's exact base and reviewed commits.
    ///
    /// All PR content loads before the tab is created, so a failure on any PR
    /// leaves no partial tab. Editors are created only for expanded files, and
    /// at most [`MAX_EXPANDED_FILE_EDITORS`] are kept live until viewport
    /// virtualization exists.
    ///
    /// The caller selects the `repository` containing every PR's `base_sha` and
    /// `reviewed_sha`. Smart Review only supports added, modified, and deleted
    /// text files; type changes, submodules, and binary files are rejected.
    pub fn open_stack(
        repository: Entity<Repository>,
        review: StackReviewModel,
        workspace: WeakEntity<Workspace>,
        window: &mut Window,
        cx: &mut App,
    ) -> Task<Result<Entity<Self>>> {
        Self::open_git(
            repository,
            review.review().clone(),
            Some(review.tour().clone()),
            None,
            None,
            workspace,
            window,
            cx,
        )
    }

    /// Opens the per-PR stack review documents under `.zed/overviews` at an
    /// explicit metadata ref.
    ///
    /// Tree documents are `.zed/overviews/<PR_NUMBER>.tree.json`; tour
    /// documents are optional `.zed/overviews/<PR_NUMBER>.tour.json`. Names
    /// must be canonical: ASCII digits only, no sign prefix, no leading zeros.
    /// Every tour document must belong to a chain PR. The shared stack metadata
    /// and schema version must agree across documents,
    /// and the PR chain reconstructed from `baseRef`/`headRef` must connect the
    /// stack base to `stack.headRef`. `metadata_ref` must be the unambiguous
    /// full branch ref `refs/heads/<name>`; short branch names, tags, and raw
    /// commit SHAs are rejected.
    ///
    /// The metadata commit may sit above the reviewed commits. Metadata and code
    /// are read from that ref and the exact PR commits, so dirty worktree
    /// contents are ignored. Missing required tree documents, malformed
    /// documents, a broken or ambiguous chain, inconsistent metadata, a
    /// mismatched metadata ref, or a code load failure leaves no partial tab. A
    /// missing tour document simply contributes no steps; if no steps exist, the
    /// Tour reading is unavailable. A present tour document must contain at least
    /// one step; an empty `steps` array is invalid.
    pub fn open_stack_at_revision(
        repository: Entity<Repository>,
        metadata_ref: impl Into<String>,
        workspace: WeakEntity<Workspace>,
        window: &mut Window,
        cx: &mut App,
    ) -> Task<Result<Entity<Self>>> {
        let metadata_ref = metadata_ref.into();
        window.spawn(cx, async move |cx| {
            let sidecars = Self::load_sidecars(&repository, &metadata_ref, cx).await?;
            Self::open_validated(
                repository,
                sidecars.review,
                sidecars.tour,
                None,
                Some(sidecars.metadata),
                workspace,
                cx,
            )
            .await
        })
    }

    /// Opens one explicitly selected PR from a validated stack review.
    ///
    /// This is the single-PR compatibility path over the same tree loader used
    /// by [`Self::open_stack`].
    pub fn open_review(
        repository: Entity<Repository>,
        review: StackReviewModel,
        pull_request_id: impl Into<String>,
        workspace: WeakEntity<Workspace>,
        window: &mut Window,
        cx: &mut App,
    ) -> Task<Result<Entity<Self>>> {
        Self::open_git(
            repository,
            review.review().clone(),
            Some(review.tour().clone()),
            Some(pull_request_id.into()),
            None,
            workspace,
            window,
            cx,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn open_git(
        repository: Entity<Repository>,
        review: StackReview,
        tour: Option<StackTour>,
        pull_request_id: Option<String>,
        metadata: Option<SidecarMetadata>,
        workspace: WeakEntity<Workspace>,
        window: &mut Window,
        cx: &mut App,
    ) -> Task<Result<Entity<Self>>> {
        window.spawn(cx, async move |cx| {
            Self::open_validated(
                repository,
                review,
                tour,
                pull_request_id,
                metadata,
                workspace,
                cx,
            )
            .await
        })
    }

    #[allow(clippy::too_many_arguments)]
    async fn open_validated(
        repository: Entity<Repository>,
        review: StackReview,
        tour: Option<StackTour>,
        pull_request_id: Option<String>,
        metadata: Option<SidecarMetadata>,
        workspace: WeakEntity<Workspace>,
        cx: &mut AsyncWindowContext,
    ) -> Result<Entity<Self>> {
        let project = workspace.update(cx, |workspace, _| workspace.project().clone())?;
        let context_lines = cx.update(|_window, cx| multibuffer_context_lines(cx))?;
        let stack = review.stack().clone();
        let expand_files = pull_request_id.is_some();
        let loaded = Self::load_git_stack(
            &review,
            pull_request_id.as_deref(),
            &repository,
            &project,
            cx,
        )
        .await?;
        let provenance = match &metadata {
            Some(metadata) => Self::sidecar_provenance(&loaded, metadata),
            None => Self::git_provenance(&loaded),
        };
        let tour = match (pull_request_id, tour.as_ref()) {
            (None, Some(tour)) => Some(build_tour_view(tour, &loaded)?),
            _ => None,
        };
        Self::open_loaded(
            stack.number,
            stack.remote,
            provenance,
            loaded,
            expand_files,
            tour,
            project,
            workspace,
            context_lines,
            cx,
        )
        .await
    }

    async fn open_loaded(
        stack_number: u64,
        remote: String,
        provenance: SmartReviewProvenance,
        loaded: Vec<LoadedPullRequest>,
        expand_files: bool,
        tour: Option<SmartReviewTourView>,
        project: Entity<Project>,
        workspace: WeakEntity<Workspace>,
        context_lines: u32,
        cx: &mut AsyncWindowContext,
    ) -> Result<Entity<Self>> {
        let pull_requests = loaded.iter().map(|loaded| loaded.view.clone()).collect();
        let mut loaded_files = StdHashMap::default();
        for loaded_pull_request in loaded {
            for file in loaded_pull_request.files {
                loaded_files.insert(file_node_id(&loaded_pull_request.id, &file.file.path), file);
            }
        }

        let workspace_weak = workspace.clone();
        let review =
            workspace.update_in(cx, |workspace, window, cx| -> Result<Entity<Self>> {
                let review = cx.new(|cx| {
                    Self::new(
                        stack_number,
                        remote,
                        provenance,
                        pull_requests,
                        loaded_files,
                        context_lines,
                        project,
                        workspace_weak,
                        expand_files,
                        tour,
                        cx,
                    )
                });
                review.update(cx, |review, cx| review.sync_file_editors(window, cx))?;

                workspace.active_pane().update(cx, |pane, cx| {
                    pane.add_item(Box::new(review.clone()), true, true, None, window, cx);
                });

                Ok(review)
            })??;
        Ok(review)
    }

    fn new(
        stack_number: u64,
        remote: String,
        provenance: SmartReviewProvenance,
        pull_requests: Vec<SmartReviewPullRequestView>,
        loaded_files: StdHashMap<SmartReviewNodeId, LoadedFile>,
        context_lines: u32,
        project: Entity<Project>,
        workspace: WeakEntity<Workspace>,
        expand_files: bool,
        tour: Option<SmartReviewTourView>,
        cx: &mut Context<Self>,
    ) -> Self {
        let mut expanded_nodes = HashSet::default();
        for pull_request in &pull_requests {
            expanded_nodes.insert(pull_request_node_id(&pull_request.id));
            expand_directory_nodes(
                &pull_request.entries,
                &pull_request.id,
                &pull_request.files,
                expand_files,
                &mut expanded_nodes,
            );
        }

        Self {
            stack_number,
            remote,
            provenance,
            pull_requests,
            loaded_files,
            expanded_nodes,
            tour,
            mode: SmartReviewMode::Tree,
            tour_step_index: 0,
            visited_tour_steps: HashSet::default(),
            tour_expanded_files: HashSet::default(),
            focused_node: None,
            diff_view_style: EditorSettings::get_global(cx).diff_view_style,
            file_editors: HashMap::default(),
            context_lines,
            project,
            workspace,
            focus_handle: cx.focus_handle(),
            component_focus_handles: RefCell::new(StdHashMap::default()),
            node_bounds: Rc::new(RefCell::new(StdHashMap::default())),
            tree_scroll_handle: ScrollHandle::new(),
            tour_scroll_handle: ScrollHandle::new(),
        }
    }

    fn git_provenance(loaded: &[LoadedPullRequest]) -> SmartReviewProvenance {
        SmartReviewProvenance::Git {
            base_sha: loaded
                .first()
                .map(|pull_request| pull_request.base_sha.clone())
                .unwrap_or_default(),
            reviewed_sha: loaded
                .last()
                .map(|pull_request| pull_request.reviewed_sha.clone())
                .unwrap_or_default(),
        }
    }

    fn sidecar_provenance(
        loaded: &[LoadedPullRequest],
        metadata: &SidecarMetadata,
    ) -> SmartReviewProvenance {
        SmartReviewProvenance::Sidecar {
            metadata_ref: metadata.reference.clone(),
            metadata_sha: metadata.sha.clone(),
            base_sha: loaded
                .first()
                .map(|pull_request| pull_request.base_sha.clone())
                .unwrap_or_default(),
            reviewed_sha: loaded
                .last()
                .map(|pull_request| pull_request.reviewed_sha.clone())
                .unwrap_or_default(),
        }
    }

    async fn load_sidecars(
        repository: &Entity<Repository>,
        metadata_ref: &str,
        cx: &mut AsyncWindowContext,
    ) -> Result<LoadedSidecars> {
        let metadata_branch = full_branch_name(metadata_ref)?;

        let metadata = repository
            .update(cx, |repository, _| repository.show(metadata_ref.to_owned()))
            .await
            .with_context(|| {
                format!("Smart Review metadata ref `{metadata_ref}` does not resolve to a commit")
            })??;
        let metadata_revision = metadata.sha.to_string();

        let overviews_path = RepoPath::new(stack_review::OVERVIEWS_DIRECTORY)
            .context("invalid Smart Review overviews directory")?;
        let entries = repository
            .update(cx, |repository, cx| {
                repository.list_revision_directory(overviews_path, metadata_revision.clone(), cx)
            })
            .await
            .with_context(|| {
                format!(
                    "failed to list `{}` at `{metadata_ref}`",
                    stack_review::OVERVIEWS_DIRECTORY
                )
            })?;

        let mut tree_documents = Vec::new();
        let mut tour_documents = BTreeMap::new();
        for entry in entries {
            if let Some(number) = entry.name.strip_suffix(stack_review::TREE_DOCUMENT_SUFFIX) {
                let number = canonical_pr_number(number).with_context(|| {
                    format!("invalid Smart Review tree document name `{}`", entry.name)
                })?;
                tree_documents.push((number, entry.name));
            } else if let Some(number) = entry.name.strip_suffix(stack_review::TOUR_DOCUMENT_SUFFIX)
            {
                let number = canonical_pr_number(number).with_context(|| {
                    format!("invalid Smart Review tour document name `{}`", entry.name)
                })?;
                if tour_documents.insert(number, entry.name.clone()).is_some() {
                    bail!("duplicate Smart Review tour documents for PR #{number}");
                }
            }
        }
        tree_documents.sort_by_key(|(number, _)| *number);
        if tree_documents.is_empty() {
            bail!(
                "`{}` at `{metadata_ref}` contains no `{}` tree documents",
                stack_review::OVERVIEWS_DIRECTORY,
                stack_review::TREE_DOCUMENT_SUFFIX
            );
        }
        for pair in tree_documents.windows(2) {
            if pair[0].0 == pair[1].0 {
                bail!(
                    "duplicate Smart Review tree documents for PR #{}: `{}` and `{}`",
                    pair[0].0,
                    pair[0].1,
                    pair[1].1
                );
            }
        }

        let mut common_stack: Option<stack_review::Stack> = None;
        let mut pull_requests = Vec::with_capacity(tree_documents.len());
        for (number, name) in tree_documents {
            let path = RepoPath::new(&format!("{}/{name}", stack_review::OVERVIEWS_DIRECTORY))
                .with_context(|| format!("invalid Smart Review tree document path `{name}`"))?;
            let json = repository
                .update(cx, |repository, cx| {
                    repository.load_revision_text(path, metadata_revision.clone(), cx)
                })
                .await
                .with_context(|| format!("failed to read `{name}` at `{metadata_ref}`"))?;
            let document: PullRequestTreeDocument = serde_json::from_str(&json)
                .with_context(|| format!("invalid `{name}` at `{metadata_ref}`"))?;
            if document.schema_version != stack_review::SCHEMA_VERSION {
                bail!(
                    "`{name}` uses schemaVersion {}; Smart Review supports {}",
                    document.schema_version,
                    stack_review::SCHEMA_VERSION
                );
            }
            if document.pr.number != number {
                bail!(
                    "`{name}` describes PR #{}; the file name requires PR #{number}",
                    document.pr.number
                );
            }
            match &common_stack {
                Some(stack) if stack != &document.stack => {
                    bail!("`{name}` has stack metadata that differs from the other documents")
                }
                Some(_) => {}
                None => common_stack = Some(document.stack.clone()),
            }
            StackReview::new(document.stack.clone(), vec![document.pr.clone()])
                .with_context(|| format!("invalid `{name}` at `{metadata_ref}`"))?;
            pull_requests.push(document.pr);
        }

        let stack = common_stack.context("Smart Review found no stack metadata")?;
        if metadata_branch != stack.head_ref {
            bail!(
                "Smart Review metadata ref `{metadata_ref}` does not match stack.headRef `{}`",
                stack.head_ref
            );
        }
        let review = StackReview::new(stack.clone(), pull_requests).with_context(|| {
            format!("Smart Review tree documents at `{metadata_ref}` do not agree")
        })?;
        let ordered_pull_requests = order_pull_requests(&review)?
            .into_iter()
            .cloned()
            .collect::<Vec<_>>();
        let review = StackReview::new(stack.clone(), ordered_pull_requests)
            .with_context(|| format!("Smart Review stack at `{metadata_ref}` is invalid"))?;

        let mut tour_steps = Vec::new();
        let mut has_tour = false;
        for pull_request in review.prs() {
            let number = pull_request.number;
            let Some(name) = tour_documents.remove(&number) else {
                continue;
            };
            let path = RepoPath::new(&format!("{}/{name}", stack_review::OVERVIEWS_DIRECTORY))
                .with_context(|| format!("invalid Smart Review tour document path `{name}`"))?;
            let json = repository
                .update(cx, |repository, cx| {
                    repository.load_optional_revision_text(path, metadata_revision.clone(), cx)
                })
                .await
                .with_context(|| format!("failed to read `{name}` at `{metadata_ref}`"))?;
            let Some(json) = json else {
                bail!("`{name}` disappeared while reading the metadata snapshot");
            };
            has_tour = true;
            let document: PullRequestTourDocument = serde_json::from_str(&json)
                .with_context(|| format!("invalid `{name}` at `{metadata_ref}`"))?;
            if document.schema_version != stack_review::SCHEMA_VERSION {
                bail!(
                    "`{name}` uses schemaVersion {}; Smart Review supports {}",
                    document.schema_version,
                    stack_review::SCHEMA_VERSION
                );
            }
            if document.stack != stack {
                bail!("`{name}` has stack metadata that differs from the tree documents");
            }
            let tour = StackTour::new(stack.number, document.steps)
                .with_context(|| format!("invalid `{name}` at `{metadata_ref}`"))?;
            tour_steps.extend(tour.steps().iter().cloned());
        }
        if let Some((number, name)) = tour_documents.into_iter().next() {
            bail!(
                "`{name}` has no matching PR #{number} in the stack chain; tour documents must belong to a tree document"
            );
        }
        let tour = if has_tour {
            Some(StackTour::new(stack.number, tour_steps).with_context(|| {
                format!("Smart Review tour documents at `{metadata_ref}` do not agree")
            })?)
        } else {
            None
        };
        if let Some(tour) = tour.as_ref() {
            StackReviewModel::new(review.clone(), tour.clone()).with_context(|| {
                format!("Smart Review documents at `{metadata_ref}` do not agree")
            })?;
        }

        Ok(LoadedSidecars {
            review,
            tour,
            metadata: SidecarMetadata {
                reference: metadata_ref.to_owned(),
                sha: metadata_revision,
            },
        })
    }

    async fn load_git_stack(
        review: &StackReview,
        pull_request_id: Option<&str>,
        repository: &Entity<Repository>,
        project: &Entity<Project>,
        cx: &mut AsyncWindowContext,
    ) -> Result<Vec<LoadedPullRequest>> {
        let mut selected = Vec::new();
        match pull_request_id {
            Some(pull_request_id) => {
                if pull_request_id.trim().is_empty() {
                    bail!("Smart Review requires a PR id");
                }
                let pull_request = review.pull_request(pull_request_id).with_context(|| {
                    format!(
                        "Smart Review stack #{} has no PR `{pull_request_id}`",
                        review.stack().number
                    )
                })?;
                selected.push(pull_request);
            }
            None => selected.extend(review.prs()),
        }

        if selected.is_empty() {
            bail!(
                "Smart Review stack #{} has no pull requests",
                review.stack().number
            );
        }

        let mut loaded = Vec::with_capacity(selected.len());
        for pull_request in selected {
            if pull_request.files.is_empty() {
                bail!("Smart Review PR #{} has no files", pull_request.number);
            }
            loaded.push(Self::load_git_pull_request(pull_request, repository, project, cx).await?);
        }
        Ok(loaded)
    }

    async fn load_git_pull_request(
        pull_request: &StackPullRequest,
        repository: &Entity<Repository>,
        project: &Entity<Project>,
        cx: &mut AsyncWindowContext,
    ) -> Result<LoadedPullRequest> {
        let files = Self::load_git_files(pull_request, repository, project, cx).await?;
        let view = build_pull_request_view(pull_request, &files)?;
        Ok(LoadedPullRequest {
            id: pull_request.id.clone(),
            view,
            files,
            base_sha: pull_request.base_sha.clone(),
            reviewed_sha: pull_request.reviewed_sha.clone(),
        })
    }

    async fn load_git_files(
        pull_request: &StackPullRequest,
        repository: &Entity<Repository>,
        project: &Entity<Project>,
        cx: &mut AsyncWindowContext,
    ) -> Result<Vec<LoadedFile>> {
        let tree_diff = repository
            .update(cx, |repository, cx| {
                repository.diff_tree(
                    DiffTreeType::Since {
                        base: pull_request.base_sha.clone().into(),
                        head: pull_request.reviewed_sha.clone().into(),
                    },
                    cx,
                )
            })
            .await
            .with_context(|| {
                format!(
                    "failed to diff {}..{}",
                    pull_request.base_sha, pull_request.reviewed_sha
                )
            })??;

        let language_registry = project.read_with(cx, |project, _| project.languages().clone());
        let mut loaded = Vec::with_capacity(pull_request.files.len());
        let mut listed_paths = std::collections::HashSet::<RepoPath>::default();

        for file_change in &pull_request.files {
            let file = smart_review_file(file_change);
            let repo_path = RepoPath::new(&file.path)
                .with_context(|| format!("invalid Smart Review path {}", file.path))?;
            if is_overview_metadata_path(&repo_path) {
                bail!(
                    "PR #{} lists metadata path `{}`; `.zed/overviews` is reserved for Smart Review documents",
                    pull_request.number,
                    file.path
                );
            }
            if !listed_paths.insert(repo_path.clone()) {
                bail!("Smart Review PR lists file {} more than once", file.path);
            }
            let status = tree_diff.entries.get(&repo_path).with_context(|| {
                format!(
                    "PR #{} path `{}` is not an added, modified, or deleted text file between {} and {}; Smart Review does not support type changes or submodules",
                    pull_request.number,
                    file.path,
                    pull_request.base_sha,
                    pull_request.reviewed_sha
                )
            })?;
            validate_tree_status(
                &file,
                status,
                &pull_request.base_sha,
                &pull_request.reviewed_sha,
            )?;

            let (base_text, head_text) = match file.status {
                SmartReviewFileStatus::Added => (
                    None,
                    Some(
                        load_revision_text(repository, &repo_path, &pull_request.reviewed_sha, cx)
                            .await?,
                    ),
                ),
                SmartReviewFileStatus::Modified => {
                    let base_text =
                        load_revision_text(repository, &repo_path, &pull_request.base_sha, cx)
                            .await?;
                    let head_text =
                        load_revision_text(repository, &repo_path, &pull_request.reviewed_sha, cx)
                            .await?;
                    (Some(base_text), Some(head_text))
                }
                SmartReviewFileStatus::Deleted => (
                    Some(
                        load_revision_text(repository, &repo_path, &pull_request.base_sha, cx)
                            .await?,
                    ),
                    None,
                ),
            };

            loaded.push(
                Self::build_git_loaded_file(
                    &file,
                    pull_request.number,
                    base_text,
                    head_text,
                    repository,
                    project,
                    &language_registry,
                    cx,
                )
                .await?,
            );
        }

        if let Some((path, _)) = tree_diff
            .entries
            .iter()
            .find(|(path, _)| !listed_paths.contains(*path) && !is_overview_metadata_path(path))
        {
            bail!(
                "PR #{} does not list changed path `{}` between {} and {}; Smart Review only supports added, modified, and deleted text files",
                pull_request.number,
                path.as_unix_str(),
                pull_request.base_sha,
                pull_request.reviewed_sha
            );
        }

        Ok(loaded)
    }

    async fn load_fixture_content(
        payload: &SmartReviewPayload,
        content: &SmartReviewContent,
        project: &Entity<Project>,
        cx: &mut AsyncWindowContext,
    ) -> Result<LoadedPullRequest> {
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
                Self::build_fixture_loaded_file(
                    file,
                    payload.pull_request.number,
                    Some(file_content.base_text.clone()),
                    Some(file_content.head_text.clone()),
                    project,
                    &language_registry,
                    cx,
                )
                .await?,
            );
        }

        if let Some(path) = content_by_path.keys().next() {
            bail!("Smart Review content for unknown path {path}");
        }

        let pull_request = fixture_stack_pull_request(payload, content)?;
        let view = build_pull_request_view(&pull_request, &loaded)?;
        Ok(LoadedPullRequest {
            id: payload.pull_request.id.clone(),
            view,
            files: loaded,
            base_sha: String::new(),
            reviewed_sha: String::new(),
        })
    }

    async fn build_fixture_loaded_file(
        file: &SmartReviewFile,
        pull_request_number: u64,
        base_text: Option<String>,
        head_text: Option<String>,
        project: &Entity<Project>,
        language_registry: &Arc<language::LanguageRegistry>,
        cx: &mut AsyncWindowContext,
    ) -> Result<LoadedFile> {
        let repo_path = RepoPath::new(&file.path)
            .with_context(|| format!("invalid Smart Review path {}", file.path))?;
        let worktree_id = project
            .read_with(cx, |project, cx| {
                project
                    .worktrees(cx)
                    .next()
                    .map(|worktree| worktree.read(cx).id())
            })
            .context("Smart Review fixture project has no worktree")?;
        let display_name = repo_path
            .file_name()
            .map(|name| name.to_string())
            .unwrap_or_else(|| file.path.clone());
        let is_deleted = head_text.is_none();
        let blob = Arc::new(GitBlob {
            path: repo_path,
            worktree_id,
            is_deleted,
            is_binary: false,
            display_name,
        }) as Arc<dyn language::File>;

        let head_buffer =
            build_buffer(head_text.unwrap_or_default(), blob, language_registry, cx).await?;
        head_buffer.update(cx, |buffer, cx| {
            buffer.set_capability(Capability::ReadOnly, cx)
        });

        Self::finish_loaded_file(file, pull_request_number, base_text, head_buffer, cx).await
    }

    async fn build_git_loaded_file(
        file: &SmartReviewFile,
        pull_request_number: u64,
        base_text: Option<String>,
        head_text: Option<String>,
        repository: &Entity<Repository>,
        project: &Entity<Project>,
        language_registry: &Arc<language::LanguageRegistry>,
        cx: &mut AsyncWindowContext,
    ) -> Result<LoadedFile> {
        let repo_path = RepoPath::new(&file.path)
            .with_context(|| format!("invalid Smart Review path {}", file.path))?;
        let worktree_id = repository
            .read_with(cx, |repository, cx| {
                worktree_id_for_repo_path(repository, project.read(cx), &repo_path, cx)
            })
            .context("Smart Review repository has no worktree")?;
        let display_name = repo_path
            .file_name()
            .map(|name| name.to_string())
            .unwrap_or_else(|| file.path.clone());
        let is_deleted = head_text.is_none();
        let blob = Arc::new(GitBlob {
            path: repo_path,
            worktree_id,
            is_deleted,
            is_binary: false,
            display_name,
        }) as Arc<dyn language::File>;

        let head_buffer =
            build_buffer(head_text.unwrap_or_default(), blob, language_registry, cx).await?;
        head_buffer.update(cx, |buffer, cx| {
            buffer.set_capability(Capability::ReadOnly, cx)
        });

        Self::finish_loaded_file(file, pull_request_number, base_text, head_buffer, cx).await
    }

    async fn finish_loaded_file(
        file: &SmartReviewFile,
        pull_request_number: u64,
        base_text: Option<String>,
        head_buffer: Entity<Buffer>,
        cx: &mut AsyncApp,
    ) -> Result<LoadedFile> {
        let path = RelPath::new(Path::new(&file.path), PathStyle::Unix)
            .with_context(|| format!("invalid Smart Review path {}", file.path))?;
        // PR numbers are unique within a validated stack review, so using one as
        // the sort prefix keeps the same path distinct across PRs.
        let path_key = PathKey::with_sort_prefix(pull_request_number, path.into_owned().into());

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

    fn visible_expanded_file_ids(&self) -> Vec<SmartReviewNodeId> {
        let mut ids = Vec::new();
        for pull_request in &self.pull_requests {
            if !self
                .expanded_nodes
                .contains(&pull_request_node_id(&pull_request.id))
            {
                continue;
            }
            self.collect_visible_expanded_files(pull_request, &pull_request.entries, &mut ids);
        }
        ids
    }

    fn visible_tour_file_ids(&self) -> Vec<SmartReviewNodeId> {
        let Some(step) = self.current_tour_step() else {
            return Vec::new();
        };
        step.citations
            .iter()
            .filter_map(|citation| {
                let id = tour_file_node_id(&step.id, &citation.pull_request_id, &citation.path);
                self.tour_expanded_files.contains(&id).then_some(id)
            })
            .collect()
    }

    fn desired_file_editor_ids(&self) -> Vec<SmartReviewNodeId> {
        match self.mode {
            SmartReviewMode::Tree => self.visible_expanded_file_ids(),
            SmartReviewMode::Tour => self.visible_tour_file_ids(),
        }
    }

    fn loaded_file_for(&self, id: &SmartReviewNodeId) -> Option<&LoadedFile> {
        match id {
            SmartReviewNodeId::File { .. } => self.loaded_files.get(id),
            SmartReviewNodeId::TourFile {
                pull_request_id,
                path,
                ..
            } => self.loaded_files.get(&file_node_id(pull_request_id, path)),
            SmartReviewNodeId::PullRequest(_) | SmartReviewNodeId::Directory { .. } => None,
        }
    }

    fn collect_visible_expanded_files(
        &self,
        pull_request: &SmartReviewPullRequestView,
        entries: &[SmartReviewTreeEntry],
        ids: &mut Vec<SmartReviewNodeId>,
    ) {
        for entry in entries {
            match entry {
                SmartReviewTreeEntry::Directory(directory) => {
                    if self
                        .expanded_nodes
                        .contains(&directory_node_id(&pull_request.id, &directory.path))
                    {
                        self.collect_visible_expanded_files(pull_request, &directory.entries, ids);
                    }
                }
                SmartReviewTreeEntry::File(index) => {
                    let Some(file) = pull_request.files.get(*index) else {
                        continue;
                    };
                    let id = file_node_id(&pull_request.id, &file.path);
                    if self.expanded_nodes.contains(&id) {
                        ids.push(id);
                    }
                }
            }
        }
    }

    fn sync_file_editors(&mut self, window: &mut Window, cx: &mut Context<Self>) -> Result<()> {
        let desired = self.desired_file_editor_ids();
        let desired_set = desired.iter().cloned().collect::<HashSet<_>>();
        let editors_before = self.file_editors.len();
        self.file_editors.retain(|id, _| desired_set.contains(id));
        let mut editors_changed = editors_before != self.file_editors.len();
        let mut created = Vec::new();

        for id in desired {
            if self.file_editors.contains_key(&id)
                || created.iter().any(
                    |(created_id, _): &(SmartReviewNodeId, SmartReviewFileEditor)| {
                        created_id == &id
                    },
                )
            {
                continue;
            }
            if self.file_editors.len() + created.len() >= MAX_EXPANDED_FILE_EDITORS {
                break;
            }
            let loaded = self
                .loaded_file_for(&id)
                .with_context(|| format!("Smart Review has no loaded content for {id:?}"))?;
            created.push((id, self.create_file_editor(loaded, window, cx)?));
        }

        if !created.is_empty() {
            editors_changed = true;
            for (id, editor) in created {
                self.file_editors.insert(id, editor);
            }
        }
        if editors_changed {
            cx.notify();
        }
        Ok(())
    }

    fn create_file_editor(
        &self,
        loaded: &LoadedFile,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<SmartReviewFileEditor> {
        let multibuffer = cx.new(|cx| {
            let mut multibuffer = MultiBuffer::without_headers(Capability::ReadOnly);
            multibuffer.set_all_diff_hunks_expanded(cx);
            multibuffer
        });

        let workspace = self
            .workspace
            .upgrade()
            .context("Smart Review workspace was dropped")?;
        let editor = cx.new(|cx| {
            let mut editor = SplittableEditor::new(
                self.diff_view_style,
                multibuffer,
                self.project.clone(),
                workspace,
                window,
                cx,
            );
            editor.set_follows_global_diff_view_style(false);
            editor.set_minimum_split_diff_width_override(Some(0.0), window, cx);
            editor.set_diff_hunk_renderer(Some(Arc::new(HiddenDiffHunkRenderer)), cx);
            editor.rhs_editor().update(cx, |editor, _| {
                editor.set_read_only(true);
            });
            editor
        });

        let editor_event_subscription = cx.subscribe(&editor, |_, _, event: &EditorEvent, cx| {
            cx.emit(event.clone());
        });

        let buffer_id = loaded.head_buffer.read(cx).remote_id();
        editor.update(cx, |editor, cx| {
            editor.update_excerpts_for_path(
                loaded.path_key.clone(),
                loaded.head_buffer.clone(),
                loaded.excerpt_ranges.clone(),
                self.context_lines,
                loaded.diff.clone(),
                cx,
            );
        });

        let displayed = editor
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
            bail!(
                "Smart Review could not show a diff for {}",
                loaded.file.path
            );
        }

        Ok(SmartReviewFileEditor {
            editor,
            _editor_event_subscription: editor_event_subscription,
        })
    }

    fn set_node_open(
        &mut self,
        id: SmartReviewNodeId,
        open: bool,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<()> {
        let is_tour_file = id.is_tour_file();
        let changed = if is_tour_file {
            if open {
                self.tour_expanded_files.insert(id.clone())
            } else {
                self.tour_expanded_files.remove(&id)
            }
        } else if open {
            self.expanded_nodes.insert(id.clone())
        } else {
            self.expanded_nodes.remove(&id)
        };
        if !changed {
            return Ok(());
        }

        if let Err(error) = self.sync_file_editors(window, cx) {
            if is_tour_file {
                if open {
                    self.tour_expanded_files.remove(&id);
                } else {
                    self.tour_expanded_files.insert(id);
                }
            } else if open {
                self.expanded_nodes.remove(&id);
            } else {
                self.expanded_nodes.insert(id);
            }
            return Err(error);
        }
        cx.notify();
        Ok(())
    }

    fn toggle_node(
        &mut self,
        id: SmartReviewNodeId,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<()> {
        let open = !self.is_expanded(&id);
        self.set_node_open(id, open, window, cx)
    }

    fn toggle_collapse_all(&mut self, window: &mut Window, cx: &mut Context<Self>) -> Result<()> {
        if self.expanded_nodes.is_empty() {
            self.expand_all_nodes();
        } else {
            self.expanded_nodes.clear();
        }
        self.sync_file_editors(window, cx)?;
        cx.notify();
        Ok(())
    }

    fn expand_all_nodes(&mut self) {
        for pull_request in &self.pull_requests {
            self.expanded_nodes
                .insert(pull_request_node_id(&pull_request.id));
            expand_directory_nodes(
                &pull_request.entries,
                &pull_request.id,
                &pull_request.files,
                true,
                &mut self.expanded_nodes,
            );
        }
    }

    #[cfg(test)]
    fn file_editor(&self, pull_request_id: &str, path: &str) -> Option<&Entity<SplittableEditor>> {
        self.file_editors
            .get(&file_node_id(pull_request_id, path))
            .map(|editor| &editor.editor)
    }

    fn is_expanded(&self, id: &SmartReviewNodeId) -> bool {
        if id.is_tour_file() {
            self.tour_expanded_files.contains(id)
        } else {
            self.expanded_nodes.contains(id)
        }
    }

    fn file_editor_is_limited(&self, id: &SmartReviewNodeId) -> bool {
        self.is_expanded(id) && !self.file_editors.contains_key(id)
    }

    fn component_focus_handle(&self, key: &str, cx: &App) -> FocusHandle {
        self.component_focus_handles
            .borrow_mut()
            .entry(key.to_owned())
            .or_insert_with(|| cx.focus_handle())
            .clone()
    }

    fn focus_node(&mut self, id: Option<SmartReviewNodeId>) {
        self.focused_node = id;
    }

    fn open_ancestors(&mut self, id: &SmartReviewNodeId) -> bool {
        match id {
            SmartReviewNodeId::PullRequest(_) => false,
            SmartReviewNodeId::Directory {
                pull_request_id,
                path,
            } => self.open_pull_request_and_parent_directories(pull_request_id, path),
            SmartReviewNodeId::File {
                pull_request_id,
                path,
            } => self.open_pull_request_and_parent_directories(pull_request_id, path),
            SmartReviewNodeId::TourFile { .. } => false,
        }
    }

    fn open_pull_request_and_parent_directories(
        &mut self,
        pull_request_id: &str,
        path: &str,
    ) -> bool {
        let mut changed = self
            .expanded_nodes
            .insert(pull_request_node_id(pull_request_id));
        let mut prefix = String::new();
        let mut segments = path.split('/').peekable();
        while let Some(segment) = segments.next() {
            if segments.peek().is_none() {
                break;
            }
            if !prefix.is_empty() {
                prefix.push('/');
            }
            prefix.push_str(segment);
            changed |= self
                .expanded_nodes
                .insert(directory_node_id(pull_request_id, &prefix));
        }
        changed
    }

    fn reveal_node(
        &mut self,
        id: SmartReviewNodeId,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<()> {
        let opened = self.open_ancestors(&id);
        self.focused_node = Some(id.clone());
        if opened {
            self.sync_file_editors(window, cx)?;
        }

        let review = cx.entity().downgrade();
        window.defer(cx, move |_, cx| {
            review
                .update(cx, |this, cx| this.scroll_to_node(&id, cx))
                .log_err();
        });
        cx.notify();
        Ok(())
    }

    fn scroll_to_node(&mut self, id: &SmartReviewNodeId, cx: &mut Context<Self>) {
        let Some(bounds) = self.node_bounds.borrow().get(id).copied() else {
            return;
        };
        let viewport = self.tree_scroll_handle.bounds();
        if viewport.size.height <= px(0.) {
            return;
        }
        let offset = self.tree_scroll_handle.offset();
        let y = (offset.y + bounds.top() - viewport.top() - px(24.)).max(px(0.));
        self.tree_scroll_handle.set_offset(point(offset.x, y));
        cx.notify();
    }

    fn track_node(&self, id: SmartReviewNodeId, element: AnyElement) -> AnyElement {
        let node_bounds = self.node_bounds.clone();
        let tracked_id = id.clone();
        div()
            .on_children_prepainted(move |children, _, _| {
                if let Some(bounds) = children.first() {
                    node_bounds.borrow_mut().insert(tracked_id.clone(), *bounds);
                }
            })
            .id(format!("smart-review-node-{}", id.element_id()))
            .child(element)
            .into_any_element()
    }

    fn breadcrumbs(&self) -> Vec<SmartReviewCrumb> {
        if self.mode == SmartReviewMode::Tour {
            let stack = SmartReviewCrumb {
                label: "Tour".to_owned(),
                target: SmartReviewCrumbTarget::TourStep(0),
                separator: Some(SmartReviewCrumbSeparator::Chevron),
            };
            return match self.current_tour_step() {
                Some(step) => vec![
                    stack,
                    SmartReviewCrumb {
                        label: step.label.clone(),
                        target: SmartReviewCrumbTarget::TourStep(self.tour_step_index),
                        separator: None,
                    },
                ],
                None => vec![SmartReviewCrumb {
                    separator: None,
                    ..stack
                }],
            };
        }

        let stack = SmartReviewCrumb {
            label: format!("Stack #{}", self.stack_number),
            target: SmartReviewCrumbTarget::Stack,
            separator: None,
        };
        let Some(id) = self.focused_node.as_ref() else {
            return vec![stack];
        };

        let (pull_request_id, path, is_file) = match id {
            SmartReviewNodeId::PullRequest(pull_request_id) => (pull_request_id, None, false),
            SmartReviewNodeId::Directory {
                pull_request_id,
                path,
            } => (pull_request_id, Some(path.as_str()), false),
            SmartReviewNodeId::File {
                pull_request_id,
                path,
            } => (pull_request_id, Some(path.as_str()), true),
            SmartReviewNodeId::TourFile { .. } => return vec![stack],
        };
        let Some(pull_request) = self
            .pull_requests
            .iter()
            .find(|pull_request| &pull_request.id == pull_request_id)
        else {
            return vec![stack];
        };

        let mut crumbs = vec![SmartReviewCrumb {
            separator: Some(SmartReviewCrumbSeparator::Chevron),
            ..stack
        }];
        let pull_request_crumb = SmartReviewCrumb {
            label: format!("PR #{}", pull_request.number),
            target: SmartReviewCrumbTarget::PullRequest(pull_request_id.clone()),
            separator: path.map(|_| SmartReviewCrumbSeparator::Slash),
        };
        crumbs.push(pull_request_crumb);

        let Some(path) = path else {
            return crumbs;
        };
        let segments = path.split('/').collect::<Vec<_>>();
        if segments.is_empty() {
            return crumbs;
        }
        let directory_count = if is_file {
            segments.len().saturating_sub(1)
        } else {
            segments.len()
        };
        for (index, segment) in segments.iter().take(directory_count).enumerate() {
            let path = segments[..=index].join("/");
            crumbs.push(SmartReviewCrumb {
                label: (*segment).to_owned(),
                target: SmartReviewCrumbTarget::Directory {
                    pull_request_id: pull_request_id.clone(),
                    path,
                },
                separator: Some(SmartReviewCrumbSeparator::Slash),
            });
        }
        if is_file {
            crumbs.push(SmartReviewCrumb {
                label: segments.last().copied().unwrap_or_default().to_owned(),
                target: SmartReviewCrumbTarget::File {
                    pull_request_id: pull_request_id.clone(),
                    path: path.to_owned(),
                },
                separator: None,
            });
        } else if let Some(last) = crumbs.last_mut() {
            last.separator = None;
        }
        crumbs
    }

    fn select_breadcrumb(
        &mut self,
        target: SmartReviewCrumbTarget,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<()> {
        match target {
            SmartReviewCrumbTarget::Stack => {
                self.focused_node = None;
                self.tree_scroll_handle.set_offset(point(px(0.), px(0.)));
                cx.notify();
            }
            SmartReviewCrumbTarget::TourStep(index) => {
                self.select_tour_step(index, window, cx)?;
            }
            SmartReviewCrumbTarget::PullRequest(pull_request_id) => {
                self.reveal_node(pull_request_node_id(&pull_request_id), window, cx)?;
            }
            SmartReviewCrumbTarget::Directory {
                pull_request_id,
                path,
            } => {
                self.reveal_node(directory_node_id(&pull_request_id, &path), window, cx)?;
            }
            SmartReviewCrumbTarget::File {
                pull_request_id,
                path,
            } => {
                self.reveal_node(file_node_id(&pull_request_id, &path), window, cx)?;
            }
        }
        Ok(())
    }

    fn set_diff_view_style(
        &mut self,
        style: DiffViewStyle,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<()> {
        if self.diff_view_style == style {
            return Ok(());
        }
        self.diff_view_style = style;
        for file_editor in self.file_editors.values() {
            file_editor.editor.update(cx, |editor, cx| {
                if editor.diff_view_style() != style {
                    editor.toggle_split(&ToggleSplitDiff, window, cx);
                }
            });
        }
        cx.notify();
        Ok(())
    }

    fn open_file(
        &mut self,
        id: &SmartReviewNodeId,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<()> {
        let loaded = self
            .loaded_file_for(id)
            .with_context(|| format!("Smart Review has no loaded content for {id:?}"))?;
        let buffer = loaded.head_buffer.clone();
        let workspace = self
            .workspace
            .upgrade()
            .context("Smart Review workspace was dropped")?;
        window.defer(cx, move |window, cx| {
            workspace
                .downgrade()
                .update(cx, |workspace, cx| {
                    let existing = workspace.panes().iter().find_map(|pane| {
                        let index =
                            pane.read(cx)
                                .items()
                                .enumerate()
                                .find_map(|(index, item)| {
                                    let editor = item.downcast::<Editor>()?;
                                    let singleton =
                                        editor.read(cx).buffer().read(cx).as_singleton()?;
                                    (singleton == buffer).then_some(index)
                                })?;
                        Some((pane.clone(), index))
                    });
                    if let Some((pane, index)) = existing {
                        pane.update(cx, |pane, cx| {
                            pane.activate_item(index, true, true, window, cx);
                        });
                        return;
                    }

                    let editor = workspace.open_project_item::<Editor>(
                        None,
                        buffer.clone(),
                        true,
                        true,
                        false,
                        false,
                        window,
                        cx,
                    );
                    editor.update(cx, |editor, _| editor.set_read_only(true));
                })
                .log_err();
        });
        Ok(())
    }

    #[cfg(test)]
    fn tour_file_editor(
        &self,
        step_id: &str,
        pull_request_id: &str,
        path: &str,
    ) -> Option<&Entity<SplittableEditor>> {
        self.file_editors
            .get(&tour_file_node_id(step_id, pull_request_id, path))
            .map(|editor| &editor.editor)
    }

    fn current_tour_step(&self) -> Option<&SmartReviewTourStepView> {
        self.tour.as_ref()?.step(self.tour_step_index)
    }

    fn tour_next_action(&self) -> SmartReviewTourNext {
        let Some(tour) = self.tour.as_ref() else {
            return SmartReviewTourNext::None;
        };
        if tour.is_empty() {
            return SmartReviewTourNext::None;
        }
        if self.tour_step_index + 1 < tour.steps.len() {
            SmartReviewTourNext::NextStep
        } else {
            SmartReviewTourNext::OpenTree
        }
    }

    fn switch_mode(
        &mut self,
        mode: SmartReviewMode,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<()> {
        if mode == SmartReviewMode::Tour && self.tour.is_none() {
            return Ok(());
        }
        if self.mode == mode {
            return Ok(());
        }

        self.mode = mode;
        self.tree_scroll_handle.set_offset(point(px(0.), px(0.)));
        self.tour_scroll_handle.set_offset(point(px(0.), px(0.)));
        if mode == SmartReviewMode::Tour {
            self.visit_current_tour_step();
        }
        self.sync_file_editors(window, cx)?;
        cx.notify();
        Ok(())
    }

    fn select_tour_step(
        &mut self,
        index: usize,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Result<()> {
        let Some(tour) = self.tour.as_ref() else {
            return Ok(());
        };
        if tour.is_empty() {
            return Ok(());
        }
        let index = index.min(tour.steps.len() - 1);
        if index == self.tour_step_index {
            return Ok(());
        }

        self.tour_step_index = index;
        self.tour_scroll_handle.set_offset(point(px(0.), px(0.)));
        self.visit_current_tour_step();
        self.sync_file_editors(window, cx)?;
        cx.notify();
        Ok(())
    }

    fn previous_tour_step(&mut self, window: &mut Window, cx: &mut Context<Self>) -> Result<()> {
        if self.mode != SmartReviewMode::Tour {
            return Ok(());
        }
        self.select_tour_step(self.tour_step_index.saturating_sub(1), window, cx)
    }

    fn next_tour_step(&mut self, window: &mut Window, cx: &mut Context<Self>) -> Result<()> {
        if self.mode != SmartReviewMode::Tour {
            return Ok(());
        }
        if self.tour_next_action() != SmartReviewTourNext::NextStep {
            return Ok(());
        }
        self.select_tour_step(self.tour_step_index + 1, window, cx)
    }

    fn visit_current_tour_step(&mut self) {
        let Some(step) = self.current_tour_step() else {
            return;
        };
        let step_id = step.id.clone();
        let files = step
            .citations
            .iter()
            .map(|citation| (citation.pull_request_id.clone(), citation.path.clone()))
            .collect::<Vec<_>>();
        if !self.visited_tour_steps.insert(step_id.clone()) {
            return;
        }
        for (pull_request_id, path) in files {
            self.tour_expanded_files
                .insert(tour_file_node_id(&step_id, &pull_request_id, &path));
        }
    }

    fn totals(&self) -> (usize, u32, u32) {
        let mut files = 0;
        let mut additions = 0;
        let mut deletions = 0;
        for pull_request in &self.pull_requests {
            files += pull_request.files.len();
            additions += pull_request.additions;
            deletions += pull_request.deletions;
        }
        (files, additions, deletions)
    }

    fn provenance_label(&self) -> String {
        match &self.provenance {
            SmartReviewProvenance::Fixture { .. } => "fixture · refs unresolved".into(),
            SmartReviewProvenance::Git {
                base_sha,
                reviewed_sha,
            } => {
                let mut label =
                    format!("Git {} → {}", short_sha(base_sha), short_sha(reviewed_sha));
                if self.pull_requests.len() > 1 {
                    label.push_str(&format!(" · {} PRs", self.pull_requests.len()));
                }
                label
            }
            SmartReviewProvenance::Sidecar {
                metadata_ref,
                metadata_sha,
                base_sha,
                reviewed_sha,
            } => {
                let mut label = format!(
                    "Sidecar {} @ {} ({}) · {} → {}",
                    stack_review::OVERVIEWS_DIRECTORY,
                    metadata_ref,
                    short_sha(metadata_sha),
                    short_sha(base_sha),
                    short_sha(reviewed_sha)
                );
                if self.pull_requests.len() > 1 {
                    label.push_str(&format!(" · {} PRs", self.pull_requests.len()));
                }
                label
            }
        }
    }

    fn render_pull_request(&self, index: usize, cx: &mut Context<Self>) -> AnyElement {
        let Some(pull_request) = self.pull_requests.get(index) else {
            return div().into_any_element();
        };
        let id = pull_request_node_id(&pull_request.id);
        let open = self.is_expanded(&id);
        let mut children = Vec::new();
        if open {
            for entry in &pull_request.entries {
                children.push(self.render_tree_entry(pull_request, entry, cx));
            }
        }

        let toggle_id = id.clone();
        let focus_id = id.clone();
        let row = h_flex()
            .id(format!("smart-review-pr-row-{}", id.element_id()))
            .gap_2()
            .px_2()
            .py_1()
            .cursor_pointer()
            .on_click(cx.listener(move |this, _, window, cx| {
                this.focus_node(Some(focus_id.clone()));
                this.toggle_node(toggle_id.clone(), window, cx).log_err();
            }))
            .child(
                Icon::new(if open {
                    IconName::ChevronDown
                } else {
                    IconName::ChevronRight
                })
                .size(IconSize::XSmall)
                .color(Color::Muted),
            )
            .child(
                Label::new(format!("#{}", pull_request.number)).weight(gpui::FontWeight::SEMIBOLD),
            )
            .child(
                Label::new(pull_request.title.clone())
                    .flex_1()
                    .truncate()
                    .color(Color::Muted),
            )
            .child(DiffStat::new(
                format!("smart-review-pr-stat-{}", id.element_id()),
                pull_request.additions as usize,
                pull_request.deletions as usize,
            ));

        let overview = Label::new(pull_request.overview.clone())
            .size(LabelSize::Small)
            .color(Color::Muted)
            .render_code_spans();

        let mut card = v_flex()
            .id(format!("smart-review-pr-card-{}", id.element_id()))
            .border_1()
            .border_color(cx.theme().colors().border)
            .rounded_md()
            .overflow_hidden()
            .bg(cx.theme().colors().editor_background)
            .child(row)
            .child(div().px_2().pb_2().child(overview));

        if open {
            card = card.child(v_flex().pl_2().gap_1().children(children));
        } else {
            card = card.child(self.render_tally_footer(id.clone(), pull_request.tally, cx));
        }

        self.track_node(id, card.into_any_element())
    }

    fn render_tree_entry(
        &self,
        pull_request: &SmartReviewPullRequestView,
        entry: &SmartReviewTreeEntry,
        cx: &mut Context<Self>,
    ) -> AnyElement {
        match entry {
            SmartReviewTreeEntry::Directory(directory) => {
                self.render_directory(pull_request, directory, cx)
            }
            SmartReviewTreeEntry::File(index) => self.render_file(pull_request, *index, cx),
        }
    }

    fn render_directory(
        &self,
        pull_request: &SmartReviewPullRequestView,
        directory: &SmartReviewDirectoryView,
        cx: &mut Context<Self>,
    ) -> AnyElement {
        let id = directory_node_id(&pull_request.id, &directory.path);
        let open = self.is_expanded(&id);
        let name = directory
            .path
            .rsplit('/')
            .next()
            .unwrap_or(&directory.path)
            .to_owned();
        let mut children = Vec::new();
        if open {
            for entry in &directory.entries {
                children.push(self.render_tree_entry(pull_request, entry, cx));
            }
        }

        let toggle_id = id.clone();
        let focus_id = id.clone();
        let row = h_flex()
            .id(format!("smart-review-dir-row-{}", id.element_id()))
            .gap_2()
            .px_2()
            .py_1()
            .cursor_pointer()
            .on_click(cx.listener(move |this, _, window, cx| {
                this.focus_node(Some(focus_id.clone()));
                this.toggle_node(toggle_id.clone(), window, cx).log_err();
            }))
            .child(
                Icon::new(if open {
                    IconName::ChevronDown
                } else {
                    IconName::ChevronRight
                })
                .size(IconSize::XSmall)
                .color(Color::Muted),
            )
            .child(
                Icon::new(if open {
                    IconName::FolderOpen
                } else {
                    IconName::Folder
                })
                .size(IconSize::XSmall)
                .color(Color::Muted),
            )
            .child(Label::new(name).flex_1().truncate())
            .child(DiffStat::new(
                format!("smart-review-dir-stat-{}", id.element_id()),
                directory.additions as usize,
                directory.deletions as usize,
            ));

        let overview = Label::new(directory.overview.clone())
            .size(LabelSize::Small)
            .color(Color::Muted)
            .render_code_spans();

        let mut card = v_flex()
            .id(format!("smart-review-dir-card-{}", id.element_id()))
            .border_1()
            .border_color(cx.theme().colors().border)
            .rounded_md()
            .overflow_hidden()
            .bg(cx.theme().colors().editor_background)
            .child(row)
            .child(div().px_2().pb_2().child(overview));

        if open {
            card = card.child(v_flex().pl_2().gap_1().children(children));
        } else {
            card = card.child(self.render_tally_footer(id.clone(), directory.tally, cx));
        }

        self.track_node(id, card.into_any_element())
    }

    fn render_file(
        &self,
        pull_request: &SmartReviewPullRequestView,
        index: usize,
        cx: &mut Context<Self>,
    ) -> AnyElement {
        let Some(file) = pull_request.files.get(index) else {
            return div().into_any_element();
        };
        let id = file_node_id(&pull_request.id, &file.path);
        let open = self.is_expanded(&id);
        let name = file
            .path
            .rsplit('/')
            .next()
            .unwrap_or(&file.path)
            .to_owned();

        let toggle_id = id.clone();
        let focus_id = id.clone();
        let open_file_id = id.clone();
        let row = h_flex()
            .id(format!("smart-review-file-row-{}", id.element_id()))
            .gap_2()
            .px_2()
            .py_1()
            .cursor_pointer()
            .on_click(cx.listener(move |this, _, window, cx| {
                this.focus_node(Some(focus_id.clone()));
                this.toggle_node(toggle_id.clone(), window, cx).log_err();
            }))
            .child(
                Icon::new(if open {
                    IconName::ChevronDown
                } else {
                    IconName::ChevronRight
                })
                .size(IconSize::XSmall)
                .color(Color::Muted),
            )
            .child(
                Icon::new(IconName::File)
                    .size(IconSize::XSmall)
                    .color(Color::Muted),
            )
            .child(
                Label::new(name)
                    .flex_1()
                    .truncate()
                    .size(LabelSize::Small)
                    .color(status_color(file.status)),
            )
            .child(DiffStat::new(
                format!("smart-review-file-stat-{}", id.element_id()),
                file.additions as usize,
                file.deletions as usize,
            ))
            .child(
                Button::new(
                    format!("smart-review-open-file-{}", id.element_id()),
                    "Open File",
                )
                .size(ButtonSize::Compact)
                .on_click(cx.listener(move |this, _, window, cx| {
                    this.open_file(&open_file_id, window, cx).log_err();
                })),
            );

        let overview = Label::new(file.overview.clone())
            .size(LabelSize::Small)
            .color(Color::Muted)
            .render_code_spans();

        let mut card = v_flex()
            .id(format!("smart-review-file-card-{}", id.element_id()))
            .border_1()
            .border_color(cx.theme().colors().border)
            .rounded_md()
            .overflow_hidden()
            .bg(cx.theme().colors().editor_background)
            .child(row)
            .child(div().px_2().pb_2().child(overview));

        if open {
            if let Some(editor) = self.file_editors.get(&id) {
                card = card.child(
                    div()
                        .h(px(FILE_EDITOR_HEIGHT))
                        .border_t_1()
                        .border_color(cx.theme().colors().border_variant)
                        .child(editor.editor.clone()),
                );
            } else if self.file_editor_is_limited(&id) {
                card = card.child(
                    div().px_2().pb_2().child(
                        Label::new("Editor limit reached. Fold another file to show this diff.")
                            .size(LabelSize::XSmall)
                            .color(Color::Muted),
                    ),
                );
            }
        }

        self.track_node(id, card.into_any_element())
    }

    fn render_tally_footer(
        &self,
        id: SmartReviewNodeId,
        tally: SmartReviewTally,
        cx: &mut Context<Self>,
    ) -> AnyElement {
        let toggle_id = id.clone();
        h_flex()
            .id(format!("smart-review-footer-{}", id.element_id()))
            .justify_center()
            .py_1()
            .cursor_pointer()
            .hover(|style| style.bg(cx.theme().colors().element_hover))
            .on_click(cx.listener(move |this, _, window, cx| {
                this.set_node_open(toggle_id.clone(), true, window, cx)
                    .log_err();
            }))
            .child(
                Label::new(tally.label())
                    .size(LabelSize::XSmall)
                    .color(Color::Muted),
            )
            .into_any_element()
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
            dir_overviews: [
                ("crates", "The replay crate lives here."),
                ("crates/replay", "Replay owns the transport retry policy."),
                (
                    "crates/replay/src",
                    "Replay sources for transport behaviour.",
                ),
            ]
            .into_iter()
            .map(|(path, overview)| (path.to_owned(), overview.to_owned()))
            .collect(),
        };

        (payload, content)
    }
}

fn expand_directory_nodes(
    entries: &[SmartReviewTreeEntry],
    pull_request_id: &str,
    files: &[SmartReviewFileView],
    expand_files: bool,
    expanded: &mut HashSet<SmartReviewNodeId>,
) {
    for entry in entries {
        match entry {
            SmartReviewTreeEntry::Directory(directory) => {
                expanded.insert(directory_node_id(pull_request_id, &directory.path));
                expand_directory_nodes(
                    &directory.entries,
                    pull_request_id,
                    files,
                    expand_files,
                    expanded,
                );
            }
            SmartReviewTreeEntry::File(index) => {
                if expand_files {
                    if let Some(file) = files.get(*index) {
                        expanded.insert(file_node_id(pull_request_id, &file.path));
                    }
                }
            }
        }
    }
}

fn build_tour_view(tour: &StackTour, loaded: &[LoadedPullRequest]) -> Result<SmartReviewTourView> {
    let pull_requests = loaded
        .iter()
        .map(|pull_request| (pull_request.id.as_str(), &pull_request.view))
        .collect::<HashMap<_, _>>();

    let steps = tour
        .steps()
        .iter()
        .map(|step| build_tour_step(step, &pull_requests))
        .collect::<Result<Vec<_>>>()?;
    Ok(SmartReviewTourView { steps })
}

fn build_tour_step(
    step: &StackTourStep,
    pull_requests: &HashMap<&str, &SmartReviewPullRequestView>,
) -> Result<SmartReviewTourStepView> {
    let pull_request =
        match &step.pr {
            Some(pull_request_id) => {
                let pull_request = pull_requests.get(pull_request_id.as_str()).with_context(|| {
                format!(
                    "Smart Review tour step `{}` references unloaded PR `{pull_request_id}`",
                    step.id
                )
            })?;
                Some(SmartReviewTourPullRequestView {
                    number: pull_request.number,
                })
            }
            None => None,
        };

    let citations = step
        .files
        .iter()
        .map(|citation| {
            let pull_request = pull_requests.get(citation.pr.as_str()).with_context(|| {
                format!(
                    "Smart Review tour step `{}` cites unloaded PR `{}`",
                    step.id, citation.pr
                )
            })?;
            let file = pull_request
                .files
                .iter()
                .find(|file| file.path == citation.path.as_str())
                .with_context(|| {
                    format!(
                        "Smart Review tour step `{}` cites unloaded path `{}`",
                        step.id,
                        citation.path.as_str()
                    )
                })?;
            Ok(SmartReviewTourCitationView {
                pull_request_id: citation.pr.clone(),
                path: citation.path.as_str().to_owned(),
                note: citation.note.clone(),
                status: file.status,
                additions: file.additions,
                deletions: file.deletions,
            })
        })
        .collect::<Result<Vec<_>>>()?;

    Ok(SmartReviewTourStepView {
        id: step.id.clone(),
        group: step.group.clone(),
        label: step.label.clone(),
        title: step.title.clone(),
        minutes: step.minutes,
        pull_request,
        prose: step.prose.clone(),
        look_for: step.look_for.clone(),
        citations,
        questions: step
            .questions
            .iter()
            .map(|question| SmartReviewTourQuestionView {
                question: question.question.clone(),
                source: question.source.clone(),
            })
            .collect(),
    })
}

fn build_pull_request_view(
    pull_request: &StackPullRequest,
    loaded: &[LoadedFile],
) -> Result<SmartReviewPullRequestView> {
    if loaded.len() != pull_request.files.len() {
        bail!(
            "Smart Review PR #{} loaded {} files but the payload lists {}",
            pull_request.number,
            loaded.len(),
            pull_request.files.len()
        );
    }

    let files = loaded.iter().map(file_view).collect::<Vec<_>>();
    let mut index_by_path = HashMap::default();
    for (index, file) in files.iter().enumerate() {
        if index_by_path.insert(file.path.as_str(), index).is_some() {
            bail!(
                "Smart Review PR #{} loaded `{}` more than once",
                pull_request.number,
                file.path
            );
        }
    }

    let tree = pull_request.directory_tree()?;
    let (entries, additions, deletions, tally) =
        convert_entries(&tree.entries, &index_by_path, &files)?;
    Ok(SmartReviewPullRequestView {
        id: pull_request.id.clone(),
        number: pull_request.number,
        title: pull_request.title.clone(),
        overview: pull_request.overview.clone(),
        files,
        entries,
        additions,
        deletions,
        tally,
    })
}

fn convert_entries(
    entries: &[DirectoryEntry<'_>],
    index_by_path: &HashMap<&str, usize>,
    files: &[SmartReviewFileView],
) -> Result<(Vec<SmartReviewTreeEntry>, u32, u32, SmartReviewTally)> {
    let mut converted = Vec::with_capacity(entries.len());
    let mut additions = 0;
    let mut deletions = 0;
    let mut tally = SmartReviewTally::default();

    for entry in entries {
        match entry {
            DirectoryEntry::Directory(directory) => {
                let (children, child_additions, child_deletions, child_tally) =
                    convert_entries(&directory.entries, index_by_path, files)?;
                additions += child_additions;
                deletions += child_deletions;
                tally.merge(child_tally);
                converted.push(SmartReviewTreeEntry::Directory(Box::new(
                    SmartReviewDirectoryView {
                        path: directory.path.as_str().to_owned(),
                        overview: directory.overview.to_owned(),
                        entries: children,
                        additions: child_additions,
                        deletions: child_deletions,
                        tally: child_tally,
                    },
                )));
            }
            DirectoryEntry::File(file) => {
                let index = *index_by_path.get(file.path.as_str()).with_context(|| {
                    format!("Smart Review loaded no file for changed path {}", file.path)
                })?;
                let view = files.get(index).with_context(|| {
                    format!(
                        "Smart Review has no file view for changed path {}",
                        file.path
                    )
                })?;
                additions += view.additions;
                deletions += view.deletions;
                tally.add_status(view.status);
                converted.push(SmartReviewTreeEntry::File(index));
            }
        }
    }

    Ok((converted, additions, deletions, tally))
}

fn fixture_stack_pull_request(
    payload: &SmartReviewPayload,
    content: &SmartReviewContent,
) -> Result<StackPullRequest> {
    let (base_ref, head_ref) = match &payload.provenance {
        SmartReviewProvenance::Fixture { base_ref, head_ref } => {
            (base_ref.clone(), head_ref.clone())
        }
        SmartReviewProvenance::Git { .. } | SmartReviewProvenance::Sidecar { .. } => {
            (String::new(), String::new())
        }
    };
    let files = payload
        .pull_request
        .files
        .iter()
        .map(|file| {
            Ok(stack_review::FileChange {
                path: stack_review::RelPath::parse(file.path.clone())?,
                status: match file.status {
                    SmartReviewFileStatus::Added => StackFileStatus::Added,
                    SmartReviewFileStatus::Modified => StackFileStatus::Modified,
                    SmartReviewFileStatus::Deleted => StackFileStatus::Deleted,
                },
                overview: file.overview.clone(),
            })
        })
        .collect::<Result<Vec<_>>>()?;

    let implied_directories = files
        .iter()
        .flat_map(|file| file.path.ancestors().map(str::to_owned))
        .collect::<BTreeSet<_>>();
    let mut dir_overviews = BTreeMap::new();
    for (path, overview) in &content.dir_overviews {
        if overview.trim().is_empty() {
            bail!("fixture directory overview for {path} is empty");
        }
        if !implied_directories.contains(path.as_str()) {
            bail!("fixture directory overview for {path} is not implied by any file path");
        }
        dir_overviews.insert(
            stack_review::RelPath::parse(path.clone())
                .with_context(|| format!("invalid fixture directory path {path}"))?,
            overview.clone(),
        );
    }
    for directory in &implied_directories {
        if !dir_overviews.contains_key(directory.as_str()) {
            bail!("fixture directory {directory} has no overview");
        }
    }

    Ok(StackPullRequest {
        id: payload.pull_request.id.clone(),
        number: payload.pull_request.number,
        title: payload.pull_request.title.clone(),
        base_ref,
        base_sha: String::new(),
        head_ref,
        reviewed_sha: String::new(),
        overview: payload.pull_request.overview.clone(),
        dir_overviews,
        files,
    })
}

fn smart_review_file(file: &stack_review::FileChange) -> SmartReviewFile {
    SmartReviewFile {
        path: file.path.as_str().to_owned(),
        status: match file.status {
            StackFileStatus::Added => SmartReviewFileStatus::Added,
            StackFileStatus::Modified => SmartReviewFileStatus::Modified,
            StackFileStatus::Deleted => SmartReviewFileStatus::Deleted,
        },
        overview: file.overview.clone(),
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
    fn focus_handle(&self, _cx: &App) -> FocusHandle {
        self.focus_handle.clone()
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
        if let [pull_request] = self.pull_requests.as_slice() {
            format!("PR #{}", pull_request.number).into()
        } else {
            format!("Stack #{}", self.stack_number).into()
        }
    }

    fn tab_tooltip_text(&self, _cx: &App) -> Option<SharedString> {
        if let [pull_request] = self.pull_requests.as_slice() {
            Some(format!("{} · PR #{}", pull_request.title, pull_request.number).into())
        } else {
            Some(
                format!(
                    "Stack #{} · {} PRs · {}",
                    self.stack_number,
                    self.pull_requests.len(),
                    self.remote
                )
                .into(),
            )
        }
    }

    fn deactivated(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let editors = self
            .file_editors
            .values()
            .map(|editor| editor.editor.clone())
            .collect::<Vec<_>>();
        for editor in editors {
            editor.update(cx, |editor, cx| editor.deactivated(window, cx));
        }
    }

    fn navigate(
        &mut self,
        data: Arc<dyn Any + Send>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> bool {
        let editors = self
            .file_editors
            .values()
            .map(|editor| editor.editor.clone())
            .collect::<Vec<_>>();
        editors
            .into_iter()
            .any(|editor| editor.update(cx, |editor, cx| editor.navigate(data.clone(), window, cx)))
    }

    fn set_nav_history(
        &mut self,
        nav_history: ItemNavHistory,
        _: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let editor = self
            .file_editors
            .values()
            .map(|editor| editor.editor.clone())
            .next();
        if let Some(editor) = editor {
            editor.update(cx, |editor, cx| {
                editor.rhs_editor().update(cx, |editor, _| {
                    editor.set_nav_history(Some(nav_history));
                });
            });
        }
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
            self.file_editors
                .values()
                .next()
                .and_then(|editor| editor.editor.act_as_type(type_id, cx))
        }
    }

    fn as_searchable(&self, _: &Entity<Self>, _: &App) -> Option<Box<dyn SearchableItemHandle>> {
        self.file_editors
            .values()
            .next()
            .map(|editor| Box::new(editor.editor.clone()) as Box<dyn SearchableItemHandle>)
    }

    fn breadcrumbs(
        &self,
        cx: &App,
    ) -> Option<(Vec<language::HighlightedText>, Option<gpui::Font>)> {
        self.file_editors
            .values()
            .next()
            .and_then(|editor| editor.editor.breadcrumbs(cx))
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
        let editors = self
            .file_editors
            .values()
            .map(|editor| editor.editor.clone())
            .collect::<Vec<_>>();
        for editor in editors {
            editor.update(cx, |editor, cx| {
                editor.added_to_workspace(workspace, window, cx)
            });
        }
    }
}

impl Render for SmartReview {
    fn render(&mut self, _window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let key_context = match self.mode {
            SmartReviewMode::Tree => "SmartReviewTree",
            SmartReviewMode::Tour => "SmartReviewTour",
        };
        let body = match self.mode {
            SmartReviewMode::Tree => self.render_tree_body(cx),
            SmartReviewMode::Tour => self.render_tour_body(cx),
        };

        v_flex()
            .id("smart-review")
            .key_context(key_context)
            .track_focus(&self.focus_handle)
            .on_action(cx.listener(|this, _: &ShowTree, window, cx| {
                this.switch_mode(SmartReviewMode::Tree, window, cx)
                    .log_err();
            }))
            .on_action(cx.listener(|this, _: &ShowTour, window, cx| {
                this.switch_mode(SmartReviewMode::Tour, window, cx)
                    .log_err();
            }))
            .on_action(cx.listener(|this, _: &PreviousTourStep, window, cx| {
                this.previous_tour_step(window, cx).log_err();
            }))
            .on_action(cx.listener(|this, _: &NextTourStep, window, cx| {
                this.next_tour_step(window, cx).log_err();
            }))
            .on_action(cx.listener(|this, _: &OpenTourInTree, window, cx| {
                this.switch_mode(SmartReviewMode::Tree, window, cx)
                    .log_err();
            }))
            .size_full()
            .bg(cx.theme().colors().editor_background)
            .child(self.render_toolbar(cx))
            .child(self.render_breadcrumbs(cx))
            .child(body)
    }
}

impl SmartReview {
    fn render_toolbar(&self, cx: &mut Context<Self>) -> AnyElement {
        let (file_count, additions, deletions) = self.totals();
        let any_open = !self.expanded_nodes.is_empty();
        let (collapse_icon, collapse_label) = if any_open {
            (IconName::ChevronDownUp, "Collapse all")
        } else {
            (IconName::ChevronUpDown, "Expand all")
        };

        let mode_switch = h_flex()
            .flex_none()
            .border_1()
            .border_color(cx.theme().colors().border)
            .rounded_sm()
            .overflow_hidden()
            .child(self.render_mode_option(
                "smart-review-tree-mode",
                "Tree",
                IconName::FileTree,
                SmartReviewMode::Tree,
                cx,
            ))
            .child(self.render_mode_option(
                "smart-review-tour-mode",
                "Tour",
                IconName::Book,
                SmartReviewMode::Tour,
                cx,
            ));

        let mut leading = h_flex().flex_none().gap_2().child(mode_switch);
        if self.mode == SmartReviewMode::Tree {
            leading = leading.child(
                IconButton::new("smart-review-toggle-all", collapse_icon)
                    .icon_size(IconSize::Small)
                    .aria_label(collapse_label)
                    .tooltip(Tooltip::text(collapse_label))
                    .tab_index(0isize)
                    .track_focus(&self.component_focus_handle("smart-review-toggle-all", cx))
                    .on_click(cx.listener(|this, _, window, cx| {
                        this.toggle_collapse_all(window, cx).log_err();
                    })),
            );
        }
        leading = leading.child(
            h_flex()
                .flex_none()
                .gap_1()
                .child(
                    IconButton::new("smart-review-diff-unified", IconName::DiffUnified)
                        .icon_size(IconSize::Small)
                        .aria_label("Unified diff")
                        .tooltip(Tooltip::text("Unified diff"))
                        .toggle_state(self.diff_view_style == DiffViewStyle::Unified)
                        .tab_index(0isize)
                        .track_focus(&self.component_focus_handle("smart-review-diff-unified", cx))
                        .on_click(cx.listener(|this, _, window, cx| {
                            this.set_diff_view_style(DiffViewStyle::Unified, window, cx)
                                .log_err();
                        })),
                )
                .child(
                    IconButton::new("smart-review-diff-split", IconName::DiffSplit)
                        .icon_size(IconSize::Small)
                        .aria_label("Split diff")
                        .tooltip(Tooltip::text("Split diff"))
                        .toggle_state(self.diff_view_style == DiffViewStyle::Split)
                        .tab_index(0isize)
                        .track_focus(&self.component_focus_handle("smart-review-diff-split", cx))
                        .on_click(cx.listener(|this, _, window, cx| {
                            this.set_diff_view_style(DiffViewStyle::Split, window, cx)
                                .log_err();
                        })),
                ),
        );

        h_flex()
            .flex_none()
            .h(px(31.))
            .px_2()
            .gap_2()
            .overflow_hidden()
            .border_b_1()
            .border_color(cx.theme().colors().border_variant)
            .child(leading)
            .child(
                Label::new(self.provenance_label())
                    .size(LabelSize::XSmall)
                    .color(Color::Muted)
                    .flex_1()
                    .truncate(),
            )
            .child(
                Label::new(format!("{file_count} files +{additions} −{deletions}"))
                    .size(LabelSize::XSmall)
                    .color(Color::Muted)
                    .flex_none(),
            )
            .into_any_element()
    }

    fn render_mode_option(
        &self,
        id: &'static str,
        label: &'static str,
        icon: IconName,
        mode: SmartReviewMode,
        cx: &mut Context<Self>,
    ) -> AnyElement {
        let selected = self.mode == mode;
        Button::new(id, label)
            .style(ButtonStyle::Transparent)
            .size(ButtonSize::Compact)
            .label_size(LabelSize::Small)
            .start_icon(Icon::new(icon).size(IconSize::Small).color(if selected {
                Color::Default
            } else {
                Color::Muted
            }))
            .toggle_state(selected)
            .selected_style(ButtonStyle::Filled)
            .disabled(mode == SmartReviewMode::Tour && self.tour.is_none())
            .tab_index(0isize)
            .track_focus(&self.component_focus_handle(id, cx))
            .on_click(cx.listener(move |this, _, window, cx| {
                this.switch_mode(mode, window, cx).log_err();
            }))
            .into_any_element()
    }

    fn render_breadcrumbs(&self, cx: &mut Context<Self>) -> AnyElement {
        let crumbs = self.breadcrumbs();
        let last_index = crumbs.len().saturating_sub(1);
        let mut children = Vec::new();
        for (index, crumb) in crumbs.into_iter().enumerate() {
            let SmartReviewCrumb {
                label,
                target,
                separator,
            } = crumb;
            children.push(self.render_crumb(label, target, index == last_index, cx));
            if let Some(separator) = separator {
                children.push(
                    Label::new(match separator {
                        SmartReviewCrumbSeparator::Chevron => "›",
                        SmartReviewCrumbSeparator::Slash => "/",
                    })
                    .size(LabelSize::XSmall)
                    .color(Color::Muted)
                    .flex_none()
                    .into_any_element(),
                );
            }
        }

        h_flex()
            .flex_none()
            .h(px(34.))
            .px_3()
            .gap_1()
            .overflow_hidden()
            .border_b_1()
            .border_color(cx.theme().colors().border_variant)
            .children(children)
            .into_any_element()
    }

    fn render_crumb(
        &self,
        label: String,
        target: SmartReviewCrumbTarget,
        is_last: bool,
        cx: &mut Context<Self>,
    ) -> AnyElement {
        let focus_key = format!("smart-review-crumb-{}", target.element_id());
        let focus_handle = self.component_focus_handle(&focus_key, cx);
        let click_target = target.clone();
        let aria_label = label.clone();
        let is_stack = matches!(target, SmartReviewCrumbTarget::Stack);
        let provenance = self.provenance_label();
        div()
            .id(focus_key)
            .role(Role::Button)
            .aria_label(aria_label)
            .tab_index(0isize)
            .track_focus(&focus_handle)
            .cursor_pointer()
            .min_w_0()
            .px_1()
            .py_0p5()
            .rounded_sm()
            .hover(|style| style.bg(cx.theme().colors().element_hover))
            .when(is_stack, |this| this.tooltip(Tooltip::text(provenance)))
            .on_click(cx.listener(move |this, _, window, cx| {
                this.select_breadcrumb(click_target.clone(), window, cx)
                    .log_err();
            }))
            .child(
                Label::new(label)
                    .buffer_font(cx)
                    .size(LabelSize::Small)
                    .color(if is_last {
                        Color::Default
                    } else {
                        Color::Muted
                    })
                    .truncate(),
            )
            .into_any_element()
    }

    fn render_tree_body(&self, cx: &mut Context<Self>) -> AnyElement {
        let pull_requests = self
            .pull_requests
            .iter()
            .enumerate()
            .map(|(index, _)| self.render_pull_request(index, cx))
            .collect::<Vec<_>>();

        div()
            .id("smart-review-tree-scroll")
            .track_scroll(&self.tree_scroll_handle)
            .flex_1()
            .min_h_0()
            .overflow_y_scroll()
            .px_3()
            .py_2()
            .child(v_flex().gap_3().children(pull_requests))
            .into_any_element()
    }

    fn render_tour_body(&self, cx: &mut Context<Self>) -> AnyElement {
        let Some(tour) = self.tour.as_ref() else {
            return self.render_empty_tour(cx);
        };
        if tour.is_empty() {
            return self.render_empty_tour(cx);
        }

        h_flex()
            .flex_1()
            .min_h_0()
            .items_stretch()
            .child(self.render_tour_rail(tour, cx))
            .child(
                v_flex()
                    .flex_1()
                    .h_full()
                    .min_h_0()
                    .child(self.render_tour_main(tour, cx))
                    .child(self.render_tour_nav(tour, cx)),
            )
            .into_any_element()
    }

    fn render_empty_tour(&self, cx: &mut Context<Self>) -> AnyElement {
        v_flex()
            .flex_1()
            .items_center()
            .justify_center()
            .gap_3()
            .child(Label::new("No tour steps for this stack.").size(LabelSize::Large))
            .child(
                Label::new("Open the stack in Tree view to review the diffs.")
                    .size(LabelSize::Small)
                    .color(Color::Muted),
            )
            .child(
                Button::new("smart-review-empty-tour-tree", "Open stack in Tree view")
                    .size(ButtonSize::Compact)
                    .on_click(cx.listener(|this, _, window, cx| {
                        this.switch_mode(SmartReviewMode::Tree, window, cx)
                            .log_err();
                    })),
            )
            .into_any_element()
    }

    fn render_tour_rail(&self, tour: &SmartReviewTourView, cx: &mut Context<Self>) -> AnyElement {
        let mut steps = Vec::new();
        let mut current_group: Option<&str> = None;
        for (index, step) in tour.steps.iter().enumerate() {
            if current_group != Some(step.group.as_str()) {
                current_group = Some(step.group.as_str());
                steps.push(
                    div()
                        .px_3()
                        .pt_3()
                        .pb_1()
                        .child(
                            Label::new(step.group.clone())
                                .size(LabelSize::XSmall)
                                .color(Color::Muted),
                        )
                        .into_any_element(),
                );
            }

            let selected = index == self.tour_step_index;
            steps.push(
                v_flex()
                    .id(format!("smart-review-tour-step-{index}"))
                    .gap_1()
                    .px_3()
                    .py_2()
                    .cursor_pointer()
                    .when(selected, |this| {
                        this.bg(cx.theme().colors().element_selected)
                    })
                    .hover(|this| this.bg(cx.theme().colors().element_hover))
                    .on_click(cx.listener(move |this, _, window, cx| {
                        this.select_tour_step(index, window, cx).log_err();
                    }))
                    .child(
                        Label::new(step.label.clone())
                            .size(LabelSize::Small)
                            .weight(if selected {
                                gpui::FontWeight::SEMIBOLD
                            } else {
                                gpui::FontWeight::NORMAL
                            }),
                    )
                    .when(step.minutes > 0, |this| {
                        this.child(
                            Label::new(format!("~{} min", step.minutes))
                                .size(LabelSize::XSmall)
                                .color(Color::Muted),
                        )
                    })
                    .into_any_element(),
            );
        }

        let progress = if tour.steps.is_empty() {
            0.0
        } else {
            (self.tour_step_index + 1) as f32 / tour.steps.len() as f32
        };

        v_flex()
            .w(px(236.))
            .h_full()
            .flex_none()
            .border_r_1()
            .border_color(cx.theme().colors().border)
            .bg(cx.theme().colors().surface_background)
            .child(
                h_flex()
                    .flex_none()
                    .h(px(31.))
                    .px_3()
                    .items_center()
                    .gap_2()
                    .border_b_1()
                    .border_color(cx.theme().colors().border_variant)
                    .child(Label::new("Tour").weight(gpui::FontWeight::SEMIBOLD))
                    .child(
                        Label::new(format!("{} steps", tour.steps.len()))
                            .size(LabelSize::XSmall)
                            .color(Color::Muted),
                    ),
            )
            .child(
                div()
                    .id("smart-review-tour-rail-scroll")
                    .flex_1()
                    .min_h_0()
                    .overflow_y_scroll()
                    .child(v_flex().pb_2().children(steps)),
            )
            .child(
                div()
                    .h(px(3.))
                    .w_full()
                    .bg(cx.theme().colors().border)
                    .child(
                        div()
                            .h_full()
                            .w(DefiniteLength::Fraction(progress))
                            .bg(cx.theme().colors().text_accent),
                    ),
            )
            .into_any_element()
    }

    fn render_tour_main(&self, tour: &SmartReviewTourView, cx: &mut Context<Self>) -> AnyElement {
        let Some(step) = tour.step(self.tour_step_index) else {
            return div().into_any_element();
        };

        let source = match &step.pull_request {
            Some(pull_request) => format!("PR #{}", pull_request.number),
            None => format!("Stack #{}", self.stack_number),
        };
        let kicker = if step.minutes > 0 {
            format!("{source} · ~{} min", step.minutes)
        } else {
            source
        };

        let mut content = v_flex()
            .w_full()
            .max_w(px(760.))
            .px_8()
            .py_6()
            .gap_5()
            .child(
                v_flex()
                    .gap_2()
                    .child(
                        Label::new(kicker)
                            .size(LabelSize::XSmall)
                            .color(Color::Muted),
                    )
                    .child(
                        Label::new(step.title.clone())
                            .size(LabelSize::Large)
                            .weight(gpui::FontWeight::SEMIBOLD),
                    )
                    .child(
                        v_flex()
                            .gap_3()
                            .children(step.prose.iter().map(|paragraph| {
                                Label::new(paragraph.clone())
                                    .render_code_spans()
                                    .color(Color::Muted)
                                    .into_any_element()
                            })),
                    ),
            );

        if !step.look_for.is_empty() {
            content = content.child(
                v_flex()
                    .gap_2()
                    .child(Label::new("Look for").weight(gpui::FontWeight::SEMIBOLD))
                    .children(step.look_for.iter().map(|item| {
                        h_flex()
                            .items_start()
                            .gap_2()
                            .child(Label::new("•").color(Color::Muted))
                            .child(Label::new(item.clone()).flex_1().render_code_spans())
                            .into_any_element()
                    })),
            );
        }

        if !step.citations.is_empty() {
            content = content.child(
                v_flex().gap_2().children(
                    step.citations
                        .iter()
                        .map(|citation| self.render_tour_citation(step, citation, cx)),
                ),
            );
        }

        if !step.questions.is_empty() {
            content = content.child(
                v_flex()
                    .gap_2()
                    .child(Label::new("Open questions").weight(gpui::FontWeight::SEMIBOLD))
                    .children(step.questions.iter().map(|question| {
                        v_flex()
                            .gap_1()
                            .child(Label::new(question.question.clone()).render_code_spans())
                            .child(
                                Label::new(question.source.clone())
                                    .size(LabelSize::XSmall)
                                    .color(Color::Muted),
                            )
                            .into_any_element()
                    })),
            );
        }

        div()
            .id("smart-review-tour-scroll")
            .debug_selector(|| "smart-review-tour-scroll".to_string())
            .track_scroll(&self.tour_scroll_handle)
            .flex_1()
            .min_h_0()
            .overflow_y_scroll()
            .child(v_flex().w_full().items_center().child(content))
            .into_any_element()
    }

    fn render_tour_citation(
        &self,
        step: &SmartReviewTourStepView,
        citation: &SmartReviewTourCitationView,
        cx: &mut Context<Self>,
    ) -> AnyElement {
        let id = tour_file_node_id(&step.id, &citation.pull_request_id, &citation.path);
        let open = self.is_expanded(&id);
        let toggle_id = id.clone();
        let open_file_id = id.clone();

        let mut card = v_flex()
            .id(format!("smart-review-tour-file-card-{}", id.element_id()))
            .border_1()
            .border_color(cx.theme().colors().border)
            .rounded_md()
            .overflow_hidden()
            .bg(cx.theme().colors().editor_background)
            .child(
                h_flex()
                    .id(format!("smart-review-tour-file-row-{}", id.element_id()))
                    .gap_2()
                    .px_2()
                    .py_1()
                    .cursor_pointer()
                    .on_click(cx.listener(move |this, _, window, cx| {
                        this.toggle_node(toggle_id.clone(), window, cx).log_err();
                    }))
                    .child(
                        Icon::new(if open {
                            IconName::ChevronDown
                        } else {
                            IconName::ChevronRight
                        })
                        .size(IconSize::XSmall)
                        .color(Color::Muted),
                    )
                    .child(
                        Icon::new(IconName::File)
                            .size(IconSize::XSmall)
                            .color(Color::Muted),
                    )
                    .child(
                        Label::new(citation.path.clone())
                            .flex_1()
                            .truncate()
                            .size(LabelSize::Small)
                            .color(status_color(citation.status)),
                    )
                    .child(DiffStat::new(
                        format!("smart-review-tour-file-stat-{}", id.element_id()),
                        citation.additions as usize,
                        citation.deletions as usize,
                    ))
                    .child(
                        Button::new(
                            format!("smart-review-tour-open-file-{}", id.element_id()),
                            "Open File",
                        )
                        .size(ButtonSize::Compact)
                        .on_click(cx.listener(
                            move |this, _, window, cx| {
                                this.open_file(&open_file_id, window, cx).log_err();
                            },
                        )),
                    ),
            )
            .child(
                div().px_2().pb_2().child(
                    Label::new(citation.note.clone())
                        .size(LabelSize::Small)
                        .color(Color::Muted)
                        .render_code_spans(),
                ),
            );

        if open {
            if let Some(editor) = self.file_editors.get(&id) {
                card = card.child(
                    div()
                        .h(px(FILE_EDITOR_HEIGHT))
                        .border_t_1()
                        .border_color(cx.theme().colors().border_variant)
                        .child(editor.editor.clone()),
                );
            } else if self.file_editor_is_limited(&id) {
                card = card.child(
                    div().px_2().pb_2().child(
                        Label::new("Editor limit reached. Fold another file to show this diff.")
                            .size(LabelSize::XSmall)
                            .color(Color::Muted),
                    ),
                );
            }
        }

        card.into_any_element()
    }

    fn render_tour_nav(&self, tour: &SmartReviewTourView, cx: &mut Context<Self>) -> AnyElement {
        let total = tour.steps.len();
        let can_go_previous = self.tour_step_index > 0;
        let next_action = self.tour_next_action();

        let nav = h_flex()
            .w_full()
            .max_w(px(760.))
            .px_8()
            .py_3()
            .gap_3()
            .items_center()
            .child(
                Button::new("smart-review-tour-previous", "Previous")
                    .size(ButtonSize::Compact)
                    .disabled(!can_go_previous)
                    .on_click(cx.listener(|this, _, window, cx| {
                        this.previous_tour_step(window, cx).log_err();
                    })),
            )
            .child(
                Label::new(format!("{} / {total}", self.tour_step_index + 1))
                    .size(LabelSize::Small)
                    .color(Color::Muted),
            )
            .child(div().flex_1());

        let nav = match next_action {
            SmartReviewTourNext::NextStep => nav.child(
                Button::new("smart-review-tour-next", "Next")
                    .size(ButtonSize::Compact)
                    .on_click(cx.listener(|this, _, window, cx| {
                        this.next_tour_step(window, cx).log_err();
                    })),
            ),
            SmartReviewTourNext::OpenTree => nav.child(
                Button::new("smart-review-tour-open-tree", "Open stack in Tree view")
                    .size(ButtonSize::Compact)
                    .on_click(cx.listener(|this, _, window, cx| {
                        this.switch_mode(SmartReviewMode::Tree, window, cx)
                            .log_err();
                    })),
            ),
            SmartReviewTourNext::None => nav,
        };

        v_flex()
            .id("smart-review-tour-nav")
            .debug_selector(|| "smart-review-tour-nav".to_string())
            .flex_none()
            .w_full()
            .items_center()
            .border_t_1()
            .border_color(cx.theme().colors().border_variant)
            .child(nav)
            .into_any_element()
    }
}

fn status_color(status: SmartReviewFileStatus) -> Color {
    match status {
        SmartReviewFileStatus::Added => Color::VersionControlAdded,
        SmartReviewFileStatus::Modified => Color::Default,
        SmartReviewFileStatus::Deleted => Color::VersionControlDeleted,
    }
}

fn canonical_pr_number(text: &str) -> Result<u64> {
    if text.is_empty() || !text.bytes().all(|byte| byte.is_ascii_digit()) {
        bail!("PR numbers must use ASCII digits without prefixes: `{text}`");
    }
    if text.len() > 1 && text.starts_with('0') {
        bail!("PR numbers must not have leading zeros: `{text}`");
    }
    let number = text
        .parse::<u64>()
        .with_context(|| format!("invalid PR number `{text}`"))?;
    if number == 0 {
        bail!("PR numbers must be positive: `{text}`");
    }
    Ok(number)
}

fn order_pull_requests(review: &StackReview) -> Result<Vec<&StackPullRequest>> {
    let stack = review.stack();
    let mut remaining = review.prs().iter().collect::<Vec<_>>();
    let mut ordered = Vec::with_capacity(remaining.len());
    let mut current_head = stack.base_ref.clone();

    while !remaining.is_empty() {
        let matches = remaining
            .iter()
            .enumerate()
            .filter(|(_, pull_request)| refs_correspond(&pull_request.base_ref, &current_head))
            .map(|(index, _)| index)
            .collect::<Vec<_>>();
        let index = match matches.as_slice() {
            [index] => *index,
            [] => bail!(
                "Smart Review stack chain is broken: no PR bases on `{current_head}`; remaining PRs: {}",
                remaining
                    .iter()
                    .map(|pull_request| pull_request.number.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            _ => bail!(
                "Smart Review stack chain is ambiguous: {} PRs base on `{current_head}`",
                matches.len()
            ),
        };
        let pull_request = remaining.remove(index);
        current_head = pull_request.head_ref.clone();
        ordered.push(pull_request);
    }

    if !refs_correspond(&current_head, &stack.head_ref) {
        bail!(
            "Smart Review stack chain ends at `{current_head}` but stack.headRef is `{}`",
            stack.head_ref
        );
    }
    Ok(ordered)
}

fn short_sha(sha: &str) -> &str {
    sha.get(..git::SHORT_SHA_LENGTH).unwrap_or(sha)
}

fn full_branch_name(reference: &str) -> Result<&str> {
    let branch = reference.strip_prefix("refs/heads/").with_context(|| {
        format!(
            "Smart Review metadata ref `{reference}` must be a full branch ref such as `refs/heads/<branch>`"
        )
    })?;
    if branch.is_empty() {
        bail!("Smart Review metadata ref `{reference}` does not name a branch");
    }
    if reference.trim() != reference {
        bail!("Smart Review metadata ref `{reference}` has surrounding whitespace");
    }
    Ok(branch)
}

fn refs_correspond(left: &str, right: &str) -> bool {
    fn normalize(reference: &str) -> &str {
        reference.strip_prefix("refs/heads/").unwrap_or(reference)
    }
    normalize(left) == normalize(right)
}

fn is_overview_metadata_path(path: &RepoPath) -> bool {
    let path = path.as_unix_str();
    path == stack_review::OVERVIEWS_DIRECTORY
        || path
            .strip_prefix(stack_review::OVERVIEWS_DIRECTORY)
            .is_some_and(|suffix| suffix.starts_with('/'))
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
        review_model_with_tour(
            pull_requests,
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
    }

    fn review_model_with_tour(
        pull_requests: Vec<stack_review::PullRequest>,
        steps: Vec<stack_review::TourStep>,
    ) -> stack_review::SmartReview {
        let stack = stack_review::Stack {
            number: 42,
            remote: "github.com/zed-industries/zed".into(),
            base_ref: "main".into(),
            head_ref: "stack".into(),
        };
        let review =
            stack_review::StackReview::new(stack, pull_requests).expect("valid stack review");
        let tour = stack_review::StackTour::new(42, steps).expect("valid stack tour");
        stack_review::SmartReview::new(review, tour).expect("valid smart review")
    }

    fn tour_step(
        id: &str,
        group: &str,
        label: &str,
        title: &str,
        minutes: u32,
        pr: Option<&str>,
        prose: &[&str],
        look_for: &[&str],
        citations: &[(&str, &str, &str)],
        questions: &[(&str, &str)],
    ) -> stack_review::TourStep {
        stack_review::TourStep {
            id: id.into(),
            group: group.into(),
            label: label.into(),
            title: title.into(),
            minutes,
            pr: pr.map(str::to_owned),
            prose: prose.iter().map(|prose| (*prose).to_owned()).collect(),
            look_for: look_for.iter().map(|item| (*item).to_owned()).collect(),
            files: citations
                .iter()
                .map(|(pr, path, note)| stack_review::TourCitation {
                    pr: (*pr).into(),
                    path: stack_review::RelPath::parse(*path).expect("valid citation path"),
                    note: (*note).into(),
                })
                .collect(),
            questions: questions
                .iter()
                .map(|(question, source)| stack_review::TourQuestion {
                    question: (*question).into(),
                    source: (*source).into(),
                })
                .collect(),
        }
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

    fn init_git_project(files: serde_json::Value) -> (util::test::TempTree, PathBuf, String) {
        let tree = util::test::TempTree::new(json!({ "project": { ".git": {} } }));
        let root = tree.path().join("project");
        let object = files
            .as_object()
            .expect("test project files must be an object");
        for (path, contents) in object {
            let contents = contents
                .as_str()
                .unwrap_or_else(|| panic!("test project file {path} must contain a string"));
            write_worktree_file(&root, path, contents);
        }
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "base"]);
        let base_sha = git(&root, &["rev-parse", "HEAD"]);
        (tree, root, base_sha)
    }

    fn commit_all(root: &Path, message: &str) -> String {
        git(root, &["add", "-A"]);
        git(root, &["commit", "-m", message]);
        git(root, &["rev-parse", "HEAD"])
    }

    fn changed_file_with_overview(
        path: &str,
        status: stack_review::FileStatus,
        overview: &str,
    ) -> stack_review::FileChange {
        stack_review::FileChange {
            path: stack_review::RelPath::parse(path).expect("valid test path"),
            status,
            overview: overview.into(),
        }
    }

    fn with_dir_overviews(
        mut pull_request: stack_review::PullRequest,
        overviews: &[(&str, &str)],
    ) -> stack_review::PullRequest {
        for (path, overview) in overviews {
            pull_request.dir_overviews.insert(
                stack_review::RelPath::parse(*path).expect("valid directory path"),
                (*overview).into(),
            );
        }
        pull_request
    }

    fn sidecar_stack() -> stack_review::Stack {
        stack_review::Stack {
            number: 42,
            remote: "github.com/zed-industries/zed".into(),
            base_ref: "main".into(),
            head_ref: "review/stack".into(),
        }
    }

    fn write_tree_document(
        root: &Path,
        stack: &stack_review::Stack,
        pull_request: &stack_review::PullRequest,
    ) {
        let document = json!({
            "schemaVersion": stack_review::SCHEMA_VERSION,
            "stack": stack,
            "pr": pull_request,
        });
        write_worktree_file(
            root,
            &stack_review::tree_document_path(pull_request.number),
            &serde_json::to_string_pretty(&document).expect("serialize tree document"),
        );
    }

    fn write_tour_document(
        root: &Path,
        stack: &stack_review::Stack,
        number: u64,
        steps: &[stack_review::TourStep],
    ) {
        let document = json!({
            "schemaVersion": stack_review::SCHEMA_VERSION,
            "stack": stack,
            "steps": steps,
        });
        write_worktree_file(
            root,
            &stack_review::tour_document_path(number),
            &serde_json::to_string_pretty(&document).expect("serialize tour document"),
        );
    }

    struct SidecarFixture {
        _tree: util::test::TempTree,
        root: PathBuf,
        base_sha: String,
        second_sha: String,
        metadata_sha: String,
        metadata_ref: String,
        first: stack_review::PullRequest,
        second: stack_review::PullRequest,
    }

    fn build_sidecar_fixture(include_tour: bool) -> SidecarFixture {
        let transport_base = indoc! {r#"
            use std::time::Duration;

            pub struct Transport {
                retries: u32,
            }

            impl Transport {
                pub fn retry_delay(&self) -> Duration {
                    Duration::from_millis(100)
                }
            }
        "#};
        let transport_one = indoc! {r#"
            use std::time::Duration;

            pub struct Transport {
                retries: u32,
                backoff: Duration,
            }

            impl Transport {
                pub fn retry_delay(&self, attempt: u32) -> Duration {
                    self.backoff * 2u32.saturating_pow(attempt)
                }
            }
        "#};
        let transport_two = indoc! {r#"
            use std::time::Duration;

            pub struct Transport {
                retries: u32,
                backoff: Duration,
                jitter: Duration,
            }

            impl Transport {
                pub fn retry_delay(&self, attempt: u32) -> Duration {
                    self.backoff * 2u32.saturating_pow(attempt) + self.jitter
                }
            }
        "#};
        let guide_base = "# Replay guide\n\nRetries share one transport.\n";
        let guide_one = "# Replay guide\n\nRetries share one transport and are audited.\n";

        let tree = util::test::TempTree::new(json!({
            "project": {
                ".git": {},
            }
        }));
        let root = tree.path().join("project");
        write_worktree_file(&root, "crates/replay/transport.rs", transport_base);
        write_worktree_file(&root, "docs/guide.md", guide_base);
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "base"]);
        let base_sha = git(&root, &["rev-parse", "HEAD"]);

        write_worktree_file(&root, "crates/replay/transport.rs", transport_one);
        write_worktree_file(&root, "docs/guide.md", guide_one);
        write_worktree_file(&root, ".zed/overviews/900.tree.json", "{}\n");
        write_worktree_file(&root, ".zed/overviews/900.tour.json", "{}\n");
        write_worktree_file(&root, ".zed/overviews/101.tree.json", "{}\n");
        write_worktree_file(&root, ".zed/overviews/101.tour.json", "{}\n");
        let first_sha = commit_all(&root, "first");

        write_worktree_file(&root, "crates/replay/transport.rs", transport_two);
        let second_sha = commit_all(&root, "second");

        git(&root, &["checkout", "-b", "review/stack"]);
        let stack = sidecar_stack();
        let first = with_dir_overviews(
            stack_review::PullRequest {
                id: "p1".into(),
                number: 900,
                title: "Add exponential backoff".into(),
                base_ref: "main".into(),
                base_sha: base_sha.clone(),
                head_ref: "review/one".into(),
                reviewed_sha: first_sha.clone(),
                overview: "The transport computes its retry delay from the attempt number.".into(),
                dir_overviews: Default::default(),
                files: vec![
                    changed_file_with_overview(
                        "crates/replay/transport.rs",
                        stack_review::FileStatus::Modified,
                        "Backoff replaces the fixed retry delay.",
                    ),
                    changed_file_with_overview(
                        "docs/guide.md",
                        stack_review::FileStatus::Modified,
                        "The guide documents the retry policy change.",
                    ),
                ],
            },
            &[
                ("crates", "Crates overview: replay owns retry policy."),
                ("crates/replay", "Replay overview: transport gains backoff."),
                ("docs", "Docs overview: the guide covers retry semantics."),
            ],
        );
        let second = with_dir_overviews(
            stack_review::PullRequest {
                id: "p2".into(),
                number: 101,
                title: "Add jitter to backoff".into(),
                base_ref: "review/one".into(),
                base_sha: first_sha,
                head_ref: "review/stack".into(),
                reviewed_sha: second_sha.clone(),
                overview: "The same transport now adds jitter on top of the backoff.".into(),
                dir_overviews: Default::default(),
                files: vec![changed_file_with_overview(
                    "crates/replay/transport.rs",
                    stack_review::FileStatus::Modified,
                    "Jitter is added to the backoff delay.",
                )],
            },
            &[
                ("crates", "Crates overview: replay owns retry policy."),
                ("crates/replay", "Replay overview: jitter refines backoff."),
            ],
        );

        write_tree_document(&root, &stack, &first);
        write_tree_document(&root, &stack, &second);
        if include_tour {
            write_tour_document(
                &root,
                &stack,
                900,
                &[
                    tour_step(
                        "intro",
                        "Overview",
                        "Stack",
                        "Two PRs move retry policy from backoff to jitter",
                        1,
                        None,
                        &["The stack starts with backoff, then adds jitter."],
                        &[],
                        &[],
                        &[],
                    ),
                    tour_step(
                        "first",
                        "PR #900",
                        "Backoff",
                        "Backoff replaces the fixed retry delay",
                        2,
                        Some("p1"),
                        &["`retry_delay` now grows with the attempt number."],
                        &[],
                        &[(
                            "p1",
                            "crates/replay/transport.rs",
                            "Start with the delay calculation in the first PR.",
                        )],
                        &[],
                    ),
                ],
            );
            write_tour_document(
                &root,
                &stack,
                101,
                &[
                    tour_step(
                        "second",
                        "PR #101",
                        "Jitter",
                        "Jitter refines the backoff",
                        2,
                        Some("p2"),
                        &["The same file now adds jitter to the delay."],
                        &[],
                        &[(
                            "p2",
                            "crates/replay/transport.rs",
                            "Compare the same path in the second PR.",
                        )],
                        &[],
                    ),
                    tour_step(
                        "wrap",
                        "Wrap-up",
                        "Ship",
                        "Both PRs keep the public retry helper",
                        1,
                        None,
                        &["The helper keeps its name for callers."],
                        &[],
                        &[],
                        &[],
                    ),
                ],
            );
        } else {
            std::fs::remove_file(root.join(stack_review::tour_document_path(900)))
                .expect("remove first tour placeholder");
            std::fs::remove_file(root.join(stack_review::tour_document_path(101)))
                .expect("remove second tour placeholder");
        }
        git(&root, &["add", "-A"]);
        git(&root, &["commit", "-m", "metadata"]);
        let metadata_sha = git(&root, &["rev-parse", "HEAD"]);
        let metadata_ref = format!("refs/heads/{}", git(&root, &["branch", "--show-current"]));

        write_worktree_file(&root, "crates/replay/transport.rs", "dirty worktree\n");
        write_worktree_file(&root, "untracked.txt", "not part of the review\n");

        SidecarFixture {
            _tree: tree,
            root,
            base_sha,
            second_sha,
            metadata_sha,
            metadata_ref,
            first,
            second,
        }
    }

    async fn open_sidecars_in(
        cx: &mut VisualTestContext,
        repository: &Entity<Repository>,
        workspace: &Entity<Workspace>,
        metadata_ref: &str,
    ) -> Result<Entity<SmartReview>> {
        workspace
            .update_in(cx, |workspace, window, cx| {
                SmartReview::open_stack_at_revision(
                    repository.clone(),
                    metadata_ref,
                    workspace.weak_handle(),
                    window,
                    cx,
                )
            })
            .await
    }

    fn smart_review_tab_count(workspace: &Entity<Workspace>, cx: &mut VisualTestContext) -> usize {
        workspace.read_with(cx, |workspace, cx| {
            workspace.items_of_type::<SmartReview>(cx).count()
        })
    }
    async fn assert_sidecar_open_fails_at(
        cx: &mut TestAppContext,
        root: &Path,
        metadata_ref: &str,
    ) {
        let (repository, workspace, window) = real_workspace(cx, root).await;
        let mut visual = VisualTestContext::from_window(window, cx);
        let result = open_sidecars_in(&mut visual, &repository, &workspace, metadata_ref).await;
        assert!(result.is_err(), "invalid sidecar metadata must fail");
        assert_eq!(smart_review_tab_count(&workspace, &mut visual), 0);
    }

    async fn assert_sidecar_open_fails(cx: &mut TestAppContext, fixture: &SidecarFixture) {
        assert_sidecar_open_fails_at(cx, &fixture.root, &fixture.metadata_ref).await;
    }

    fn file_editor_weak(
        review: &Entity<SmartReview>,
        cx: &mut VisualTestContext,
        pull_request_id: &str,
        path: &str,
    ) -> Option<WeakEntity<SplittableEditor>> {
        file_editor_for(review, cx, pull_request_id, path).map(|editor| editor.downgrade())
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

    async fn open_stack_in(
        cx: &mut VisualTestContext,
        repository: &Entity<Repository>,
        workspace: &Entity<Workspace>,
        review: stack_review::SmartReview,
    ) -> Result<Entity<SmartReview>> {
        workspace
            .update_in(cx, |workspace, window, cx| {
                SmartReview::open_stack(
                    repository.clone(),
                    review,
                    workspace.weak_handle(),
                    window,
                    cx,
                )
            })
            .await
    }

    fn set_node_open_in(
        review: &Entity<SmartReview>,
        cx: &mut VisualTestContext,
        id: &SmartReviewNodeId,
        open: bool,
    ) -> Result<()> {
        review.update_in(cx, |review, window, cx| {
            review.set_node_open(id.clone(), open, window, cx)
        })
    }

    fn toggle_collapse_all_in(
        review: &Entity<SmartReview>,
        cx: &mut VisualTestContext,
    ) -> Result<()> {
        review.update_in(cx, |review, window, cx| {
            review.toggle_collapse_all(window, cx)
        })
    }

    fn file_editor_for(
        review: &Entity<SmartReview>,
        cx: &mut VisualTestContext,
        pull_request_id: &str,
        path: &str,
    ) -> Option<Entity<SplittableEditor>> {
        review.read_with(cx, |review, _| {
            review
                .file_editor(pull_request_id, path)
                .map(|editor| editor.clone())
        })
    }

    fn review_file_texts(
        review: &Entity<SmartReview>,
        cx: &mut VisualTestContext,
    ) -> Vec<(String, String, String)> {
        review.read_with(cx, |review, cx| {
            let mut files = review
                .file_editors
                .values()
                .map(|file_editor| {
                    let rhs_editor = file_editor.editor.read(cx).rhs_editor();
                    let multibuffer = rhs_editor.read(cx).buffer().read(cx);
                    let snapshot = multibuffer.snapshot(cx);
                    let buffer = multibuffer
                        .all_buffers()
                        .into_iter()
                        .next()
                        .expect("file editor has a buffer");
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
            let mut files = review
                .file_editors
                .values()
                .map(|file_editor| {
                    let rhs_editor = file_editor.editor.read(cx).rhs_editor();
                    let multibuffer = rhs_editor.read(cx).buffer().read(cx);
                    let snapshot = multibuffer.snapshot(cx);
                    let buffer = multibuffer
                        .all_buffers()
                        .into_iter()
                        .next()
                        .expect("file editor has a buffer");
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
            let file_editor = review.file_editors.values().next()?;
            let rhs_editor = file_editor.editor.read(cx).rhs_editor();
            let multibuffer = rhs_editor.read(cx).buffer().read(cx);
            let snapshot = multibuffer.snapshot(cx);
            let buffer = multibuffer.all_buffers().into_iter().next()?;
            snapshot
                .path_for_buffer(buffer.read(cx).remote_id())
                .and_then(|path| path.sort_prefix)
        })
    }

    fn editor_texts(
        editor: &Entity<SplittableEditor>,
        cx: &mut VisualTestContext,
    ) -> (String, String, u32, u32, bool, bool) {
        editor.read_with(cx, |editor, cx| {
            let rhs_editor = editor.rhs_editor();
            let read_only = rhs_editor.read(cx).read_only(cx);
            let multibuffer = rhs_editor.read(cx).buffer().read(cx);
            let buffers = multibuffer.all_buffers();
            assert_eq!(buffers.len(), 1);
            let head_buffer = buffers.into_iter().next().unwrap();
            let head_buffer_id = head_buffer.read(cx).remote_id();
            let diff = multibuffer.diff_for(head_buffer_id).unwrap();
            let base_text = diff.read(cx).base_text_string(cx).unwrap();
            let head_text = head_buffer.read(cx).snapshot().text();
            let (additions, deletions) = diff.read(cx).changed_row_counts();
            let operations_are_none = diff.read(cx).operations().is_none();
            (
                base_text,
                head_text,
                additions,
                deletions,
                read_only,
                operations_are_none,
            )
        })
    }

    fn switch_mode_in(
        review: &Entity<SmartReview>,
        cx: &mut VisualTestContext,
        mode: SmartReviewMode,
    ) -> Result<()> {
        review.update_in(cx, |review, window, cx| {
            review.switch_mode(mode, window, cx)
        })
    }

    fn select_tour_step_in(
        review: &Entity<SmartReview>,
        cx: &mut VisualTestContext,
        index: usize,
    ) -> Result<()> {
        review.update_in(cx, |review, window, cx| {
            review.select_tour_step(index, window, cx)
        })
    }

    fn tour_file_editor_for(
        review: &Entity<SmartReview>,
        cx: &mut VisualTestContext,
        step_id: &str,
        pull_request_id: &str,
        path: &str,
    ) -> Option<Entity<SplittableEditor>> {
        review.read_with(cx, |review, _| {
            review
                .tour_file_editor(step_id, pull_request_id, path)
                .map(|editor| editor.clone())
        })
    }

    fn find_directory<'a>(
        entries: &'a [SmartReviewTreeEntry],
        path: &str,
    ) -> Option<&'a SmartReviewDirectoryView> {
        for entry in entries {
            if let SmartReviewTreeEntry::Directory(directory) = entry {
                if directory.path == path {
                    return Some(directory);
                }
                if let Some(found) = find_directory(&directory.entries, path) {
                    return Some(found);
                }
            }
        }
        None
    }

    fn find_file<'a>(
        entries: &'a [SmartReviewTreeEntry],
        path: &str,
        files: &'a [SmartReviewFileView],
    ) -> Option<&'a SmartReviewFileView> {
        for entry in entries {
            match entry {
                SmartReviewTreeEntry::Directory(directory) => {
                    if let Some(found) = find_file(&directory.entries, path, files) {
                        return Some(found);
                    }
                }
                SmartReviewTreeEntry::File(index) => {
                    let file = files.get(*index)?;
                    if file.path == path {
                        return Some(file);
                    }
                }
            }
        }
        None
    }

    #[gpui::test]
    async fn test_open_fixture_builds_read_only_diff(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        let (payload, content) = SmartReview::fixture();
        let expected_base = content.files[0].base_text.clone();
        let expected_head = content.files[0].head_text.clone();
        let (review, window) = open_fixture(cx, payload, content).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        cx.run_until_parked();

        assert_eq!(
            review.read_with(&mut cx, |review, cx| review.tab_content_text(0, cx)),
            SharedString::from("PR #4821")
        );

        let editor = file_editor_for(
            &review,
            &mut cx,
            "fixture-pr",
            "crates/replay/src/transport.rs",
        )
        .expect("fixture file has an editor");
        let (base_text, head_text, additions, deletions, read_only, operations_are_none) =
            editor_texts(&editor, &mut cx);

        assert!(read_only);
        assert!(operations_are_none);
        assert_eq!(base_text, expected_base);
        assert_eq!(head_text, expected_head);
        assert_eq!((additions, deletions), (12, 3));
        assert_eq!(
            review.read_with(&mut cx, |review, _| {
                review.pull_requests[0]
                    .files
                    .first()
                    .map(|file| (file.additions, file.deletions))
            }),
            Some((12, 3))
        );
    }

    #[gpui::test]
    async fn test_breadcrumbs_track_focus_and_open_ancestors(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        let (payload, content) = SmartReview::fixture();
        let (review, window) = open_fixture(cx, payload, content).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        cx.run_until_parked();

        let pull_request_id = "fixture-pr";
        let path = "crates/replay/src/transport.rs";
        let file_id = file_node_id(pull_request_id, path);
        review
            .update_in(&mut cx, |review, window, cx| {
                review.expanded_nodes.clear();
                review.focused_node = None;
                review.sync_file_editors(window, cx)
            })
            .expect("reset folds");
        cx.run_until_parked();

        assert_eq!(
            review.read_with(&mut cx, |review, _| review.breadcrumbs()),
            vec![SmartReviewCrumb {
                label: "Stack #137".into(),
                target: SmartReviewCrumbTarget::Stack,
                separator: None,
            }]
        );

        review.update(&mut cx, |review, _| {
            review.focus_node(Some(file_id.clone()));
        });
        assert_eq!(
            review
                .read_with(&mut cx, |review, _| review.breadcrumbs())
                .into_iter()
                .map(|crumb| crumb.label)
                .collect::<Vec<_>>(),
            vec![
                "Stack #137",
                "PR #4821",
                "crates",
                "replay",
                "src",
                "transport.rs"
            ]
        );

        let directory_id = directory_node_id(pull_request_id, "crates/replay");
        review
            .update_in(&mut cx, |review, window, cx| {
                review.select_breadcrumb(
                    SmartReviewCrumbTarget::Directory {
                        pull_request_id: pull_request_id.into(),
                        path: "crates/replay".into(),
                    },
                    window,
                    cx,
                )
            })
            .expect("select directory crumb");
        cx.run_until_parked();

        let (focused, expanded, file_open) = review.read_with(&mut cx, |review, _| {
            (
                review.focused_node.clone(),
                review.expanded_nodes.clone(),
                review.is_expanded(&file_id),
            )
        });
        assert_eq!(focused, Some(directory_id.clone()));
        assert!(expanded.contains(&pull_request_node_id(pull_request_id)));
        assert!(expanded.contains(&directory_node_id(pull_request_id, "crates")));
        assert!(
            !expanded.contains(&directory_id),
            "a crumb focuses its target without changing the target's fold state"
        );
        assert!(!expanded.contains(&directory_node_id(pull_request_id, "crates/replay/src")));
        assert!(
            !file_open,
            "selecting an ancestor must not fold or open the file"
        );

        review
            .update_in(&mut cx, |review, window, cx| {
                review.select_breadcrumb(
                    SmartReviewCrumbTarget::File {
                        pull_request_id: pull_request_id.into(),
                        path: path.into(),
                    },
                    window,
                    cx,
                )
            })
            .expect("select file crumb");
        cx.run_until_parked();
        let (focused, expanded, file_open) = review.read_with(&mut cx, |review, _| {
            (
                review.focused_node.clone(),
                review.expanded_nodes.clone(),
                review.is_expanded(&file_id),
            )
        });
        assert_eq!(focused, Some(file_id.clone()));
        assert!(expanded.contains(&directory_node_id(pull_request_id, "crates/replay/src")));
        assert!(
            !file_open,
            "opening ancestors must preserve the file's own fold state"
        );

        review
            .update_in(&mut cx, |review, window, cx| {
                review.select_breadcrumb(SmartReviewCrumbTarget::Stack, window, cx)
            })
            .expect("select stack crumb");
        assert_eq!(
            review.read_with(&mut cx, |review, _| (
                review.focused_node.clone(),
                review.breadcrumbs().len()
            )),
            (None, 1)
        );
    }

    #[gpui::test]
    async fn test_diff_layout_applies_to_live_and_future_editors(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        let (payload, content) = SmartReview::fixture();
        let (review, window) = open_fixture(cx, payload, content).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        cx.run_until_parked();

        let file_editor = file_editor_for(
            &review,
            &mut cx,
            "fixture-pr",
            "crates/replay/src/transport.rs",
        )
        .expect("fixture editor");
        assert_eq!(
            file_editor.read_with(&mut cx, |editor, _| editor.diff_view_style()),
            DiffViewStyle::Unified
        );

        review
            .update_in(&mut cx, |review, window, cx| {
                review.set_diff_view_style(DiffViewStyle::Split, window, cx)
            })
            .expect("switch to split");
        cx.run_until_parked();
        assert_eq!(
            review.read_with(&mut cx, |review, _| review.diff_view_style),
            DiffViewStyle::Split
        );
        assert!(
            file_editor.read_with(&mut cx, |editor, _| editor.is_split()),
            "live editor must follow the review's diff layout"
        );

        cx.update(|_, cx| {
            cx.update_global::<SettingsStore, _>(|store, cx| {
                store.update_user_settings(cx, |settings| {
                    settings.editor.diff_view_style = Some(DiffViewStyle::Unified);
                });
            });
        });
        cx.run_until_parked();
        assert_eq!(
            review.read_with(&mut cx, |review, _| review.diff_view_style),
            DiffViewStyle::Split,
            "unrelated settings updates must not change the review toolbar"
        );
        assert!(
            file_editor.read_with(&mut cx, |editor, _| editor.is_split()),
            "unrelated settings updates must not change a live review editor"
        );

        let file_id = file_node_id("fixture-pr", "crates/replay/src/transport.rs");
        set_node_open_in(&review, &mut cx, &file_id, false).expect("fold file");
        set_node_open_in(&review, &mut cx, &file_id, true).expect("reopen file");
        cx.run_until_parked();
        let future_editor = file_editor_for(
            &review,
            &mut cx,
            "fixture-pr",
            "crates/replay/src/transport.rs",
        )
        .expect("new fixture editor");
        assert!(
            future_editor.read_with(&mut cx, |editor, _| editor.is_split()),
            "future editors must use the review's diff layout"
        );

        review
            .update_in(&mut cx, |review, window, cx| {
                review.set_diff_view_style(DiffViewStyle::Unified, window, cx)
            })
            .expect("switch to unified");
        cx.run_until_parked();
        assert!(
            !future_editor.read_with(&mut cx, |editor, _| editor.is_split()),
            "live editor must return to unified"
        );
    }

    #[gpui::test]
    async fn test_file_editors_suppress_embedded_buffer_headers(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        let (payload, content) = SmartReview::fixture();
        let (review, window) = open_fixture(cx, payload, content).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        cx.run_until_parked();

        let file_editor = file_editor_for(
            &review,
            &mut cx,
            "fixture-pr",
            "crates/replay/src/transport.rs",
        )
        .expect("fixture editor");
        assert!(
            !file_editor.read_with(&mut cx, |editor, cx| {
                editor
                    .rhs_editor()
                    .read(cx)
                    .buffer()
                    .read(cx)
                    .snapshot(cx)
                    .show_headers()
            }),
            "the outer file card owns the path header in unified mode"
        );

        review
            .update_in(&mut cx, |review, window, cx| {
                review.set_diff_view_style(DiffViewStyle::Split, window, cx)
            })
            .expect("switch to split");
        cx.run_until_parked();
        assert!(
            !file_editor.read_with(&mut cx, |editor, cx| {
                editor
                    .lhs_editor()
                    .expect("split editor has a base side")
                    .read(cx)
                    .buffer()
                    .read(cx)
                    .snapshot(cx)
                    .show_headers()
            }),
            "the base side must not reintroduce the path header"
        );
    }

    #[gpui::test]
    async fn test_outer_open_file_opens_the_loaded_git_blob(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        let (payload, content) = SmartReview::fixture();
        let expected_head = content.files[0].head_text.clone();
        let (review, window) = open_fixture(cx, payload, content).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        cx.run_until_parked();

        let file_id = file_node_id("fixture-pr", "crates/replay/src/transport.rs");
        let workspace = review.read_with(&mut cx, |review, _| {
            review.workspace.upgrade().expect("workspace")
        });
        let head_buffer = review.read_with(&mut cx, |review, _| {
            review
                .loaded_file_for(&file_id)
                .expect("loaded file")
                .head_buffer
                .clone()
        });

        review
            .update_in(&mut cx, |review, window, cx| {
                review.open_file(&file_id, window, cx)
            })
            .expect("open file action");
        cx.run_until_parked();

        workspace.read_with(&mut cx, |workspace, cx| {
            let editor = workspace
                .active_item_as::<Editor>(cx)
                .expect("Open File activates an editor tab");
            let editor = editor.read(cx);
            assert!(editor.read_only(cx));
            assert_eq!(
                editor
                    .buffer()
                    .read(cx)
                    .as_singleton()
                    .expect("singleton Git blob buffer"),
                head_buffer
            );
            assert_eq!(editor.buffer().read(cx).snapshot(cx).text(), expected_head);
        });

        review
            .update_in(&mut cx, |review, window, cx| {
                review.open_file(&file_id, window, cx)
            })
            .expect("second open file action");
        cx.run_until_parked();

        let (editor_count, active_buffer) = workspace.read_with(&mut cx, |workspace, cx| {
            let editor_count = workspace
                .active_pane()
                .read(cx)
                .items()
                .filter_map(|item| item.downcast::<Editor>())
                .filter(|editor| {
                    editor
                        .read(cx)
                        .buffer()
                        .read(cx)
                        .as_singleton()
                        .is_some_and(|singleton| singleton == head_buffer)
                })
                .count();
            let active_buffer = workspace
                .active_item_as::<Editor>(cx)
                .expect("Open File keeps an editor active")
                .read(cx)
                .buffer()
                .read(cx)
                .as_singleton()
                .expect("active Git blob buffer");
            (editor_count, active_buffer)
        });
        assert_eq!(
            editor_count, 1,
            "repeated Open File clicks must reuse the existing tab"
        );
        assert_eq!(active_buffer, head_buffer);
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

        let editor = file_editor_for(
            &review,
            &mut cx,
            "fixture-pr",
            "crates/replay/src/transport.rs",
        )
        .expect("fixture file has an editor");
        let rhs_editor = editor.read_with(&mut cx, |editor, _cx| editor.rhs_editor().clone());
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

        let (base_text, head_text, additions, deletions, _read_only, operations_are_none) =
            editor_texts(&editor, &mut cx);

        assert_eq!(base_text, expected_base);
        assert_eq!(head_text, expected_head);
        assert_eq!((additions, deletions), (12, 3));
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

        let (review, window) = open_fixture(cx, payload, content).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        cx.run_until_parked();

        let editor = file_editor_for(
            &review,
            &mut cx,
            "fixture-pr",
            "crates/replay/src/transport.rs",
        )
        .expect("deleted file has an editor");
        let (base_text, _head_text, additions, deletions, _read_only, operations_are_none) =
            editor_texts(&editor, &mut cx);
        let (excerpt_count, all_expanded) = editor.read_with(&mut cx, |editor, cx| {
            let multibuffer = editor.rhs_editor().read(cx).buffer().read(cx);
            let buffers = multibuffer.all_buffers();
            assert_eq!(buffers.len(), 1);
            let head_buffer_id = buffers.into_iter().next().unwrap().read(cx).remote_id();
            (
                multibuffer
                    .snapshot(cx)
                    .excerpts_for_buffer(head_buffer_id)
                    .count(),
                multibuffer.snapshot(cx).all_diff_hunks_expanded(),
            )
        });
        let rhs_editor = editor.read_with(&mut cx, |editor, _cx| editor.rhs_editor().clone());
        let display_rows = rhs_editor.update(&mut cx, |editor, cx| {
            editor.display_snapshot(cx).max_point().row().0
        });

        assert_eq!(base_text, "pub fn removed() {}\n");
        assert_eq!((additions, deletions), (0, 1));
        assert!(excerpt_count > 0, "deleted file must have an excerpt");
        assert!(display_rows > 0, "deleted hunk must be visible");
        assert!(all_expanded);
        assert!(operations_are_none);

        let file_id = file_node_id("fixture-pr", "crates/replay/src/transport.rs");
        let workspace = review.read_with(&mut cx, |review, _| {
            review.workspace.upgrade().expect("workspace")
        });
        let head_buffer = review.read_with(&mut cx, |review, _| {
            review
                .loaded_file_for(&file_id)
                .expect("loaded deleted file")
                .head_buffer
                .clone()
        });
        for _ in 0..2 {
            review
                .update_in(&mut cx, |review, window, cx| {
                    review.open_file(&file_id, window, cx)
                })
                .expect("open deleted file");
            cx.run_until_parked();
        }
        let editor_count = workspace.read_with(&mut cx, |workspace, cx| {
            let editor = workspace
                .active_item_as::<Editor>(cx)
                .expect("deleted file opens an editor");
            assert!(editor.read(cx).read_only(cx));
            assert_eq!(editor.read(cx).buffer().read(cx).snapshot(cx).text(), "");
            workspace
                .active_pane()
                .read(cx)
                .items()
                .filter_map(|item| item.downcast::<Editor>())
                .filter(|editor| {
                    editor
                        .read(cx)
                        .buffer()
                        .read(cx)
                        .as_singleton()
                        .is_some_and(|singleton| singleton == head_buffer)
                })
                .count()
        });
        assert_eq!(editor_count, 1, "deleted-file Open File must reuse its tab");
    }

    #[gpui::test]
    async fn test_split_view_uses_fixture_base_and_head_text(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Split);
        let (payload, content) = SmartReview::fixture();
        let expected_base = content.files[0].base_text.clone();
        let expected_head = content.files[0].head_text.clone();
        let (review, window) = open_fixture(cx, payload, content).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        cx.run_until_parked();

        let editor = file_editor_for(
            &review,
            &mut cx,
            "fixture-pr",
            "crates/replay/src/transport.rs",
        )
        .expect("fixture file has an editor");
        let (is_split, lhs_read_only, rhs_read_only, lhs_text, rhs_text) =
            editor.read_with(&mut cx, |editor, cx| {
                let is_split = editor.is_split();
                let lhs_editor = editor.lhs_editor().unwrap();
                let rhs_editor = editor.rhs_editor();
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
    async fn test_multiple_files_get_independent_diff_editors(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        let (mut payload, mut content) = SmartReview::fixture();
        let expected_base = content.files[0].base_text.clone();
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

        let (review, window) = open_fixture(cx, payload, content).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        cx.run_until_parked();

        let transport = file_editor_for(
            &review,
            &mut cx,
            "fixture-pr",
            "crates/replay/src/transport.rs",
        )
        .expect("transport editor");
        let config = file_editor_for(
            &review,
            &mut cx,
            "fixture-pr",
            "crates/replay/src/config.rs",
        )
        .expect("config editor");
        assert_ne!(transport.entity_id(), config.entity_id());

        let (transport_base, transport_head, transport_additions, transport_deletions, _, _) =
            editor_texts(&transport, &mut cx);
        let (config_base, config_head, config_additions, config_deletions, _, _) =
            editor_texts(&config, &mut cx);
        assert_eq!(transport_base, expected_base);
        assert_eq!(transport_head, expected_head);
        assert_eq!((transport_additions, transport_deletions), (12, 3));
        assert_eq!(config_base, "");
        assert_eq!(config_head, "pub const DEFAULT_RETRIES: u32 = 3;\n");
        assert_eq!((config_additions, config_deletions), (1, 0));

        let rhs_editor = transport.read_with(&mut cx, |editor, _cx| editor.rhs_editor().clone());
        let display_rows = rhs_editor.update(&mut cx, |editor, cx| {
            editor.display_snapshot(cx).max_point().row().0
        });
        assert!(display_rows > 0);

        review.read_with(&mut cx, |review, cx| {
            let pull_request = &review.pull_requests[0];
            assert_eq!(
                pull_request
                    .files
                    .iter()
                    .map(|file| (file.path.as_str(), file.additions, file.deletions))
                    .collect::<Vec<_>>(),
                vec![
                    ("crates/replay/src/transport.rs", 12, 3),
                    ("crates/replay/src/config.rs", 1, 0),
                ]
            );
            assert_eq!(
                pull_request.tally,
                SmartReviewTally {
                    added: 1,
                    modified: 1,
                    removed: 0,
                }
            );
            assert_eq!((pull_request.additions, pull_request.deletions), (13, 3));
            let multibuffer = transport.read(cx).rhs_editor().read(cx).buffer().read(cx);
            assert!(multibuffer.snapshot(cx).all_diff_hunks_expanded());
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
                review.pull_requests[0]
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
            review
                .file_editor("p1", "modified.txt")
                .is_some_and(|editor| editor.read(cx).rhs_editor().read(cx).read_only(cx))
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

        let file_id = file_node_id("p1", "modified.txt");
        let head_buffer = smart_review.read_with(&mut cx, |review, _| {
            review
                .loaded_file_for(&file_id)
                .expect("loaded file")
                .head_buffer
                .clone()
        });
        for _ in 0..2 {
            smart_review
                .update_in(&mut cx, |review, window, cx| {
                    review.open_file(&file_id, window, cx)
                })
                .expect("open reviewed file");
            cx.run_until_parked();
        }

        let (text, editor_count) = workspace.read_with(&mut cx, |workspace, cx| {
            let editor_count = workspace
                .active_pane()
                .read(cx)
                .items()
                .filter_map(|item| item.downcast::<Editor>())
                .filter(|editor| {
                    editor
                        .read(cx)
                        .buffer()
                        .read(cx)
                        .as_singleton()
                        .is_some_and(|singleton| singleton == head_buffer)
                })
                .count();
            let text = workspace
                .active_item_as::<Editor>(cx)
                .expect("Open File activates an editor")
                .read(cx)
                .buffer()
                .read(cx)
                .snapshot(cx)
                .text();
            (text, editor_count)
        });
        assert_eq!(editor_count, 1, "Open File must reuse the same tab");
        assert_eq!(
            text, "reviewed\n",
            "Open File must use the reviewed Git blob"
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
        write_worktree_file(&root, ".zed/overviews/101.tree.json", "{}\n");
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

    #[gpui::test]
    async fn test_stack_review_opens_prs_in_payload_order_not_numeric_order(
        cx: &mut TestAppContext,
    ) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let (_tree, root, base_sha) = init_git_project(json!({
            "a.txt": "a base\n",
            "b.txt": "b base\n",
            "c.txt": "c base\n",
        }));
        write_worktree_file(&root, "a.txt", "a one\n");
        let one_sha = commit_all(&root, "one");
        write_worktree_file(&root, "b.txt", "b two\n");
        let two_sha = commit_all(&root, "two");
        write_worktree_file(&root, "c.txt", "c three\n");
        let three_sha = commit_all(&root, "three");

        let review = review_model(vec![
            pull_request(
                "p1",
                900,
                &base_sha,
                &one_sha,
                vec![changed_file("a.txt", stack_review::FileStatus::Modified)],
            ),
            pull_request(
                "p2",
                101,
                &one_sha,
                &two_sha,
                vec![changed_file("b.txt", stack_review::FileStatus::Modified)],
            ),
            pull_request(
                "p3",
                500,
                &two_sha,
                &three_sha,
                vec![changed_file("c.txt", stack_review::FileStatus::Modified)],
            ),
        ]);

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review = open_stack_in(&mut cx, &repository, &workspace, review)
            .await
            .expect("open multi-PR stack");
        cx.run_until_parked();

        let (numbers, ids, tab_text) = smart_review.read_with(&mut cx, |review, cx| {
            (
                review
                    .pull_requests
                    .iter()
                    .map(|pull_request| pull_request.number)
                    .collect::<Vec<_>>(),
                review
                    .pull_requests
                    .iter()
                    .map(|pull_request| pull_request.id.clone())
                    .collect::<Vec<_>>(),
                review.tab_content_text(0, cx).to_string(),
            )
        });
        assert_eq!(numbers, vec![900, 101, 500]);
        assert_eq!(ids, vec!["p1", "p2", "p3"]);
        assert_eq!(tab_text, "Stack #42");
    }

    #[gpui::test]
    async fn test_stack_review_builds_nested_directory_and_file_overviews(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let (_tree, root, base_sha) = init_git_project(json!({
            "crates/replay/src/transport.rs": "base transport\n",
            "docs/README.md": "base docs\n",
        }));
        write_worktree_file(
            &root,
            "crates/replay/src/transport.rs",
            "reviewed transport\n",
        );
        write_worktree_file(&root, "crates/replay/src/config.rs", "new config\n");
        write_worktree_file(&root, "docs/README.md", "reviewed docs\n");
        let reviewed_sha = commit_all(&root, "reviewed");

        let pull_request = with_dir_overviews(
            pull_request(
                "p1",
                101,
                &base_sha,
                &reviewed_sha,
                vec![
                    changed_file_with_overview(
                        "crates/replay/src/config.rs",
                        stack_review::FileStatus::Added,
                        "Adds the replay default configuration.",
                    ),
                    changed_file_with_overview(
                        "crates/replay/src/transport.rs",
                        stack_review::FileStatus::Modified,
                        "Adds the backoff policy to the transport.",
                    ),
                    changed_file_with_overview(
                        "docs/README.md",
                        stack_review::FileStatus::Modified,
                        "Documents the new retry behaviour.",
                    ),
                ],
            ),
            &[
                ("crates", "Crates overview."),
                ("crates/replay", "Replay crate overview."),
                ("crates/replay/src", "Replay source overview."),
                ("docs", "Documentation overview."),
            ],
        );
        let review = review_model(vec![pull_request]);

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review = open_stack_in(&mut cx, &repository, &workspace, review)
            .await
            .expect("open nested stack");
        cx.run_until_parked();

        smart_review.read_with(&mut cx, |review, _| {
            let pull_request = &review.pull_requests[0];
            assert_eq!(pull_request.overview, "Overview for PR 101.");

            let crates = find_directory(&pull_request.entries, "crates").unwrap();
            assert_eq!(crates.overview, "Crates overview.");
            let replay = find_directory(&crates.entries, "crates/replay").unwrap();
            assert_eq!(replay.overview, "Replay crate overview.");
            let source = find_directory(&replay.entries, "crates/replay/src").unwrap();
            assert_eq!(source.overview, "Replay source overview.");
            let docs = find_directory(&pull_request.entries, "docs").unwrap();
            assert_eq!(docs.overview, "Documentation overview.");

            let config = find_file(
                &source.entries,
                "crates/replay/src/config.rs",
                &pull_request.files,
            )
            .unwrap();
            assert_eq!(config.overview, "Adds the replay default configuration.");
            assert_eq!(config.status, SmartReviewFileStatus::Added);
            let transport = find_file(
                &source.entries,
                "crates/replay/src/transport.rs",
                &pull_request.files,
            )
            .unwrap();
            assert_eq!(
                transport.overview,
                "Adds the backoff policy to the transport."
            );
            assert_eq!(
                source.tally,
                SmartReviewTally {
                    added: 1,
                    modified: 1,
                    removed: 0,
                }
            );
        });
    }

    #[gpui::test]
    async fn test_stack_fold_semantics_preserve_descendant_state_and_destroy_editors(
        cx: &mut TestAppContext,
    ) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let (_tree, root, base_sha) = init_git_project(json!({
            "crates/replay/src/transport.rs": "base transport\n",
            "crates/replay/src/config.rs": "base config\n",
        }));
        write_worktree_file(
            &root,
            "crates/replay/src/transport.rs",
            "reviewed transport\n",
        );
        write_worktree_file(&root, "crates/replay/src/config.rs", "reviewed config\n");
        let reviewed_sha = commit_all(&root, "reviewed");

        let pull_request = with_dir_overviews(
            pull_request(
                "p1",
                101,
                &base_sha,
                &reviewed_sha,
                vec![
                    changed_file(
                        "crates/replay/src/config.rs",
                        stack_review::FileStatus::Modified,
                    ),
                    changed_file(
                        "crates/replay/src/transport.rs",
                        stack_review::FileStatus::Modified,
                    ),
                ],
            ),
            &[
                ("crates", "Crates overview."),
                ("crates/replay", "Replay crate overview."),
                ("crates/replay/src", "Replay source overview."),
            ],
        );
        let review = review_model(vec![pull_request]);

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review = open_stack_in(&mut cx, &repository, &workspace, review)
            .await
            .expect("open nested stack");
        cx.run_until_parked();

        let pull_request_id = pull_request_node_id("p1");
        let directory_id = directory_node_id("p1", "crates/replay/src");
        let transport_id = file_node_id("p1", "crates/replay/src/transport.rs");
        let config_id = file_node_id("p1", "crates/replay/src/config.rs");

        smart_review.read_with(&mut cx, |review, _| {
            assert!(review.is_expanded(&pull_request_id));
            assert!(review.is_expanded(&directory_id));
            assert!(!review.is_expanded(&transport_id));
            assert!(!review.is_expanded(&config_id));
            assert!(review.file_editors.is_empty());
            assert_eq!(review.pull_requests[0].overview, "Overview for PR 101.");
            assert_eq!(
                find_directory(&review.pull_requests[0].entries, "crates/replay/src")
                    .unwrap()
                    .overview,
                "Replay source overview."
            );
        });

        set_node_open_in(&smart_review, &mut cx, &transport_id, true).unwrap();
        cx.run_until_parked();
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| review.file_editors.len()),
            1
        );
        let transport_weak = file_editor_weak(
            &smart_review,
            &mut cx,
            "p1",
            "crates/replay/src/transport.rs",
        )
        .expect("transport editor");

        set_node_open_in(&smart_review, &mut cx, &config_id, true).unwrap();
        cx.run_until_parked();
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| review.file_editors.len()),
            2
        );

        set_node_open_in(&smart_review, &mut cx, &directory_id, false).unwrap();
        cx.run_until_parked();
        smart_review.read_with(&mut cx, |review, _| {
            assert!(review.file_editors.is_empty());
            assert!(review.is_expanded(&transport_id));
            assert!(review.is_expanded(&config_id));
        });
        assert!(
            transport_weak.upgrade().is_none(),
            "folding a directory must destroy descendant editors"
        );

        set_node_open_in(&smart_review, &mut cx, &directory_id, true).unwrap();
        cx.run_until_parked();
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| review.file_editors.len()),
            2,
            "reopening a directory must recreate editors for files that stayed open"
        );

        set_node_open_in(&smart_review, &mut cx, &pull_request_id, false).unwrap();
        cx.run_until_parked();
        smart_review.read_with(&mut cx, |review, _| {
            assert!(review.file_editors.is_empty());
            assert!(review.is_expanded(&transport_id));
            assert!(review.is_expanded(&config_id));
        });

        set_node_open_in(&smart_review, &mut cx, &pull_request_id, true).unwrap();
        cx.run_until_parked();
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| review.file_editors.len()),
            2
        );
        let transport_weak = file_editor_weak(
            &smart_review,
            &mut cx,
            "p1",
            "crates/replay/src/transport.rs",
        )
        .expect("transport editor");

        set_node_open_in(&smart_review, &mut cx, &transport_id, false).unwrap();
        cx.run_until_parked();
        smart_review.read_with(&mut cx, |review, _| {
            assert_eq!(review.file_editors.len(), 1);
            assert!(review.is_expanded(&config_id));
        });
        assert!(
            transport_weak.upgrade().is_none(),
            "folding a file must destroy its editor"
        );

        set_node_open_in(&smart_review, &mut cx, &config_id, false).unwrap();
        cx.run_until_parked();
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| review.file_editors.len()),
            0
        );
        smart_review.read_with(&mut cx, |review, _| {
            assert_eq!(
                find_file(
                    &review.pull_requests[0].entries,
                    "crates/replay/src/transport.rs",
                    &review.pull_requests[0].files,
                )
                .unwrap()
                .overview,
                "Overview for crates/replay/src/transport.rs."
            );
        });
    }

    #[gpui::test]
    async fn test_stack_collapse_all_and_expand_all_follow_prototype_semantics(
        cx: &mut TestAppContext,
    ) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let (_tree, root, base_sha) = init_git_project(json!({
            "a.txt": "a base\n",
            "dir/b.txt": "b base\n",
        }));
        write_worktree_file(&root, "a.txt", "a reviewed\n");
        write_worktree_file(&root, "dir/b.txt", "b reviewed\n");
        let reviewed_sha = commit_all(&root, "reviewed");

        let pull_request = with_dir_overviews(
            pull_request(
                "p1",
                101,
                &base_sha,
                &reviewed_sha,
                vec![
                    changed_file("a.txt", stack_review::FileStatus::Modified),
                    changed_file("dir/b.txt", stack_review::FileStatus::Modified),
                ],
            ),
            &[("dir", "Directory overview.")],
        );
        let review = review_model(vec![pull_request]);

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review = open_stack_in(&mut cx, &repository, &workspace, review)
            .await
            .expect("open stack");
        cx.run_until_parked();

        let pull_request_id = pull_request_node_id("p1");
        let directory_id = directory_node_id("p1", "dir");
        let first_file_id = file_node_id("p1", "a.txt");
        let second_file_id = file_node_id("p1", "dir/b.txt");

        smart_review.read_with(&mut cx, |review, _| {
            assert!(review.is_expanded(&pull_request_id));
            assert!(review.is_expanded(&directory_id));
            assert!(!review.is_expanded(&first_file_id));
            assert!(!review.is_expanded(&second_file_id));
            assert!(review.file_editors.is_empty());
        });

        toggle_collapse_all_in(&smart_review, &mut cx).unwrap();
        cx.run_until_parked();
        smart_review.read_with(&mut cx, |review, _| {
            assert!(review.expanded_nodes.is_empty());
            assert!(review.file_editors.is_empty());
        });

        toggle_collapse_all_in(&smart_review, &mut cx).unwrap();
        cx.run_until_parked();
        smart_review.read_with(&mut cx, |review, _| {
            assert!(review.is_expanded(&pull_request_id));
            assert!(review.is_expanded(&directory_id));
            assert!(review.is_expanded(&first_file_id));
            assert!(review.is_expanded(&second_file_id));
            assert_eq!(review.file_editors.len(), 2);
        });

        toggle_collapse_all_in(&smart_review, &mut cx).unwrap();
        cx.run_until_parked();
        smart_review.read_with(&mut cx, |review, _| {
            assert!(review.expanded_nodes.is_empty());
            assert!(review.file_editors.is_empty());
        });
    }

    #[gpui::test]
    async fn test_stack_stats_and_tallies_are_derived_from_loaded_diffs(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let (_tree, root, base_sha) = init_git_project(json!({
            "src/modified.txt": "base\n",
            "src/deleted.txt": "deleted\n",
        }));
        write_worktree_file(&root, "src/modified.txt", "reviewed\n");
        write_worktree_file(&root, "src/added.txt", "added\n");
        write_worktree_file(&root, "docs/guide.md", "guide\n");
        git(&root, &["rm", "src/deleted.txt"]);
        let reviewed_sha = commit_all(&root, "reviewed");

        let pull_request = with_dir_overviews(
            pull_request(
                "p1",
                101,
                &base_sha,
                &reviewed_sha,
                vec![
                    changed_file("docs/guide.md", stack_review::FileStatus::Added),
                    changed_file("src/added.txt", stack_review::FileStatus::Added),
                    changed_file("src/deleted.txt", stack_review::FileStatus::Deleted),
                    changed_file("src/modified.txt", stack_review::FileStatus::Modified),
                ],
            ),
            &[("docs", "Docs overview."), ("src", "Source overview.")],
        );
        let review = review_model(vec![pull_request]);

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review = open_stack_in(&mut cx, &repository, &workspace, review)
            .await
            .expect("open stack");
        cx.run_until_parked();

        smart_review.read_with(&mut cx, |review, _| {
            let pull_request = &review.pull_requests[0];
            assert_eq!((pull_request.additions, pull_request.deletions), (3, 2));
            assert_eq!(
                pull_request.tally,
                SmartReviewTally {
                    added: 2,
                    modified: 1,
                    removed: 1,
                }
            );
            assert_eq!(
                pull_request.tally.label(),
                "2 added · 1 modified · 1 removed"
            );

            let source = find_directory(&pull_request.entries, "src").unwrap();
            assert_eq!((source.additions, source.deletions), (2, 2));
            assert_eq!(
                source.tally,
                SmartReviewTally {
                    added: 1,
                    modified: 1,
                    removed: 1,
                }
            );
            assert_eq!(source.tally.label(), "1 added · 1 modified · 1 removed");

            let docs = find_directory(&pull_request.entries, "docs").unwrap();
            assert_eq!((docs.additions, docs.deletions), (1, 0));
            assert_eq!(docs.tally.label(), "1 added");

            assert_eq!(
                find_file(&pull_request.entries, "src/added.txt", &pull_request.files)
                    .map(|file| (file.additions, file.deletions)),
                Some((1, 0))
            );
            assert_eq!(
                find_file(
                    &pull_request.entries,
                    "src/deleted.txt",
                    &pull_request.files
                )
                .map(|file| (file.additions, file.deletions)),
                Some((0, 1))
            );
            assert_eq!(
                find_file(
                    &pull_request.entries,
                    "src/modified.txt",
                    &pull_request.files
                )
                .map(|file| (file.additions, file.deletions)),
                Some((1, 1))
            );
        });
    }

    #[gpui::test]
    async fn test_stack_same_path_across_prs_keeps_independent_content_and_fold_state(
        cx: &mut TestAppContext,
    ) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let (_tree, root, base_sha) = init_git_project(json!({
            "shared.txt": "base\n",
        }));
        write_worktree_file(&root, "shared.txt", "one\n");
        let one_sha = commit_all(&root, "one");
        write_worktree_file(&root, "shared.txt", "two\n");
        let two_sha = commit_all(&root, "two");

        let review = review_model(vec![
            pull_request(
                "p1",
                900,
                &base_sha,
                &one_sha,
                vec![changed_file(
                    "shared.txt",
                    stack_review::FileStatus::Modified,
                )],
            ),
            pull_request(
                "p2",
                101,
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
        let smart_review = open_stack_in(&mut cx, &repository, &workspace, review)
            .await
            .expect("open stack");
        cx.run_until_parked();

        let first_id = file_node_id("p1", "shared.txt");
        let second_id = file_node_id("p2", "shared.txt");
        assert_ne!(first_id, second_id);
        set_node_open_in(&smart_review, &mut cx, &first_id, true).unwrap();
        set_node_open_in(&smart_review, &mut cx, &second_id, true).unwrap();
        cx.run_until_parked();

        let first =
            file_editor_for(&smart_review, &mut cx, "p1", "shared.txt").expect("first PR editor");
        let second =
            file_editor_for(&smart_review, &mut cx, "p2", "shared.txt").expect("second PR editor");
        assert_ne!(first.entity_id(), second.entity_id());
        let (first_base, first_head, _, _, _, _) = editor_texts(&first, &mut cx);
        let (second_base, second_head, _, _, _, _) = editor_texts(&second, &mut cx);
        assert_eq!(
            (first_base.as_str(), first_head.as_str()),
            ("base\n", "one\n")
        );
        assert_eq!(
            (second_base.as_str(), second_head.as_str()),
            ("one\n", "two\n")
        );
        drop(second);

        let first_weak = first.downgrade();
        drop(first);
        set_node_open_in(&smart_review, &mut cx, &first_id, false).unwrap();
        cx.run_until_parked();
        assert!(first_weak.upgrade().is_none());
        let second = file_editor_for(&smart_review, &mut cx, "p2", "shared.txt")
            .expect("second PR editor survives");
        let (_, head, _, _, _, _) = editor_texts(&second, &mut cx);
        assert_eq!(head, "two\n");
        smart_review.read_with(&mut cx, |review, _| {
            assert!(!review.is_expanded(&first_id));
            assert!(review.is_expanded(&second_id));
        });

        let second_weak = second.downgrade();
        drop(second);
        set_node_open_in(&smart_review, &mut cx, &pull_request_node_id("p2"), false).unwrap();
        cx.run_until_parked();
        smart_review.read_with(&mut cx, |review, _| {
            assert!(review.file_editors.is_empty());
            assert!(review.is_expanded(&second_id));
        });
        assert!(second_weak.upgrade().is_none());

        set_node_open_in(&smart_review, &mut cx, &pull_request_node_id("p2"), true).unwrap();
        cx.run_until_parked();
        let second = file_editor_for(&smart_review, &mut cx, "p2", "shared.txt")
            .expect("second PR editor is recreated");
        let (_, head, _, _, _, _) = editor_texts(&second, &mut cx);
        assert_eq!(head, "two\n");
    }

    #[gpui::test]
    async fn test_stack_expanded_file_editors_are_read_only_in_split_view(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Split);
        cx.executor().allow_parking();

        let (_tree, root, base_sha) = init_git_project(json!({
            "one.txt": "one base\n",
            "two.txt": "two base\n",
        }));
        write_worktree_file(&root, "one.txt", "one reviewed\n");
        write_worktree_file(&root, "two.txt", "two reviewed\n");
        let reviewed_sha = commit_all(&root, "reviewed");

        let review = review_model(vec![pull_request(
            "p1",
            101,
            &base_sha,
            &reviewed_sha,
            vec![
                changed_file("one.txt", stack_review::FileStatus::Modified),
                changed_file("two.txt", stack_review::FileStatus::Modified),
            ],
        )]);

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review = open_stack_in(&mut cx, &repository, &workspace, review)
            .await
            .expect("open stack");
        cx.run_until_parked();

        for path in ["one.txt", "two.txt"] {
            set_node_open_in(&smart_review, &mut cx, &file_node_id("p1", path), true).unwrap();
        }
        cx.run_until_parked();

        for path in ["one.txt", "two.txt"] {
            let editor = file_editor_for(&smart_review, &mut cx, "p1", path)
                .unwrap_or_else(|| panic!("{path} has an editor"));
            let (is_split, lhs_read_only, rhs_read_only, lhs_text, rhs_text) =
                editor.read_with(&mut cx, |editor, cx| {
                    let is_split = editor.is_split();
                    let lhs_editor = editor.lhs_editor().unwrap();
                    let rhs_editor = editor.rhs_editor();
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
            assert!(is_split, "{path} should open split");
            assert!(lhs_read_only, "{path} lhs should be read-only");
            assert!(rhs_read_only, "{path} rhs should be read-only");
            assert_eq!(
                lhs_text,
                format!("{} base\n", path.trim_end_matches(".txt"))
            );
            assert_eq!(
                rhs_text,
                format!("{} reviewed\n", path.trim_end_matches(".txt"))
            );
        }
    }

    #[gpui::test]
    async fn test_open_stack_failure_creates_no_partial_tab(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let (_tree, root, base_sha) = init_git_project(json!({
            "one.txt": "one base\n",
            "two.txt": "two base\n",
        }));
        write_worktree_file(&root, "one.txt", "one reviewed\n");
        let one_sha = commit_all(&root, "one");
        write_worktree_file(&root, "two.txt", "two reviewed\n");
        let two_sha = commit_all(&root, "two");

        let review = review_model(vec![
            pull_request(
                "p1",
                101,
                &base_sha,
                &one_sha,
                vec![changed_file("one.txt", stack_review::FileStatus::Modified)],
            ),
            pull_request(
                "p2",
                202,
                &one_sha,
                &two_sha,
                vec![changed_file("two.txt", stack_review::FileStatus::Added)],
            ),
        ]);

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let result = open_stack_in(&mut cx, &repository, &workspace, review).await;

        assert!(
            result.is_err(),
            "a mismatched second PR must fail the whole stack"
        );
        assert_eq!(
            workspace.read_with(&mut cx, |workspace, cx| {
                workspace.items_of_type::<SmartReview>(cx).count()
            }),
            0,
            "failed stack loading must not create a partial tab"
        );
    }

    #[gpui::test]
    async fn test_sidecar_review_assembles_per_pr_documents_in_chain_order(
        cx: &mut TestAppContext,
    ) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let fixture = build_sidecar_fixture(true);
        let (repository, workspace, window) = real_workspace(cx, &fixture.root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review =
            open_sidecars_in(&mut cx, &repository, &workspace, &fixture.metadata_ref)
                .await
                .expect("open sidecar-backed Smart Review");
        cx.run_until_parked();

        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| review
                .pull_requests
                .iter()
                .map(|pull_request| (pull_request.id.clone(), pull_request.number))
                .collect::<Vec<_>>()),
            vec![("p1".into(), 900), ("p2".into(), 101)],
            "chain order must not follow PR number order"
        );
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| review
                .pull_requests
                .iter()
                .flat_map(|pull_request| pull_request.files.iter())
                .map(|file| file.path.clone())
                .collect::<Vec<String>>()),
            vec![
                "crates/replay/transport.rs".to_owned(),
                "docs/guide.md".to_owned(),
                "crates/replay/transport.rs".to_owned(),
            ],
            "overview documents must not appear as code files"
        );
        assert!(smart_review.read_with(&mut cx, |review, _| {
            review
                .pull_requests
                .iter()
                .flat_map(|pull_request| pull_request.files.iter())
                .all(|file| !file.path.starts_with(".zed/overviews/"))
        }));

        toggle_collapse_all_in(&smart_review, &mut cx).expect("collapse all");
        toggle_collapse_all_in(&smart_review, &mut cx).expect("expand all");

        let first_editor =
            file_editor_for(&smart_review, &mut cx, "p1", "crates/replay/transport.rs")
                .expect("first PR transport editor");
        let (first_base, first_head, _, _, _, _) = editor_texts(&first_editor, &mut cx);
        let second_editor =
            file_editor_for(&smart_review, &mut cx, "p2", "crates/replay/transport.rs")
                .expect("second PR transport editor");
        let (second_base, second_head, _, _, _, _) = editor_texts(&second_editor, &mut cx);
        assert!(first_base.contains("Duration::from_millis(100)"));
        assert!(first_head.contains("saturating_pow(attempt)"));
        assert_eq!(second_base, first_head);
        assert!(second_head.contains("jitter: Duration"));
        assert!(!first_head.contains("dirty worktree"));
        assert!(!second_head.contains("dirty worktree"));

        let (steps, notes) = smart_review.read_with(&mut cx, |review, _| {
            let tour = review.tour.as_ref().expect("tour documents should load");
            let steps = tour
                .steps
                .iter()
                .map(|step| step.id.clone())
                .collect::<Vec<_>>();
            let notes = tour
                .steps
                .iter()
                .flat_map(|step| step.citations.iter())
                .map(|citation| {
                    (
                        citation.pull_request_id.clone(),
                        citation.path.clone(),
                        citation.note.clone(),
                    )
                })
                .collect::<Vec<_>>();
            (steps, notes)
        });
        assert_eq!(steps, vec!["intro", "first", "second", "wrap"]);
        assert_eq!(
            notes,
            vec![
                (
                    "p1".into(),
                    "crates/replay/transport.rs".into(),
                    "Start with the delay calculation in the first PR.".into()
                ),
                (
                    "p2".into(),
                    "crates/replay/transport.rs".into(),
                    "Compare the same path in the second PR.".into()
                ),
            ]
        );

        let label = smart_review.read_with(&mut cx, |review, _| review.provenance_label());
        assert!(label.contains(stack_review::OVERVIEWS_DIRECTORY), "{label}");
        assert!(label.contains(&fixture.metadata_ref), "{label}");
        assert!(label.contains(short_sha(&fixture.metadata_sha)), "{label}");
        assert!(label.contains(short_sha(&fixture.base_sha)), "{label}");
        assert!(label.contains(short_sha(&fixture.second_sha)), "{label}");
        assert!(!label.contains("fixture"), "{label}");
    }

    #[gpui::test]
    async fn test_sidecar_review_ignores_overview_documents_in_code_diff(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let fixture = build_sidecar_fixture(true);
        let (repository, workspace, window) = real_workspace(cx, &fixture.root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review =
            open_sidecars_in(&mut cx, &repository, &workspace, &fixture.metadata_ref)
                .await
                .expect("the reviewed commit may contain overview placeholders");

        assert!(smart_review.read_with(&mut cx, |review, _| {
            review
                .pull_requests
                .iter()
                .flat_map(|pull_request| pull_request.files.iter())
                .all(|file| !file.path.starts_with(".zed/overviews/"))
        }));
        assert_eq!(smart_review_tab_count(&workspace, &mut cx), 1);
    }

    #[gpui::test]
    async fn test_sidecar_review_missing_tour_documents_disable_tour(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let fixture = build_sidecar_fixture(false);
        let (repository, workspace, window) = real_workspace(cx, &fixture.root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review =
            open_sidecars_in(&mut cx, &repository, &workspace, &fixture.metadata_ref)
                .await
                .expect("open sidecar-backed Smart Review without a tour");
        cx.run_until_parked();

        assert!(smart_review.read_with(&mut cx, |review, _| review.tour.is_none()));
        switch_mode_in(&smart_review, &mut cx, SmartReviewMode::Tour).expect("switch mode");
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| review.mode),
            SmartReviewMode::Tree
        );
    }

    #[gpui::test]
    async fn test_sidecar_review_requires_every_tree_document(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let fixture = build_sidecar_fixture(true);
        let second_tree = stack_review::tree_document_path(101);
        git(&fixture.root, &["rm", second_tree.as_str()]);
        commit_all(&fixture.root, "remove second tree document");
        let (repository, workspace, window) = real_workspace(cx, &fixture.root).await;
        let mut cx = VisualTestContext::from_window(window, cx);

        let result =
            open_sidecars_in(&mut cx, &repository, &workspace, &fixture.metadata_ref).await;
        assert!(result.is_err(), "a missing tree document must fail");
        assert_eq!(smart_review_tab_count(&workspace, &mut cx), 0);
    }

    #[gpui::test]
    async fn test_sidecar_review_rejects_malformed_documents(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let fixture = build_sidecar_fixture(true);
        write_worktree_file(
            &fixture.root,
            &stack_review::tree_document_path(900),
            "{ not json",
        );
        commit_all(&fixture.root, "malformed tree document");
        let (repository, workspace, window) = real_workspace(cx, &fixture.root).await;
        let mut visual = VisualTestContext::from_window(window, cx);
        let result =
            open_sidecars_in(&mut visual, &repository, &workspace, &fixture.metadata_ref).await;
        assert!(result.is_err(), "malformed JSON must fail");
        assert_eq!(smart_review_tab_count(&workspace, &mut visual), 0);
    }

    #[gpui::test]
    async fn test_sidecar_review_code_load_failure_happens_after_metadata_parse(
        cx: &mut TestAppContext,
    ) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let fixture = build_sidecar_fixture(true);
        let mut broken = fixture.first.clone();
        broken.reviewed_sha = "0000000000000000000000000000000000000000".into();
        write_tree_document(&fixture.root, &sidecar_stack(), &broken);
        commit_all(&fixture.root, "missing reviewed commit");
        assert_sidecar_open_fails(cx, &fixture).await;
    }

    #[gpui::test]
    async fn test_sidecar_review_ignores_dirty_overview_worktree(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let fixture = build_sidecar_fixture(true);
        write_worktree_file(
            &fixture.root,
            ".zed/overviews/900.tree.json",
            "{ dirty worktree metadata\n",
        );
        write_worktree_file(
            &fixture.root,
            ".zed/overviews/999.tour.json",
            "{ dirty orphan metadata\n",
        );
        let (repository, workspace, window) = real_workspace(cx, &fixture.root).await;
        let mut visual = VisualTestContext::from_window(window, cx);
        let review = open_sidecars_in(&mut visual, &repository, &workspace, &fixture.metadata_ref)
            .await
            .expect("dirty overview files must not affect the metadata snapshot");
        assert_eq!(
            review.read_with(&mut visual, |review, _| review
                .pull_requests
                .iter()
                .map(|pull_request| pull_request.number)
                .collect::<Vec<_>>()),
            vec![900, 101]
        );
        assert_eq!(smart_review_tab_count(&workspace, &mut visual), 1);
    }

    #[gpui::test]
    async fn test_sidecar_review_rejects_unlisted_nonmetadata_code_file(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let (_tree, root, base_sha) = init_git_project(json!({ "listed.txt": "base\n" }));
        write_worktree_file(&root, "listed.txt", "reviewed\n");
        write_worktree_file(&root, "extra.txt", "unlisted\n");
        let reviewed_sha = commit_all(&root, "reviewed");
        git(&root, &["checkout", "-b", "review/stack"]);

        let mut pull_request = pull_request(
            "p1",
            900,
            &base_sha,
            &reviewed_sha,
            vec![changed_file(
                "listed.txt",
                stack_review::FileStatus::Modified,
            )],
        );
        pull_request.head_ref = "review/stack".into();
        write_tree_document(&root, &sidecar_stack(), &pull_request);
        commit_all(&root, "metadata");
        let metadata_ref = format!("refs/heads/{}", git(&root, &["branch", "--show-current"]));

        assert_sidecar_open_fails_at(cx, &root, &metadata_ref).await;
    }

    #[gpui::test]
    async fn test_sidecar_review_rejects_present_tour_directory(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let fixture = build_sidecar_fixture(true);
        std::fs::remove_file(fixture.root.join(stack_review::tour_document_path(900)))
            .expect("remove tour document before replacing it with a directory");
        write_worktree_file(
            &fixture.root,
            ".zed/overviews/900.tour.json/child.txt",
            "not a tour\n",
        );
        commit_all(&fixture.root, "tour path is a directory");
        assert_sidecar_open_fails(cx, &fixture).await;
    }

    #[gpui::test]
    async fn test_sidecar_review_rejects_orphan_and_noncanonical_tour_documents(
        cx: &mut TestAppContext,
    ) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let fixture = build_sidecar_fixture(true);
        write_tour_document(
            &fixture.root,
            &sidecar_stack(),
            999,
            &[tour_step(
                "orphan",
                "Overview",
                "Orphan",
                "Orphan tour document",
                1,
                None,
                &["This document has no tree document."],
                &[],
                &[],
                &[],
            )],
        );
        commit_all(&fixture.root, "orphan tour document");
        assert_sidecar_open_fails(cx, &fixture).await;

        let fixture = build_sidecar_fixture(true);
        write_worktree_file(&fixture.root, ".zed/overviews/0900.tour.json", "{}\n");
        commit_all(&fixture.root, "noncanonical tour document");
        assert_sidecar_open_fails(cx, &fixture).await;

        let fixture = build_sidecar_fixture(true);
        write_worktree_file(&fixture.root, ".zed/overviews/0900.tree.json", "{}\n");
        commit_all(&fixture.root, "noncanonical tree document");
        assert_sidecar_open_fails(cx, &fixture).await;
    }

    #[gpui::test]
    async fn test_sidecar_review_rejects_metadata_paths_listed_as_code(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let fixture = build_sidecar_fixture(true);
        let mut first = fixture.first.clone();
        first.files.push(changed_file_with_overview(
            ".zed/overviews/900.tree.json",
            stack_review::FileStatus::Added,
            "Metadata must never render as a code file.",
        ));
        let first = with_dir_overviews(
            first,
            &[
                (".zed", "Zed settings and review metadata."),
                (".zed/overviews", "Smart Review documents for this stack."),
            ],
        );
        write_tree_document(&fixture.root, &sidecar_stack(), &first);
        commit_all(&fixture.root, "metadata path listed as code");
        assert_sidecar_open_fails(cx, &fixture).await;
    }

    #[gpui::test]
    async fn test_sidecar_review_rejects_duplicate_ids_and_inconsistent_stack_metadata(
        cx: &mut TestAppContext,
    ) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let fixture = build_sidecar_fixture(true);
        let mut duplicate = fixture.second.clone();
        duplicate.id = fixture.first.id.clone();
        write_tree_document(&fixture.root, &sidecar_stack(), &duplicate);
        commit_all(&fixture.root, "duplicate PR id");
        assert_sidecar_open_fails(cx, &fixture).await;

        let fixture = build_sidecar_fixture(true);
        let mut other_stack = sidecar_stack();
        other_stack.remote = "github.com/example/other".into();
        write_tree_document(&fixture.root, &other_stack, &fixture.first);
        commit_all(&fixture.root, "inconsistent stack metadata");
        assert_sidecar_open_fails(cx, &fixture).await;
    }

    #[gpui::test]
    async fn test_sidecar_review_rejects_malformed_tour_documents(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let fixture = build_sidecar_fixture(true);
        write_worktree_file(
            &fixture.root,
            &stack_review::tour_document_path(900),
            "{ not json",
        );
        commit_all(&fixture.root, "malformed tour document");
        assert_sidecar_open_fails(cx, &fixture).await;
    }

    #[gpui::test]
    async fn test_sidecar_review_rejects_validation_failures(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let fixture = build_sidecar_fixture(true);
        let mut invalid = fixture.first.clone();
        invalid
            .dir_overviews
            .retain(|path, _| path.as_str() != "crates/replay");
        write_tree_document(&fixture.root, &sidecar_stack(), &invalid);
        commit_all(&fixture.root, "invalid tree document");
        let (repository, workspace, window) = real_workspace(cx, &fixture.root).await;
        let mut visual = VisualTestContext::from_window(window, cx);
        let result =
            open_sidecars_in(&mut visual, &repository, &workspace, &fixture.metadata_ref).await;
        assert!(result.is_err(), "validation failures must fail");
        assert_eq!(smart_review_tab_count(&workspace, &mut visual), 0);
    }

    #[gpui::test]
    async fn test_sidecar_review_rejects_wrong_metadata_ref_and_stack_tip(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let fixture = build_sidecar_fixture(true);
        let (repository, workspace, window) = real_workspace(cx, &fixture.root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let missing = open_sidecars_in(
            &mut cx,
            &repository,
            &workspace,
            "refs/heads/missing-metadata-ref",
        )
        .await;
        assert!(missing.is_err(), "an unknown metadata ref must fail");
        assert_eq!(smart_review_tab_count(&workspace, &mut cx), 0);

        let mut wrong_stack = sidecar_stack();
        wrong_stack.head_ref = "review/other".into();
        write_tree_document(&fixture.root, &wrong_stack, &fixture.first);
        write_tree_document(&fixture.root, &wrong_stack, &fixture.second);
        commit_all(&fixture.root, "wrong stack tip");
        let wrong_tip =
            open_sidecars_in(&mut cx, &repository, &workspace, &fixture.metadata_ref).await;
        assert!(wrong_tip.is_err(), "metadata ref must match stack.headRef");
        assert_eq!(smart_review_tab_count(&workspace, &mut cx), 0);
    }

    #[gpui::test]
    async fn test_sidecar_review_rejects_ambiguous_metadata_refs(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let fixture = build_sidecar_fixture(true);
        git(&fixture.root, &["tag", "review/stack", "HEAD~1"]);
        let (repository, workspace, window) = real_workspace(cx, &fixture.root).await;
        let mut visual = VisualTestContext::from_window(window, cx);
        let short_branch = fixture
            .metadata_ref
            .strip_prefix("refs/heads/")
            .expect("fixture metadata ref is a full branch ref");
        for reference in [
            short_branch,
            "refs/tags/review/stack",
            fixture.metadata_sha.as_str(),
        ] {
            let result = open_sidecars_in(&mut visual, &repository, &workspace, reference).await;
            assert!(result.is_err(), "`{reference}` must not be accepted");
            assert_eq!(smart_review_tab_count(&workspace, &mut visual), 0);
        }

        let review = open_sidecars_in(&mut visual, &repository, &workspace, &fixture.metadata_ref)
            .await
            .expect("the full branch ref should still open");
        assert_eq!(
            review.read_with(&mut visual, |review, _| review.pull_requests.len()),
            2
        );
        assert_eq!(smart_review_tab_count(&workspace, &mut visual), 1);
    }

    #[gpui::test]
    async fn test_deploy_smart_review_reports_missing_repository_and_detached_head(
        cx: &mut TestAppContext,
    ) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let project = test_project(cx).await;
        let (multi_workspace, cx) =
            cx.add_window_view(|window, cx| MultiWorkspace::test_new(project, window, cx));
        let window = cx.windows()[0];
        let workspace =
            multi_workspace.read_with(cx, |multi_workspace, _| multi_workspace.workspace().clone());
        let mut visual = VisualTestContext::from_window(window, cx);
        workspace.update_in(&mut visual, |workspace, window, cx| {
            SmartReview::deploy_from_single_local_repository(workspace, window, cx);
        });
        visual.run_until_parked();
        assert!(
            !workspace
                .read_with(&mut visual, |workspace, _| workspace.notification_ids())
                .is_empty(),
            "missing repository should show an error"
        );
        assert_eq!(smart_review_tab_count(&workspace, &mut visual), 0);
        drop(visual);

        let (_tree, root, _) = init_git_project(json!({ "README.md": "base\n" }));
        git(&root, &["checkout", "--detach"]);
        let (_repository, workspace, window) = real_workspace(cx, &root).await;
        let mut visual = VisualTestContext::from_window(window, cx);
        workspace.update_in(&mut visual, |workspace, window, cx| {
            SmartReview::deploy_from_single_local_repository(workspace, window, cx);
        });
        visual.run_until_parked();
        assert!(
            !workspace
                .read_with(&mut visual, |workspace, _| workspace.notification_ids())
                .is_empty(),
            "detached HEAD should show an error"
        );
        assert_eq!(smart_review_tab_count(&workspace, &mut visual), 0);
    }

    #[gpui::test]
    async fn test_deploy_smart_review_uses_full_branch_ref_with_same_name_tag(
        cx: &mut TestAppContext,
    ) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let fixture = build_sidecar_fixture(true);
        git(&fixture.root, &["tag", "review/stack", "HEAD~1"]);
        let (repository, workspace, window) = real_workspace(cx, &fixture.root).await;
        let mut visual = VisualTestContext::from_window(window, cx);

        let (selected, metadata_ref) = workspace
            .read_with(&mut visual, |workspace, cx| {
                let project = workspace.project();
                SmartReview::deployment_target(project.read(cx), cx)
            })
            .expect("one local repository with a branch should deploy");
        assert_eq!(selected.entity_id(), repository.entity_id());
        assert_eq!(metadata_ref, "refs/heads/review/stack");

        let review = open_sidecars_in(&mut visual, &repository, &workspace, &metadata_ref)
            .await
            .expect("the full branch ref should open the sidecar review");
        assert_eq!(smart_review_tab_count(&workspace, &mut visual), 1);
        assert_eq!(
            review.read_with(&mut visual, |review, _| review
                .pull_requests
                .iter()
                .map(|pull_request| pull_request.number)
                .collect::<Vec<_>>()),
            vec![900, 101]
        );
    }

    #[gpui::test]
    async fn test_deploy_smart_review_action_opens_sidecar_review(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();
        cx.update(|cx| {
            cx.observe_new(|workspace: &mut Workspace, _, _| {
                SmartReview::register(workspace);
            })
            .detach();
        });

        let fixture = build_sidecar_fixture(true);
        let (repository, workspace, window) = real_workspace(cx, &fixture.root).await;
        let mut visual = VisualTestContext::from_window(window, cx);
        workspace.update_in(&mut visual, |workspace, window, cx| {
            window.focus(&workspace.focus_handle(cx), cx);
        });
        visual.dispatch_action(DeploySmartReview);
        for _ in 0..100 {
            visual.run_until_parked();
            if smart_review_tab_count(&workspace, &mut visual) == 1 {
                break;
            }
            cx.background_executor
                .timer(std::time::Duration::from_millis(20))
                .await;
        }

        assert_eq!(smart_review_tab_count(&workspace, &mut visual), 1);
        let review = workspace
            .read_with(&mut visual, |workspace, cx| {
                workspace.items_of_type::<SmartReview>(cx).next()
            })
            .expect("the DeploySmartReview action should open a sidecar review");
        assert_eq!(
            review.read_with(&mut visual, |review, _| {
                (
                    review.provenance_label(),
                    review
                        .pull_requests
                        .iter()
                        .map(|pull_request| pull_request.number)
                        .collect::<Vec<_>>(),
                )
            }),
            (
                format!(
                    "Sidecar .zed/overviews @ {} ({}) · {} → {} · 2 PRs",
                    fixture.metadata_ref,
                    short_sha(&fixture.metadata_sha),
                    short_sha(&fixture.base_sha),
                    short_sha(&fixture.second_sha),
                ),
                vec![900, 101],
            )
        );
        assert_eq!(repository.entity_id(), {
            workspace
                .read_with(&mut visual, |workspace, cx| {
                    workspace.project().read(cx).active_repository(cx)
                })
                .expect("the fixture repository stays active")
                .entity_id()
        });
    }

    #[gpui::test]
    async fn test_deploy_smart_review_rejects_multiple_repositories(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let fs = FakeFs::new(cx.executor());
        fs.insert_tree(
            Path::new(path!("/project")),
            json!({
                "repo_a": { ".git": {} },
                "repo_b": { ".git": {} },
            }),
        )
        .await;
        let project = Project::test(fs, [Path::new(path!("/project"))], cx).await;
        project
            .update(cx, |project, cx| project.git_scans_complete(cx))
            .await;
        cx.run_until_parked();
        let repositories = project.read_with(cx, |project, cx| {
            project
                .repositories(cx)
                .values()
                .cloned()
                .collect::<Vec<_>>()
        });
        assert_eq!(repositories.len(), 2);
        let error = SmartReview::select_deployment_repository(true, &repositories)
            .err()
            .expect("multiple repositories must fail");
        assert!(
            error.to_string().contains("exactly one Git repository"),
            "{error}"
        );

        let (multi_workspace, cx) =
            cx.add_window_view(|window, cx| MultiWorkspace::test_new(project, window, cx));
        let window = cx.windows()[0];
        let workspace =
            multi_workspace.read_with(cx, |multi_workspace, _| multi_workspace.workspace().clone());
        let mut visual = VisualTestContext::from_window(window, cx);
        workspace.update_in(&mut visual, |workspace, window, cx| {
            SmartReview::deploy_from_single_local_repository(workspace, window, cx);
        });
        visual.run_until_parked();
        assert!(
            !workspace
                .read_with(&mut visual, |workspace, _| workspace.notification_ids())
                .is_empty(),
            "multiple repositories should show an error"
        );
        assert_eq!(smart_review_tab_count(&workspace, &mut visual), 0);
    }

    #[test]
    fn test_deploy_smart_review_rejects_remote_repositories() {
        let error = SmartReview::select_deployment_repository(false, &[])
            .err()
            .expect("remote repositories must fail");
        assert!(
            error
                .to_string()
                .contains("only supports local repositories"),
            "{error}"
        );
    }

    #[test]
    fn test_node_identities_do_not_collide_when_pr_ids_and_paths_contain_colons() {
        let first_file = file_node_id("a", "b:c");
        let second_file = file_node_id("a:b", "c");
        assert_ne!(first_file, second_file);

        let first_directory = directory_node_id("a", "b:c");
        let second_directory = directory_node_id("a:b", "c");
        assert_ne!(first_directory, second_directory);

        let first_pull_request = pull_request_node_id("a:b");
        let second_pull_request = pull_request_node_id("a");
        assert_ne!(first_pull_request, second_pull_request);
    }

    #[gpui::test]
    async fn test_stack_editor_cap_limits_expanded_files_and_reuses_freed_slots(
        cx: &mut TestAppContext,
    ) {
        init_test(cx, DiffViewStyle::Unified);
        let (mut payload, mut content) = SmartReview::fixture();
        payload.pull_request.files = (1..=13)
            .map(|index| SmartReviewFile {
                path: format!("file-{index:02}.txt"),
                status: SmartReviewFileStatus::Added,
                overview: format!("Overview for file {index}."),
            })
            .collect();
        content.files = (1..=13)
            .map(|index| SmartReviewFileContent {
                path: format!("file-{index:02}.txt"),
                base_text: String::new(),
                head_text: format!("file {index}\n"),
            })
            .collect();
        content.dir_overviews = Default::default();

        let (review, window) = open_fixture(cx, payload, content).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        cx.run_until_parked();

        let first_id = file_node_id("fixture-pr", "file-01.txt");
        let last_id = file_node_id("fixture-pr", "file-13.txt");
        review.read_with(&mut cx, |review, _| {
            assert_eq!(MAX_EXPANDED_FILE_EDITORS, 12);
            assert_eq!(review.file_editors.len(), MAX_EXPANDED_FILE_EDITORS);
            assert!(review.is_expanded(&first_id));
            assert!(review.is_expanded(&last_id));
            assert!(!review.file_editor_is_limited(&first_id));
            assert!(review.file_editor_is_limited(&last_id));
        });
        let first_weak = file_editor_weak(&review, &mut cx, "fixture-pr", "file-01.txt")
            .expect("first file editor");

        set_node_open_in(&review, &mut cx, &first_id, false).unwrap();
        cx.run_until_parked();

        review.read_with(&mut cx, |review, _| {
            assert_eq!(review.file_editors.len(), MAX_EXPANDED_FILE_EDITORS);
            assert!(!review.is_expanded(&first_id));
            assert!(!review.file_editor_is_limited(&last_id));
        });
        assert!(
            first_weak.upgrade().is_none(),
            "the folded file editor must be destroyed"
        );
        assert!(
            file_editor_for(&review, &mut cx, "fixture-pr", "file-01.txt").is_none(),
            "the folded file must not keep an editor"
        );
        assert!(
            file_editor_for(&review, &mut cx, "fixture-pr", "file-13.txt").is_some(),
            "folding one file must free a slot for the limited file"
        );
    }

    #[gpui::test]
    async fn test_window_close_releases_smart_review_and_workspace(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        let (payload, content) = SmartReview::fixture();
        let (review, window) = open_fixture(cx, payload, content).await;

        let weak_review = review.downgrade();
        let weak_workspace = review.read_with(cx, |review, _| review.workspace.clone());
        drop(review);
        cx.update_window(window, |_, window, _| window.remove_window())
            .expect("remove Smart Review window");
        cx.run_until_parked();

        weak_review.assert_released();
        weak_workspace.assert_released();
    }

    #[gpui::test]
    async fn test_fixture_missing_directory_overview_creates_no_tab(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        let (payload, mut content) = SmartReview::fixture();
        content.dir_overviews.clear();

        let project = test_project(cx).await;
        let (multi_workspace, cx) =
            cx.add_window_view(|window, cx| MultiWorkspace::test_new(project, window, cx));
        let workspace =
            multi_workspace.read_with(cx, |multi_workspace, _| multi_workspace.workspace().clone());

        let result = workspace
            .update_in(cx, |workspace, window, cx| {
                SmartReview::open(payload, content, workspace.weak_handle(), window, cx)
            })
            .await;

        assert!(
            result.is_err(),
            "fixture directory prose must be explicit, not generated"
        );
        assert_eq!(
            workspace.read_with(cx, |workspace, cx| {
                workspace.items_of_type::<SmartReview>(cx).count()
            }),
            0
        );
    }

    #[gpui::test]
    async fn test_tour_groups_order_bounds_and_last_action(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let (_tree, root, base_sha) = init_git_project(json!({ "a.txt": "a base\n" }));
        write_worktree_file(&root, "a.txt", "a reviewed\n");
        let reviewed_sha = commit_all(&root, "reviewed");
        let review = review_model_with_tour(
            vec![pull_request(
                "p1",
                101,
                &base_sha,
                &reviewed_sha,
                vec![changed_file("a.txt", stack_review::FileStatus::Modified)],
            )],
            vec![
                tour_step(
                    "s1",
                    "Overview",
                    "Stack",
                    "Start with the stack",
                    1,
                    None,
                    &["Read the stack."],
                    &[],
                    &[],
                    &[],
                ),
                tour_step(
                    "s2",
                    "PR #101 · Batching",
                    "Batch the send",
                    "Batch the send path",
                    2,
                    Some("p1"),
                    &["Read the change."],
                    &[],
                    &[("p1", "a.txt", "The batching note.")],
                    &[],
                ),
                tour_step(
                    "s3",
                    "PR #101 · Batching",
                    "Check the edge",
                    "Check the empty batch",
                    1,
                    Some("p1"),
                    &["Check the edge."],
                    &[],
                    &[("p1", "a.txt", "The edge note.")],
                    &[],
                ),
                tour_step(
                    "s4",
                    "Wrap-up",
                    "Wrap-up",
                    "Wrap up the review",
                    1,
                    None,
                    &["Wrap up."],
                    &[],
                    &[],
                    &[("Is the retry budget right?", "#101")],
                ),
            ],
        );

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review = open_stack_in(&mut cx, &repository, &workspace, review)
            .await
            .expect("open stack with tour");
        cx.run_until_parked();

        let (ids, groups) = smart_review.read_with(&mut cx, |review, _| {
            let tour = review.tour.as_ref().expect("tour view");
            (
                tour.steps
                    .iter()
                    .map(|step| step.id.clone())
                    .collect::<Vec<_>>(),
                tour.steps
                    .iter()
                    .map(|step| step.group.clone())
                    .collect::<Vec<_>>(),
            )
        });
        assert_eq!(ids, vec!["s1", "s2", "s3", "s4"]);
        assert_eq!(
            groups,
            vec![
                "Overview",
                "PR #101 · Batching",
                "PR #101 · Batching",
                "Wrap-up"
            ]
        );

        let mode_focus = smart_review.read_with(&mut cx, |review, cx| {
            review.component_focus_handle("smart-review-tour-mode", cx)
        });
        cx.update(|window, cx| {
            mode_focus.focus(window, cx);
            drop(window.draw(cx));
        });
        cx.simulate_keystrokes("space");
        cx.update(|window, cx| {
            window.dispatch_event(
                gpui::PlatformInput::KeyUp(gpui::KeyUpEvent {
                    keystroke: gpui::Keystroke::parse("space").expect("space key"),
                }),
                cx,
            );
        });
        cx.run_until_parked();
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| review.mode),
            SmartReviewMode::Tour,
            "the mode segment activates from the keyboard"
        );
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| review.tour_step_index),
            0
        );
        assert_eq!(
            smart_review
                .read_with(&mut cx, |review, _| review.breadcrumbs())
                .into_iter()
                .map(|crumb| crumb.label)
                .collect::<Vec<_>>(),
            vec!["Tour", "Stack"]
        );

        select_tour_step_in(&smart_review, &mut cx, 1).expect("select the second step");
        cx.run_until_parked();
        assert_eq!(
            smart_review
                .read_with(&mut cx, |review, _| review.breadcrumbs())
                .into_iter()
                .map(|crumb| crumb.label)
                .collect::<Vec<_>>(),
            vec!["Tour", "Batch the send"]
        );
        let citation_editor = tour_file_editor_for(&smart_review, &mut cx, "s2", "p1", "a.txt")
            .expect("tour citation editor");
        assert!(
            !citation_editor.read_with(&mut cx, |editor, cx| {
                editor
                    .rhs_editor()
                    .read(cx)
                    .buffer()
                    .read(cx)
                    .snapshot(cx)
                    .show_headers()
            }),
            "tour citations use the same header-free diff editor"
        );
        smart_review
            .update_in(&mut cx, |review, window, cx| {
                review.set_diff_view_style(DiffViewStyle::Split, window, cx)
            })
            .expect("tour diff layout switch");
        cx.run_until_parked();
        let (rhs_headers, style, is_split, lhs_headers) =
            citation_editor.read_with(&mut cx, |editor, cx| {
                (
                    editor
                        .rhs_editor()
                        .read(cx)
                        .buffer()
                        .read(cx)
                        .snapshot(cx)
                        .show_headers(),
                    editor.diff_view_style(),
                    editor.is_split(),
                    editor
                        .lhs_editor()
                        .map(|lhs| lhs.read(cx).buffer().read(cx).snapshot(cx).show_headers()),
                )
            });
        assert_eq!(style, DiffViewStyle::Split);
        assert!(
            is_split,
            "the Tour card must render split, not only report the selected style"
        );
        assert!(!rhs_headers);
        assert!(!lhs_headers.expect("Tour split editor has a base side"));
        smart_review
            .update_in(&mut cx, |review, window, cx| {
                review.select_breadcrumb(SmartReviewCrumbTarget::TourStep(0), window, cx)
            })
            .expect("the Tour crumb returns to the first step");
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| review.tour_step_index),
            0
        );

        smart_review
            .update_in(&mut cx, |review, window, cx| {
                review.previous_tour_step(window, cx)
            })
            .expect("previous at first step is a no-op");
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| review.tour_step_index),
            0
        );

        select_tour_step_in(&smart_review, &mut cx, 99).expect("clamp past last step");
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| (
                review.tour_step_index,
                review.tour_next_action()
            )),
            (3, SmartReviewTourNext::OpenTree)
        );

        smart_review
            .update_in(&mut cx, |review, window, cx| {
                review.next_tour_step(window, cx)
            })
            .expect("next at last step is a no-op");
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| (review.tour_step_index, review.mode)),
            (3, SmartReviewMode::Tour)
        );

        select_tour_step_in(&smart_review, &mut cx, 0).expect("back to first step");
        smart_review
            .update_in(&mut cx, |review, window, cx| {
                review.next_tour_step(window, cx)
            })
            .expect("next moves one step");
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| review.tour_step_index),
            1
        );
    }

    #[gpui::test]
    async fn test_tour_notes_use_citation_identity_across_steps_and_prs(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let first_text = "pub fn send() { /* first */ }\n";
        let second_text = "pub fn send() { /* second */ }\n";
        let (_tree, root, base_sha) =
            init_git_project(json!({ "transport.rs": "pub fn send() {}\n" }));
        write_worktree_file(&root, "transport.rs", first_text);
        let first_sha = commit_all(&root, "first");
        write_worktree_file(&root, "transport.rs", second_text);
        let second_sha = commit_all(&root, "second");

        let review = review_model_with_tour(
            vec![
                pull_request(
                    "p1",
                    101,
                    &base_sha,
                    &first_sha,
                    vec![changed_file_with_overview(
                        "transport.rs",
                        stack_review::FileStatus::Modified,
                        "Generic first overview.",
                    )],
                ),
                pull_request(
                    "p2",
                    202,
                    &first_sha,
                    &second_sha,
                    vec![changed_file_with_overview(
                        "transport.rs",
                        stack_review::FileStatus::Modified,
                        "Generic second overview.",
                    )],
                ),
            ],
            vec![
                tour_step(
                    "s1",
                    "Overview",
                    "Queue side",
                    "Read the queue side",
                    1,
                    Some("p1"),
                    &["Read the first state."],
                    &[],
                    &[("p1", "transport.rs", "The queue side note.")],
                    &[],
                ),
                tour_step(
                    "s2",
                    "Review",
                    "Wiring side",
                    "Read the wiring side",
                    1,
                    Some("p2"),
                    &["Read the second state."],
                    &[],
                    &[("p2", "transport.rs", "The wiring side note.")],
                    &[],
                ),
                tour_step(
                    "s3",
                    "Review",
                    "Return to queue",
                    "Compare with the queue side",
                    1,
                    Some("p1"),
                    &["Read the first state again."],
                    &[],
                    &[("p1", "transport.rs", "The comparison note.")],
                    &[],
                ),
            ],
        );

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review = open_stack_in(&mut cx, &repository, &workspace, review)
            .await
            .expect("open stack with shared paths");
        cx.run_until_parked();

        switch_mode_in(&smart_review, &mut cx, SmartReviewMode::Tour).expect("switch to tour");
        cx.run_until_parked();

        let first_note = smart_review.read_with(&mut cx, |review, _| {
            review.current_tour_step().expect("first step").citations[0]
                .note
                .clone()
        });
        assert_eq!(first_note, "The queue side note.");
        assert_ne!(first_note, "Generic first overview.");

        let first_editor = tour_file_editor_for(&smart_review, &mut cx, "s1", "p1", "transport.rs")
            .expect("first step editor");
        assert_eq!(editor_texts(&first_editor, &mut cx).1, first_text);

        select_tour_step_in(&smart_review, &mut cx, 1).expect("select second step");
        cx.run_until_parked();
        let second_note = smart_review.read_with(&mut cx, |review, _| {
            review.current_tour_step().expect("second step").citations[0]
                .note
                .clone()
        });
        assert_eq!(second_note, "The wiring side note.");
        assert_ne!(second_note, "Generic second overview.");

        let second_editor =
            tour_file_editor_for(&smart_review, &mut cx, "s2", "p2", "transport.rs")
                .expect("second step editor");
        assert_eq!(editor_texts(&second_editor, &mut cx).1, second_text);
        assert_ne!(first_editor.entity_id(), second_editor.entity_id());

        select_tour_step_in(&smart_review, &mut cx, 2).expect("select third step");
        cx.run_until_parked();
        let third_editor = tour_file_editor_for(&smart_review, &mut cx, "s3", "p1", "transport.rs")
            .expect("third step editor");
        assert_eq!(editor_texts(&third_editor, &mut cx).1, first_text);
        assert_ne!(first_editor.entity_id(), third_editor.entity_id());
    }

    #[gpui::test]
    async fn test_tour_first_visit_expands_and_later_visits_remember_folds(
        cx: &mut TestAppContext,
    ) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let (_tree, root, base_sha) = init_git_project(json!({
            "a.txt": "a base\n",
            "b.txt": "b base\n",
        }));
        write_worktree_file(&root, "a.txt", "a reviewed\n");
        write_worktree_file(&root, "b.txt", "b reviewed\n");
        let reviewed_sha = commit_all(&root, "reviewed");
        let review = review_model_with_tour(
            vec![pull_request(
                "p1",
                101,
                &base_sha,
                &reviewed_sha,
                vec![
                    changed_file("a.txt", stack_review::FileStatus::Modified),
                    changed_file("b.txt", stack_review::FileStatus::Modified),
                ],
            )],
            vec![
                tour_step(
                    "s1",
                    "Overview",
                    "Both files",
                    "Start with both files",
                    1,
                    Some("p1"),
                    &["Read both files."],
                    &[],
                    &[
                        ("p1", "a.txt", "Note for a."),
                        ("p1", "b.txt", "Note for b."),
                    ],
                    &[],
                ),
                tour_step(
                    "s2",
                    "Review",
                    "Second step",
                    "Nothing cited here",
                    1,
                    None,
                    &["Nothing to read."],
                    &[],
                    &[],
                    &[],
                ),
            ],
        );

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review = open_stack_in(&mut cx, &repository, &workspace, review)
            .await
            .expect("open stack with two files");
        cx.run_until_parked();

        switch_mode_in(&smart_review, &mut cx, SmartReviewMode::Tour).expect("switch to tour");
        cx.run_until_parked();
        assert!(tour_file_editor_for(&smart_review, &mut cx, "s1", "p1", "a.txt").is_some());
        assert!(tour_file_editor_for(&smart_review, &mut cx, "s1", "p1", "b.txt").is_some());

        set_node_open_in(
            &smart_review,
            &mut cx,
            &tour_file_node_id("s1", "p1", "a.txt"),
            false,
        )
        .expect("fold first citation");
        assert!(tour_file_editor_for(&smart_review, &mut cx, "s1", "p1", "a.txt").is_none());
        assert!(tour_file_editor_for(&smart_review, &mut cx, "s1", "p1", "b.txt").is_some());

        select_tour_step_in(&smart_review, &mut cx, 1).expect("select second step");
        assert!(tour_file_editor_for(&smart_review, &mut cx, "s1", "p1", "b.txt").is_none());
        select_tour_step_in(&smart_review, &mut cx, 0).expect("return to first step");
        cx.run_until_parked();
        assert!(
            tour_file_editor_for(&smart_review, &mut cx, "s1", "p1", "a.txt").is_none(),
            "first visit auto-expands, later visits keep the reviewer's fold"
        );
        assert!(tour_file_editor_for(&smart_review, &mut cx, "s1", "p1", "b.txt").is_some());

        switch_mode_in(&smart_review, &mut cx, SmartReviewMode::Tree).expect("switch to tree");
        switch_mode_in(&smart_review, &mut cx, SmartReviewMode::Tour).expect("back to tour");
        assert!(tour_file_editor_for(&smart_review, &mut cx, "s1", "p1", "a.txt").is_none());
        assert!(tour_file_editor_for(&smart_review, &mut cx, "s1", "p1", "b.txt").is_some());
    }

    #[gpui::test]
    async fn test_tree_and_tour_folds_are_independent_and_hidden_mode_releases_editors(
        cx: &mut TestAppContext,
    ) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let (_tree, root, base_sha) = init_git_project(json!({ "a.txt": "a base\n" }));
        write_worktree_file(&root, "a.txt", "a reviewed\n");
        let reviewed_sha = commit_all(&root, "reviewed");
        let review = review_model_with_tour(
            vec![pull_request(
                "p1",
                101,
                &base_sha,
                &reviewed_sha,
                vec![changed_file("a.txt", stack_review::FileStatus::Modified)],
            )],
            vec![tour_step(
                "s1",
                "Overview",
                "One file",
                "Read the file",
                1,
                Some("p1"),
                &["Read the file."],
                &[],
                &[("p1", "a.txt", "The tour note.")],
                &[],
            )],
        );

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review = open_stack_in(&mut cx, &repository, &workspace, review)
            .await
            .expect("open stack");
        cx.run_until_parked();

        let tree_id = file_node_id("p1", "a.txt");
        let tour_id = tour_file_node_id("s1", "p1", "a.txt");
        smart_review.update(&mut cx, |review, _| {
            review
                .tree_scroll_handle
                .set_offset(point(px(0.), px(-120.)));
            review
                .tour_scroll_handle
                .set_offset(point(px(0.), px(-120.)));
        });
        set_node_open_in(&smart_review, &mut cx, &tree_id, true).expect("open tree file");
        assert!(file_editor_for(&smart_review, &mut cx, "p1", "a.txt").is_some());

        switch_mode_in(&smart_review, &mut cx, SmartReviewMode::Tour).expect("switch to tour");
        cx.run_until_parked();
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| {
                (
                    review.tree_scroll_handle.offset().y,
                    review.tour_scroll_handle.offset().y,
                )
            }),
            (px(0.), px(0.)),
            "switching modes starts the new body at the top"
        );
        assert!(
            file_editor_for(&smart_review, &mut cx, "p1", "a.txt").is_none(),
            "the tree editor is released while tour is showing"
        );
        assert!(tour_file_editor_for(&smart_review, &mut cx, "s1", "p1", "a.txt").is_some());
        assert!(smart_review.read_with(&mut cx, |review, _| review.is_expanded(&tree_id)));
        assert!(smart_review.read_with(&mut cx, |review, _| review.is_expanded(&tour_id)));

        switch_mode_in(&smart_review, &mut cx, SmartReviewMode::Tree).expect("switch to tree");
        cx.run_until_parked();
        assert!(tour_file_editor_for(&smart_review, &mut cx, "s1", "p1", "a.txt").is_none());
        assert!(file_editor_for(&smart_review, &mut cx, "p1", "a.txt").is_some());

        set_node_open_in(&smart_review, &mut cx, &tree_id, false).expect("fold tree file");
        assert!(!smart_review.read_with(&mut cx, |review, _| review.is_expanded(&tree_id)));
        assert!(smart_review.read_with(&mut cx, |review, _| review.is_expanded(&tour_id)));

        switch_mode_in(&smart_review, &mut cx, SmartReviewMode::Tour).expect("switch to tour");
        assert!(smart_review.read_with(&mut cx, |review, _| review.is_expanded(&tour_id)));
        assert!(!smart_review.read_with(&mut cx, |review, _| review.is_expanded(&tree_id)));
    }

    #[gpui::test]
    async fn test_long_tour_step_fills_body_and_pins_nav(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();

        let (_tree, root, base_sha) = init_git_project(json!({ "a.txt": "a base\n" }));
        write_worktree_file(&root, "a.txt", "a reviewed\n");
        let reviewed_sha = commit_all(&root, "reviewed");
        let paragraphs = (0..40)
            .map(|index| format!("Paragraph {index} keeps the tour step taller than the viewport."))
            .collect::<Vec<_>>();
        let prose = paragraphs.iter().map(String::as_str).collect::<Vec<_>>();
        let review = review_model_with_tour(
            vec![pull_request(
                "p1",
                101,
                &base_sha,
                &reviewed_sha,
                vec![changed_file("a.txt", stack_review::FileStatus::Modified)],
            )],
            vec![tour_step(
                "s1",
                "Overview",
                "Long step",
                "A long step keeps its navigation pinned",
                1,
                None,
                &prose,
                &[],
                &[],
                &[],
            )],
        );

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review = open_stack_in(&mut cx, &repository, &workspace, review)
            .await
            .expect("open stack with long tour step");
        cx.run_until_parked();
        switch_mode_in(&smart_review, &mut cx, SmartReviewMode::Tour).expect("switch to tour");
        cx.run_until_parked();

        let scroll_bounds = cx
            .debug_bounds("smart-review-tour-scroll")
            .expect("tour scroll region renders");
        let nav_bounds = cx
            .debug_bounds("smart-review-tour-nav")
            .expect("tour nav renders");
        assert!(scroll_bounds.size.height > px(0.));
        assert!(
            nav_bounds.top() >= scroll_bounds.bottom() - px(1.),
            "nav should sit below the scroll region: scroll={scroll_bounds:?}, nav={nav_bounds:?}"
        );
        assert!(nav_bounds.bottom() > scroll_bounds.bottom());
        assert!(
            smart_review.read_with(&mut cx, |review, _| {
                review.tour_scroll_handle.max_offset().y
            }) > px(0.),
            "a long step should scroll inside the body"
        );
    }

    #[gpui::test]
    async fn test_absent_tour_is_hidden_and_safe(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);

        let (payload, content) = SmartReview::fixture();
        let (fixture_review, window) = open_fixture(cx, payload, content).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        cx.run_until_parked();
        assert!(fixture_review.read_with(&mut cx, |review, _| review.tour.is_none()));
        switch_mode_in(&fixture_review, &mut cx, SmartReviewMode::Tour)
            .expect("absent tour is safe");
        assert_eq!(
            fixture_review.read_with(&mut cx, |review, _| review.mode),
            SmartReviewMode::Tree
        );
    }

    #[gpui::test]
    async fn test_empty_tour_is_explicit_and_safe(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();
        let (_tree, root, base_sha) = init_git_project(json!({ "a.txt": "a base\n" }));
        write_worktree_file(&root, "a.txt", "a reviewed\n");
        let reviewed_sha = commit_all(&root, "reviewed");
        let review = review_model(vec![pull_request(
            "p1",
            101,
            &base_sha,
            &reviewed_sha,
            vec![changed_file("a.txt", stack_review::FileStatus::Modified)],
        )]);
        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review = open_stack_in(&mut cx, &repository, &workspace, review)
            .await
            .expect("open stack");
        cx.run_until_parked();

        smart_review
            .update_in(&mut cx, |review, window, cx| {
                review.tour = Some(SmartReviewTourView::default());
                review.switch_mode(SmartReviewMode::Tour, window, cx)
            })
            .expect("empty tour is safe");
        cx.run_until_parked();
        assert!(smart_review.read_with(&mut cx, |review, _| {
            review
                .tour
                .as_ref()
                .is_some_and(SmartReviewTourView::is_empty)
        }));
        assert!(smart_review.read_with(&mut cx, |review, _| review.current_tour_step().is_none()));
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| review.tour_next_action()),
            SmartReviewTourNext::None
        );

        switch_mode_in(&smart_review, &mut cx, SmartReviewMode::Tree).expect("back to tree");
        let tree_id = file_node_id("p1", "a.txt");
        set_node_open_in(&smart_review, &mut cx, &tree_id, true).expect("tree still works");
        assert!(file_editor_for(&smart_review, &mut cx, "p1", "a.txt").is_some());
    }

    #[gpui::test]
    async fn test_tour_keyboard_context_does_not_shadow_editor_keys(cx: &mut TestAppContext) {
        init_test(cx, DiffViewStyle::Unified);
        cx.executor().allow_parking();
        cx.update(|cx| {
            cx.bind_keys([
                gpui::KeyBinding::new("right", NextTourStep, Some("SmartReviewTour && !Editor")),
                gpui::KeyBinding::new("left", PreviousTourStep, Some("SmartReviewTour && !Editor")),
            ]);
        });

        let (_tree, root, base_sha) = init_git_project(json!({ "a.txt": "a base\n" }));
        write_worktree_file(&root, "a.txt", "a reviewed\n");
        let reviewed_sha = commit_all(&root, "reviewed");
        let review = review_model_with_tour(
            vec![pull_request(
                "p1",
                101,
                &base_sha,
                &reviewed_sha,
                vec![changed_file("a.txt", stack_review::FileStatus::Modified)],
            )],
            vec![
                tour_step(
                    "s1",
                    "Overview",
                    "One",
                    "Read one",
                    1,
                    Some("p1"),
                    &["Read one."],
                    &[],
                    &[("p1", "a.txt", "The note.")],
                    &[],
                ),
                tour_step(
                    "s2",
                    "Review",
                    "Two",
                    "Read two",
                    1,
                    Some("p1"),
                    &["Read two."],
                    &[],
                    &[],
                    &[],
                ),
            ],
        );

        let (repository, workspace, window) = real_workspace(cx, &root).await;
        let mut cx = VisualTestContext::from_window(window, cx);
        let smart_review = open_stack_in(&mut cx, &repository, &workspace, review)
            .await
            .expect("open stack");
        cx.run_until_parked();
        switch_mode_in(&smart_review, &mut cx, SmartReviewMode::Tour).expect("switch to tour");
        smart_review.update_in(&mut cx, |review, window, cx| {
            review.focus_handle.focus(window, cx);
        });
        cx.run_until_parked();

        cx.simulate_keystrokes("right");
        cx.run_until_parked();
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| review.tour_step_index),
            1
        );
        cx.simulate_keystrokes("left");
        cx.run_until_parked();
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| review.tour_step_index),
            0
        );

        let editor =
            tour_file_editor_for(&smart_review, &mut cx, "s1", "p1", "a.txt").expect("tour editor");
        editor.update_in(&mut cx, |editor, window, cx| {
            editor
                .rhs_editor()
                .update(cx, |editor, cx| editor.focus_handle(cx).focus(window, cx));
        });
        cx.run_until_parked();
        cx.simulate_keystrokes("right");
        cx.run_until_parked();
        assert_eq!(
            smart_review.read_with(&mut cx, |review, _| review.tour_step_index),
            0,
            "editor focus keeps the editor's arrow binding"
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
                let mut files = review
                    .file_editors
                    .values()
                    .map(|file_editor| {
                        let rhs_editor = file_editor.editor.read(cx).rhs_editor();
                        let multibuffer = rhs_editor.read(cx).buffer().read(cx);
                        let snapshot = multibuffer.snapshot(cx);
                        let buffer = multibuffer
                            .all_buffers()
                            .into_iter()
                            .next()
                            .expect("file editor has a buffer");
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
    #[test]
    #[ignore = "renders a PNG through the headless wgpu renderer; run explicitly"]
    fn render_multi_pr_tree_smart_review_headless() {
        let transport_base = indoc! {r#"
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
        let transport_one = indoc! {r#"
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

                pub fn retry_delay(&self, attempt: u32) -> Duration {
                    self.backoff * 2u32.saturating_pow(attempt)
                }
            }
        "#};
        let transport_two = indoc! {r#"
            use std::time::Duration;

            pub struct Transport {
                retries: u32,
                backoff: Duration,
                jitter: Duration,
            }

            impl Transport {
                pub fn new() -> Self {
                    Self {
                        retries: 3,
                        backoff: Duration::from_millis(100),
                        jitter: Duration::from_millis(15),
                    }
                }

                pub fn retry_delay(&self, attempt: u32) -> Duration {
                    self.backoff * 2u32.saturating_pow(attempt) + self.jitter
                }
            }
        "#};
        let guide_base = "# Replay guide\n\nRetries share one transport.\n";
        let guide_reviewed = "# Replay guide\n\nRetries share one transport and are audited.\n";
        let replay_config = "pub const REPLAY_BUFFER: usize = 16;\n";

        let (_tree, root, base_sha) = init_git_project(json!({
            "crates/replay/transport.rs": transport_base,
            "docs/guide.md": guide_base,
        }));
        write_worktree_file(&root, "crates/replay/transport.rs", transport_one);
        write_worktree_file(&root, "docs/guide.md", guide_reviewed);
        let one_sha = commit_all(&root, "one");
        write_worktree_file(&root, "crates/replay/transport.rs", transport_two);
        let two_sha = commit_all(&root, "two");
        write_worktree_file(
            &root,
            "docs/guide.md",
            "# Replay guide\n\nRetries are audited per attempt.\n",
        );
        write_worktree_file(&root, "crates/replay/config.rs", replay_config);
        let three_sha = commit_all(&root, "three");

        let first = with_dir_overviews(
            pull_request(
                "p1",
                900,
                &base_sha,
                &one_sha,
                vec![
                    changed_file_with_overview(
                        "crates/replay/transport.rs",
                        stack_review::FileStatus::Modified,
                        "Adds exponential backoff and keeps the public retry helper.",
                    ),
                    changed_file_with_overview(
                        "docs/guide.md",
                        stack_review::FileStatus::Modified,
                        "Documents the new retry behaviour.",
                    ),
                ],
            ),
            &[
                ("crates", "Crates overview: replay owns retry policy."),
                ("crates/replay", "Replay overview: transport gains backoff."),
                ("docs", "Docs overview: the guide covers retry semantics."),
            ],
        );
        let second = with_dir_overviews(
            pull_request(
                "p2",
                101,
                &one_sha,
                &two_sha,
                vec![changed_file_with_overview(
                    "crates/replay/transport.rs",
                    stack_review::FileStatus::Modified,
                    "The same transport file now adds jitter on top of backoff.",
                )],
            ),
            &[
                ("crates", "Crates overview: replay owns retry policy."),
                (
                    "crates/replay",
                    "Replay overview: jitter is added to the delay.",
                ),
            ],
        );
        let third = with_dir_overviews(
            pull_request(
                "p3",
                500,
                &two_sha,
                &three_sha,
                vec![
                    changed_file_with_overview(
                        "crates/replay/config.rs",
                        stack_review::FileStatus::Added,
                        "Adds the replay buffer size next to the retry policy.",
                    ),
                    changed_file_with_overview(
                        "docs/guide.md",
                        stack_review::FileStatus::Modified,
                        "Documents per-attempt auditing.",
                    ),
                ],
            ),
            &[
                ("crates", "Crates overview: replay owns retry policy."),
                (
                    "crates/replay",
                    "Replay overview: configuration is explicit.",
                ),
                ("docs", "Docs overview: the guide covers retry semantics."),
            ],
        );
        let review = review_model(vec![first, second, third]);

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
            .open_window(size(px(1440.0), px(1100.0)), |window, cx| {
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

        let review_slot = Rc::new(RefCell::new(None));
        headless
            .update_window(window_handle, |_, window, cx| {
                let task = workspace.update(cx, |workspace, cx| {
                    SmartReview::open_stack(
                        repository.clone(),
                        review,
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
            .expect("open multi-PR Smart Review update");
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
            .expect("multi-PR Smart Review should open headlessly")
            .as_ref()
            .unwrap_or_else(|error| panic!("multi-PR Smart Review failed: {error}"))
            .clone();
        assert!(headless.update(|cx| {
            workspace
                .read(cx)
                .active_item_as::<SmartReview>(cx)
                .is_some_and(|active| active == review)
        }));

        headless
            .update_window(window_handle, |_, window, cx| {
                review.update(cx, |review, cx| {
                    review
                        .set_node_open(
                            file_node_id("p1", "crates/replay/transport.rs"),
                            true,
                            window,
                            cx,
                        )
                        .expect("expand the first PR diff");
                    review
                        .set_node_open(directory_node_id("p1", "docs"), false, window, cx)
                        .expect("fold the docs directory");
                    review
                        .set_node_open(pull_request_node_id("p3"), false, window, cx)
                        .expect("fold the third PR");
                    review.focus_node(Some(file_node_id("p1", "crates/replay/transport.rs")));
                });
            })
            .expect("set multi-PR folds");
        headless.run_until_parked();

        let (numbers, first_editor, second_editor, second_overview, third_tally, third_open) =
            headless.update(|cx| {
                review.read_with(cx, |review, _| {
                    (
                        review
                            .pull_requests
                            .iter()
                            .map(|pull_request| pull_request.number)
                            .collect::<Vec<_>>(),
                        review
                            .file_editor("p1", "crates/replay/transport.rs")
                            .is_some(),
                        review
                            .file_editor("p2", "crates/replay/transport.rs")
                            .is_some(),
                        find_file(
                            &review.pull_requests[1].entries,
                            "crates/replay/transport.rs",
                            &review.pull_requests[1].files,
                        )
                        .map(|file| file.overview.clone()),
                        review.pull_requests[2].tally.label(),
                        review.is_expanded(&pull_request_node_id("p3")),
                    )
                })
            });

        assert_eq!(numbers, vec![900, 101, 500]);
        assert!(first_editor, "the first PR diff should be expanded");
        assert!(
            !second_editor,
            "same path in the second PR stays folded and independent"
        );
        assert_eq!(
            second_overview.as_deref(),
            Some("The same transport file now adds jitter on top of backoff.")
        );
        assert_eq!(third_tally, "1 added · 1 modified");
        assert!(!third_open, "the third PR should render its folded tally");

        capture_and_assert_smart_review(
            &mut headless,
            window_handle,
            Path::new("/workspace/opendesign-review/multi-pr-tree-smart-review-gpui.png"),
        );
    }

    #[test]
    #[ignore = "renders a PNG through the headless wgpu renderer; run explicitly"]
    fn render_tour_smart_review_headless() {
        let transport_base = indoc! {r#"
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
        let transport_one = indoc! {r#"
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

                pub fn retry_delay(&self, attempt: u32) -> Duration {
                    self.backoff * 2u32.saturating_pow(attempt)
                }
            }
        "#};
        let transport_two = indoc! {r#"
            use std::time::Duration;

            pub struct Transport {
                retries: u32,
                backoff: Duration,
                jitter: Duration,
            }

            impl Transport {
                pub fn new() -> Self {
                    Self {
                        retries: 3,
                        backoff: Duration::from_millis(100),
                        jitter: Duration::from_millis(15),
                    }
                }

                pub fn retry_delay(&self, attempt: u32) -> Duration {
                    self.backoff * 2u32.saturating_pow(attempt) + self.jitter
                }
            }
        "#};
        let guide_base = "# Replay guide\n\nRetries share one transport.\n";
        let guide_reviewed = "# Replay guide\n\nRetries share one transport and are audited.\n";

        let (_tree, root, base_sha) = init_git_project(json!({
            "crates/replay/transport.rs": transport_base,
            "docs/guide.md": guide_base,
        }));
        write_worktree_file(&root, "crates/replay/transport.rs", transport_one);
        write_worktree_file(&root, "docs/guide.md", guide_reviewed);
        let one_sha = commit_all(&root, "one");
        write_worktree_file(&root, "crates/replay/transport.rs", transport_two);
        let two_sha = commit_all(&root, "two");

        let first = with_dir_overviews(
            pull_request(
                "p1",
                900,
                &base_sha,
                &one_sha,
                vec![
                    changed_file_with_overview(
                        "crates/replay/transport.rs",
                        stack_review::FileStatus::Modified,
                        "Adds exponential backoff and keeps the public retry helper.",
                    ),
                    changed_file_with_overview(
                        "docs/guide.md",
                        stack_review::FileStatus::Modified,
                        "Documents the new retry behaviour.",
                    ),
                ],
            ),
            &[
                ("crates", "Crates overview: replay owns retry policy."),
                ("crates/replay", "Replay overview: transport gains backoff."),
                ("docs", "Docs overview: the guide covers retry semantics."),
            ],
        );
        let second = with_dir_overviews(
            pull_request(
                "p2",
                101,
                &one_sha,
                &two_sha,
                vec![changed_file_with_overview(
                    "crates/replay/transport.rs",
                    stack_review::FileStatus::Modified,
                    "The same transport file now adds jitter on top of backoff.",
                )],
            ),
            &[
                ("crates", "Crates overview: replay owns retry policy."),
                (
                    "crates/replay",
                    "Replay overview: jitter is added to the delay.",
                ),
            ],
        );
        let review = review_model_with_tour(
            vec![first, second],
            vec![
                tour_step(
                    "s1",
                    "Overview",
                    "Stack",
                    "Two steps through the retry stack",
                    1,
                    None,
                    &[
                        "The stack moves from a fixed delay to backoff, then adds jitter.",
                        "Both PRs touch `Transport`.",
                    ],
                    &[],
                    &[],
                    &[],
                ),
                tour_step(
                    "s2",
                    "PR #900 · Batching",
                    "Backoff",
                    "Backoff replaces the fixed retry delay",
                    2,
                    Some("p1"),
                    &[
                        "`retry_delay` now grows with the attempt number instead of returning one fixed duration.",
                        "The public constructor still works for existing callers.",
                    ],
                    &[
                        "The retry loop that feeds `attempt` into `retry_delay`.",
                        "The public API that must keep its shape.",
                    ],
                    &[(
                        "p1",
                        "crates/replay/transport.rs",
                        "Start with the delay calculation: the attempt number is now part of the policy.",
                    )],
                    &[(
                        "Does exponential backoff belong inside `Transport`?",
                        "#4821",
                    )],
                ),
                tour_step(
                    "s3",
                    "PR #101 · Retry",
                    "Jitter",
                    "Jitter is layered on top of backoff",
                    1,
                    Some("p2"),
                    &["The same path now adds jitter to every delay."],
                    &[],
                    &[(
                        "p2",
                        "crates/replay/transport.rs",
                        "The same path, read for the second PR: jitter is the new term.",
                    )],
                    &[],
                ),
                tour_step(
                    "s4",
                    "Wrap-up",
                    "Wrap-up",
                    "Confirm the stack is coherent",
                    1,
                    None,
                    &["Nothing cited here; open the stack in Tree view for the full diff."],
                    &[],
                    &[],
                    &[("Is jitter bounded per attempt?", "#4822")],
                ),
            ],
        );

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
            .open_window(size(px(1440.0), px(1100.0)), |window, cx| {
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

        let review_slot = Rc::new(RefCell::new(None));
        headless
            .update_window(window_handle, |_, window, cx| {
                let task = workspace.update(cx, |workspace, cx| {
                    SmartReview::open_stack(
                        repository.clone(),
                        review,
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
            .expect("open Tour Smart Review update");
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
            .expect("Tour Smart Review should open headlessly")
            .as_ref()
            .unwrap_or_else(|error| panic!("Tour Smart Review failed: {error}"))
            .clone();
        assert!(headless.update(|cx| {
            workspace
                .read(cx)
                .active_item_as::<SmartReview>(cx)
                .is_some_and(|active| active == review)
        }));

        headless
            .update_window(window_handle, |_, window, cx| {
                review.update(cx, |review, cx| {
                    review
                        .switch_mode(SmartReviewMode::Tour, window, cx)
                        .expect("switch to tour");
                    review
                        .select_tour_step(1, window, cx)
                        .expect("select the cited step");
                    review
                        .set_diff_view_style(DiffViewStyle::Split, window, cx)
                        .expect("render the tour diff in split mode");
                });
            })
            .expect("set tour state");
        headless.run_until_parked();

        let (groups, title, note, look_for, questions, next_action, editor_text) =
            headless.update(|cx| {
                review.read_with(cx, |review, cx| {
                    let tour = review.tour.as_ref().expect("tour view");
                    let step = tour.step(review.tour_step_index).expect("selected step");
                    let editor = review
                        .file_editors
                        .get(&tour_file_node_id("s2", "p1", "crates/replay/transport.rs"))
                        .expect("selected citation editor");
                    let rhs_editor = editor.editor.read(cx).rhs_editor();
                    let multibuffer = rhs_editor.read(cx).buffer().read(cx);
                    let buffer = multibuffer
                        .all_buffers()
                        .into_iter()
                        .next()
                        .expect("file editor has a buffer");
                    (
                        tour.steps
                            .iter()
                            .map(|step| step.group.clone())
                            .collect::<Vec<_>>(),
                        step.title.clone(),
                        step.citations[0].note.clone(),
                        step.look_for.clone(),
                        step.questions.clone(),
                        review.tour_next_action(),
                        buffer.read(cx).snapshot().text(),
                    )
                })
            });

        assert_eq!(
            groups,
            vec![
                "Overview",
                "PR #900 · Batching",
                "PR #101 · Retry",
                "Wrap-up",
            ]
        );
        assert_eq!(title, "Backoff replaces the fixed retry delay");
        assert_eq!(
            note,
            "Start with the delay calculation: the attempt number is now part of the policy."
        );
        assert_eq!(look_for.len(), 2);
        assert_eq!(questions.len(), 1);
        assert_eq!(
            questions[0].question,
            "Does exponential backoff belong inside `Transport`?"
        );
        assert_eq!(next_action, SmartReviewTourNext::NextStep);
        assert_eq!(editor_text, transport_one);

        capture_and_assert_smart_review(
            &mut headless,
            window_handle,
            Path::new("/workspace/opendesign-review/tour-smart-review-gpui.png"),
        );
    }
    #[test]
    #[ignore = "renders a PNG through the headless wgpu renderer; run explicitly"]
    fn render_sidecar_smart_review_headless() {
        let fixture = build_sidecar_fixture(true);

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
            .open_window(size(px(1440.0), px(1100.0)), |window, cx| {
                cx.new(|cx| Workspace::new(None, project.clone(), app_state.clone(), window, cx))
            })
            .expect("headless window");
        headless.run_until_parked();

        let workspace = window.root(&mut headless).expect("window root");
        let window_handle: AnyWindowHandle = window.into();

        let setup_done = Rc::new(RefCell::new(false));
        headless.update(|cx| {
            let project = project.clone();
            let root = fixture.root.clone();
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

        let review_slot = Rc::new(RefCell::new(None));
        headless
            .update_window(window_handle, |_, window, cx| {
                let task = workspace.update(cx, |workspace, cx| {
                    SmartReview::open_stack_at_revision(
                        repository.clone(),
                        fixture.metadata_ref.clone(),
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
            .expect("open sidecar Smart Review update");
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
            .expect("sidecar Smart Review should open headlessly")
            .as_ref()
            .unwrap_or_else(|error| panic!("sidecar Smart Review failed: {error}"))
            .clone();
        assert!(headless.update(|cx| {
            workspace
                .read(cx)
                .active_item_as::<SmartReview>(cx)
                .is_some_and(|active| active == review)
        }));

        headless
            .update_window(window_handle, |_, window, cx| {
                review.update(cx, |review, cx| {
                    review
                        .switch_mode(SmartReviewMode::Tour, window, cx)
                        .expect("switch to tour");
                    review
                        .select_tour_step(2, window, cx)
                        .expect("select the second PR citation");
                });
            })
            .expect("set tour state");
        headless.run_until_parked();

        let (label, groups, title, note, editor_text) = headless.update(|cx| {
            review.read_with(cx, |review, cx| {
                let tour = review.tour.as_ref().expect("tour view");
                let step = tour.step(review.tour_step_index).expect("selected step");
                let editor = review
                    .file_editors
                    .get(&tour_file_node_id(
                        "second",
                        "p2",
                        "crates/replay/transport.rs",
                    ))
                    .expect("selected citation editor");
                let rhs_editor = editor.editor.read(cx).rhs_editor();
                let multibuffer = rhs_editor.read(cx).buffer().read(cx);
                let buffer = multibuffer
                    .all_buffers()
                    .into_iter()
                    .next()
                    .expect("file editor has a buffer");
                (
                    review.provenance_label(),
                    tour.steps
                        .iter()
                        .map(|step| step.group.clone())
                        .collect::<Vec<_>>(),
                    step.title.clone(),
                    step.citations[0].note.clone(),
                    buffer.read(cx).snapshot().text(),
                )
            })
        });

        assert!(label.contains(stack_review::OVERVIEWS_DIRECTORY), "{label}");
        assert!(label.contains(&fixture.metadata_ref), "{label}");
        assert!(label.contains(short_sha(&fixture.metadata_sha)), "{label}");
        assert!(!label.contains("fixture"), "{label}");
        assert_eq!(groups, vec!["Overview", "PR #900", "PR #101", "Wrap-up"]);
        assert_eq!(title, "Jitter refines the backoff");
        assert_eq!(note, "Compare the same path in the second PR.");
        assert!(editor_text.contains("jitter: Duration"), "{editor_text}");
        assert!(!editor_text.contains("dirty worktree"), "{editor_text}");
        println!("sidecar provenance: {label}");
        println!("sidecar metadata ref: {}", fixture.metadata_ref);
        println!("sidecar metadata sha: {}", fixture.metadata_sha);

        capture_and_assert_smart_review(
            &mut headless,
            window_handle,
            Path::new("/workspace/opendesign-review/sidecar-smart-review-gpui.png"),
        );
    }
}
