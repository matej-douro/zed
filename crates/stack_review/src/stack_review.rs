//! Payloads for a read-only stacked pull-request review.
//!
//! Canonical reviews are committed as one tree document per PR,
//! `.zed/overviews/<PR_NUMBER>.tree.json`, with optional per-PR tour
//! documents at `.zed/overviews/<PR_NUMBER>.tour.json`. Each tree document
//! carries the shared stack metadata and one pull request; each tour document
//! carries the shared stack metadata and its steps. The review layer discovers
//! the documents at one metadata ref, checks shared metadata consistency, and
//! concatenates tour steps in the reconstructed base-most chain order. A present
//! tour document must contain at least one step; empty `steps` arrays are
//! invalid. The payloads carry prose and identity only. Diffs, stats, language
//! server data, and diagnostics come from git and the editor at review time.
//!
//! [`StackReview`] and [`StackTour`] also describe whole-stack payloads. The
//! per-PR documents are assembled into those validated values before use.
//!
//! # Revisions
//!
//! Refs locate code and may move. [`PullRequest::head_ref`] names the branch
//! whose tip should be read, while [`PullRequest::reviewed_sha`] pins the code
//! snapshot that the prose describes. `base_ref` and `base_sha` pin the other
//! side of the diff.
//!
//! `reviewed_sha` is deliberately not a branch tip and is not required to equal
//! the tip of `head_ref`. The payload may be committed on top of the reviewed
//! branch (for example in an ignored metadata path), so the branch tip includes
//! the payload itself. The Git-backed Smart Review loader reads content from
//! `base_sha` and `reviewed_sha`. Freshness resolution remains a later layer,
//! which must use the commit graph rather than raw ref equality.
//!
//! # Entry points
//!
//! [`StackReview::parse`] and [`StackTour::parse`] deserialize and validate a
//! single payload. [`SmartReview::parse`] additionally enforces the
//! cross-payload invariants (the tour may only cite PRs and files that exist).
//!
//! [`PullRequest::directory_tree`] derives the deterministic directory tree
//! used by the tree view: entries are ordered case-insensitively by name with
//! directories and files interleaved.

use std::borrow::Borrow;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;

use path::rel_path::RelPathBuf;
use serde::de::Error as DeError;
use serde::{Deserialize, Serialize};

/// The only payload schema this crate accepts.
pub const SCHEMA_VERSION: u32 = 1;

/// Repository-relative directory holding one tree document per PR.
pub const OVERVIEWS_DIRECTORY: &str = ".zed/overviews";

/// Suffix of the required per-PR tree document.
pub const TREE_DOCUMENT_SUFFIX: &str = ".tree.json";

/// Suffix of the optional per-PR tour document.
pub const TOUR_DOCUMENT_SUFFIX: &str = ".tour.json";

/// Path of the required tree document for a PR number.
pub fn tree_document_path(number: u64) -> String {
    format!("{OVERVIEWS_DIRECTORY}/{number}{TREE_DOCUMENT_SUFFIX}")
}

/// Path of the optional tour document for a PR number.
pub fn tour_document_path(number: u64) -> String {
    format!("{OVERVIEWS_DIRECTORY}/{number}{TOUR_DOCUMENT_SUFFIX}")
}

/// A POSIX-relative path inside a repository.
///
/// Paths are relative to the repository root, use `/` separators, and never
/// contain `.` or `..` segments, empty segments, a leading `/`, a backslash,
/// or control characters. [`RelPath::parse`] and the [`Deserialize`]
/// implementation enforce these rules.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RelPath(RelPathBuf);

impl Serialize for RelPath {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        serializer.serialize_str(self.as_str())
    }
}

impl PartialOrd for RelPath {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for RelPath {
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_str().cmp(other.as_str())
    }
}

impl<'de> Deserialize<'de> for RelPath {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let path = String::deserialize(deserializer)?;
        Self::parse(path).map_err(DeError::custom)
    }
}

impl RelPath {
    /// Validates and wraps a repository-relative path.
    pub fn parse(path: impl Into<String>) -> Result<Self, PathError> {
        let path = path.into();
        let path = parse_relative_path(&path)?;
        Ok(Self(path))
    }

    pub fn as_str(&self) -> &str {
        self.0.as_unix_str()
    }

    /// The final path component, which is never empty for a valid path.
    pub fn file_name(&self) -> &str {
        self.0.file_name().unwrap_or(self.as_str())
    }

    /// The parent directory, or `None` for a path at the repository root.
    pub fn parent(&self) -> Option<&str> {
        self.0
            .parent()
            .filter(|parent| !parent.is_empty())
            .map(|parent| parent.as_unix_str())
    }

    /// Every ancestor directory, shortest first.
    ///
    /// `a/b/c.rs` yields `a` and `a/b`.
    pub fn ancestors(&self) -> impl Iterator<Item = &str> {
        self.0
            .ancestors()
            .rev()
            .skip(1)
            .take(self.0.len().saturating_sub(1))
            .map(|ancestor| ancestor.as_unix_str())
    }

    pub fn components(&self) -> impl DoubleEndedIterator<Item = &str> {
        self.0.components()
    }
}

impl Borrow<str> for RelPath {
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl fmt::Display for RelPath {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.as_str())
    }
}

/// Why a string is not a safe repository-relative path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PathError {
    Empty,
    Absolute,
    Backslash,
    ParentDirectory,
    CurrentDirectory,
    EmptySegment,
    TrailingSlash,
    ControlCharacter,
    WindowsPrefix,
}

impl fmt::Display for PathError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::Empty => "path must not be empty",
            Self::Absolute => "path must be relative",
            Self::Backslash => "path must use POSIX separators",
            Self::ParentDirectory => "path must not traverse to a parent directory",
            Self::CurrentDirectory => "path must not contain `.` segments",
            Self::EmptySegment => "path must not contain empty segments",
            Self::TrailingSlash => "path must not end with a trailing slash",
            Self::ControlCharacter => "path must not contain control characters",
            Self::WindowsPrefix => "path must not begin with a Windows drive prefix",
        })
    }
}

impl Error for PathError {}

fn parse_relative_path(path: &str) -> Result<RelPathBuf, PathError> {
    validate_relative_path(path)?;
    // Strict validation rejects every input `RelPathBuf` would normalize, so
    // this conversion preserves the validated string byte-for-byte. The error
    // is unreachable; it is mapped rather than panicking.
    RelPathBuf::try_from(path).map_err(|_| PathError::Empty)
}

fn validate_relative_path(path: &str) -> Result<(), PathError> {
    if path.is_empty() {
        return Err(PathError::Empty);
    }
    if path.starts_with('/') {
        return Err(PathError::Absolute);
    }
    if path.contains('\\') {
        return Err(PathError::Backslash);
    }
    if path.ends_with('/') {
        return Err(PathError::TrailingSlash);
    }
    if path.chars().any(char::is_control) {
        return Err(PathError::ControlCharacter);
    }

    let mut components = path.split('/');
    if let Some(first) = components.next()
        && first.as_bytes().get(1).is_some_and(|byte| *byte == b':')
        && first
            .chars()
            .next()
            .is_some_and(|character| character.is_ascii_alphabetic())
    {
        return Err(PathError::WindowsPrefix);
    }

    for component in path.split('/') {
        if component.is_empty() {
            return Err(PathError::EmptySegment);
        }
        if component == "." {
            return Err(PathError::CurrentDirectory);
        }
        if component == ".." {
            return Err(PathError::ParentDirectory);
        }
    }

    Ok(())
}

/// How a file changed relative to its PR base.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum FileStatus {
    #[serde(rename = "A")]
    Added,
    #[serde(rename = "M")]
    Modified,
    #[serde(rename = "D")]
    Deleted,
}

/// The contents of a whole-stack review document.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", try_from = "StackReviewWire")]
pub struct StackReview {
    schema_version: u32,
    stack: Stack,
    prs: Vec<PullRequest>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct StackReviewWire {
    schema_version: u32,
    stack: Stack,
    prs: Vec<PullRequest>,
}

impl TryFrom<StackReviewWire> for StackReview {
    type Error = ParseError;

    fn try_from(wire: StackReviewWire) -> Result<Self, Self::Error> {
        let review = Self {
            schema_version: wire.schema_version,
            stack: wire.stack,
            prs: wire.prs,
        };
        let errors = review.validate();
        if errors.is_empty() {
            Ok(review)
        } else {
            Err(ParseError::Invalid(errors))
        }
    }
}

/// The stack as a whole.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Stack {
    /// The stack identifier used to root the review UI.
    pub number: u64,
    /// `host/owner/repo`, without a scheme.
    pub remote: String,
    /// The branch the stack merges into.
    pub base_ref: String,
    /// The branch at the tip of the stack. Each PR pins its own reviewed
    /// content with `reviewed_sha`; there is no stack-level reviewed SHA.
    pub head_ref: String,
}

/// One pull request in the stack.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PullRequest {
    /// Stable key used by the tour and by UI fold state.
    pub id: String,
    /// The forge PR number.
    pub number: u64,
    /// Fallback label when the forge title is unavailable.
    #[serde(default)]
    pub title: String,
    /// The branch this PR targets. Refs locate code and may move.
    pub base_ref: String,
    /// The commit the diff is taken from.
    pub base_sha: String,
    /// The branch that carries this PR. Refs locate code and may move.
    pub head_ref: String,
    /// The commit that pins the code snapshot described by `overview`,
    /// `dir_overviews`, and the file overviews. Freshness relative to
    /// `head_ref` is resolved by a later review layer, not here.
    pub reviewed_sha: String,
    /// Required prose for the PR node.
    pub overview: String,
    /// Required prose for every directory implied by `files`.
    #[serde(default)]
    pub dir_overviews: BTreeMap<RelPath, String>,
    pub files: Vec<FileChange>,
}

/// One changed file and its required overview.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct FileChange {
    pub path: RelPath,
    pub status: FileStatus,
    pub overview: String,
}

/// One step in a per-PR tour document.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct TourStep {
    /// Stable step key used by the rail and by tour fold state.
    pub id: String,
    /// Rail group heading. Groups must be contiguous in reading order.
    pub group: String,
    /// Short rail and breadcrumb label.
    pub label: String,
    /// Step title.
    pub title: String,
    /// Estimated reading time in minutes (`min` in JSON).
    #[serde(rename = "min", default)]
    pub minutes: u32,
    /// The PR this step belongs to, or `None` for a stack-level step.
    #[serde(default)]
    pub pr: Option<String>,
    /// Paragraphs of plain text with inline code.
    pub prose: Vec<String>,
    /// Optional "look for" bullets.
    #[serde(rename = "look", default)]
    pub look_for: Vec<String>,
    /// Files cited by this step, each with the note shown above its diff.
    #[serde(default)]
    pub files: Vec<TourCitation>,
    #[serde(default)]
    pub questions: Vec<TourQuestion>,
}

/// A file citation and the prose that belongs to it in one step.
///
/// Keeping the note on the citation, rather than in a path-keyed map, lets the
/// same path be cited from different PRs with different notes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct TourCitation {
    pub pr: String,
    pub path: RelPath,
    /// Required prose for this citation.
    pub note: String,
}

/// An open question attached to a tour step.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct TourQuestion {
    #[serde(rename = "q")]
    pub question: String,
    #[serde(rename = "src")]
    pub source: String,
}

/// The contents of a whole-stack tour document.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", try_from = "StackTourWire")]
pub struct StackTour {
    schema_version: u32,
    stack: u64,
    steps: Vec<TourStep>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct StackTourWire {
    schema_version: u32,
    stack: u64,
    steps: Vec<TourStep>,
}

impl TryFrom<StackTourWire> for StackTour {
    type Error = ParseError;

    fn try_from(wire: StackTourWire) -> Result<Self, Self::Error> {
        let tour = Self {
            schema_version: wire.schema_version,
            stack: wire.stack,
            steps: wire.steps,
        };
        let errors = tour.validate();
        if errors.is_empty() {
            Ok(tour)
        } else {
            Err(ParseError::Invalid(errors))
        }
    }
}

/// A validated pair of review and tour payloads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SmartReview {
    review: StackReview,
    tour: StackTour,
}

/// A directory node derived from file paths.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirectoryNode<'a> {
    pub path: &'a RelPath,
    /// Required prose from [`PullRequest::dir_overviews`].
    pub overview: &'a str,
    pub entries: Vec<DirectoryEntry<'a>>,
}

/// A child of a PR root or a directory, ordered as it should render.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DirectoryEntry<'a> {
    Directory(DirectoryNode<'a>),
    File(&'a FileChange),
}

/// The deterministic tree derived from a PR's file paths.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirectoryTree<'a> {
    pub entries: Vec<DirectoryEntry<'a>>,
}

impl StackReview {
    /// The payload schema version, always [`SCHEMA_VERSION`] for a validated
    /// value.
    pub fn schema_version(&self) -> u32 {
        self.schema_version
    }

    /// The stack-level identity and refs.
    pub fn stack(&self) -> &Stack {
        &self.stack
    }

    /// Pull requests in review order, base-most first.
    pub fn prs(&self) -> &[PullRequest] {
        &self.prs
    }

    /// Parses and validates a whole-stack review document.
    pub fn parse(json: &str) -> Result<Self, ParseError> {
        let wire: StackReviewWire = serde_json::from_str(json)?;
        wire.try_into()
    }

    /// Builds a review at the current [`SCHEMA_VERSION`] and validates it.
    pub fn new(stack: Stack, prs: Vec<PullRequest>) -> Result<Self, ParseError> {
        let review = Self {
            schema_version: SCHEMA_VERSION,
            stack,
            prs,
        };
        let errors = review.validate();
        if errors.is_empty() {
            Ok(review)
        } else {
            Err(ParseError::Invalid(errors))
        }
    }

    /// Checks the invariants that do not depend on the tour payload.
    pub fn validate(&self) -> Vec<ValidationError> {
        let mut errors = Vec::new();

        if self.schema_version != SCHEMA_VERSION {
            errors.push(ValidationError::new(
                "schemaVersion",
                ValidationErrorKind::UnsupportedSchemaVersion {
                    found: self.schema_version,
                    supported: SCHEMA_VERSION,
                },
            ));
        }

        if self.stack.number == 0 {
            errors.push(ValidationError::new(
                "stack.number",
                ValidationErrorKind::ZeroNumber,
            ));
        }
        if is_blank(&self.stack.remote) {
            errors.push(ValidationError::new(
                "stack.remote",
                ValidationErrorKind::EmptyValue,
            ));
        } else if !is_valid_remote(&self.stack.remote) {
            errors.push(ValidationError::new(
                "stack.remote",
                ValidationErrorKind::InvalidRemote {
                    remote: self.stack.remote.clone(),
                },
            ));
        }
        validate_ref("stack.baseRef", &self.stack.base_ref, &mut errors);
        validate_ref("stack.headRef", &self.stack.head_ref, &mut errors);

        if self.prs.is_empty() {
            errors.push(ValidationError::new("prs", ValidationErrorKind::EmptyValue));
        }

        let mut pr_ids = BTreeSet::new();
        let mut pr_numbers = BTreeSet::new();
        for (index, pr) in self.prs.iter().enumerate() {
            let location = format!("prs[{index}]");

            if is_blank(&pr.id) {
                errors.push(ValidationError::new(
                    format!("{location}.id"),
                    ValidationErrorKind::EmptyValue,
                ));
            } else if !pr_ids.insert(pr.id.as_str()) {
                errors.push(ValidationError::new(
                    format!("{location}.id"),
                    ValidationErrorKind::DuplicatePrId { id: pr.id.clone() },
                ));
            }

            if pr.number == 0 {
                errors.push(ValidationError::new(
                    format!("{location}.number"),
                    ValidationErrorKind::ZeroNumber,
                ));
            } else if !pr_numbers.insert(pr.number) {
                errors.push(ValidationError::new(
                    format!("{location}.number"),
                    ValidationErrorKind::DuplicatePrNumber { number: pr.number },
                ));
            }

            validate_ref(&format!("{location}.baseRef"), &pr.base_ref, &mut errors);
            validate_sha(&format!("{location}.baseSha"), &pr.base_sha, &mut errors);
            validate_ref(&format!("{location}.headRef"), &pr.head_ref, &mut errors);
            validate_sha(
                &format!("{location}.reviewedSha"),
                &pr.reviewed_sha,
                &mut errors,
            );

            if is_blank(&pr.overview) {
                errors.push(ValidationError::new(
                    format!("{location}.overview"),
                    ValidationErrorKind::EmptyValue,
                ));
            }

            pr.validate_files(&location, &mut errors);
        }

        errors
    }

    /// Checks the invariants that tie a tour to this review.
    pub fn validate_tour(&self, tour: &StackTour) -> Vec<ValidationError> {
        let mut errors = Vec::new();

        if self.stack.number != tour.stack {
            errors.push(ValidationError::new(
                "tour.stack",
                ValidationErrorKind::StackNumberMismatch {
                    review: self.stack.number,
                    tour: tour.stack,
                },
            ));
        }

        for (index, step) in tour.steps.iter().enumerate() {
            if let Some(pr_id) = &step.pr
                && self.pull_request(pr_id).is_none()
            {
                errors.push(ValidationError::new(
                    format!("steps[{index}].pr"),
                    ValidationErrorKind::UnknownPrReference { id: pr_id.clone() },
                ));
            }

            for (file_index, citation) in step.files.iter().enumerate() {
                let location = format!("steps[{index}].files[{file_index}]");
                let Some(pr) = self.pull_request(&citation.pr) else {
                    errors.push(ValidationError::new(
                        location,
                        ValidationErrorKind::UnknownPrReference {
                            id: citation.pr.clone(),
                        },
                    ));
                    continue;
                };
                if pr.file(citation.path.as_str()).is_none() {
                    errors.push(ValidationError::new(
                        location,
                        ValidationErrorKind::UnknownFileReference {
                            pr: citation.pr.clone(),
                            path: citation.path.as_str().to_owned(),
                        },
                    ));
                }
            }
        }

        errors
    }

    pub fn pull_request(&self, id: &str) -> Option<&PullRequest> {
        self.prs.iter().find(|pr| pr.id == id)
    }

    pub fn pull_request_by_number(&self, number: u64) -> Option<&PullRequest> {
        self.prs.iter().find(|pr| pr.number == number)
    }
}

impl PullRequest {
    pub fn file(&self, path: &str) -> Option<&FileChange> {
        self.files.iter().find(|file| file.path.as_str() == path)
    }

    /// Derives the directory tree in render order.
    ///
    /// Entries are ordered case-insensitively by name, with directories and
    /// files interleaved. Duplicate file paths, unsafe paths, missing
    /// directory overviews, and file/directory collisions are rejected rather
    /// than silently collapsed. A payload accepted by [`StackReview::parse`]
    /// always has an overview for every implied directory; an error here means
    /// the value was constructed outside that entry point.
    pub fn directory_tree(&self) -> Result<DirectoryTree<'_>, ValidationError> {
        let mut builder = DirectoryBuilder::default();
        let mut paths = BTreeSet::new();
        for file in &self.files {
            if let Err(reason) = validate_relative_path(file.path.as_str()) {
                return Err(ValidationError::new(
                    format!("pr {}.file {}", self.id, file.path),
                    ValidationErrorKind::UnsafePath {
                        path: file.path.as_str().to_owned(),
                        reason,
                    },
                ));
            }
            if !paths.insert(file.path.as_str()) {
                return Err(ValidationError::new(
                    format!("pr {}.files", self.id),
                    ValidationErrorKind::DuplicateFilePath {
                        path: file.path.as_str().to_owned(),
                    },
                ));
            }
            builder.insert(file);
        }

        let mut prefix = Vec::new();
        let entries = builder.finish(self, &mut prefix)?;
        Ok(DirectoryTree { entries })
    }

    fn validate_files(&self, pr_location: &str, errors: &mut Vec<ValidationError>) {
        let mut file_paths = BTreeSet::new();
        for (index, file) in self.files.iter().enumerate() {
            let location = format!("{pr_location}.files[{index}]");
            if let Err(reason) = validate_relative_path(file.path.as_str()) {
                errors.push(ValidationError::new(
                    format!("{location}.path"),
                    ValidationErrorKind::UnsafePath {
                        path: file.path.as_str().to_owned(),
                        reason,
                    },
                ));
            } else if !file_paths.insert(file.path.as_str()) {
                errors.push(ValidationError::new(
                    format!("{location}.path"),
                    ValidationErrorKind::DuplicateFilePath {
                        path: file.path.as_str().to_owned(),
                    },
                ));
            }

            if is_blank(&file.overview) {
                errors.push(ValidationError::new(
                    format!("{location}.overview"),
                    ValidationErrorKind::EmptyValue,
                ));
            }
        }

        let mut implied_directories = BTreeSet::new();
        for file in &self.files {
            if validate_relative_path(file.path.as_str()).is_ok() {
                implied_directories.extend(file.path.ancestors());
            }
        }

        for directory in &implied_directories {
            if !self.dir_overviews.contains_key(*directory) {
                errors.push(ValidationError::new(
                    format!("{pr_location}.dirOverviews[\"{directory}\"]"),
                    ValidationErrorKind::MissingDirectoryOverview {
                        path: (*directory).to_owned(),
                    },
                ));
            }
        }

        for (directory, overview) in &self.dir_overviews {
            let location = format!("{pr_location}.dirOverviews[\"{}\"]", directory.as_str());
            if let Err(reason) = validate_relative_path(directory.as_str()) {
                errors.push(ValidationError::new(
                    location.clone(),
                    ValidationErrorKind::UnsafePath {
                        path: directory.as_str().to_owned(),
                        reason,
                    },
                ));
            } else if !implied_directories.contains(directory.as_str()) {
                errors.push(ValidationError::new(
                    location.clone(),
                    ValidationErrorKind::UnknownDirectoryOverview {
                        path: directory.as_str().to_owned(),
                    },
                ));
            }

            if is_blank(overview) {
                errors.push(ValidationError::new(
                    location,
                    ValidationErrorKind::EmptyValue,
                ));
            }
        }

        for path in implied_directories.intersection(&file_paths) {
            errors.push(ValidationError::new(
                format!("{pr_location}.files"),
                ValidationErrorKind::FileDirectoryConflict {
                    path: (*path).to_owned(),
                },
            ));
        }
    }
}

impl StackTour {
    /// The payload schema version, always [`SCHEMA_VERSION`] for a validated
    /// value.
    pub fn schema_version(&self) -> u32 {
        self.schema_version
    }

    /// The stack number, which must match [`Stack::number`] in the review
    /// payload.
    pub fn stack(&self) -> u64 {
        self.stack
    }

    /// Steps in reading order.
    pub fn steps(&self) -> &[TourStep] {
        &self.steps
    }

    /// Parses and validates a whole-stack tour document.
    pub fn parse(json: &str) -> Result<Self, ParseError> {
        let wire: StackTourWire = serde_json::from_str(json)?;
        wire.try_into()
    }

    /// Builds a tour at the current [`SCHEMA_VERSION`] and validates it.
    pub fn new(stack: u64, steps: Vec<TourStep>) -> Result<Self, ParseError> {
        let tour = Self {
            schema_version: SCHEMA_VERSION,
            stack,
            steps,
        };
        let errors = tour.validate();
        if errors.is_empty() {
            Ok(tour)
        } else {
            Err(ParseError::Invalid(errors))
        }
    }

    /// Checks the invariants that do not depend on the review payload.
    pub fn validate(&self) -> Vec<ValidationError> {
        let mut errors = Vec::new();

        if self.schema_version != SCHEMA_VERSION {
            errors.push(ValidationError::new(
                "schemaVersion",
                ValidationErrorKind::UnsupportedSchemaVersion {
                    found: self.schema_version,
                    supported: SCHEMA_VERSION,
                },
            ));
        }

        if self.stack == 0 {
            errors.push(ValidationError::new(
                "stack",
                ValidationErrorKind::ZeroNumber,
            ));
        }

        if self.steps.is_empty() {
            errors.push(ValidationError::new(
                "steps",
                ValidationErrorKind::EmptyValue,
            ));
        }

        let mut step_ids = BTreeSet::new();
        let mut seen_groups = BTreeSet::new();
        let mut current_group: Option<&str> = None;

        for (index, step) in self.steps.iter().enumerate() {
            let location = format!("steps[{index}]");

            if is_blank(&step.id) {
                errors.push(ValidationError::new(
                    format!("{location}.id"),
                    ValidationErrorKind::EmptyValue,
                ));
            } else if !step_ids.insert(step.id.as_str()) {
                errors.push(ValidationError::new(
                    format!("{location}.id"),
                    ValidationErrorKind::DuplicateStepId {
                        id: step.id.clone(),
                    },
                ));
            }

            for (field, value) in [
                ("group", step.group.as_str()),
                ("label", step.label.as_str()),
                ("title", step.title.as_str()),
            ] {
                if is_blank(value) {
                    errors.push(ValidationError::new(
                        format!("{location}.{field}"),
                        ValidationErrorKind::EmptyValue,
                    ));
                }
            }

            if current_group != Some(step.group.as_str()) {
                if seen_groups.contains(step.group.as_str()) {
                    errors.push(ValidationError::new(
                        format!("{location}.group"),
                        ValidationErrorKind::NonContiguousGroup {
                            group: step.group.clone(),
                        },
                    ));
                }
                seen_groups.insert(step.group.as_str());
                current_group = Some(step.group.as_str());
            }

            if step.prose.is_empty() {
                errors.push(ValidationError::new(
                    format!("{location}.prose"),
                    ValidationErrorKind::EmptyValue,
                ));
            }
            for (paragraph_index, paragraph) in step.prose.iter().enumerate() {
                if is_blank(paragraph) {
                    errors.push(ValidationError::new(
                        format!("{location}.prose[{paragraph_index}]"),
                        ValidationErrorKind::EmptyValue,
                    ));
                }
            }

            for (look_index, item) in step.look_for.iter().enumerate() {
                if is_blank(item) {
                    errors.push(ValidationError::new(
                        format!("{location}.look[{look_index}]"),
                        ValidationErrorKind::EmptyValue,
                    ));
                }
            }

            let mut citations = BTreeSet::new();
            for (file_index, citation) in step.files.iter().enumerate() {
                let citation_location = format!("{location}.files[{file_index}]");

                if let Err(reason) = validate_relative_path(citation.path.as_str()) {
                    errors.push(ValidationError::new(
                        format!("{citation_location}.path"),
                        ValidationErrorKind::UnsafePath {
                            path: citation.path.as_str().to_owned(),
                            reason,
                        },
                    ));
                }

                if is_blank(&citation.pr) {
                    errors.push(ValidationError::new(
                        format!("{citation_location}.pr"),
                        ValidationErrorKind::EmptyValue,
                    ));
                } else if !citations.insert((citation.pr.as_str(), citation.path.as_str())) {
                    errors.push(ValidationError::new(
                        citation_location.clone(),
                        ValidationErrorKind::DuplicateCitation {
                            pr: citation.pr.clone(),
                            path: citation.path.as_str().to_owned(),
                        },
                    ));
                }

                if is_blank(&citation.note) {
                    errors.push(ValidationError::new(
                        format!("{citation_location}.note"),
                        ValidationErrorKind::EmptyValue,
                    ));
                }
            }

            for (question_index, question) in step.questions.iter().enumerate() {
                if is_blank(&question.question) {
                    errors.push(ValidationError::new(
                        format!("{location}.questions[{question_index}].q"),
                        ValidationErrorKind::EmptyValue,
                    ));
                }
                if is_blank(&question.source) {
                    errors.push(ValidationError::new(
                        format!("{location}.questions[{question_index}].src"),
                        ValidationErrorKind::EmptyValue,
                    ));
                }
            }
        }

        errors
    }

    pub fn step(&self, id: &str) -> Option<&TourStep> {
        self.steps.iter().find(|step| step.id == id)
    }
}

impl TourStep {
    pub fn citation(&self, pr: &str, path: &str) -> Option<&TourCitation> {
        self.files
            .iter()
            .find(|citation| citation.pr == pr && citation.path.as_str() == path)
    }

    /// The note for a cited file, if this step cites that PR/path pair.
    pub fn note(&self, pr: &str, path: &str) -> Option<&str> {
        self.citation(pr, path)
            .map(|citation| citation.note.as_str())
    }
}

impl SmartReview {
    pub fn review(&self) -> &StackReview {
        &self.review
    }

    pub fn tour(&self) -> &StackTour {
        &self.tour
    }

    /// Parses both payloads and enforces the cross-payload invariants.
    pub fn parse(review_json: &str, tour_json: &str) -> Result<Self, ParseError> {
        let review = StackReview::parse(review_json)?;
        let tour = StackTour::parse(tour_json)?;
        let errors = review.validate_tour(&tour);
        if errors.is_empty() {
            Ok(Self { review, tour })
        } else {
            Err(ParseError::Invalid(errors))
        }
    }

    /// Builds and validates a pair from already parsed parts.
    pub fn new(review: StackReview, tour: StackTour) -> Result<Self, ParseError> {
        let pair = Self { review, tour };
        let errors = pair.validate();
        if errors.is_empty() {
            Ok(pair)
        } else {
            Err(ParseError::Invalid(errors))
        }
    }

    /// Validates a pair that was constructed programmatically.
    pub fn validate(&self) -> Vec<ValidationError> {
        let mut errors = self.review.validate();
        errors.extend(self.tour.validate());
        errors.extend(self.review.validate_tour(&self.tour));
        errors
    }
}

#[derive(Default)]
struct DirectoryBuilder<'a> {
    directories: BTreeMap<&'a str, DirectoryBuilder<'a>>,
    files: BTreeMap<&'a str, &'a FileChange>,
}

impl<'a> DirectoryBuilder<'a> {
    fn insert(&mut self, file: &'a FileChange) {
        let mut components = file.path.components().peekable();
        let mut directory = self;
        while let Some(component) = components.next() {
            if components.peek().is_some() {
                directory = directory.directories.entry(component).or_default();
            } else {
                directory.files.insert(component, file);
            }
        }
    }

    fn finish(
        self,
        pr: &'a PullRequest,
        prefix: &mut Vec<&'a str>,
    ) -> Result<Vec<DirectoryEntry<'a>>, ValidationError> {
        let Self {
            mut directories,
            files,
        } = self;

        let mut names: Vec<&'a str> = directories
            .keys()
            .copied()
            .chain(files.keys().copied())
            .collect();
        names.sort_by(|left, right| compare_names(left, right));

        let mut entries = Vec::with_capacity(names.len());
        for name in names {
            let directory = directories.remove(name);
            let file = files.get(name).copied();

            match (directory, file) {
                (Some(directory), None) => {
                    prefix.push(name);
                    let path_text = prefix.join("/");
                    let Some((path, overview)) = pr.dir_overviews.get_key_value(path_text.as_str())
                    else {
                        return Err(ValidationError::new(
                            format!("pr {}.dirOverviews[\"{path_text}\"]", pr.id),
                            ValidationErrorKind::MissingDirectoryOverview {
                                path: path_text.clone(),
                            },
                        ));
                    };
                    let entries_inside = directory.finish(pr, prefix)?;
                    prefix.pop();
                    entries.push(DirectoryEntry::Directory(DirectoryNode {
                        path,
                        overview,
                        entries: entries_inside,
                    }));
                }
                (None, Some(file)) => entries.push(DirectoryEntry::File(file)),
                (Some(_), Some(_)) => {
                    return Err(ValidationError::new(
                        format!("pr {}.files", pr.id),
                        ValidationErrorKind::FileDirectoryConflict {
                            path: name.to_owned(),
                        },
                    ));
                }
                (None, None) => {}
            }
        }

        Ok(entries)
    }
}

fn compare_names(left: &str, right: &str) -> Ordering {
    left.to_lowercase()
        .cmp(&right.to_lowercase())
        .then_with(|| left.cmp(right))
}

/// A payload could not be read as JSON or failed validation.
#[derive(Debug)]
pub enum ParseError {
    Json(serde_json::Error),
    Invalid(Vec<ValidationError>),
}

impl fmt::Display for ParseError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Json(error) => write!(formatter, "invalid payload JSON: {error}"),
            Self::Invalid(errors) => {
                write!(formatter, "payload validation failed:")?;
                for error in errors {
                    write!(formatter, "\n  {error}")?;
                }
                Ok(())
            }
        }
    }
}

impl Error for ParseError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Json(error) => Some(error),
            Self::Invalid(_) => None,
        }
    }
}

impl From<serde_json::Error> for ParseError {
    fn from(error: serde_json::Error) -> Self {
        Self::Json(error)
    }
}

/// One rejected invariant, with the JSON location that violated it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidationError {
    pub location: String,
    pub kind: ValidationErrorKind,
}

impl ValidationError {
    fn new(location: impl Into<String>, kind: ValidationErrorKind) -> Self {
        Self {
            location: location.into(),
            kind,
        }
    }
}

impl fmt::Display for ValidationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{}: ", self.location)?;
        match &self.kind {
            ValidationErrorKind::UnsupportedSchemaVersion { found, supported } => {
                write!(
                    formatter,
                    "unsupported schema version {found}, expected {supported}"
                )
            }
            ValidationErrorKind::EmptyValue => formatter.write_str("value must not be empty"),
            ValidationErrorKind::ZeroNumber => {
                formatter.write_str("value must be greater than zero")
            }
            ValidationErrorKind::InvalidRemote { remote } => write!(
                formatter,
                "remote `{remote}` must have the form `host/owner/repo` without a scheme"
            ),
            ValidationErrorKind::InvalidRef { value } => {
                write!(formatter, "`{value}` is not a valid git ref")
            }
            ValidationErrorKind::InvalidSha { value } => write!(
                formatter,
                "`{value}` is not a full commit SHA (exactly 40 or 64 hex digits)"
            ),
            ValidationErrorKind::UnsafePath { path, reason } => {
                write!(formatter, "unsafe path `{path}`: {reason}")
            }
            ValidationErrorKind::DuplicatePrId { id } => {
                write!(formatter, "duplicate PR id `{id}`")
            }
            ValidationErrorKind::DuplicatePrNumber { number } => {
                write!(formatter, "duplicate PR number #{number}")
            }
            ValidationErrorKind::DuplicateFilePath { path } => {
                write!(formatter, "duplicate file path `{path}`")
            }
            ValidationErrorKind::DuplicateStepId { id } => {
                write!(formatter, "duplicate tour step id `{id}`")
            }
            ValidationErrorKind::DuplicateCitation { pr, path } => {
                write!(formatter, "`{path}` is cited twice from PR `{pr}`")
            }
            ValidationErrorKind::FileDirectoryConflict { path } => write!(
                formatter,
                "`{path}` is both a file and a directory in the same PR"
            ),
            ValidationErrorKind::MissingDirectoryOverview { path } => {
                write!(formatter, "directory `{path}` has no overview")
            }
            ValidationErrorKind::UnknownDirectoryOverview { path } => write!(
                formatter,
                "directory overview `{path}` is not implied by any file path"
            ),
            ValidationErrorKind::UnknownPrReference { id } => {
                write!(formatter, "unknown PR id `{id}`")
            }
            ValidationErrorKind::UnknownFileReference { pr, path } => {
                write!(formatter, "PR `{pr}` does not contain `{path}`")
            }
            ValidationErrorKind::StackNumberMismatch { review, tour } => write!(
                formatter,
                "tour stack number {tour} does not match review stack number {review}"
            ),
            ValidationErrorKind::NonContiguousGroup { group } => {
                write!(formatter, "group `{group}` is not contiguous")
            }
        }
    }
}

impl Error for ValidationError {}

/// The specific invariant that was rejected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ValidationErrorKind {
    UnsupportedSchemaVersion { found: u32, supported: u32 },
    EmptyValue,
    ZeroNumber,
    InvalidRemote { remote: String },
    InvalidRef { value: String },
    InvalidSha { value: String },
    UnsafePath { path: String, reason: PathError },
    DuplicatePrId { id: String },
    DuplicatePrNumber { number: u64 },
    DuplicateFilePath { path: String },
    DuplicateStepId { id: String },
    DuplicateCitation { pr: String, path: String },
    FileDirectoryConflict { path: String },
    MissingDirectoryOverview { path: String },
    UnknownDirectoryOverview { path: String },
    UnknownPrReference { id: String },
    UnknownFileReference { pr: String, path: String },
    StackNumberMismatch { review: u64, tour: u64 },
    NonContiguousGroup { group: String },
}

fn is_blank(value: &str) -> bool {
    value.trim().is_empty()
}

fn is_valid_remote(remote: &str) -> bool {
    if remote.contains("://")
        || remote.contains('@')
        || remote.contains(':')
        || remote.contains('?')
        || remote.contains('#')
        || remote.contains('\\')
        || remote.starts_with('/')
        || remote.ends_with('/')
        || remote
            .chars()
            .any(|character| character.is_whitespace() || character.is_control())
    {
        return false;
    }

    remote.split('/').count() == 3
        && remote
            .split('/')
            .all(|segment| !segment.is_empty() && segment != "." && segment != "..")
}

fn is_valid_ref_name(name: &str) -> bool {
    !name.is_empty()
        && !name.starts_with('-')
        && !name.starts_with('/')
        && !name.ends_with('/')
        && !name.ends_with('.')
        && !name.ends_with(".lock")
        && !name.contains("..")
        && !name.contains("//")
        && !name.contains("@{")
        && !name.contains('\\')
        && !name.chars().any(|character| {
            character.is_whitespace()
                || character.is_control()
                || matches!(character, '~' | '^' | ':' | '?' | '*' | '[')
        })
}

fn is_valid_sha(sha: &str) -> bool {
    (sha.len() == 40 || sha.len() == 64) && sha.bytes().all(|byte| byte.is_ascii_hexdigit())
}

fn validate_ref(location: &str, value: &str, errors: &mut Vec<ValidationError>) {
    if is_blank(value) {
        errors.push(ValidationError::new(
            location,
            ValidationErrorKind::EmptyValue,
        ));
    } else if !is_valid_ref_name(value) {
        errors.push(ValidationError::new(
            location,
            ValidationErrorKind::InvalidRef {
                value: value.to_owned(),
            },
        ));
    }
}

fn validate_sha(location: &str, value: &str, errors: &mut Vec<ValidationError>) {
    if is_blank(value) {
        errors.push(ValidationError::new(
            location,
            ValidationErrorKind::EmptyValue,
        ));
    } else if !is_valid_sha(value) {
        errors.push(ValidationError::new(
            location,
            ValidationErrorKind::InvalidSha {
                value: value.to_owned(),
            },
        ));
    }
}

#[cfg(test)]
mod tests {
    use std::error::Error;

    use serde_json::{Value, json};

    use super::*;

    const MINIMAL_REVIEW: &str = include_str!("../tests/fixtures/minimal.review.json");
    const MINIMAL_TOUR: &str = include_str!("../tests/fixtures/minimal.tour.json");
    const MULTI_REVIEW: &str = include_str!("../tests/fixtures/multi.review.json");
    const MULTI_TOUR: &str = include_str!("../tests/fixtures/multi.tour.json");
    const ORDER_REVIEW: &str = include_str!("../tests/fixtures/order.review.json");

    type TestResult = Result<(), Box<dyn Error>>;

    fn missing(what: &str) -> Box<dyn Error> {
        std::io::Error::new(std::io::ErrorKind::NotFound, what.to_owned()).into()
    }

    fn pointer_mut<'a>(
        value: &'a mut Value,
        pointer: &str,
    ) -> Result<&'a mut Value, Box<dyn Error>> {
        value.pointer_mut(pointer).ok_or_else(|| missing(pointer))
    }

    fn mutate_review(
        base: &str,
        mutate: impl FnOnce(&mut Value) -> Result<(), Box<dyn Error>>,
    ) -> Result<String, Box<dyn Error>> {
        let mut value: Value = serde_json::from_str(base)?;
        mutate(&mut value)?;
        Ok(serde_json::to_string(&value)?)
    }

    fn mutate_tour(
        base: &str,
        mutate: impl FnOnce(&mut Value) -> Result<(), Box<dyn Error>>,
    ) -> Result<String, Box<dyn Error>> {
        let mut value: Value = serde_json::from_str(base)?;
        mutate(&mut value)?;
        Ok(serde_json::to_string(&value)?)
    }

    fn review_errors(json: &str) -> Vec<ValidationError> {
        match StackReview::parse(json) {
            Ok(_) => panic!("expected review validation errors"),
            Err(ParseError::Invalid(errors)) => errors,
            Err(error) => panic!("expected review validation errors, got {error}"),
        }
    }

    fn tour_errors(json: &str) -> Vec<ValidationError> {
        match StackTour::parse(json) {
            Ok(_) => panic!("expected tour validation errors"),
            Err(ParseError::Invalid(errors)) => errors,
            Err(error) => panic!("expected tour validation errors, got {error}"),
        }
    }

    fn cross_errors(review_json: &str, tour_json: &str) -> Vec<ValidationError> {
        match (StackReview::parse(review_json), StackTour::parse(tour_json)) {
            (Ok(review), Ok(tour)) => review.validate_tour(&tour),
            (Err(error), _) | (_, Err(error)) => {
                panic!("expected valid payloads, got {error}")
            }
        }
    }

    fn flatten(entries: &[DirectoryEntry<'_>]) -> Vec<String> {
        fn collect(entries: &[DirectoryEntry<'_>], paths: &mut Vec<String>) {
            for entry in entries {
                match entry {
                    DirectoryEntry::Directory(directory) => {
                        paths.push(format!("dir:{}", directory.path));
                        collect(&directory.entries, paths);
                    }
                    DirectoryEntry::File(file) => {
                        paths.push(format!("file:{}", file.path));
                    }
                }
            }
        }

        let mut paths = Vec::new();
        collect(entries, &mut paths);
        paths
    }

    #[test]
    fn parses_a_single_file_pr_without_a_directory_level() -> TestResult {
        let review = StackReview::parse(MINIMAL_REVIEW)?;
        assert_eq!(review.schema_version(), SCHEMA_VERSION);
        assert_eq!(review.stack().number, 137);
        assert_eq!(review.prs().len(), 1);

        let pr = review.pull_request("p1").ok_or_else(|| missing("p1"))?;
        assert_eq!(pr.number, 4821);
        assert_eq!(
            pr.file("README.md").map(|file| file.status),
            Some(FileStatus::Modified)
        );

        let tree = pr.directory_tree()?;
        assert_eq!(flatten(&tree.entries), vec!["file:README.md"]);

        let tour = StackTour::parse(MINIMAL_TOUR)?;
        let step = tour.step("s1").ok_or_else(|| missing("s1"))?;
        assert_eq!(
            step.note("p1", "README.md"),
            Some("Start with the only file.")
        );
        assert!(review.validate_tour(&tour).is_empty());
        Ok(())
    }

    #[test]
    fn payloads_round_trip_through_serialization() -> TestResult {
        let review = StackReview::parse(MULTI_REVIEW)?;
        assert_eq!(
            StackReview::parse(&serde_json::to_string(&review)?)?,
            review
        );

        let tour = StackTour::parse(MULTI_TOUR)?;
        assert_eq!(StackTour::parse(&serde_json::to_string(&tour)?)?, tour);
        Ok(())
    }

    #[test]
    fn shared_path_across_prs_keeps_notes_per_citation() -> TestResult {
        let review = StackReview::parse(MULTI_REVIEW)?;
        let tour = StackTour::parse(MULTI_TOUR)?;
        let step = tour.step("s2").ok_or_else(|| missing("s2"))?;
        let path = "crates/replay/src/transport.rs";

        assert_eq!(step.note("p1", path), Some("The queue side."));
        assert_eq!(step.note("p2", path), Some("The wiring side."));
        assert_eq!(step.note("p1", "crates/replay/src/batch.rs"), None);

        let p1 = review.pull_request("p1").ok_or_else(|| missing("p1"))?;
        let p2 = review.pull_request("p2").ok_or_else(|| missing("p2"))?;
        assert_eq!(
            p1.file(path).map(|file| file.overview.as_str()),
            Some("Submit becomes non-blocking.")
        );
        assert_eq!(
            p2.file(path).map(|file| file.overview.as_str()),
            Some("The same file, changed again.")
        );

        assert_eq!(
            flatten(&p1.directory_tree()?.entries),
            vec![
                "dir:crates",
                "dir:crates/replay",
                "dir:crates/replay/src",
                "file:crates/replay/src/batch.rs",
                "file:crates/replay/src/transport.rs",
            ]
        );

        let pair = SmartReview::parse(MULTI_REVIEW, MULTI_TOUR)?;
        assert_eq!(pair.review(), &review);
        assert_eq!(pair.tour(), &tour);
        assert!(pair.validate().is_empty());
        Ok(())
    }

    #[test]
    fn missing_directory_overview_is_rejected() -> TestResult {
        let json = mutate_review(MULTI_REVIEW, |value| {
            let overviews = pointer_mut(value, "/prs/0/dirOverviews")?
                .as_object_mut()
                .ok_or_else(|| missing("dirOverviews object"))?;
            if overviews.remove("crates/replay/src").is_none() {
                return Err(missing("fixture directory"));
            }
            Ok(())
        })?;

        let errors = review_errors(&json);
        assert!(errors.iter().any(|error| matches!(
            &error.kind,
            ValidationErrorKind::MissingDirectoryOverview { path }
                if path == "crates/replay/src"
        )));
        assert!(
            errors
                .iter()
                .any(|error| { error.location == "prs[0].dirOverviews[\"crates/replay/src\"]" })
        );
        Ok(())
    }

    #[test]
    fn unknown_directory_overview_is_rejected() -> TestResult {
        let json = mutate_review(MULTI_REVIEW, |value| {
            let overviews = pointer_mut(value, "/prs/0/dirOverviews")?
                .as_object_mut()
                .ok_or_else(|| missing("dirOverviews object"))?;
            let previous =
                overviews.insert("unused".to_owned(), Value::String("Dead prose.".to_owned()));
            assert!(previous.is_none());
            Ok(())
        })?;

        let errors = review_errors(&json);
        assert!(errors.iter().any(|error| matches!(
            &error.kind,
            ValidationErrorKind::UnknownDirectoryOverview { path } if path == "unused"
        )));
        Ok(())
    }

    #[test]
    fn duplicate_pr_identities_are_rejected() -> TestResult {
        let json = mutate_review(MULTI_REVIEW, |value| {
            *pointer_mut(value, "/prs/1/id")? = Value::String("p1".to_owned());
            *pointer_mut(value, "/prs/1/number")? = json!(5001);
            Ok(())
        })?;

        let errors = review_errors(&json);
        assert!(errors.iter().any(|error| matches!(
            &error.kind,
            ValidationErrorKind::DuplicatePrId { id } if id == "p1"
        )));
        assert!(errors.iter().any(|error| matches!(
            &error.kind,
            ValidationErrorKind::DuplicatePrNumber { number } if *number == 5001
        )));
        Ok(())
    }

    #[test]
    fn duplicate_file_path_is_rejected() -> TestResult {
        let json = mutate_review(MULTI_REVIEW, |value| {
            *pointer_mut(value, "/prs/0/files/1/path")? =
                Value::String("crates/replay/src/transport.rs".to_owned());
            Ok(())
        })?;

        let errors = review_errors(&json);
        assert!(errors.iter().any(|error| matches!(
            &error.kind,
            ValidationErrorKind::DuplicateFilePath { path }
                if path == "crates/replay/src/transport.rs"
        )));
        Ok(())
    }

    #[test]
    fn relative_path_deserialization_validates() -> TestResult {
        let cases = [
            ("", PathError::Empty),
            ("/root.rs", PathError::Absolute),
            ("../escape.rs", PathError::ParentDirectory),
            ("./local.rs", PathError::CurrentDirectory),
            ("dir//file.rs", PathError::EmptySegment),
            ("dir/", PathError::TrailingSlash),
            ("dir\\file.rs", PathError::Backslash),
            ("C:/file.rs", PathError::WindowsPrefix),
            ("C:file.rs", PathError::WindowsPrefix),
            ("z:relative", PathError::WindowsPrefix),
            ("a/./b.rs", PathError::CurrentDirectory),
            ("a/../b.rs", PathError::ParentDirectory),
        ];

        for (path, expected) in cases {
            assert_eq!(RelPath::parse(path), Err(expected));
            match serde_json::from_str::<RelPath>(&serde_json::to_string(path)?) {
                Err(error) => assert!(
                    error.to_string().contains(&expected.to_string()),
                    "path {path:?} did not report {expected:?}: {error}"
                ),
                Ok(_) => panic!("path {path:?} deserialized without validation"),
            }
        }

        assert_eq!(
            serde_json::from_str::<RelPath>("\"src/lib.rs\"")?,
            RelPath::parse("src/lib.rs")?
        );
        Ok(())
    }

    #[test]
    fn strict_paths_reject_what_zed_normalizes() -> TestResult {
        let cases = [
            ("a/./b.rs", "a/b.rs", PathError::CurrentDirectory),
            ("a/../b.rs", "b.rs", PathError::ParentDirectory),
            ("dir//file.rs", "dir/file.rs", PathError::EmptySegment),
            ("dir/", "dir", PathError::TrailingSlash),
            ("./local.rs", "local.rs", PathError::CurrentDirectory),
        ];

        for (input, normalized, expected) in cases {
            let zed_path = path::rel_path::RelPathBuf::try_from(input)?;
            assert_eq!(zed_path.as_rel_path().as_unix_str(), normalized);
            assert_eq!(RelPath::parse(input), Err(expected));
            assert_eq!(RelPath::parse(normalized)?.as_str(), normalized);
        }

        for accepted in [
            "a",
            ".gitignore",
            "a b/c",
            "a-b/c",
            "a.b/c",
            "a/b.c",
            "docs/Guide.md",
            "README.md",
            "über/x",
        ] {
            assert_eq!(
                RelPath::parse(accepted)?.as_str(),
                accepted,
                "accepted path changed identity"
            );
        }
        Ok(())
    }

    #[test]
    fn payload_parsing_rejects_unsafe_paths() -> TestResult {
        let json = mutate_review(MULTI_REVIEW, |value| {
            *pointer_mut(value, "/prs/0/files/0/path")? = Value::String("../escape.rs".to_owned());
            Ok(())
        })?;

        match StackReview::parse(&json) {
            Err(ParseError::Json(error)) => {
                assert!(error.to_string().contains("parent directory"));
            }
            Ok(_) => panic!("expected unsafe path rejection"),
            Err(error) => panic!("expected unsafe path rejection, got {error}"),
        }
        Ok(())
    }

    #[test]
    fn commit_shas_must_be_full_length() -> TestResult {
        for length in [7usize, 39, 41, 63] {
            let sha = "a".repeat(length);
            let json = mutate_review(MULTI_REVIEW, |value| {
                *pointer_mut(value, "/prs/0/baseSha")? = Value::String(sha.clone());
                *pointer_mut(value, "/prs/0/reviewedSha")? = Value::String(sha.clone());
                Ok(())
            })?;
            let errors = review_errors(&json);
            let invalid_count = errors
                .iter()
                .filter(|error| matches!(&error.kind, ValidationErrorKind::InvalidSha { .. }))
                .count();
            assert_eq!(invalid_count, 2, "length {length} was not rejected");
        }

        let non_hex = "g".repeat(40);
        let json = mutate_review(MULTI_REVIEW, |value| {
            *pointer_mut(value, "/prs/0/baseSha")? = Value::String(non_hex.clone());
            Ok(())
        })?;
        let errors = review_errors(&json);
        assert!(
            errors
                .iter()
                .any(|error| matches!(&error.kind, ValidationErrorKind::InvalidSha { .. }))
        );

        for sha in ["a".repeat(40), "b".repeat(64)] {
            let json = mutate_review(MULTI_REVIEW, |value| {
                *pointer_mut(value, "/prs/0/baseSha")? = Value::String(sha.clone());
                *pointer_mut(value, "/prs/0/reviewedSha")? = Value::String(sha.clone());
                Ok(())
            })?;
            let review = StackReview::parse(&json)?;
            assert_eq!(review.prs()[0].base_sha, sha);
            assert_eq!(review.prs()[0].reviewed_sha, sha);
        }
        Ok(())
    }

    #[test]
    fn file_directory_collisions_are_rejected() -> TestResult {
        let json = mutate_review(MULTI_REVIEW, |value| {
            pointer_mut(value, "/prs/0/files")?
                .as_array_mut()
                .ok_or_else(|| missing("files array"))?
                .push(json!({
                    "path": "crates/replay",
                    "status": "A",
                    "overview": "Conflicting path."
                }));
            Ok(())
        })?;

        let errors = review_errors(&json);
        assert!(errors.iter().any(|error| matches!(
            &error.kind,
            ValidationErrorKind::FileDirectoryConflict { path } if path == "crates/replay"
        )));
        Ok(())
    }

    #[test]
    fn empty_prose_is_rejected() -> TestResult {
        let json = mutate_review(MULTI_REVIEW, |value| {
            *pointer_mut(value, "/prs/0/overview")? = Value::String("   ".to_owned());
            *pointer_mut(value, "/prs/0/files/0/overview")? = Value::String(String::new());
            Ok(())
        })?;

        let errors = review_errors(&json);
        assert!(errors.iter().any(|error| {
            error.location == "prs[0].overview" && error.kind == ValidationErrorKind::EmptyValue
        }));
        assert!(errors.iter().any(|error| {
            error.location == "prs[0].files[0].overview"
                && error.kind == ValidationErrorKind::EmptyValue
        }));
        Ok(())
    }

    #[test]
    fn mutable_refs_and_reviewed_shas_are_validated_separately() -> TestResult {
        let json = mutate_review(MULTI_REVIEW, |value| {
            *pointer_mut(value, "/prs/0/baseRef")? = Value::String("bad ref".to_owned());
            *pointer_mut(value, "/prs/0/headRef")? = Value::String("review/queue".to_owned());
            *pointer_mut(value, "/prs/0/baseSha")? =
                Value::String("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".to_owned());
            *pointer_mut(value, "/prs/0/reviewedSha")? = Value::String("review/queue".to_owned());
            Ok(())
        })?;

        let errors = review_errors(&json);
        assert!(errors.iter().any(|error| matches!(
            &error.kind,
            ValidationErrorKind::InvalidRef { value } if value == "bad ref"
        )));
        assert!(errors.iter().any(|error| matches!(
            &error.kind,
            ValidationErrorKind::InvalidSha { value } if value == "review/queue"
        )));
        assert!(!errors.iter().any(|error| {
            error.location == "prs[0].baseRef" && error.kind == ValidationErrorKind::EmptyValue
        }));
        Ok(())
    }

    #[test]
    fn invalid_remote_is_rejected() -> TestResult {
        for invalid in [
            "https://github.com/example/replay",
            "git@github.com:example/replay",
            "github.com/example/replay?tab=files",
            "github.com/example/replay#readme",
            "github.com\\example\\replay",
            "github.com/example",
            "github.com/example/replay/extra",
        ] {
            let json = mutate_review(MULTI_REVIEW, |value| {
                *pointer_mut(value, "/stack/remote")? = Value::String(invalid.to_owned());
                Ok(())
            })?;

            let errors = review_errors(&json);
            assert!(
                errors.iter().any(|error| matches!(
                    &error.kind,
                    ValidationErrorKind::InvalidRemote { remote } if remote == invalid
                )),
                "remote {invalid:?} was accepted: {errors:?}"
            );
        }
        Ok(())
    }

    #[test]
    fn unsupported_schema_version_is_rejected() -> TestResult {
        let json = mutate_review(MULTI_REVIEW, |value| {
            *pointer_mut(value, "/schemaVersion")? = json!(2);
            Ok(())
        })?;

        let errors = review_errors(&json);
        assert!(errors.iter().any(|error| matches!(
            &error.kind,
            ValidationErrorKind::UnsupportedSchemaVersion { found: 2, .. }
        )));
        Ok(())
    }

    #[test]
    fn malformed_json_is_rejected() {
        match StackReview::parse("{") {
            Err(ParseError::Json(_)) => {}
            Ok(_) => panic!("expected a JSON error"),
            Err(error) => panic!("expected a JSON error, got {error}"),
        }
    }

    #[test]
    fn unknown_fields_are_rejected() -> TestResult {
        let json = mutate_review(MINIMAL_REVIEW, |value| {
            let previous = pointer_mut(value, "/prs/0/files/0")?
                .as_object_mut()
                .ok_or_else(|| missing("file object"))?
                .insert("hunks".to_owned(), json!([]));
            assert!(previous.is_none());
            Ok(())
        })?;

        match StackReview::parse(&json) {
            Err(ParseError::Json(error)) => {
                assert!(error.to_string().contains("unknown field"));
            }
            Ok(_) => panic!("expected unknown-field rejection"),
            Err(error) => panic!("expected unknown-field rejection, got {error}"),
        }
        Ok(())
    }

    #[test]
    fn direct_deserialization_is_validated() -> TestResult {
        let json = mutate_review(MULTI_REVIEW, |value| {
            *pointer_mut(value, "/schemaVersion")? = json!(2);
            Ok(())
        })?;

        match serde_json::from_str::<StackReview>(&json) {
            Err(error) => {
                assert!(error.to_string().contains("unsupported schema version"));
            }
            Ok(_) => panic!("expected deserialization to validate the schema version"),
        }

        let json = mutate_review(MINIMAL_REVIEW, |value| {
            let previous = pointer_mut(value, "/stack")?
                .as_object_mut()
                .ok_or_else(|| missing("stack object"))?
                .insert("unexpected".to_owned(), json!(true));
            assert!(previous.is_none());
            Ok(())
        })?;
        match StackReview::parse(&json) {
            Err(ParseError::Json(error)) => {
                assert!(error.to_string().contains("unknown field"));
            }
            Ok(_) => panic!("expected unknown-field rejection"),
            Err(error) => panic!("expected unknown-field rejection, got {error}"),
        }
        Ok(())
    }

    #[test]
    fn tour_citations_must_reference_review_content() -> TestResult {
        let unknown_file = mutate_tour(MULTI_TOUR, |value| {
            *pointer_mut(value, "/steps/1/files/0/path")? =
                Value::String("crates/replay/src/missing.rs".to_owned());
            Ok(())
        })?;
        let errors = cross_errors(MULTI_REVIEW, &unknown_file);
        assert!(errors.iter().any(|error| matches!(
            &error.kind,
            ValidationErrorKind::UnknownFileReference { pr, path }
                if pr == "p1" && path == "crates/replay/src/missing.rs"
        )));

        let unknown_pr = mutate_tour(MULTI_TOUR, |value| {
            *pointer_mut(value, "/steps/1/pr")? = Value::String("p9".to_owned());
            Ok(())
        })?;
        let errors = cross_errors(MULTI_REVIEW, &unknown_pr);
        assert!(errors.iter().any(|error| matches!(
            &error.kind,
            ValidationErrorKind::UnknownPrReference { id } if id == "p9"
        )));
        Ok(())
    }

    #[test]
    fn every_citation_requires_a_note() -> TestResult {
        let json = mutate_tour(MULTI_TOUR, |value| {
            *pointer_mut(value, "/steps/1/files/0/note")? = Value::String("   ".to_owned());
            Ok(())
        })?;

        let errors = tour_errors(&json);
        assert!(errors.iter().any(|error| {
            error.location == "steps[1].files[0].note"
                && error.kind == ValidationErrorKind::EmptyValue
        }));
        Ok(())
    }

    #[test]
    fn duplicate_citations_and_step_ids_are_rejected() -> TestResult {
        let duplicate_citation = mutate_tour(MULTI_TOUR, |value| {
            *pointer_mut(value, "/steps/1/files/1/pr")? = Value::String("p1".to_owned());
            Ok(())
        })?;
        let errors = tour_errors(&duplicate_citation);
        assert!(errors.iter().any(|error| matches!(
            &error.kind,
            ValidationErrorKind::DuplicateCitation { pr, path }
                if pr == "p1" && path == "crates/replay/src/transport.rs"
        )));

        let duplicate_step = mutate_tour(MULTI_TOUR, |value| {
            *pointer_mut(value, "/steps/1/id")? = Value::String("s1".to_owned());
            Ok(())
        })?;
        let errors = tour_errors(&duplicate_step);
        assert!(errors.iter().any(|error| matches!(
            &error.kind,
            ValidationErrorKind::DuplicateStepId { id } if id == "s1"
        )));
        Ok(())
    }

    #[test]
    fn tour_groups_must_stay_contiguous() -> TestResult {
        let json = mutate_tour(MULTI_TOUR, |value| {
            pointer_mut(value, "/steps")?
                .as_array_mut()
                .ok_or_else(|| missing("steps array"))?
                .push(json!({
                    "id": "s3",
                    "group": "Overview",
                    "label": "Again",
                    "title": "Back to the overview",
                    "min": 1,
                    "prose": ["Returns to an earlier group."]
                }));
            Ok(())
        })?;

        let errors = tour_errors(&json);
        assert!(errors.iter().any(|error| matches!(
            &error.kind,
            ValidationErrorKind::NonContiguousGroup { group } if group == "Overview"
        )));
        Ok(())
    }

    #[test]
    fn tour_stack_number_must_match_the_review() -> TestResult {
        let json = mutate_tour(MULTI_TOUR, |value| {
            *pointer_mut(value, "/stack")? = json!(999);
            Ok(())
        })?;

        let errors = cross_errors(MULTI_REVIEW, &json);
        assert!(errors.iter().any(|error| matches!(
            &error.kind,
            ValidationErrorKind::StackNumberMismatch {
                review: 200,
                tour: 999
            }
        )));
        Ok(())
    }

    #[test]
    fn directory_tree_rejects_manual_duplicate_paths() -> TestResult {
        let review = StackReview::parse(MULTI_REVIEW)?;
        let mut pr = review.prs()[0].clone();
        let duplicate = pr.files[0].clone();
        pr.files.push(duplicate);

        match pr.directory_tree() {
            Err(error) => assert!(matches!(
                &error.kind,
                ValidationErrorKind::DuplicateFilePath { path }
                    if path == "crates/replay/src/transport.rs"
            )),
            Ok(_) => panic!("expected directory_tree to reject duplicate paths"),
        }
        Ok(())
    }

    #[test]
    fn directory_tree_is_deterministic_and_case_insensitive() -> TestResult {
        let review = StackReview::parse(ORDER_REVIEW)?;
        let pr = review.pull_request("p1").ok_or_else(|| missing("p1"))?;
        let tree = pr.directory_tree()?;

        assert_eq!(
            flatten(&tree.entries),
            vec![
                "dir:docs",
                "file:docs/apple.md",
                "file:docs/Guide.md",
                "file:README.md",
                "dir:src",
                "file:src/a.rs",
                "file:src/b.rs",
                "dir:src/lib",
                "file:src/lib/z.rs",
                "file:Zed.toml",
            ]
        );
        assert_eq!(tree, pr.directory_tree()?);

        assert_eq!(compare_names("A.md", "a.md"), Ordering::Less);
        assert_eq!(compare_names("a.md", "A.md"), Ordering::Greater);
        assert_eq!(compare_names("apple", "Guide"), Ordering::Less);
        assert_eq!(compare_names("same", "same"), Ordering::Equal);
        Ok(())
    }

    #[test]
    fn validated_constructors_reject_invalid_parts() -> TestResult {
        let review = StackReview::parse(MINIMAL_REVIEW)?;
        let tour = StackTour::parse(MINIMAL_TOUR)?;

        let rebuilt_review = StackReview::new(review.stack().clone(), review.prs().to_vec())?;
        assert_eq!(rebuilt_review, review);
        let rebuilt_tour = StackTour::new(tour.stack(), tour.steps().to_vec())?;
        assert_eq!(rebuilt_tour, tour);
        let pair = SmartReview::new(rebuilt_review, rebuilt_tour)?;
        assert_eq!(pair.review(), &review);
        assert_eq!(pair.tour(), &tour);

        let mut broken_pr = review.prs()[0].clone();
        broken_pr.overview = "  ".to_owned();
        assert!(StackReview::new(review.stack().clone(), vec![broken_pr]).is_err());

        let mut broken_step = tour.steps()[0].clone();
        broken_step.id.clear();
        assert!(StackTour::new(tour.stack(), vec![broken_step]).is_err());
        Ok(())
    }

    #[test]
    fn relative_paths_expose_components_and_ancestors() -> TestResult {
        let path = RelPath::parse("crates/replay/src/transport.rs")?;
        assert_eq!(path.file_name(), "transport.rs");
        assert_eq!(path.parent(), Some("crates/replay/src"));
        assert_eq!(
            path.ancestors().collect::<Vec<_>>(),
            vec!["crates", "crates/replay", "crates/replay/src"]
        );
        assert_eq!(
            path.components().collect::<Vec<_>>(),
            vec!["crates", "replay", "src", "transport.rs"]
        );

        assert_eq!(RelPath::parse("README.md")?.parent(), None);
        match RelPath::parse("a/..") {
            Err(PathError::ParentDirectory) => {}
            Err(error) => panic!("unexpected path error: {error}"),
            Ok(_) => panic!("expected a parent-directory error"),
        }
        Ok(())
    }

    #[test]
    fn relative_path_ancestors_and_parent_are_shortest_first() -> TestResult {
        let path = RelPath::parse("a/b/c/d.rs")?;
        assert_eq!(path.file_name(), "d.rs");
        assert_eq!(path.parent(), Some("a/b/c"));
        assert_eq!(
            path.ancestors().collect::<Vec<_>>(),
            vec!["a", "a/b", "a/b/c"]
        );
        assert_eq!(
            path.components().collect::<Vec<_>>(),
            vec!["a", "b", "c", "d.rs"]
        );

        let path = RelPath::parse("a/b")?;
        assert_eq!(path.parent(), Some("a"));
        assert_eq!(path.ancestors().collect::<Vec<_>>(), vec!["a"]);

        let path = RelPath::parse("a")?;
        assert_eq!(path.file_name(), "a");
        assert_eq!(path.parent(), None);
        assert_eq!(path.ancestors().collect::<Vec<_>>(), Vec::<&str>::new());

        let path = RelPath::parse("über/x")?;
        assert_eq!(path.parent(), Some("über"));
        assert_eq!(path.ancestors().collect::<Vec<_>>(), vec!["über"]);
        Ok(())
    }

    #[test]
    fn relative_path_serde_round_trips_as_a_string() -> TestResult {
        let path = RelPath::parse("crates/replay/src/transport.rs")?;
        let serialized = serde_json::to_value(&path)?;
        assert_eq!(serialized, json!("crates/replay/src/transport.rs"));
        assert_eq!(serde_json::from_value::<RelPath>(serialized)?, path);

        let path = RelPath::parse("README.md")?;
        assert_eq!(serde_json::to_string(&path)?, "\"README.md\"");
        assert_eq!(serde_json::from_str::<RelPath>("\"README.md\"")?, path);
        Ok(())
    }

    #[test]
    fn relative_path_ordering_stays_lexicographic() -> TestResult {
        let ordered = ["a.b", "a/b", "a/b/c", "a/bc", "ab/c"]
            .into_iter()
            .map(RelPath::parse)
            .collect::<Result<Vec<_>, _>>()?;
        let mut sorted = ordered.clone();
        sorted.sort();
        assert_eq!(sorted, ordered);

        let mut overviews = BTreeMap::new();
        for path in ["a.b", "a/b", "a"] {
            overviews.insert(RelPath::parse(path)?, path);
        }
        assert_eq!(
            overviews.keys().map(RelPath::as_str).collect::<Vec<_>>(),
            vec!["a", "a.b", "a/b"]
        );
        assert_eq!(overviews.get("a"), Some(&"a"));
        assert_eq!(overviews.get("a.b"), Some(&"a.b"));
        assert_eq!(overviews.get("a/b"), Some(&"a/b"));
        Ok(())
    }
}
