//! Load declarations once, in dependency order, preserving source locations.
use std::fs;
use std::io::ErrorKind;
use std::path::{Component, Path, PathBuf};

#[derive(Clone, Copy)]
pub(crate) enum Kind {
    Program,
    Theory,
}

pub(crate) struct SourceLine {
    pub file: Option<String>,
    pub line: usize,
}

impl SourceLine {
    pub fn local(line: usize) -> Self {
        Self { file: None, line }
    }

    pub fn split_diagnostic(message: &str) -> Option<(usize, &str)> {
        let rest = message.strip_prefix("line ")?;
        let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
        Some((rest[..digits].parse().ok()?, &rest[digits..]))
    }

    pub fn diagnostic(&self, message: &str) -> String {
        let prefix = self
            .file
            .as_ref()
            .map(|name| format!("{name}: "))
            .unwrap_or_default();
        format!("{prefix}line {}{message}", self.line)
    }
}

pub(crate) fn with_source<T>(
    path: &Path,
    kind: Kind,
    check: impl FnOnce(&str) -> Result<T, String>,
) -> Result<T, String> {
    with_locations(path, kind, |source, _| check(source))
}

pub(crate) fn with_locations<T>(
    path: &Path,
    kind: Kind,
    check: impl FnOnce(&str, &dyn Fn(usize) -> SourceLine) -> Result<T, String>,
) -> Result<T, String> {
    let canonical = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let root_dir = canonical
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .to_path_buf();
    let mut collector = Collector {
        kind,
        root_dir,
        import_chain: Vec::new(),
        loaded: Vec::new(),
        header_line: None,
        body_lines: Vec::new(),
    };

    collector.collect(&canonical, true)?;

    let imported_files = collector.loaded;
    let body_lines = collector.body_lines;

    // A sibling law file must be part of the proof being checked.
    if let Some(fname) = canonical.file_name().and_then(|s| s.to_str()) {
        if fname.eq_ignore_ascii_case("proof.bean") {
            if let Some(parent) = canonical.parent() {
                for candidate in ["LAWS.bean", "laws.bean"] {
                    let laws_path = parent.join(candidate);
                    if laws_path.exists() {
                        let laws_canon =
                            fs::canonicalize(&laws_path).unwrap_or_else(|_| laws_path.clone());
                        if !imported_files.iter().any(|p| p == &laws_canon) {
                            return Err(format!(
                                "{}: sits beside '{}' without importing it; add `import \"{candidate}\"` so every law is verified",
                                path.display(),
                                laws_path.display()
                            ));
                        }
                    }
                }
            }
        }
    }

    let (header_orig_line, hdr) = collector
        .header_line
        .unwrap_or_else(|| (1, "program Main".to_string()));
    let mut combined = String::new();
    combined.push_str(&hdr);
    combined.push('\n');
    for (_, _, text) in &body_lines {
        combined.push_str(text);
        combined.push('\n');
    }
    let locate = |line: usize| {
        if line == 1 {
            return SourceLine::local(header_orig_line);
        }
        let Some((file, original, _)) = line.checked_sub(2).and_then(|i| body_lines.get(i)) else {
            return SourceLine::local(line);
        };
        let path = &imported_files[*file];
        SourceLine {
            file: (path != &canonical).then(|| path.display().to_string()),
            line: *original,
        }
    };
    check(&combined, &locate).map_err(|error| match SourceLine::split_diagnostic(&error) {
        Some((line, message)) => locate(line).diagnostic(message),
        None => error,
    })
}

struct Collector {
    kind: Kind,
    root_dir: PathBuf,
    import_chain: Vec<(PathBuf, usize)>,
    loaded: Vec<PathBuf>,
    header_line: Option<(usize, String)>,
    body_lines: Vec<(usize, usize, String)>,
}

impl Collector {
    fn collect(&mut self, path: &Path, is_root: bool) -> Result<(), String> {
        if self.loaded.iter().any(|p| p == path) {
            return Ok(());
        }
        let raw = fs::read_to_string(path).map_err(|e| {
            if self.import_chain.is_empty() {
                format!("{}: {e}", path.display())
            } else {
                format!(
                    "{}: {e} (imported via {})",
                    path.display(),
                    format_chain(&self.import_chain)
                )
            }
        })?;
        let source = raw.strip_prefix('\u{feff}').unwrap_or(&raw);
        let base_dir = path.parent().unwrap_or_else(|| Path::new("."));

        let mut seen_header = false;
        let mut helper = false;
        let mut local_lines = Vec::new();
        for (idx, line) in source.lines().enumerate() {
            let line_no = idx + 1;
            let stripped = crate::text::before_comment(line).trim();
            if stripped.is_empty() {
                continue;
            }
            // A helper file contributes a single data declaration. Never
            // interpret a path inside it as another import or an executable.
            if helper {
                if !line.starts_with("  ") {
                    return Err(format!(
                        "{}:{line_no}: expected an indented helper rule",
                        path.display(),
                    ));
                }
                local_lines.push((line_no, format!("  {line}")));
                continue;
            }
            if !is_root
                && !seen_header
                && matches!(self.kind, Kind::Theory)
                && line.starts_with("helper ")
            {
                seen_header = true;
                helper = true;
                local_lines.push((line_no, format!("  {line}")));
                continue;
            }
            let is_header = match self.kind {
                Kind::Theory => line.starts_with("theory ") && stripped != "theory",
                Kind::Program => {
                    stripped.starts_with("program ")
                        || stripped.starts_with("laws ")
                        || stripped.starts_with("proofs ")
                }
            };
            if !seen_header && matches!(self.kind, Kind::Theory) && !is_header {
                return Err(format!(
                    "{}:{line_no}: expected a theory header",
                    path.display(),
                ));
            }
            if !seen_header && is_header {
                seen_header = true;
                if is_root {
                    self.header_line = Some((line_no, stripped.to_string()));
                }
                continue;
            }
            if let Some(rest) = stripped
                .strip_prefix("import")
                .filter(|r| r.is_empty() || r.starts_with(char::is_whitespace))
            {
                if matches!(self.kind, Kind::Theory)
                    && (!local_lines.is_empty()
                        || (!line.starts_with("  import ") && line.trim_end() != "  import"))
                {
                    return Err(format!(
                        "{}:{line_no}: put theory imports directly under the header",
                        path.display(),
                    ));
                }
                let trimmed = rest.trim();
                let rel = trimmed
                    .strip_prefix('"')
                    .and_then(|s| s.strip_suffix('"'))
                    .filter(|s| !s.contains('"'))
                    .ok_or_else(|| {
                        format!(
                            "{}:{line_no}: expected `import \"path/to/file.bean\"`",
                            path.display(),
                        )
                    })?;
                if rel.is_empty() {
                    return Err(format!(
                        "{}:{line_no}: empty import path; expected `import \"path/to/file.bean\"`",
                        path.display(),
                    ));
                }
                let target = base_dir.join(rel);
                let target_canon = match canonical_import(base_dir, Path::new(rel)) {
                    Ok(canon) => canon,
                    Err(err) => {
                        return Err(self.missing_or_unreadable_error(
                            path, line_no, rel, base_dir, &target, &err,
                        ));
                    }
                };
                if target_canon.is_dir() {
                    return Err(self.directory_import_error(
                        path,
                        line_no,
                        rel,
                        base_dir,
                        &target_canon,
                    ));
                }
                if self.is_active(&target_canon, path) {
                    return Err(self.cycle_error(path, line_no, &target_canon));
                }
                self.import_chain.push((path.to_path_buf(), line_no));
                let result = self.collect(&target_canon, false);
                self.import_chain.pop();
                result?;
                continue;
            }
            if matches!(self.kind, Kind::Theory)
                && local_lines.is_empty()
                && line.len() - line.trim_start().len() != 2
            {
                return Err(format!(
                    "{}:{line_no}: expected a declaration with two spaces",
                    path.display(),
                ));
            }
            local_lines.push((line_no, line.to_string()));
        }

        if matches!(self.kind, Kind::Theory) && !seen_header {
            return Err(format!("{}: missing theory header", path.display()));
        }
        let file = self.loaded.len();
        self.loaded.push(path.to_path_buf());
        self.body_lines
            .extend(local_lines.into_iter().map(|(no, text)| (file, no, text)));
        Ok(())
    }

    fn is_active(&self, candidate: &Path, importer: &Path) -> bool {
        candidate == importer || self.import_chain.iter().any(|(p, _)| p == candidate)
    }

    fn cycle_error(&self, path: &Path, line_no: usize, target: &Path) -> String {
        let mut parts: Vec<String> = self
            .import_chain
            .iter()
            .map(|(p, line)| format!("{}:{line}", p.display()))
            .collect();
        parts.push(format!("{}:{line_no}", path.display()));
        parts.push(target.display().to_string());
        format!(
            "cyclic import: {} (remove one import in this cycle or move shared declarations into a separate file)",
            parts.join(" -> ")
        )
    }

    fn missing_or_unreadable_error(
        &self,
        path: &Path,
        line_no: usize,
        rel: &str,
        base_dir: &Path,
        target: &Path,
        err: &std::io::Error,
    ) -> String {
        let resolved = normalize_path(target);
        let via = if self.import_chain.is_empty() {
            String::new()
        } else {
            format!("; imported via {}", format_chain(&self.import_chain))
        };
        if err.kind() != ErrorKind::NotFound {
            return format!(
                "{}:{line_no}: cannot open import \"{rel}\" (resolved to '{}'{via}): {err}",
                path.display(),
                resolved.display(),
            );
        }
        let relative_note = if Path::new(rel).is_absolute() {
            String::new()
        } else {
            format!("; imports resolve relative to '{}'", base_dir.display())
        };
        let guidance = match self.suggest_import_path(rel, base_dir, path) {
            Some(suggestion) => format!("did you mean `import \"{suggestion}\"`?"),
            None => format!("check the path or create '{}'", resolved.display()),
        };
        format!(
            "{}:{line_no}: cannot find import \"{rel}\" (looked for '{}'{via}){relative_note}; {guidance}",
            path.display(),
            resolved.display(),
        )
    }

    fn directory_import_error(
        &self,
        path: &Path,
        line_no: usize,
        rel: &str,
        base_dir: &Path,
        dir: &Path,
    ) -> String {
        let via = if self.import_chain.is_empty() {
            String::new()
        } else {
            format!(" (imported via {})", format_chain(&self.import_chain))
        };
        let guidance = match self.suggest_import_path(rel, base_dir, path) {
            Some(suggestion) => format!("did you mean `import \"{suggestion}\"`?"),
            None => "expected a .bean file path".to_string(),
        };
        format!(
            "{}:{line_no}: import \"{rel}\" resolves to directory '{}'{via}; {guidance}",
            path.display(),
            dir.display(),
        )
    }

    fn suggest_import_path(&self, rel: &str, base_dir: &Path, importer: &Path) -> Option<String> {
        if rel == "."
            || rel == ".."
            || rel.ends_with('/')
            || rel.ends_with("/.")
            || rel.ends_with("/..")
        {
            return None;
        }
        self.find_candidate_in(base_dir, rel, base_dir, importer)
            .or_else(|| {
                (!Path::new(rel).is_absolute() && self.root_dir != base_dir)
                    .then(|| self.find_candidate_in(&self.root_dir, rel, base_dir, importer))
                    .flatten()
            })
    }

    fn find_candidate_in(
        &self,
        search_dir: &Path,
        rel: &str,
        base_dir: &Path,
        importer: &Path,
    ) -> Option<String> {
        if search_dir != base_dir {
            if let Some(suggestion) =
                self.valid_suggestion(&search_dir.join(rel), base_dir, importer)
            {
                return Some(suggestion);
            }
        }
        if !rel.ends_with(".bean") {
            if let Some(suggestion) =
                self.valid_suggestion(&search_dir.join(format!("{rel}.bean")), base_dir, importer)
            {
                return Some(suggestion);
            }
        }
        let resolved = normalize_path(&search_dir.join(rel));
        let parent = resolved.parent()?;
        let wanted = resolved.file_name()?.to_str()?;
        let wanted_with_ext = (!wanted.ends_with(".bean")).then(|| format!("{wanted}.bean"));
        let Ok(entries) = fs::read_dir(parent) else {
            return None;
        };
        let mut names: Vec<(String, PathBuf)> = entries
            .filter_map(Result::ok)
            .filter_map(|entry| {
                let name = entry.file_name().into_string().ok()?;
                Some((name, entry.path()))
            })
            .collect();
        names.sort_by(|a, b| a.0.cmp(&b.0));
        for (name, candidate) in names {
            let matches_name = name.eq_ignore_ascii_case(wanted)
                || wanted_with_ext
                    .as_deref()
                    .is_some_and(|with_ext| name.eq_ignore_ascii_case(with_ext));
            if matches_name {
                if let Some(suggestion) = self.valid_suggestion(&candidate, base_dir, importer) {
                    return Some(suggestion);
                }
            }
        }
        None
    }

    fn valid_suggestion(
        &self,
        candidate: &Path,
        base_dir: &Path,
        importer: &Path,
    ) -> Option<String> {
        if !candidate.is_file() {
            return None;
        }
        let canon = fs::canonicalize(candidate).ok()?;
        if self.is_active(&canon, importer) {
            return None;
        }
        relative_import_path(base_dir, &canon)
    }
}

// A case-insensitive volume can resolve an import that fails on Linux.
// Check each written component before following symlinks to its destination.
fn canonical_import(base: &Path, relative: &Path) -> std::io::Result<PathBuf> {
    let target = fs::canonicalize(base.join(relative))?;
    let mut parent = base.to_path_buf();
    for component in relative.components() {
        if let Component::Normal(wanted) = component {
            let mut found = false;
            for entry in fs::read_dir(&parent)? {
                if entry?.file_name() == wanted {
                    found = true;
                    break;
                }
            }
            if !found {
                return Err(ErrorKind::NotFound.into());
            }
        }
        parent.push(component);
    }
    Ok(target)
}

fn format_chain(chain: &[(PathBuf, usize)]) -> String {
    chain
        .iter()
        .map(|(p, line)| format!("{}:{line}", p.display()))
        .collect::<Vec<_>>()
        .join(" -> ")
}

fn normalize_path(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::Prefix(prefix) => out.push(prefix.as_os_str()),
            Component::RootDir => out.push(comp.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                if matches!(out.components().next_back(), Some(Component::Normal(_))) {
                    out.pop();
                } else if !out.has_root() {
                    out.push(comp.as_os_str());
                }
            }
            Component::Normal(part) => out.push(part),
        }
    }
    out
}

fn relative_import_path(from_dir: &Path, to_file: &Path) -> Option<String> {
    let from_comps: Vec<_> = from_dir.components().collect();
    let to_comps: Vec<_> = to_file.components().collect();
    let common = from_comps
        .iter()
        .zip(&to_comps)
        .take_while(|(a, b)| a == b)
        .count();
    if common == 0 {
        return Some(to_file.to_string_lossy().replace('\\', "/"));
    }
    let mut parts = Vec::new();
    for comp in &from_comps[common..] {
        if matches!(comp, Component::Normal(_)) {
            parts.push("..".to_string());
        }
    }
    for comp in &to_comps[common..] {
        if let Component::Normal(seg) = comp {
            parts.push(seg.to_string_lossy().into_owned());
        }
    }
    if parts.is_empty() {
        None
    } else {
        Some(parts.join("/"))
    }
}
