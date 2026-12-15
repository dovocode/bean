//! Load declarations once, in dependency order, preserving source locations.
use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Clone, Copy)]
pub(crate) enum Kind {
    Program,
    Theory,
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
    check: impl FnOnce(&str, &dyn Fn(String) -> String) -> Result<T, String>,
) -> Result<T, String> {
    let canonical = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let mut visited = HashSet::new();
    let mut imported_files = Vec::new();
    let mut header_line: Option<String> = None;
    let mut body_lines = Vec::new();

    collect_imported_source(
        &canonical,
        kind,
        true,
        &mut visited,
        &mut imported_files,
        &mut header_line,
        &mut body_lines,
    )?;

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

    let hdr = header_line.unwrap_or_else(|| "program Main".to_string());
    let mut combined = String::new();
    combined.push_str(&hdr);
    combined.push('\n');
    for (_, _, text) in &body_lines {
        combined.push_str(text);
        combined.push('\n');
    }
    let locate = |error: String| {
        let Some(rest) = error.strip_prefix("line ") else {
            return error;
        };
        let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
        let Some(index) = rest[..digits]
            .parse::<usize>()
            .ok()
            .and_then(|n| n.checked_sub(2))
        else {
            return error;
        };
        let message = &rest[digits..];
        let Some((file, original, _)) = body_lines.get(index) else {
            return error;
        };
        let source = &imported_files[*file];
        if source == &canonical {
            format!("line {original}{message}")
        } else {
            format!("{}: line {original}{message}", source.display())
        }
    };
    check(&combined, &locate).map_err(locate)
}

fn collect_imported_source(
    path: &Path,
    kind: Kind,
    is_root: bool,
    visiting: &mut HashSet<PathBuf>,
    loaded: &mut Vec<PathBuf>,
    header_line: &mut Option<String>,
    out_lines: &mut Vec<(usize, usize, String)>,
) -> Result<(), String> {
    if loaded.iter().any(|p| p == path) {
        return Ok(());
    }
    if !visiting.insert(path.to_path_buf()) {
        return Err(format!("cyclic import involving '{}'", path.display()));
    }
    let raw = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let source = raw.strip_prefix('\u{feff}').unwrap_or(&raw);
    let base_dir = path.parent().unwrap_or_else(|| Path::new("."));

    let mut seen_header = false;
    let mut helper = false;
    let mut local_lines = Vec::new();
    for (idx, line) in source.lines().enumerate() {
        let stripped = match line.find('#') {
            Some(p) => &line[..p],
            None => line,
        }
        .trim();
        if stripped.is_empty() {
            continue;
        }
        // A helper file contributes a single data declaration. Never
        // interpret a path inside it as another import or an executable.
        if helper {
            if !line.starts_with("  ") {
                return Err(format!(
                    "{}:{}: expected an indented helper rule",
                    path.display(),
                    idx + 1
                ));
            }
            local_lines.push((idx + 1, format!("  {line}")));
            continue;
        }
        if !is_root && !seen_header && matches!(kind, Kind::Theory) && line.starts_with("helper ") {
            seen_header = true;
            helper = true;
            local_lines.push((idx + 1, format!("  {line}")));
            continue;
        }
        let is_header = match kind {
            Kind::Theory => line.starts_with("theory ") && stripped != "theory",
            Kind::Program => {
                stripped.starts_with("program ")
                    || stripped.starts_with("laws ")
                    || stripped.starts_with("proofs ")
            }
        };
        if !seen_header && matches!(kind, Kind::Theory) && !is_header {
            return Err(format!(
                "{}:{}: expected a theory header",
                path.display(),
                idx + 1
            ));
        }
        if !seen_header && is_header {
            seen_header = true;
            if is_root {
                *header_line = Some(stripped.to_string());
            }
            continue;
        }
        if let Some(rest) = stripped.strip_prefix("import ") {
            if matches!(kind, Kind::Theory)
                && (!local_lines.is_empty() || !line.starts_with("  import "))
            {
                return Err(format!(
                    "{}:{}: put theory imports directly under the header",
                    path.display(),
                    idx + 1
                ));
            }
            let trimmed = rest.trim();
            let rel = trimmed
                .strip_prefix('"')
                .and_then(|s| s.strip_suffix('"'))
                .ok_or_else(|| {
                    format!(
                        "{}:{}: expected `import \"path/to/file.bean\"`",
                        path.display(),
                        idx + 1
                    )
                })?;
            let target = base_dir.join(rel);
            let target_canon = fs::canonicalize(&target)
                .map_err(|e| format!("{}:{}: import '{}': {e}", path.display(), idx + 1, rel))?;
            collect_imported_source(
                &target_canon,
                kind,
                false,
                visiting,
                loaded,
                header_line,
                out_lines,
            )?;
            continue;
        }
        if matches!(kind, Kind::Theory)
            && local_lines.is_empty()
            && line.len() - line.trim_start().len() != 2
        {
            return Err(format!(
                "{}:{}: expected a declaration with two spaces",
                path.display(),
                idx + 1
            ));
        }
        local_lines.push((idx + 1, line.to_string()));
    }

    if matches!(kind, Kind::Theory) && !seen_header {
        return Err(format!("{}: missing theory header", path.display()));
    }
    visiting.remove(path);
    let file = loaded.len();
    loaded.push(path.to_path_buf());
    out_lines.extend(local_lines.into_iter().map(|(no, text)| (file, no, text)));
    Ok(())
}
