use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static NEXT_DIR: AtomicUsize = AtomicUsize::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(label: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "bean-import-paths-{label}-{}-{}",
            std::process::id(),
            NEXT_DIR.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&path).unwrap();
        Self { path }
    }

    fn write(&self, rel: &str, content: &str) -> PathBuf {
        let full = self.path.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&full, content).unwrap();
        fs::canonicalize(&full).unwrap()
    }

    fn mkdir(&self, rel: &str) -> PathBuf {
        let full = self.path.join(rel);
        fs::create_dir_all(&full).unwrap();
        fs::canonicalize(&full).unwrap()
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn run_bean(command: &str, file: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_bean"))
        .env("PATH", "")
        .arg(command)
        .arg(file)
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn theory_diamond_imports_deduplicate_and_preserve_source_locations() {
    let dir = TempDir::new("theory-diamond");
    let base = dir.write(
        "shared/base.bean",
        "\
# Shared theory declarations
theory Base

  tactic auto_prop
    search
      assumption
      both
      left
      right
      apply any fact

  # Line 13 is the law declaration below
  law base_identity
    for any ready: Prop
    given ok: ready
    then ready
    using auto_prop
",
    );
    dir.write(
        "sub/left.bean",
        "\
theory Left
  import \"../shared/base.bean\"

  law left_choice
    for any a: Prop
    for any b: Prop
    given ha: a
    then a or b
    using auto_prop
",
    );
    dir.write(
        "sub/right.bean",
        "\
theory Right
  import \"../shared/./base.bean\"

  law right_choice
    for any a: Prop
    for any b: Prop
    given hb: b
    then a or b
    using auto_prop
",
    );
    let main = dir.write(
        "main.bean",
        "\
theory Main
  import \"sub/left.bean\"
  import \"sub/right.bean\"

  law main_combines_both
    for any a: Prop
    for any b: Prop
    given ha: a
    given hb: b
    then a and b
    using auto_prop
",
    );

    let ok = run_bean("verdict", &main, &[]);
    let ok_stdout = String::from_utf8_lossy(&ok.stdout);
    let ok_stderr = String::from_utf8_lossy(&ok.stderr);
    assert!(ok.status.success(), "stderr: {ok_stderr}");
    assert!(ok_stdout.contains("verified 4 laws"), "stdout: {ok_stdout}");

    let report_ok = run_bean("verdict", &main, &["--all", "--offline"]);
    assert!(
        report_ok.status.success(),
        "{}",
        String::from_utf8_lossy(&report_ok.stderr)
    );
    assert!(
        String::from_utf8_lossy(&report_ok.stdout).contains("4 verified, 0 unverified, 0 disproved")
    );

    // Break the deeply imported law and confirm diagnostics point to base.bean: line 13.
    fs::write(
        &base,
        "\
# Shared theory declarations
theory Base

  tactic auto_prop
    search
      assumption
      both
      left
      right
      apply any fact

  # Line 13 is the law declaration below
  law base_identity
    for any ready: Prop
    then ready
    using auto_prop
",
    )
    .unwrap();

    let broken = run_bean("verdict", &main, &[]);
    assert!(!broken.status.success() && broken.stdout.is_empty());
    let broken_err = String::from_utf8_lossy(&broken.stderr);
    let expected_loc = format!("{}: line 13 (base_identity)", base.display());
    assert!(broken_err.contains(&expected_loc), "{broken_err}");

    let report_broken = run_bean("verdict", &main, &["--all", "--offline"]);
    let report_err = String::from_utf8_lossy(&report_broken.stderr);
    assert_eq!(report_broken.status.code(), Some(3), "{report_err}");
    assert!(
        report_err.contains(&format!("{}: line 16: law disproved", base.display())),
        "{report_err}"
    );
    assert!(
        report_err.contains("3 verified, 0 unverified, 1 disproved"),
        "{report_err}"
    );
}

#[test]
fn program_diamond_imports_deduplicate_and_preserve_source_locations() {
    let dir = TempDir::new("program-diamond");
    let core = dir.write(
        "core/math.bean",
        "\
# Core helper functions
program Math

  function double
    takes x: Int
    returns Int
    x + x
",
    );
    dir.write(
        "laws/left.bean",
        "\
laws Left Laws
  import \"../core/math.bean\"

  law double_zero
    double(0) == 0
",
    );
    dir.write(
        "laws/right.bean",
        "\
laws Right Laws
  import \"../core/./math.bean\"

  law double_commutes (for any x: Int)
    double(x) == x + x
",
    );
    let main = dir.write(
        "app/main.bean",
        "\
proofs Main Proofs
  import \"../laws/left.bean\"
  import \"../laws/right.bean\"
",
    );

    let ok = run_bean("verdict", &main, &[]);
    assert!(
        ok.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&ok.stderr)
    );

    // Introduce a parse error on line 6 of core/math.bean and verify the reported line.
    fs::write(
        &core,
        "\
# Core helper functions
program Math

  function double
    takes x: Int
    returns UnknownType
    x + x
",
    )
    .unwrap();
    let bad = run_bean("verdict", &main, &[]);
    assert!(!bad.status.success() && bad.stdout.is_empty());
    let bad_err = String::from_utf8_lossy(&bad.stderr);
    assert!(
        bad_err.contains(&format!("{}: line 6:", core.display())),
        "{bad_err}"
    );
}

#[test]
fn missing_nested_import_shows_chain_resolved_path_and_guidance() {
    let dir = TempDir::new("nested-missing");
    let deep = dir.write(
        "a/b/deep.bean",
        "\
# Deep helper
theory Deep

  # Missing file on line 5
  import \"missing.bean\"

  law deep_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    );
    let mid = dir.write(
        "a/mid.bean",
        "\
theory Mid
  import \"b/deep.bean\"

  law mid_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    );
    let main = dir.write(
        "main.bean",
        "\
# Entry file
theory Main
  import \"a/mid.bean\"

  law main_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    );

    let out = run_bean("verdict", &main, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    let err = String::from_utf8_lossy(&out.stderr);
    let expected_resolved = deep.parent().unwrap().join("missing.bean");
    let expected_chain = format!("{}:3 -> {}:2", main.display(), mid.display());

    assert!(
        err.contains(&format!("{}:5:", deep.display())),
        "missing importer location: {err}"
    );
    assert!(
        err.contains("cannot find import \"missing.bean\""),
        "missing import phrase: {err}"
    );
    assert!(
        err.contains(&expected_resolved.display().to_string()),
        "missing resolved path: {err}"
    );
    assert!(
        err.contains(&format!("imported via {expected_chain}")),
        "missing import chain: {err}"
    );
    assert!(
        err.contains(&format!(
            "imports resolve relative to '{}'",
            deep.parent().unwrap().display()
        )),
        "missing relative resolution explanation: {err}"
    );
    assert!(
        err.contains("check the path or create"),
        "missing repair guidance: {err}"
    );
}

#[test]
fn missing_nested_import_suggests_relative_extension_and_case_fixes() {
    let dir = TempDir::new("nested-suggestions");
    dir.write(
        "shared.bean",
        "\
theory Shared

  law shared_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    );
    dir.write(
        "sub/leaf.bean",
        "\
theory Leaf

  law leaf_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    );

    // 1. Nested file writes path relative to root ("shared.bean") instead of "../shared.bean".
    let mid = dir.write(
        "sub/mid.bean",
        "\
theory Mid
  import \"shared.bean\"

  law mid_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    );
    let main = dir.write(
        "main.bean",
        "\
theory Main
  import \"sub/mid.bean\"

  law main_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    );
    let out = run_bean("verdict", &main, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains(&format!("{}:2:", mid.display())), "{err}");
    assert!(
        err.contains(&format!("imported via {}:2", main.display())),
        "{err}"
    );
    assert!(
        err.contains("did you mean `import \"../shared.bean\"`?"),
        "{err}"
    );

    // 2. Nested file writes redundant subdir prefix ("sub/leaf.bean") instead of "leaf.bean".
    fs::write(
        &mid,
        "\
theory Mid
  import \"sub/leaf.bean\"

  law mid_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    )
    .unwrap();
    let out = run_bean("verdict", &main, &[]);
    assert!(!out.status.success());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains("did you mean `import \"leaf.bean\"`?"),
        "{err}"
    );

    // 3. Missing .bean extension ("leaf" -> "leaf.bean").
    fs::write(
        &mid,
        "\
theory Mid
  import \"leaf\"

  law mid_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    )
    .unwrap();
    let out = run_bean("verdict", &main, &[]);
    assert!(!out.status.success());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains("did you mean `import \"leaf.bean\"`?"),
        "{err}"
    );

    // 4. Case mismatch ("LEAF.bean" -> "leaf.bean").
    fs::write(
        &mid,
        "\
theory Mid
  import \"LEAF.bean\"

  law mid_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    )
    .unwrap();
    let out = run_bean("verdict", &main, &[]);
    assert!(!out.status.success());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains("did you mean `import \"leaf.bean\"`?"),
        "{err}"
    );
}

#[test]
fn directory_empty_and_program_broken_imports_are_actionable() {
    let dir = TempDir::new("broken-misc");
    let sub_dir = dir.mkdir("sub/nested");

    let mid = dir.write(
        "sub/mid.bean",
        "\
theory Mid
  import \"nested\"

  law mid_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    );
    let main = dir.write(
        "main.bean",
        "\
theory Main
  import \"sub/mid.bean\"

  law main_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    );
    let out = run_bean("verdict", &main, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains(&format!("{}:2:", mid.display())), "{err}");
    assert!(
        err.contains(&format!("resolves to directory '{}'", sub_dir.display())),
        "{err}"
    );
    assert!(
        err.contains(&format!("imported via {}:2", main.display())),
        "{err}"
    );
    assert!(err.contains("expected a .bean file path"), "{err}");

    // Empty import path.
    fs::write(
        &mid,
        "\
theory Mid
  import \"\"

  law mid_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    )
    .unwrap();
    let out = run_bean("verdict", &main, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains(&format!("{}:2:", mid.display())), "{err}");
    assert!(err.contains("empty import path"), "{err}");

    // Program (Kind::Program) broken nested import.
    let laws = dir.write(
        "prog/laws.bean",
        "\
laws Sample Laws
  import \"missing_app.bean\"

  law trivial
    1 == 1
",
    );
    let proofs = dir.write(
        "prog/proofs.bean",
        "\
proofs Sample Proofs
  import \"laws.bean\"
",
    );
    let out = run_bean("verdict", &proofs, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains(&format!("{}:2:", laws.display())), "{err}");
    assert!(
        err.contains("cannot find import \"missing_app.bean\""),
        "{err}"
    );
    assert!(
        err.contains(&format!("imported via {}:2", proofs.display())),
        "{err}"
    );
}

#[test]
fn cycle_errors_show_full_chain_with_file_and_import_line_numbers() {
    let dir = TempDir::new("cycles");

    // 1. Self-import (comment shifts import to line 3).
    let self_file = dir.write(
        "self_cycle.bean",
        "\
# Self-importing theory
theory SelfCycle
  import \"self_cycle.bean\"

  law ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    );
    let out = run_bean("verdict", &self_file, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains(&format!(
            "cyclic import: {}:3 -> {}",
            self_file.display(),
            self_file.display()
        )),
        "{err}"
    );

    // 2. Three-file cycle across directories with distinct import line numbers (3, 4, 5).
    let a = dir.write(
        "a.bean",
        "\
# File A
theory A
  import \"sub/b.bean\"

  law a_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    );
    let b = dir.write(
        "sub/b.bean",
        "\
# File B
# Extra comment
theory B
  import \"c.bean\"

  law b_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    );
    let c = dir.write(
        "sub/c.bean",
        "\
# File C
# Comment 2
# Comment 3
theory C
  import \"../a.bean\"

  law c_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    );
    let out = run_bean("verdict", &a, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains(&format!(
            "cyclic import: {}:3 -> {}:4 -> {}:5 -> {}",
            a.display(),
            b.display(),
            c.display(),
            a.display()
        )),
        "{err}"
    );

    // 3. Lasso cycle: entry -> x -> y -> x.
    let x = dir.write(
        "lasso/x.bean",
        "\
# X
theory X
  import \"y.bean\"

  law x_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    );
    let y = dir.write(
        "lasso/y.bean",
        "\
# Y
# pad
theory Y
  import \"x.bean\"

  law y_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    );
    let entry = dir.write(
        "entry.bean",
        "\
theory Entry
  import \"lasso/x.bean\"

  law entry_ok
    for any p: Prop
    given hp: p
    then p
    assumption
",
    );
    let out = run_bean("verdict", &entry, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains(&format!(
            "cyclic import: {}:2 -> {}:3 -> {}:4 -> {}",
            entry.display(),
            x.display(),
            y.display(),
            x.display()
        )),
        "{err}"
    );

    // 4. Program (Kind::Program) cycle.
    let p1 = dir.write(
        "prog_cycle/p1.bean",
        "\
program P1
  import \"p2.bean\"

  function f
    takes x: Int
    returns Int
    x
",
    );
    let p2 = dir.write(
        "prog_cycle/p2.bean",
        "\
# P2
program P2
  import \"p1.bean\"

  function g
    takes x: Int
    returns Int
    x
",
    );
    let out = run_bean("verdict", &p1, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains(&format!(
            "cyclic import: {}:2 -> {}:3 -> {}",
            p1.display(),
            p2.display(),
            p1.display()
        )),
        "{err}"
    );
}

#[test]
fn moving_a_project_rechecks_definitions_and_rejects_an_unchecked_dependency() {
    let dir = TempDir::new("relocated");
    dir.write(
        "original/shared/first.bean",
        include_str!("../examples/first_item.bean"),
    );
    dir.write(
        "original/shared/reader.bean",
        "theory Reader\n  import \"first.bean\"",
    );
    let entry = dir.write(
        "original/app.bean",
        "theory Library
  import \"shared/reader.bean\"

  law first_price
    then first Nat 0 (Pack.add 0 42 Pack.empty) is 42
    by definition",
    );
    assert!(run_bean("verdict", &entry, &[]).status.success());
    fs::rename(dir.path.join("original"), dir.path.join("moved")).unwrap();
    let moved = dir.path.join("moved/app.bean");
    let out = run_bean("verdict", &moved, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let dependency = dir.path.join("moved/shared/first.bean");
    let source = fs::read_to_string(&dependency).unwrap();
    for change in ["use sorry", "use by admit"] {
        fs::write(&dependency, source.replace("by definition", change)).unwrap();
        let out = run_bean("verdict", &moved, &[]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && error.contains("first.bean") && error.contains("not allowed"),
            "{error}"
        );
    }
}

#[test]
fn import_directories_must_use_the_same_case_on_every_platform() {
    let dir = TempDir::new("import-case");
    dir.write("shared/items.bean", "theory Items\n  law valid\n    then True\n    solve\n");
    for (name, valid) in [("Shared", false), ("shared", true)] {
        let main = dir.write("main.bean", &format!("theory Main\n  import \"{name}/items.bean\"\n"));
        let out = run_bean("verdict", &main, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.success(), valid, "{err}");
        if !valid {
            assert!(err.contains("cannot find import"), "{err}");
        }
    }
}
