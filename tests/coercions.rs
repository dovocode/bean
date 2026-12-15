mod common;

use common::bean;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

const EXAMPLE: &str = include_str!("../examples/coercions.bean");

const MONEY: &str = "
  data Cents : Type
    of (amount : Nat) : Cents

  data Tokens : Type
    of (count : Nat) : Tokens

  data Price : Type
    net (cents : Cents) : Price
    points (tokens : Tokens) : Price

  function cents_of_number
    takes n: Nat
    returns Cents
    Cents.of n

  function tokens_of_number
    takes n: Nat
    returns Tokens
    Tokens.of n

  function price_of_cents
    takes c: Cents
    returns Price
    Price.net c

  function price_of_tokens
    takes t: Tokens
    returns Price
    Price.points t

  function number_of_cents
    takes c: Cents
    returns Nat
    match c
      Cents.of n => n

  function same_number
    takes n: Nat
    returns Nat
    n

  function add_cents
    takes n: Nat
    takes c: Cents
    returns Cents
    c
";

const CHAIN: &str = "  coercion cents_of_number\n  coercion price_of_cents";

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn passes(command: &[&str], source: &str) -> String {
    let out = bean(command, source, &[]);
    assert!(out.status.success(), "{command:?}: {}", stderr(&out));
    stdout(&out)
}

// No mode may accept the theory or print a proof for it.
fn rejected(source: &str, expected: &str) {
    for command in [&["verdict"][..], &["emit", "bean"], &["emit", "lean"], &["emit", "rocq"]] {
        let out = bean(command, source, &[]);
        let why = stderr(&out);
        assert!(
            !out.status.success() && out.stdout.is_empty() && why.contains(expected),
            "{command:?}: {why}"
        );
    }
}

fn scratch(label: &str) -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "bean-coercions-{label}-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn replay(source: &str, saved: &str) -> Output {
    let dir = scratch("replay");
    let path = dir.join("saved.bean");
    std::fs::write(&path, saved).unwrap();
    let out = bean(&["replay"], source, &[path.to_str().unwrap()]);
    std::fs::remove_dir_all(dir).unwrap();
    out
}

fn theory(declarations: &str, law: &str) -> String {
    format!("theory Coercions\n{MONEY}\n{declarations}\n\n  law claim\n{law}\n")
}

fn claim_of(source: &str) -> String {
    let saved = passes(&["emit", "bean"], source);
    let line = saved.lines().find(|line| line.starts_with("    then ")).unwrap();
    line.trim().to_owned()
}

#[test]
fn example_checks_replays_and_exports_only_explicit_calls() {
    assert!(passes(&["verdict"], EXAMPLE).contains("ALL PROOFS CHECK (Bean verified 4 laws)"));
    let saved = passes(&["emit", "bean"], EXAMPLE);
    let lean = passes(&["emit", "lean"], EXAMPLE);
    let rocq = passes(&["emit", "rocq"], EXAMPLE);
    for output in [&saved, &lean, &rocq] {
        for word in ["converted", "coercion ", "Coercion ", "↑"] {
            assert!(!output.contains(word), "{word}:\n{output}");
        }
        assert!(output.contains("price_of_cents (") && output.contains("cents_of_number 5)"), "{output}");
    }
    let out = replay(EXAMPLE, &saved);
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(stdout(&out).contains("ALL PROOFS CHECK (replayed 4 laws)"));
}

#[test]
fn a_numeral_and_a_name_follow_the_whole_chain() {
    let numeral = theory(CHAIN, "    then (7 converted to Price) is Price.net (Cents.of 7)\n    by definition");
    assert_eq!(claim_of(&numeral), "then ((price_of_cents (cents_of_number 7))) is Price.net (Cents.of 7)");
    let name = theory(
        CHAIN,
        "    for any n: Nat\n    then (n converted to Price) is Price.net (Cents.of n)\n    by definition",
    );
    assert_eq!(claim_of(&name), "then ((price_of_cents (cents_of_number n))) is Price.net (Cents.of n)");
    // The inserted calls are real terms: a different value is a different claim.
    rejected(
        &theory(CHAIN, "    then (7 converted to Price) is Price.net (Cents.of 8)\n    by definition"),
        "(claim)",
    );
}

#[test]
fn the_type_is_read_from_binders_function_results_and_earlier_conversions() {
    for (law, expected) in [
        (
            "    then for every k: Nat, (k converted to Cents) is Cents.of k\n    introduce k\n    by definition",
            "then for every k: Nat, ((cents_of_number k)) is Cents.of k",
        ),
        (
            "    for any c: Cents\n    then ((number_of_cents c) converted to Cents) is cents_of_number (number_of_cents c)\n    by definition",
            "then ((cents_of_number (number_of_cents c))) is cents_of_number (number_of_cents c)",
        ),
        (
            "    then (3 converted to Cents converted to Price) is Price.net (Cents.of 3)\n    by definition",
            "then ((price_of_cents (cents_of_number 3))) is Price.net (Cents.of 3)",
        ),
        (
            "    for any n: Nat\n    then ((n + 1) converted from Nat to Cents) is Cents.of (n + 1)\n    by definition",
            "then ((cents_of_number (n + 1))) is Cents.of (n + 1)",
        ),
    ] {
        assert_eq!(claim_of(&theory(CHAIN, law)), expected);
    }
}

#[test]
fn a_type_bean_cannot_read_is_reported_and_a_wrong_stated_type_fails_the_check() {
    rejected(
        &theory(CHAIN, "    for any n: Nat\n    then ((n + 1) converted to Cents) is Cents.of (n + 1)\n    by definition"),
        "cannot read the type of '(n + 1)'. Write '(n + 1) converted from TYPE to Cents'",
    );
    rejected(
        &theory(CHAIN, "    for any n: Nat\n    then (n converted from Cents to Price) is Price.net (Cents.of n)\n    by definition"),
        "type mismatch",
    );
    // 'converted' takes the nearest name or number. The sum of a number and Cents is ill-typed.
    rejected(
        &theory(CHAIN, "    for any n: Nat\n    then (n + 1 converted to Cents) is Cents.of (n + 1)\n    by definition"),
        "type mismatch",
    );
}

#[test]
fn a_missing_link_or_a_missing_coercion_is_rejected_in_every_mode() {
    let law = "    then (7 converted to Price) is Price.net (Cents.of 7)\n    by definition";
    rejected(&theory("", law), "no coercion from Nat to Price is in scope");
    rejected(&theory("  coercion cents_of_number", law), "no coercion from Nat to Price is in scope");
    rejected(&theory("  coercion price_of_cents", law), "no coercion from Nat to Price is in scope");
    // Coercions only run forwards.
    rejected(
        &theory(CHAIN, "    for any c: Cents\n    then (c converted to Nat) is number_of_cents c\n    by definition"),
        "no coercion from Cents to Nat is in scope",
    );
}

#[test]
fn a_coercion_is_in_scope_only_between_its_declaration_and_removal() {
    let law = "    then (7 converted to Cents) is Cents.of 7\n    by definition";
    passes(&["verdict"], &theory("  coercion cents_of_number", law));
    let later = format!("theory Coercions\n{MONEY}\n  law claim\n{law}\n\n  coercion cents_of_number\n");
    rejected(&later, "no coercion from Nat to Cents is in scope");
    rejected(
        &theory("  coercion cents_of_number\n  remove coercion cents_of_number", law),
        "no coercion from Nat to Cents is in scope",
    );
    rejected(
        &theory("  remove coercion cents_of_number", law),
        "'remove coercion' needs the name of a declared coercion",
    );
    // Removing a link allows another route through the same types.
    let rerouted = theory(
        &format!("{CHAIN}\n  remove coercion cents_of_number\n  coercion number_of_cents"),
        "    for any c: Cents\n    then (c converted to Nat) is number_of_cents c\n    by definition",
    );
    passes(&["verdict"], &rerouted);
}

#[test]
fn a_cycle_is_rejected_when_it_is_declared() {
    let law = "    then 1 is 1\n    by definition";
    rejected(
        &theory("  coercion cents_of_number\n  coercion number_of_cents", law),
        "coercion 'number_of_cents' would make a cycle: Nat back to Cents through cents_of_number is already converted",
    );
    rejected(
        &theory("  coercion same_number", law),
        "coercion 'same_number' would make a cycle: Nat to itself is already converted",
    );
    let longer = "
  function number_of_price
    takes p: Price
    returns Nat
    0

  coercion cents_of_number
  coercion price_of_cents
  coercion number_of_price";
    rejected(
        &theory(longer, law),
        "would make a cycle: Nat back to Price through cents_of_number, price_of_cents is already converted",
    );
}

#[test]
fn two_routes_between_the_same_types_are_never_chosen_silently() {
    let law = "    then (7 converted to Price) is Price.net (Cents.of 7)\n    by definition";
    let second = "
  function other_cents
    takes n: Nat
    returns Cents
    Cents.of (n + 1)

  coercion cents_of_number
  coercion other_cents";
    rejected(&theory(second, law), "Nat is already converted to Cents through cents_of_number");
    let diamond = "  coercion cents_of_number\n  coercion tokens_of_number\n  coercion price_of_cents\n  coercion price_of_tokens";
    rejected(
        &theory(diamond, law),
        "two coercion chains lead from Nat to Price: cents_of_number then price_of_cents and tokens_of_number then price_of_tokens",
    );
    // Each half of the diamond is still usable where only one chain applies.
    passes(
        &["verdict"],
        &theory(diamond, "    then (7 converted to Tokens) is Tokens.of 7\n    by definition"),
    );
}

#[test]
fn only_a_one_argument_function_between_named_types_can_be_a_coercion() {
    let law = "    then 1 is 1\n    by definition";
    let generic = "
  data Box (T : Type) : Type
    wrap (item : T) : Box T

  function box_of_number
    takes n: Nat
    returns Box Nat
    Box.wrap n

  coercion box_of_number";
    for declarations in [
        "  coercion missing",
        "  coercion add_cents",
        "  coercion Cents.of",
        generic,
        "  law fact\n    then 1 is 1\n    by definition\n\n  coercion fact",
    ] {
        rejected(&theory(declarations, law), "'coercion' needs an earlier function that takes one value");
    }
    rejected(
        &theory("  coercion cents_of_number\n  coercion cents_of_number", law),
        "'cents_of_number' is already a coercion",
    );
    rejected(
        &format!("theory Coercions\n  coercion later\n\n  function later\n    takes n: Nat\n    returns Nat\n    n\n\n  law claim\n{law}\n"),
        "'coercion' needs an earlier function",
    );
}

#[test]
fn conversions_work_in_proof_steps_tactics_and_notation() {
    let declarations = format!(
        "{CHAIN}\n  notation priced n means n converted from Nat to Price\n
  tactic wrap n\n    have same: ($n converted to Cents) is Cents.of $n\n      by definition\n    by definition"
    );
    let source = theory(
        &declarations,
        "    for any n: Nat\n    then (priced (n + 2)) is Price.net ((n + 2) converted from Nat to Cents)\n    using wrap n",
    );
    let saved = passes(&["emit", "bean"], &source);
    assert!(saved.contains("have same: ((cents_of_number n)) is Cents.of n"), "{saved}");
    assert!(saved.contains("(price_of_cents (cents_of_number (n + 2)))"), "{saved}");
    assert!(replay(&source, &saved).status.success());
    passes(&["emit", "lean"], &source);
    passes(&["emit", "rocq"], &source);
}

#[test]
fn replay_rejects_a_saved_proof_that_declares_a_coercion_or_changes_a_call() {
    let source = theory(CHAIN, "    then (7 converted to Price) is Price.net (Cents.of 7)\n    by definition");
    let saved = passes(&["emit", "bean"], &source);
    assert!(replay(&source, &saved).status.success());
    for unexpanded in [format!("{saved}\n  coercion number_of_cents\n"), format!("{saved}\n  remove coercion price_of_cents\n")] {
        let out = replay(&source, &unexpanded);
        assert!(
            !out.status.success() && stderr(&out).contains("expected a standalone proof with explicit steps"),
            "{}",
            stderr(&out)
        );
    }
    let other = saved.replace("(price_of_cents (cents_of_number 7))", "(price_of_tokens (tokens_of_number 7))");
    assert_ne!(other, saved);
    let out = replay(&source, &other);
    assert!(
        !out.status.success() && stderr(&out).contains("does not match the current definitions"),
        "{}",
        stderr(&out)
    );
}

fn run_file(command: &[&str], path: &std::path::Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_bean"))
        .env("PATH", "")
        .args(command)
        .arg(path)
        .output()
        .unwrap()
}

#[test]
fn an_imported_coercion_is_in_scope_for_the_importer_until_it_removes_it() {
    let dir = scratch("import");
    let write = |name: &str, text: &str| {
        let path = dir.join(name);
        std::fs::write(&path, text).unwrap();
        path
    };
    let law = "  law claim\n    then (7 converted to Price) is Price.net (Cents.of 7)\n    by definition\n";
    let base = write("base.bean", &format!("theory Base\n{MONEY}\n{CHAIN}\n\n  law base_claim\n    then (1 converted to Cents) is Cents.of 1\n    by definition\n"));
    let uses = write("uses.bean", &format!("theory Uses\n  import \"base.bean\"\n\n{law}"));
    let alone = write("alone.bean", &format!("theory Alone\n{MONEY}\n{law}"));
    let left = write("left.bean", "theory Left\n  import \"base.bean\"\n\n  law left_claim\n    then (2 converted to Cents) is Cents.of 2\n    by definition\n");
    let right = write("right.bean", "theory Right\n  import \"base.bean\"\n\n  law right_claim\n    then (3 converted to Price) is Price.net (Cents.of 3)\n    by definition\n");
    let both = write("both.bean", &format!("theory Both\n  import \"left.bean\"\n  import \"right.bean\"\n\n{law}"));
    let removes = write(
        "removes.bean",
        &format!("theory Removes\n  import \"base.bean\"\n\n  remove coercion price_of_cents\n\n{law}"),
    );
    let cycle = write(
        "cycle.bean",
        &format!("theory Cycle\n  import \"base.bean\"\n\n  coercion number_of_cents\n\n{law}"),
    );

    for (path, laws) in [(&base, 1), (&uses, 2), (&left, 2), (&right, 2), (&both, 4)] {
        let out = run_file(&["verdict"], path);
        assert!(out.status.success(), "{path:?}: {}", stderr(&out));
        let plural = if laws == 1 { "law" } else { "laws" };
        assert!(stdout(&out).contains(&format!("Bean verified {laws} {plural}")), "{path:?}: {}", stdout(&out));
    }
    let saved = run_file(&["emit", "bean"], &uses);
    assert!(saved.status.success(), "{}", stderr(&saved));
    assert!(stdout(&saved).contains("price_of_cents (cents_of_number 7)") && !stdout(&saved).contains("converted"));

    for (path, expected) in [
        (&alone, "no coercion from Nat to Price is in scope"),
        (&removes, "no coercion from Nat to Price is in scope"),
        (&cycle, "coercion 'number_of_cents' would make a cycle"),
    ] {
        for command in [&["verdict"][..], &["emit", "bean"], &["emit", "lean"], &["emit", "rocq"]] {
            let out = run_file(command, path);
            assert!(
                !out.status.success() && out.stdout.is_empty() && stderr(&out).contains(expected),
                "{path:?} {command:?}: {}",
                stderr(&out)
            );
        }
    }
    // The importer's removal does not reach back into the imported file.
    assert!(run_file(&["verdict"], &base).status.success());
    std::fs::remove_dir_all(dir).unwrap();
}
