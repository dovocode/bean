mod common;
use common::bean;

const DOOR: &str = include_str!("../examples/choices.bean");
const COUNTER: &str = "model Counter
  for any capacity >= 1
  seats = 0
  rule reserve
    when seats < capacity
    then seats += 1
  always seats <= capacity";

#[test]
fn same_seed_replays_every_step_and_branch() {
    let args = ["--seed", "42", "--depth", "10", "--traces", "4"];
    let result = bean(&["simulate"], DOOR, &args);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, bean(&["simulate"], DOOR, &args).stdout);
    let text = String::from_utf8(result.stdout).unwrap();
    assert!(text.contains("sampled") && !text.contains("Verified"));
    assert_eq!(text.matches("initial:").count(), 4);
    assert_eq!(text.matches("step ").count(), 40);
    assert!(text.contains("choose [1]") && text.contains("choose [2]"));
    assert!(text.contains("door = open") && text.contains("door = shut"));
    let single = bean(&["simulate"], DOOR, &["--seed", "43", "--depth", "10"]);
    let single = String::from_utf8(single.stdout).unwrap();
    assert!(text.contains(single.split("Action coverage").next().unwrap()));
}

#[test]
fn simulation_checks_the_boundary_and_never_promises_liveness() {
    let args = ["--depth", "2", "--param", "capacity=2"];
    let bad = COUNTER.replace("seats <= capacity", "seats < capacity");
    let result = bean(&["simulate"], &bad, &args);
    let err = String::from_utf8(result.stderr).unwrap();
    assert!(
        !result.status.success()
            && err.contains("violated after 2 steps")
            && err.contains("step 2: reserve")
            && err.contains("seed 0"),
        "{err}"
    );
    let out = bean(
        &["simulate"],
        &bad,
        &["--depth", "1", "--param", "capacity=2"],
    );
    assert!(out.status.success());
    assert!(String::from_utf8(out.stdout)
        .unwrap()
        .contains("not a proof"));
    let live = DOOR.replace("never gets stuck", "eventually door is shut");
    assert!(!bean(&["simulate"], &live, &[]).status.success());
    for flags in [
        &["--traces", "0"][..],
        &["--seed", "-1"],
        &["--depth", "no"],
        &["--wrong"],
        &["--prove"],
    ] {
        assert!(!bean(&["simulate"], DOOR, flags).status.success());
    }
}

#[test]
fn deadlock_checks_are_additive_and_coverage_counts_parallel_edges() {
    let checked = bean(&["check"], DOOR, &["--coverage"]);
    let text = String::from_utf8(checked.stdout).unwrap();
    assert!(
        checked.status.success()
            && text.contains("choose [1]: 1")
            && text.contains("choose [2]: 1")
            && text.contains("stay [3]: 1"),
        "{text}"
    );
    for command in ["check", "simulate"] {
        assert!(bean(&[command], COUNTER, &["--param", "capacity=1"])
            .status
            .success());
        let blocked = bean(
            &[command],
            COUNTER,
            &["--param", "capacity=1", "--check-deadlock"],
        );
        assert!(
            !blocked.status.success()
                && String::from_utf8_lossy(&blocked.stderr).contains("deadlock after 1 steps")
        );
        assert!(!bean(
            &[command],
            &format!("{COUNTER}\n  never deadlocks"),
            &["--param", "capacity=1"]
        )
        .status
        .success());
    }
    assert!(!bean(&["check"], DOOR, &["--coverage", "--graph"])
        .status
        .success());
    assert!(!bean(&["prove"], DOOR, &["--coverage"]).status.success());
}

#[test]
fn overflow_is_an_evaluation_error_and_false_guards_do_not_evaluate_updates() {
    let source = "model Limits
  seats = 2147483647
  rule overflow
    when seats > 0
    then seats += 1
  always seats >= 0";
    for command in ["check", "simulate"] {
        let out = bean(&[command], source, &[]);
        let err = String::from_utf8(out.stderr).unwrap();
        assert!(
            !out.status.success()
                && err.contains("arithmetic overflow")
                && !err.contains("violated"),
            "{err}"
        );
        assert!(
            bean(&[command], &source.replace("seats > 0", "seats < 0"), &[])
                .status
                .success()
        );
    }
}

#[test]
fn a_sample_command_cannot_accidentally_run_an_exhaustive_check() {
    let out = bean(&["--graph", "simulate"], DOOR, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
}

#[test]
fn a_failing_schedule_can_be_replayed_on_its_own() {
    let source = DOOR.replace("never gets stuck", "always step next door is shut");
    let out = bean(
        &["simulate"],
        &source,
        &["--seed", "10", "--traces", "30", "--depth", "3"],
    );
    assert!(!out.status.success());
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(
        error.contains("transition claim") && error.contains("choose [2]"),
        "{error}"
    );
    let seed = error.lines().find_map(|s| s.strip_prefix("seed ")).unwrap();
    let replay = bean(&["simulate"], &source, &["--seed", seed, "--depth", "3"]);
    assert!(!replay.status.success());
    assert_eq!(out.stderr, replay.stderr);
}
