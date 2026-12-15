mod common;
use common::bean;
const FRUIT: &str = include_str!("../examples/fruit_bags.bean");

#[test]
fn copies_sum_difference_set_conversion_and_subbags() {
    let checked = bean(&["check"], FRUIT, &["--graph"]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    let graph = String::from_utf8(checked.stdout).unwrap();
    assert!(
        graph.contains("delivery apple = 2, delivery pear = 1"),
        "{graph}"
    );
    assert!(
        graph.contains("leftovers apple = 0, leftovers pear = 1, kinds apple = 1, kinds pear = 1"),
        "{graph}"
    );
    let broken = FRUIT.replace("basket == 2", "basket == 1");
    let result = bean(&["check"], &broken, &[]);
    assert!(
        !result.status.success()
            && String::from_utf8_lossy(&result.stderr).contains("violated after 2 steps")
    );
}

#[test]
fn collection_reads_cannot_escape_state_scope_or_be_primed_twice() {
    for value in [
        "size of items",
        "length of jobs",
        "front of jobs",
        "if items is empty then 1 else 0",
        "if 1 is in items then 1 else 0",
    ] {
        let source=format!("model Invalid\n  set items of (1..2)\n  queue jobs of (1..2) max 2\n  x = {value}\n  rule reset\n    then x = 0\n  always x >= 0");
        for command in [&["check"][..], &["prove"], &["emit", "rust"]] {
            let out = bean(command, &source, &[]);
            let error = String::from_utf8_lossy(&out.stderr);
            assert!(
                !out.status.success()
                    && error.contains("line 4")
                    && error.contains("initial")
                    && !error.contains("panicked"),
                "{value}: {error}"
            );
        }
    }
    for assumption in [
        "copies of 1 in items == 0",
        "items is a subbag of items",
        "items is empty",
    ] {
        let source = format!(
            "model Invalid\n  bag items of (1..2)\n  assume {assumption}\n  always items is empty"
        );
        let out = bean(&["prove"], &source, &[]);
        assert!(
            !out.status.success()
                && String::from_utf8_lossy(&out.stderr).contains("parameter assumption")
        );
    }
    let source =
        "model Levels\n  x = 0\n  rule reset\n    then x = 0\n  always step next (next x) == x";
    assert!(!bean(&["check"], source, &[]).status.success());
}

#[test]
fn dynamic_members_and_removal_keep_counts_nonnegative() {
    let source = "model Coins
  bag purse of (1..2)
  coin = 2
  phase = 0

  rule insert
    when phase < 2
    add coin to purse
    then phase += 1

  rule withdraw
    when phase >= 2 and phase < 5
    remove coin from purse
    then phase += 1

  always copies of coin in purse == size of purse
  whenever phase == 2, coin is in purse and size of purse == 2
  whenever phase >= 4, purse is empty
  always size of purse >= 0";
    let out = bean(&["check"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    for bad in [
        "add 3 to purse",
        "add -2147483648 to purse",
        "set purse 1 to 5",
    ] {
        let out = bean(&["check"], &source.replace("add coin to purse", bad), &[]);
        assert!(
            !out.status.success() && !String::from_utf8_lossy(&out.stderr).contains("panicked")
        );
    }
}

#[test]
fn collection_operations_check_domains_before_export() {
    for invalid in [
        FRUIT.replace("bag delivery of Fruit", "bag delivery of (1..2)"),
        FRUIT.replace("using apple, apple", "using apple"),
        FRUIT.replace("using apple, apple", "using pear, unknown"),
        FRUIT.replace(
            "combine basket and extras into delivery",
            "combine basket and extras into kinds",
        ),
    ] {
        let out = bean(&["emit", "go"], &invalid, &[]);
        assert!(
            !out.status.success()
                && out.stdout.is_empty()
                && String::from_utf8_lossy(&out.stderr).contains("line ")
        );
    }
}

#[test]
fn an_out_of_range_bag_write_blocks_only_the_branch_that_uses_it() {
    let source = "model Warehouse
  bag stock of (1..2)
  item = 3
  phase = 0

  rule try
    if phase > 0
      add item to stock
    then phase += 1

  always phase <= 1
  whenever phase == 0, enabled(try)
  whenever phase == 1, not enabled(try)";
    let out = bean(&["check"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let err = bean(&["check"], source, &["--check-deadlock"]);
    assert!(String::from_utf8_lossy(&err.stderr).contains("deadlock after 1 steps"));
}
