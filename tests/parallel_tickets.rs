mod common;

use common::bean;

const BATCHES: &str = include_str!("../examples/ticket_batches.bean");

#[test]
fn each_parallel_result_can_only_be_redeemed_once() {
    let call = "redeem(collect(both(one(fresh(7)), one(fresh(2)))))";
    let out = bean(&["run"], BATCHES, &[call, "--verify-parallel"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(out.stdout.starts_with(b"9 : Int"));
    let twice = BATCHES.replace("collect(right)", "collect(left)");
    for target in ["rust", "go", "typescript"] {
        let out = bean(&["emit", target], &twice, &[]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(error.contains("single-use value 'left'"), "{error}");
    }
}

#[test]
fn recursive_calls_cannot_share_a_single_use_argument() {
    let source = format!(
        "{BATCHES}
  fn submit(items: Batch, pass: Ticket) -> Int
    fold items
      one(item) => redeem(pass)
      both(left, right) => left + right"
    );
    let out = bean(&["check"], &source, &[]);
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("pass single-use value 'pass' to 2 children")
    );

    let source = format!(
        "{BATCHES}
  fn submit(n: Int, pass: Ticket) -> Int
    bend n
      when n <= 0 => redeem(pass)
      otherwise => fork(n - 1) + fork(n - 1)"
    );
    let out = bean(&["check"], &source, &[]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("include single-use value 'pass'"));
    let valid = source
        .replace("bend n", "bend n, pass")
        .replace("fork(n - 1) + fork(n - 1)", "fork(n - 1, pass)");
    let out = bean(&["run"], &valid, &["submit(3, fresh(7))"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(out.stdout.starts_with(b"7 : Int"));
}
