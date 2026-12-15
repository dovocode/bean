mod common;
use common::bean;

#[test]
fn one_step_per_line_preserves_the_result_proof_and_generated_code() {
    let source = "program Totals
  function double
    takes amount: Int
    returns Int
    amount * 2

  function add
    takes extra: Int
    takes current: Int
    returns Int
    current + extra

  function bill
    takes amount: Int
    returns Int
    amount
      |> double
      |> add(1)

  law price (for any amount: Int)
    bill(amount) == 2 * amount + 1";
    let compact = source.replace("\n      |>", " |>");
    for command in [
        &["verdict"][..],
        &["emit", "rust"],
        &["emit", "go"],
        &["emit", "typescript"],
    ] {
        let single = bean(command, &compact, &[]);
        let split = bean(command, source, &[]);
        assert!(
            single.status.success(),
            "{}",
            String::from_utf8_lossy(&single.stderr)
        );
        assert!(
            split.status.success(),
            "{}",
            String::from_utf8_lossy(&split.stderr)
        );
        assert_eq!(single.stdout, split.stdout);
    }
    let out = bean(&["run"], source, &["bill(5)"]);
    assert!(out.stdout.starts_with(b"11 : Int"));
    let bad = source.replace("      |> add", "    |> add");
    let out = bean(&["verdict"], &bad, &[]);
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("line 18"));
}
