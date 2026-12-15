mod common;
use common::bean;

#[test]
fn simplifying_a_nested_call_requires_the_local_equality() {
    let source = include_str!("../examples/review_queue.bean");
    let missing = source.replace("using swap previous", "using swap");
    for command in [
        &["verdict"][..],
        &["emit", "bean"],
        &["emit", "lean"],
        &["emit", "rocq"],
    ] {
        let good = bean(command, source, &[]);
        assert!(
            good.status.success(),
            "{}",
            String::from_utf8_lossy(&good.stderr)
        );
        let out = bean(command, &missing, &[]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success()
                && out.stdout.is_empty()
                && error.contains("simplify using swap could not prove"),
            "{error}"
        );
    }
}

#[test]
fn subtraction_at_zero_depends_on_the_number_type() {
    let natural = "theory Difference
  law result
    then 0 - 1 is 0
    arithmetic";
    let integer = "program Difference
  law result (for any x: Int)
    when x == 0
    x - 1 == -1";
    for (good, bad) in [
        (natural, natural.replace("is 0", "is 1")),
        (integer, integer.replace("== -1", "== 0")),
    ] {
        let ok = bean(&["verdict"], good, &[]);
        assert!(
            ok.status.success(),
            "{}",
            String::from_utf8_lossy(&ok.stderr)
        );
        assert!(!bean(&["verdict"], &bad, &[]).status.success());
    }
}

#[test]
fn a_price_must_respect_the_equivalence_relation() {
    let source = include_str!("../examples/ticket_classes.bean");
    let broken = source.replace("zone ticket * 5",
        "match ticket\n      Ticket.single => 5\n      Ticket.return_trip => 8\n      Ticket.express => 10");
    for command in [
        &["verdict"][..],
        &["emit", "bean"],
        &["emit", "lean"],
        &["emit", "rocq"],
    ] {
        let good = bean(command, source, &[]);
        assert!(
            good.status.success(),
            "{}",
            String::from_utf8_lossy(&good.stderr)
        );
        let out = bean(command, &broken, &[]);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("price_ignores_the_representative"));
    }
}
