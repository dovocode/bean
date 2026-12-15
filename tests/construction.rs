//! Automatic constructor proofs must survive ordinary replay.
mod common;

use common::bean;

const PAIRS: &str = "theory Pairs
  proposition Even: Nat -> Prop
    zero: Even 0
    add_two (size: Nat) (previous: Even size): Even (size + 2)

  law packed
    then Even 200
    prove automatically";

#[test]
fn constructor_steps_can_outgrow_the_expression_parser() {
    let out = bean(&["emit", "bean"], PAIRS, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proof = String::from_utf8(out.stdout).unwrap();
    assert!(proof.contains("apply Even.add_two 198"));
    assert!(bean(&["verdict"], &proof, &["--search-budget", "1"])
        .status
        .success());
    for wrong in [
        proof.replace("apply Even.add_two 198", "apply Even.add_two 197"),
        proof.replace("apply Even.add_two 198", "apply Even.add_two"),
        proof.replace("apply Even.add_two 198", "use Even.add_two 198"),
        PAIRS.replace("Even 200", "Even 201"),
    ] {
        let out = bean(&["emit", "bean"], &wrong, &[]);
        assert!(!out.status.success() && out.stdout.is_empty());
    }
}

#[test]
fn applying_a_constructor_cannot_drop_a_dependent_field() {
    let source = "theory Receipts
  proposition Receipt: Prop
    signed (n: Nat) (proof: n is 1): Receipt
  law sign
    then Receipt
    apply Receipt.signed 1
    by definition";
    assert!(bean(&["verdict"], source, &[]).status.success());
    let wrong = source.replace("signed 1", "signed");
    let out = bean(&["verdict"], &wrong, &[]);
    assert!(String::from_utf8_lossy(&out.stderr).contains("dependent field 'n'"));
}

#[test]
fn witness_search_backtracks_inside_a_constructor() {
    let source = "theory Settings
  data Switch: Type
    off: Switch
    on: Switch

  data Panel: Type
    make (main: Switch) (lamp: Switch): Panel

  function active
    takes setting: Switch
    returns Nat
    match setting
      Switch.off => 0
      Switch.on => 1

  function power
    takes panel: Panel
    returns Nat
    match panel
      Panel.make main lamp => active main + 2 * active lamp

  law turn_on
    then there is panel: Panel, power panel is 2
    prove automatically";
    let out = bean(&["emit", "bean"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proof = String::from_utf8(out.stdout).unwrap();
    assert!(proof.contains("choose Panel.make Switch.off Switch.on"));
    let wrong = source.replace("power panel is 2", "power panel is 4");
    assert!(!bean(&["verdict"], &wrong, &[]).status.success());
}

#[test]
fn witness_depth_grows_with_search_and_cycles_still_stop() {
    let source = "theory Packages
  data Pack: Nat -> Type
    empty: Pack 0
    add (n: Nat) (rest: Pack n): Pack (n + 1)
  law many
    then there is items: Pack 45, items is items
    prove automatically";
    let out = bean(&["emit", "bean"], source, &[]);
    assert!(
        out.status.success() && String::from_utf8_lossy(&out.stdout).contains("choose Pack.add 44")
    );
    let cyclic = "theory Cycles
  data Loop: Type
    next (child: Loop): Loop
  law impossible
    then Nonempty Loop
    prove automatically";
    let out = bean(&["verdict"], cyclic, &["--search-budget", "100"]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("no proof found"));
}

#[test]
fn choose_using_checks_the_predicate_and_builds_the_rest() {
    let source = include_str!("../examples/large_package.bean");
    let out = bean(&["emit", "bean"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proof = String::from_utf8(out.stdout).unwrap();
    assert!(proof.contains("choose using Package.add 149 order"));
    assert!(proof.contains("apply Package.add 148 order"));
    assert!(bean(&["verdict"], &proof, &["--search-budget", "1"])
        .status
        .success());
    for wrong in [
        proof.replace("149 order", "148 order"),
        proof.replace("149 order", "149 0"),
        proof.replace("149 order", "149"),
        proof.split("    construct").next().unwrap().to_string(),
    ] {
        let out = bean(&["emit", "bean"], &wrong, &[]);
        assert!(!out.status.success() && out.stdout.is_empty());
    }
}

#[test]
fn an_empty_tail_cannot_witness_an_existential() {
    let source = "theory No tail
  data Empty: Type
    next (child: Empty): Empty
  data Parcel: Type
    send (item: Empty): Parcel
  law cannot_ship
    then there is parcel: Parcel, parcel is parcel
    choose using Parcel.send
    introduce item
    by definition
    construct
    use item";
    let out = bean(&["verdict"], source, &[]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("Unknown identifier 'item'"));
}

#[test]
fn the_order_number_survives_every_layer_in_a_saved_witness() {
    let source = include_str!("../examples/shipping_labels.bean");
    let low_budget = ["--search-budget", "1"];
    assert!(!bean(&["verdict"], source, &low_budget).status.success());
    let out = bean(&["emit", "bean"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proof = String::from_utf8(out.stdout).unwrap();
    let (first, next) = proof.split_once("law next_order").unwrap();
    assert_eq!(first.matches("choose through Parcel.wrap ").count(), 150);
    assert!(next.contains("choose order + 1"));
    assert!(bean(&["verdict"], &proof, &low_budget).status.success());
    for wrong in [
        proof.replace("Parcel.wrap 149", "Parcel.wrap 148"),
        proof.replace("choose order + 1", "choose order"),
        proof.replace("choose Parcel.label order", "choose Parcel.label 0"),
        proof.replace("choose Parcel.label order", ""),
    ] {
        let out = bean(&["emit", "bean"], &wrong, &[]);
        assert!(!out.status.success() && out.stdout.is_empty());
    }
}
