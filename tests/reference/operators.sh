#!/usr/bin/env bash
# Run the exact same operator JAR in TLC and a Bean witness helper.
set -euo pipefail
: "${TLA2TOOLS_JAR:?Provide the local TLC 2.19 jar}"
jar_path=$(realpath "$TLA2TOOLS_JAR")
bean=$(realpath "${CARGO_TARGET_DIR:-target}/debug/bean")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp tests/reference/operators/* "$work"
cd "$work"
build() {
  javac -cp "$jar_path" -d . TLCOverrides.java
  jar cf charges.jar tlc2
}
build
cp CheckoutTool.tla baseline
java -cp "charges.jar:$jar_path" tlc2.TLC -workers 1 -dump dot graph.dot CheckoutTool > tlc.log
grep -Fq 'Loading Charge operator override' tlc.log
grep -Fq '<<1, 2, 3>>' tlc.log
grep -Fq 'bill = 12' graph.dot
sed 's/!left/!unknown/' baseline > CheckoutTool.tla
java -cp "$jar_path" tla2sany.SANY CheckoutTool.tla > sany.log || true
grep -Fq 'Cannot find label' sany.log

proof() {
  "$bean" emit bean price.bean --plugin price="$PWD/ChargeProof.java" \
    --plugin-host price=java --host-arg price=--class-path --host-arg "price=$PWD/charges.jar:$jar_path"
}
for amount in 0 6 137; do
  cat >price.bean <<BEAN
theory Price
  law charge
    then there is total: Nat, total is $amount * 2
    ask price
BEAN
  proof >saved.bean
  grep -Fq "choose $((amount*2))" saved.bean
  env PATH="" "$bean" replay price.bean saved.bean
done
cp TLCOverrides.java original
for edit in 's/x.val, 2/x.val, 3/' 's/Charge/Missing/' 's/charge(IntValue x)/charge(IntValue x, IntValue y)/'; do
  sed "$edit" original >TLCOverrides.java
  build
  if proof >bad 2>error; then echo "accepted $edit" >&2; exit 1; fi
  test ! -s bad
  grep -Eq 'arithmetic could not prove|Missing CheckoutTool|Expected a unary' error || { cat error; exit 1; }
done
echo 'TLC, SANY and Bean checked operator lookup, arity, results and offline replay.'
