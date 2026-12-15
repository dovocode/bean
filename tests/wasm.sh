#!/usr/bin/env bash
# Install the example compiler target once with rustup target add wasm32-wasip1.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cargo build --quiet --locked --manifest-path wasm/Cargo.toml
bean="${CARGO_TARGET_DIR:-wasm/target}/debug/bean"
helper="$work/receipt helper.wasm"
receipt=examples/plugins/receipt.bean
plugin=(--plugin "matching_fact=$helper")
run() {
  PATH="" "$bean" "$@"
}
reject() {
  local error=$1
  shift
  if run emit bean "$receipt" "${plugin[@]}" "$@" >"$work/out" 2>"$work/error"; then
    echo "Expected failure: $error" >&2
    exit 1
  fi
  test ! -s "$work/out"
  grep -Fq "$error" "$work/error" || { cat "$work/error" >&2; exit 1; }
}

rustc --target wasm32-wasip1 -O examples/plugins/matching_fact.rs -o "$helper"
run emit bean "$receipt" "${plugin[@]}" >"$work/proof.bean"
grep -Fq 'use receipt' "$work/proof.bean"
run emit helper "$receipt" "${plugin[@]}" >"$work/helper.bean"
reject 'cannot run executable plugins' --offline
rm "$helper"
run replay "$receipt" "$work/proof.bean"
run verdict examples/plugins/shipping.bean --offline --plugin "matching_fact=$work/helper.bean"

# A successful process cannot assert a false proof. A failed process cannot
# supply a proof even if it printed a correct answer first.
cat >"$work/check.rs" <<'RS'
fn main() {
    assert!(std::env::vars_os().next().is_none());
    assert!(std::fs::read("Cargo.toml").is_err());
    if cfg!(invalid) {
        println!("use paid");
    } else {
        println!("use receipt");
        if cfg!(stall) {
            loop { std::hint::spin_loop(); }
        }
        std::process::exit(7);
    }
}
RS
rustc --target wasm32-wasip1 --cfg invalid "$work/check.rs" -o "$helper"
reject 'type mismatch'
rustc --target wasm32-wasip1 "$work/check.rs" -o "$helper"
reject 'exit status 7'
rustc --target wasm32-wasip1 --cfg stall "$work/check.rs" -o "$helper"
reject 'inconclusive: plugin timed out' --timeout-ms 200
printf 'invalid module' >"$helper"
reject 'WASI helper'
echo 'WASI execution, proof replay and rejection checks passed.'
