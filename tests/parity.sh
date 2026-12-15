#!/usr/bin/env bash
# Run from the repository root with the reference tools on PATH.
set -euo pipefail
: "${TLA2TOOLS_JAR:?Set TLA2TOOLS_JAR to the local tla2tools.jar}"
export CARGO_NET_OFFLINE=true
cargo check --locked --all-targets
cargo test --locked --quiet
run_comparison() {
  "$@"
  printf "Completed %s\n" "$2"
}
run_comparison node tests/evidence.mjs test
run_comparison node tests/linked.mjs test
run_comparison node docs/parity/review.mjs test
run_comparison node tests/packages.mjs
run_comparison node docs/parity/changes.mjs test
node tests/evidence.mjs list | diff -u docs/parity/rust-cases.tsv -
run_comparison bash tests/certified.sh
run_comparison bash tests/reference/compare_proofs.sh
run_comparison bash tests/reference/instances.sh
run_comparison bash tests/reference/operators.sh
run_comparison bash tests/generated.sh
run_comparison bash tests/ownership.sh
run_comparison bash tests/numeric.sh
run_comparison bash tests/arrays.sh
run_comparison bash tests/result_helpers.sh
run_comparison bash tests/receipt_text.sh
run_comparison node tests/editor.mjs
run_comparison node tests/reference/compare.mjs
run_comparison node tests/reference/compare_distributed.mjs
run_comparison node tests/reference/compare_choices.mjs
