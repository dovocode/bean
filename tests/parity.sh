#!/usr/bin/env bash
# Run from the repository root with the reference tools on PATH.
set -euo pipefail
: "${TLA2TOOLS_JAR:?Set TLA2TOOLS_JAR to the local tla2tools.jar}"
export CARGO_NET_OFFLINE=true
cargo check --locked --all-targets
cargo test --locked --quiet
node tests/evidence.mjs test
node docs/parity/changes.mjs test
node tests/evidence.mjs list | diff -u docs/parity/rust-cases.tsv -
bash tests/certified.sh
bash tests/reference/compare_proofs.sh
bash tests/generated.sh
bash tests/result_helpers.sh
bash tests/receipt_text.sh
node tests/editor.mjs
node tests/reference/compare.mjs
node tests/reference/compare_distributed.mjs
node tests/reference/compare_choices.mjs
