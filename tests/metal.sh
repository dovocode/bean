#!/usr/bin/env bash
set -euo pipefail
if [[ $(uname -s) != Darwin ]]; then
  echo 'Metal execution requires macOS.' >&2
  exit 2
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cargo build --offline --locked --quiet
bean="${CARGO_TARGET_DIR:-target}/debug/bean"
"$bean" emit metal examples/batch.bean > "$work/batch.metal"
"$bean" emit metal examples/template_fees.bean > "$work/fees.metal"
swift tests/reference/metal.swift "$work/batch.metal" "$work/fees.metal"
