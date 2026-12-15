#!/usr/bin/env bash
# Run TLA2TeX and both LaTeX passes without writing beside the sources.
set -euo pipefail
if ! command -v latex >/dev/null; then
  echo 'TLA2TeX needs LaTeX.' >&2
  exit 2
fi
jar=$(realpath "${TLA2TOOLS_JAR:?Provide the local TLC jar}")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp tests/reference/operators/CheckoutTool.tla "$work/"
cd "$work"
java -cp "$jar" tla2tex.TLA -number -nops CheckoutTool.tla </dev/null
test -s CheckoutTool.dvi
grep -Fq 'Charge ( Total (' CheckoutTool.tex
grep -Fq 'Cardinality ( Permutations (' CheckoutTool.tex
grep -F 'Output written on CheckoutTool.dvi' CheckoutTool.log
