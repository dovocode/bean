#!/usr/bin/env bash
# Use files from rocq-prover/rocq adfbf1855c348766beb4b790dcc8ebc02f908f63.
set -euo pipefail
base=${ROCQ_SORTS:-target/reference/projects/rocq/test-suite/output}
base=$(realpath -m "$base")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
check() {
  local file=$1
  if [[ ! -f $base/$file ]]; then
    echo "Missing pinned Rocq fixture: $base/$file" >&2
    exit 2
  fi
  cp "$base/$file" "$work/"
  test "$(git hash-object "$work/$file")" = "$2"
  (cd "$work" && rocq compile "$file")
}
check SortQuality.v e5eebec41c0e2d8787290e9c4f78c627b0045758
check sort_poly_elim_error.v f2b493a1e6c5460269afdcfe03d5d198f7d473bc
cd "$work"
sed 's/^Fail Check/Check/' sort_poly_elim_error.v >Forbidden.v
if rocq compile Forbidden.v >log 2>&1; then exit 1; fi
grep -i 'Incorrect elimination' log

# Quality-sensitive rewrite rules are opt-in. The same file must fail without the flag.
rules="$base/../success/rewrule_quality_match.v"
cp "$rules" .
test "$(git hash-object rewrule_quality_match.v)" = 13ce4018c76323ee897b553c88a9bc04bf595250
if rocq compile rewrule_quality_match.v >error 2>&1; then exit 1; fi
grep -F 'requires passing the flag "-allow-rewrite-rules"' error
rocq compile -allow-rewrite-rules rewrule_quality_match.v
