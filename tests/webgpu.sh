#!/usr/bin/env bash
# Run with no arguments for the system default or pass "egl" or "opencl".
set -euo pipefail
if [[ -z "${BEAN_BIN:-}" ]]; then
  cargo build --offline --quiet
  BEAN_BIN="${CARGO_TARGET_DIR:-target}/debug/bean"
fi
backend=()
if [[ $# -gt 0 ]]; then backend=(--backend "$1"); fi
gpu() {
  PATH="" "$BEAN_BIN" gpu "${backend[@]}" "$@"
}
batch=examples/batch.bean
check() {
  local expected=$1
  shift
  local output
  output=$(gpu "$batch" "$@")
  [[ "$output" == "$expected" ]] || { echo "Expected $expected, got $output" >&2; exit 1; }
}

check '-4 8 50' map double <<< '-2 4 25'
check 24 reduce product <<< '2 3 4'
check 7 reduce product <<< '7'
seq 1 64 | check 2080 reduce total
seq 1 65 | check 2145 reduce total
seq 1 4097 | check 8394753 reduce total
for input in '' '4.5' '2147483648' '2147483647'; do
  if gpu "$batch" map double <<< "$input"; then
    echo "Unexpected success for '$input'" >&2
    exit 1
  fi
done

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cat > "$work/guard.bean" <<'BEAN'
program Guard
  fn is_large(n: Int) -> Int
    requires n is greater than 0
    if n * n is greater than 0 then 1 else 0
BEAN
# 50000 squared is positive on the CPU but overflows signed 32-bit shader arithmetic.
for value in 0 50000; do
  if gpu "$work/guard.bean" map is_large <<< "$value" > "$work/out" 2> "$work/err"; then
    echo "Expected rejection for $value" >&2
    exit 1
  fi
  test ! -s "$work/out"
  if [[ "$value" == 0 ]]; then
    grep -Fq 'requires n is greater than 0' "$work/err"
  else
    grep -Fq "result 2500000000 is outside GPU's signed 32-bit range" "$work/err"
  fi
  if grep -Eq 'OpenGL ES:|OpenCL:' "$work/err"; then exit 1; fi
done

# Pair order matters for subtraction. The last element survives two passes.
batch="$work/order.bean"
cat > "$batch" <<'BEAN'
program Order
  fn minus(left: Int, right: Int) -> Int
    left - right
  fn adjust(value: Int) -> Int
    let positive = value > 0
    if positive then minus(value, 1) else 0
BEAN
check 7 reduce minus <<< '20 3 8 2 4'
check '0 0 2' map adjust <<< '-2 0 3'
