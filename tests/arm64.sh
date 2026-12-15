#!/usr/bin/env bash
# Requires the ARM64 Rust target, a cross compiler, QEMU and an ARM64
# Linux sysroot with glibc and libffi.so.8.
set -euo pipefail
: "${QEMU_LD_PREFIX:?Set QEMU_LD_PREFIX to the ARM64 Linux sysroot}"
cc=${CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER:-aarch64-linux-gnu-gcc}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cargo build --quiet --offline
cargo build --quiet --offline --target aarch64-unknown-linux-gnu
bean="${CARGO_TARGET_DIR:-target}/debug/bean"
worker="${CARGO_TARGET_DIR:-target}/aarch64-unknown-linux-gnu/debug/bean"
qemu=$(command -v qemu-aarch64)
"$qemu" "$worker" verdict examples/plugins/packaging.bean --offline
"$qemu" "$worker" verdict examples/solved/three_cubes.bean --offline
"$qemu" "$worker" verdict examples/impossible/fermat_frontier.bean

library="$work/arm helper.so"
cat >"$work/layout.c" <<'C'
#include <math.h>
#include <stdint.h>
double direct(double width, double height) { return hypot(width, height); }
double diagonal(uint16_t width, double height) { return hypot(width, height); }
double wrong(uint16_t width, double height) { return width + height; }
C
"$cc" -std=c11 -Iinclude -shared -fPIC examples/plugins/{matching_fact,stream_receipt}.c \
  "$work/layout.c" -lm -o "$library"
prove() {
  local id=$1 source=$2
  shift 2
  PATH="" "$bean" emit bean "$source" --plugin "$id=$library" --plugin-worker "$id=$worker" \
    --plugin-host "$id=$qemu" --host-arg "$id=-L" --host-arg "$id=$QEMU_LD_PREFIX" "$@"
}
receipt=examples/plugins/receipt.bean
prove matching_fact "$receipt" >"$work/default.bean"
prove matching_fact "$receipt" --plugin-entry matching_fact=stream_receipt:callback >"$work/callback.bean"
cmp "$work/default.bean" "$work/callback.bean"
grep -q 'use receipt' "$work/callback.bean"
screen=examples/plugins/diagonal.bean
prove measure "$screen" --plugin-entry 'measure=diagonal(u16,f64):f64' >"$work/answer.bean"
grep -q 'choose 13' "$work/answer.bean"
prove measure "$screen" --plugin-entry 'measure=direct(f64,f64):f64' >"$work/direct.bean"
cmp "$work/answer.bean" "$work/direct.bean"
if prove measure "$screen" --plugin-entry 'measure=wrong(u16,f64):f64' >"$work/out" 2>"$work/error"; then
  echo 'Accepted 12 + 5 as the diagonal' >&2
  exit 1
fi
test ! -s "$work/out"
grep -Fq 'by definition could not prove' "$work/error"
rm "$library"
PATH="" "$bean" replay "$screen" "$work/answer.bean"
echo 'ARM64 proof buffers, callbacks, numeric calls and offline replay passed under QEMU.'
