#!/usr/bin/env bash
# Run from the checkout with a C compiler and Rust installed.
set -euo pipefail
ulimit -c 0
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cargo build --quiet --offline
bean="${CARGO_TARGET_DIR:-target}/debug/bean"
case "$(uname -s)" in
  Darwin) suffix=dylib; link=(-dynamiclib) ;;
  Linux|FreeBSD) suffix=so; link=(-shared -fPIC) ;;
  *) echo 'Run the native library comparison on Linux, FreeBSD or macOS.' >&2; exit 1 ;;
esac
library="$work/my helper.$suffix"
receipt=examples/plugins/receipt.bean
plugin=(--plugin "matching_fact=$library")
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

"${CC:-cc}" -std=c11 -Wall -Wextra -Werror -Iinclude "${link[@]}" examples/plugins/matching_fact.c -o "$library"
# Registration canonicalizes this path before selecting the loader.
mv "$library" "$library.1.2"
ln -s "$library.1.2" "$library"
run emit bean "$receipt" "${plugin[@]}" --timeout-ms unlimited >"$work/checked.bean"
grep -q 'use receipt' "$work/checked.bean"
run emit bean "$receipt" "${plugin[@]}" --plugin-entry matching_fact=bean_prove_v1:bean >"$work/explicit.bean"
cmp "$work/checked.bean" "$work/explicit.bean"
run emit helper "$receipt" "${plugin[@]}" >"$work/reusable.bean"
reject 'cannot run executable plugins' --offline
rm "$library" "$library.1.2"
run replay "$receipt" "$work/checked.bean"
run verdict examples/plugins/shipping.bean --offline --plugin "matching_fact=$work/reusable.bean"

if command -v go >/dev/null && [[ $(go env CGO_ENABLED) == 1 ]]; then
  go build -buildmode=c-shared -o "$library" examples/plugins/matching_fact.go
  run emit bean "$receipt" "${plugin[@]}" >"$work/go.bean"
  cmp "$work/checked.bean" "$work/go.bean"
  run emit bean examples/plugins/shipping.bean "${plugin[@]}" >"$work/shipping.bean"
  grep -q 'use tracking' "$work/shipping.bean"
  echo 'Go library agreed with C and found a renamed fact.'
fi

# Exercise the same ABI from Rust. The verifier must survive a failed worker
# and discard even a correct suggestion if the worker did not exit cleanly.
cat >"$work/check.rs" <<'RS'
#[no_mangle]
pub unsafe extern "C" fn bean_prove_v1(
    goal: *const u8, len: usize, reply: *mut u8, capacity: usize,
) -> isize {
    let goal = std::slice::from_raw_parts(goal, len);
    assert!(goal.ends_with("⊢ paid\n".as_bytes()));
    let answer: &[u8] = match std::env::var("BEAN_TEST").unwrap().as_str() {
        "invalid" => b"use paid",
        "empty" => return 0,
        "error" => return -7,
        "overflow" => return capacity as isize + 1,
        "encoding" => &[255],
        "extra" => b"use receipt\nuse receipt",
        "exit" => { println!("use receipt"); std::process::exit(7) }
        "stall" => { println!("use receipt"); std::thread::sleep(std::time::Duration::from_secs(5)); b"" }
        "ok" => b"use receipt",
        _ => std::process::abort(),
    };
    assert!(answer.len() <= capacity);
    reply.copy_from_nonoverlapping(answer.as_ptr(), answer.len());
    answer.len() as isize
}
RS
rustc --edition 2021 --crate-type cdylib "$work/check.rs" -o "$library"
BEAN_TEST=invalid reject 'type mismatch'
BEAN_TEST=empty reject 'no proof steps'
BEAN_TEST=error reject 'returned error -7'
BEAN_TEST=overflow reject 'exceeded 1 MiB'
BEAN_TEST=encoding reject 'expected UTF-8'
BEAN_TEST=extra reject 'no remaining goals'
BEAN_TEST=exit reject 'exit status'
BEAN_TEST=stall reject 'inconclusive: plugin timed out' --timeout-ms 200
BEAN_TEST=abort reject 'SIGABRT'
BEAN_TEST=ok run verdict "$receipt" "${plugin[@]}"
echo 'int wrong_version(void) { return 0; }' >"$work/other.c"
"${CC:-cc}" "${link[@]}" "$work/other.c" -o "$library"
reject 'missing bean_prove_v1'
printf 'invalid library' >"$library"
reject 'native helper'
echo 'Native C and Rust libraries, offline replay, worker failures and proof rejection passed.'

# This library has no Bean header or bean_prove_v1 symbol.
cat >"$work/existing.c" <<'C'
#include <stdint.h>
#include <string.h>
#include <math.h>
const char *lookup(const char *request) {
    return strstr(request, "receipt : paid") ? "use receipt" : NULL;
}
const char *empty(const char *request) { (void)request; return NULL; }
const char *large(const char *request) {
    (void)request;
    static char reply[1024 * 1024 + 2];
    memset(reply, 'a', sizeof(reply) - 1);
    return reply;
}
uint64_t half(uint64_t n) { return n / 2; }
double root(double n) { return sqrt(n); }
double diagonal(double a, double b) { return hypot(a, b); }
uint64_t measured(uint64_t a, uint64_t b) { return a == 12 && b == 5 ? 13 : 0; }
uint64_t wrong(uint64_t a, uint64_t b) { return a + b; }
double negative(double n) { return -n; }
double too_large(double n) { (void)n; return 0x1p64; }
double invalid(double n) { (void)n; return NAN; }
C
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror "${link[@]}" "$work/existing.c" -lm -o "$library"
run emit bean "$receipt" "${plugin[@]}" --plugin-entry matching_fact=lookup:text >"$work/text.bean"
cmp "$work/checked.bean" "$work/text.bean"
reject 'no proof steps' --plugin-entry matching_fact=empty:text
reject 'exceeded 1 MiB' --plugin-entry matching_fact=large:text
reject 'missing unknown' --plugin-entry matching_fact=unknown:text
reject 'numeric plugin needs an equation' --plugin-entry matching_fact=half:u64
reject 'cannot use both' --plugin-entry matching_fact=lookup:text --plugin-host matching_fact=/bin/sh
reject 'duplicate entry' --plugin-entry matching_fact=lookup:text --plugin-entry matching_fact=lookup:text
reject 'cannot run executable plugins' --offline --plugin-entry matching_fact=lookup:text
reject 'expected a C function type' --plugin-entry matching_fact=lookup:pointer
reject 'requires --plugin' --plugin-entry other=lookup:text

receipt=examples/plugins/tile_count.bean
plugin=(--plugin "layout=$library")
run emit bean "$receipt" --plugin-entry layout=root:f64 "${plugin[@]}" >"$work/square.bean"
grep -q 'choose 17' "$work/square.bean"
run replay "$receipt" "$work/square.bean"
run emit bean "$receipt" --offline >"$work/offline.bean"
cmp "$work/offline.bean" "$work/square.bean"
if [[ $(uname -s) == Linux ]]; then
  math=$("${CC:-cc}" -print-file-name=libm.so.6)
  if [[ $math == /* && -f $math ]]; then
    run emit bean "$receipt" --plugin "layout=$math" --plugin-entry layout=sqrt:f64 >"$work/libm.bean"
    cmp "$work/libm.bean" "$work/square.bean"
  fi
fi
reject 'by definition could not prove' --plugin-entry layout=half:u64
for symbol in negative too_large invalid; do
  reject 'did not return a natural number' --plugin-entry "layout=$symbol:f64"
done
sed 's/side \* side is 289/34 is side + side/' "$receipt" >"$work/twice.bean"
run verdict "$work/twice.bean" "${plugin[@]}" --plugin-entry layout=half:u64
reject_root() {
  sed "s/289/$1/" examples/plugins/tile_count.bean >"$work/input.bean"
  receipt="$work/input.bean" reject "$2" --plugin-entry layout=root:f64
}
reject_root 290 'did not return a natural number'
reject_root 9007199254740993 'cannot be represented exactly'
# 67108865 squared plus one. sqrt rounds down to the integer 67108865.
reject_root 4503599761588226 'by definition could not prove'
echo 'Named C functions, checked numeric witnesses and offline replay passed.'

receipt=examples/plugins/diagonal.bean
plugin=(--plugin "measure=$library")
for entry in 'diagonal(f64,f64):f64' 'measured(u64,u64):u64'; do
  run emit bean "$receipt" "${plugin[@]}" --plugin-entry "measure=$entry" >"$work/direct.bean"
  grep -q 'choose 13' "$work/direct.bean"
  run replay "$receipt" "$work/direct.bean"
done
reject 'by definition could not prove' --plugin-entry 'measure=wrong(u64,u64):u64'

# Extended signatures use the system libffi ABI only in the worker.
if [[ $(uname -s) == Linux && $(uname -m) =~ ^(x86_64|aarch64)$ && -f $math && -f $("${CC:-cc}" -print-file-name=libffi.so.8) ]]; then
  receipt=examples/plugins/diagonal.bean
  plugin=(--plugin "measure=$math")
  run emit bean "$receipt" "${plugin[@]}" --plugin-entry 'measure=hypot(f64,f64):f64' >"$work/hypot.bean"
  grep -q 'choose 13' "$work/hypot.bean"
  run emit bean "$receipt" --offline >"$work/local.bean"
  cmp "$work/hypot.bean" "$work/local.bean"
  run replay "$receipt" "$work/hypot.bean"
  reject 'input count: expected 1' --plugin-entry measure=sqrt:f64
  reject 'expected a C function type' --plugin-entry 'measure=hypot(f64,ptr):f64'
  reject 'cannot run executable plugins' --offline --plugin-entry 'measure=hypot(f64,f64):f64'

  cat >"$work/mixed.c" <<'C'
#include <stdint.h>
int32_t mixed(uint8_t a, int8_t b, uint16_t c, int16_t d, uint32_t e,
              int32_t f, uint64_t g, int64_t h, float i, double j) {
    return a + 2*b + 3*c + 4*d + 5*e + 6*f + 7*g + 8*h + 9*i + 10*j;
}
int8_t negative(uint16_t input) { (void)input; return -1; }
float square_root(uint16_t input) { return input == 289 ? 17.0f : 0.0f; }
uint8_t narrow(uint8_t n) { return n; }
C
  "${CC:-cc}" -std=c11 -Wall -Wextra -Werror "${link[@]}" "$work/mixed.c" -o "$library"
  cat >"$work/mixed.bean" <<'BEAN'
theory Weighted total
  function total
    takes a: Nat
    takes b: Nat
    takes c: Nat
    takes d: Nat
    takes e: Nat
    takes f: Nat
    takes g: Nat
    takes h: Nat
    takes i: Nat
    takes j: Nat
    returns Nat
    a + 2*b + 3*c + 4*d + 5*e + 6*f + 7*g + 8*h + 9*i + 10*j

  law count
    then there is score: Nat, score is total 1 2 3 4 5 6 7 8 9 10
    ask weights
BEAN
  run emit bean "$work/mixed.bean" --plugin "weights=$library" \
    --plugin-entry 'weights=mixed(u8,i8,u16,i16,u32,i32,u64,i64,f32,f64):i32' >"$work/total.bean"
  grep -q 'choose 385' "$work/total.bean"
  receipt=examples/plugins/tile_count.bean
  plugin=(--plugin "layout=$library")
  reject 'outside the declared integer range' --plugin-entry 'layout=narrow(u8):u8'
  reject 'did not return a natural number' --plugin-entry 'layout=negative(u16):i8'
  run verdict "$receipt" "${plugin[@]}" --plugin-entry 'layout=square_root(u16):f32'
  echo 'System hypot, mixed arguments, narrow types and offline replay passed.'
fi

receipt=examples/plugins/receipt.bean
plugin=(--plugin "matching_fact=$library")
cat >"$work/chunks.c" <<'C'
#include "bean_plugin.h"
#include <string.h>

int32_t stream_receipt(const char *, size_t, bean_write_chunk, void *);

int32_t bad_chunk(const char *goal, size_t len, bean_write_chunk write, void *context) {
    if (stream_receipt(goal, len, write, context)) return -1;
    write(context, NULL, 1);
    return 0;
}
int32_t overflow(const char *goal, size_t len, bean_write_chunk write, void *context) {
    static const char block[1024 * 1024] = {0};
    if (stream_receipt(goal, len, write, context)) return -1;
    write(context, block, sizeof(block));
    return 0;
}
int32_t failed(const char *goal, size_t len, bean_write_chunk write, void *context) {
    stream_receipt(goal, len, write, context);
    return -9;
}
#if defined(__x86_64__) && defined(__linux__)
__attribute__((ms_abi))
int32_t windows_receipt(const char *goal, size_t len, bean_write_chunk write, void *context) {
    return stream_receipt(goal, len, write, context);
}
__attribute__((ms_abi))
uint64_t windows_half(uint64_t input) { return input / 2; }
__attribute__((ms_abi))
uint32_t windows_root(uint16_t input) { return input == 289 ? 17 : 0; }
uint32_t unix_root(uint16_t input) { return input == 289 ? 17 : 0; }
#endif
C
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror -Iinclude "${link[@]}" \
  examples/plugins/stream_receipt.c "$work/chunks.c" -o "$library"
check_stream() {
  run emit bean "$receipt" "${plugin[@]}" --plugin-entry "matching_fact=$1:callback" >"$work/chunks.bean"
  cmp "$work/checked.bean" "$work/chunks.bean"
}
check_stream stream_receipt
worker=(--plugin-worker "matching_fact=$bean")
run emit bean "$receipt" "${plugin[@]}" "${worker[@]}" --plugin-entry matching_fact=stream_receipt:callback >"$work/worker.bean"
cmp "$work/checked.bean" "$work/worker.bean"
reject 'duplicate worker' "${worker[@]}" "${worker[@]}"
reject 'expected a Bean worker' --plugin-worker "matching_fact=$work"
reject 'cannot run executable plugins' --offline "${worker[@]}"
reject 'already has' "${worker[@]}" --plugin-protocol matching_fact=node
reject 'requires a native --plugin' --plugin-worker "other=$bean"
reject 'null plugin output' --plugin-entry matching_fact=bad_chunk:callback
reject 'exceeded 1 MiB' --plugin-entry matching_fact=overflow:callback
reject 'returned error -9' --plugin-entry matching_fact=failed:callback
reject 'cannot run executable plugins' --offline --plugin-entry matching_fact=stream_receipt:callback
reject 'unsupported calling convention' --plugin-entry matching_fact=unknown/stream_receipt:callback
sed 's/given receipt/given invoice/' "$receipt" >"$work/renamed.bean"
receipt="$work/renamed.bean" reject "Unknown identifier 'receipt'" --plugin-entry matching_fact=stream_receipt:callback
receipt=examples/plugins/shipping.bean reject 'no proof steps' --plugin-entry matching_fact=stream_receipt:callback
echo 'Callback proof replay and rejection of partial or invalid answers passed.'
if [[ $(uname -sm) == 'Linux x86_64' ]]; then
  check_stream sysv64/stream_receipt
  check_stream win64/windows_receipt
  run verdict "$work/twice.bean" --plugin "layout=$library" --plugin-entry layout=win64/windows_half:u64
  if [[ -f $("${CC:-cc}" -print-file-name=libffi.so.8) ]]; then
    for entry in sysv64/unix_root win64/windows_root; do
      run emit bean examples/plugins/tile_count.bean --plugin "layout=$library" \
        --plugin-entry "layout=$entry(u16):u32" >"$work/root.bean"
      cmp "$work/square.bean" "$work/root.bean"
    done
    echo 'System V and Microsoft x64 callbacks and numeric functions agreed.'
  fi
fi
