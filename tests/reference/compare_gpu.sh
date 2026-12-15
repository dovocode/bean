#!/usr/bin/env bash
# Optional independent WebGPU run of the exported WGSL.
set -euo pipefail
cargo build --offline --quiet
bean="${CARGO_TARGET_DIR:-target}/debug/bean"
batch=examples/batch.bean
compare() {
  local mode=$1 function=$2 input=$3 expected=$4
  local native webgpu
  native=$(PATH="" "$bean" gpu "$batch" "$mode" "$function" <<< "$input")
  webgpu=$({ echo "$input"; "$bean" emit wgsl "$batch"; } |
    deno run --no-config --no-lock --no-prompt --cached-only tests/reference/webgpu.js "${mode}_$function")
  test "$native" = "$expected"
  test "$webgpu" = "$expected"
}
compare map double '-2 4 25' '-4 8 50'
compare reduce product '2 3 4' '24'
compare reduce total "$(seq -s ' ' 1 4097)" '8394753'
batch=examples/template_fees.bean
compare map add_two '0 40 100' '2 42 102'
compare map sixteen_times '-1 0 3' '-16 0 48'
