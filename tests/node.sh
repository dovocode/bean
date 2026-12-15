#!/usr/bin/env bash
# Run with Node.js, its Node-API headers and a C compiler.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cargo build --quiet --offline
bean="${CARGO_TARGET_DIR:-target}/debug/bean"
receipt=examples/plugins/receipt.bean
addon="$work/receipt #1.node"
headers="${NODE_INCLUDE_DIR:-$(dirname "$(node -p process.execPath)")/../include/node}"
link=(-shared -fPIC)
if [[ $(uname -s) == Darwin ]]; then link=(-bundle -undefined dynamic_lookup); fi

cat >"$work/receipt.c" <<'C'
#include <node_api.h>
#include <string.h>

static napi_value prove(napi_env env, napi_callback_info info) {
    napi_value input, result;
    size_t argc = 1;
    char goal[1024];
    if (napi_get_cb_info(env, info, &argc, &input, NULL, NULL) != napi_ok || argc != 1 ||
        napi_get_value_string_utf8(env, input, goal, sizeof goal, NULL) != napi_ok ||
        !strstr(goal, "receipt : paid") || !strstr(goal, "⊢ paid\n")) {
        napi_throw_error(env, NULL, "expected receipt goal");
        return NULL;
    }
    napi_create_string_utf8(env, "use receipt", NAPI_AUTO_LENGTH, &result);
    return result;
}

NAPI_MODULE_INIT() {
    napi_value function;
    napi_create_function(env, "prove", NAPI_AUTO_LENGTH, prove, NULL, &function);
    napi_set_named_property(env, exports, "prove", function);
    return exports;
}
C
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror -I"$headers" "${link[@]}" "$work/receipt.c" -o "$addon"

prove() {
  local file=$1
  shift
  "$bean" emit bean "$receipt" --plugin "matching_fact=$file" --plugin-protocol matching_fact=node "$@"
}
reject() {
  local error=$1
  shift
  if prove "$@" >"$work/output" 2>"$work/error"; then
    echo "expected rejection: $error" >&2
    exit 1
  fi
  test ! -s "$work/output"
  grep -Fq "$error" "$work/error" || { cat "$work/error" >&2; exit 1; }
}

prove "$addon" >"$work/proof.bean"
grep -q 'use receipt' "$work/proof.bean"
receipt=examples/plugins/shipping.bean reject 'expected receipt goal' "$addon"
reject 'cannot run executable plugins' "$addon" --offline
rm "$addon"
PATH="" "$bean" replay "$receipt" "$work/proof.bean"

module="$work/helper #1.mjs"
cp examples/plugins/matching_fact.mjs "$module"
prove "$module" >"$work/module.bean"
cmp "$work/module.bean" "$work/proof.bean"
receipt=examples/plugins/shipping.bean prove "$module" >"$work/shipping.bean"
grep -q 'use tracking' "$work/shipping.bean"
reject 'already has' "$module" --plugin-entry matching_fact=foo:callback
reject 'already has' "$module" --plugin-host matching_fact=node
reject 'already has' "$module" --plugin-protocol matching_fact=node

module="$work/check.cjs"
echo 'exports.prove = () => "use receipt"' >"$module"
prove "$module" >"$work/common.bean"
cmp "$work/common.bean" "$work/proof.bean"
echo 'exports.prove = () => ["use paid"]' >"$module"
reject 'type mismatch' "$module"
echo 'exports.prove = () => ["use receipt", "use receipt"]' >"$module"
reject 'no remaining goals' "$module"
echo 'exports.prove = () => ["use receipt\nsolve"]' >"$module"
reject 'one proof step' "$module"
echo 'exports.prove = () => ({verified: true})' >"$module"
reject 'expected proof text' "$module"
echo 'exports.prove = () => "x".repeat(1024 * 1024 + 1)' >"$module"
reject 'exceeded 1 MiB' "$module"
echo 'exports.prove = async () => { console.log("use receipt"); throw Error("failed after writing") }' >"$module"
reject 'failed after writing' "$module"
echo 'exports.prove = () => { setInterval(() => {}, 1000); return "use receipt" }' >"$module"
reject 'inconclusive: plugin timed out' "$module" --timeout-ms 300
echo 'Node-API addon, async ESM, CommonJS, failed helpers and offline replay passed.'
