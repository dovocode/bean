#!/usr/bin/env bash
# Requires a C compiler and Python 3.9+ with its development headers.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cargo build --quiet --offline
bean="${CARGO_TARGET_DIR:-target}/debug/bean"
receipt=examples/plugins/receipt.bean
prove() {
  local file=$1
  shift
  "$bean" emit bean "$receipt" --plugin "matching_fact=$file" --plugin-protocol matching_fact=python "$@"
}
reject() {
  local error=$1
  shift
  if prove "$@" >"$work/out" 2>"$work/error"; then
    echo "Expected failure: $error" >&2
    exit 1
  fi
  test ! -s "$work/out"
  grep -Fq "$error" "$work/error" || { cat "$work/error" >&2; exit 1; }
}

extension="$work/receipt$(python3 -c 'import sysconfig; print(sysconfig.get_config_var("EXT_SUFFIX"))')"
headers=$(python3 -c 'import sysconfig; print(sysconfig.get_path("include"))')
link=(-shared -fPIC)
if [[ $(uname -s) == Darwin ]]; then link=(-bundle -undefined dynamic_lookup); fi
cat >"$work/receipt.c" <<'C'
#include <Python.h>
#include <string.h>
static PyObject *prove(PyObject *self, PyObject *goal) {
    (void)self;
    const char *text = PyUnicode_AsUTF8(goal);
    if (!text) return NULL;
    if (!strstr(text, "receipt : paid") || !strstr(text, "⊢ paid\n")) {
        PyErr_SetString(PyExc_ValueError, "expected receipt goal");
        return NULL;
    }
    return PyUnicode_FromString("use receipt");
}
static PyMethodDef methods[] = {
    {"prove", prove, METH_O, NULL},
    {NULL, NULL, 0, NULL}
};
static struct PyModuleDef module = {
    PyModuleDef_HEAD_INIT, .m_name = "receipt", .m_size = -1, .m_methods = methods
};
PyMODINIT_FUNC PyInit_receipt(void) { return PyModule_Create(&module); }
C
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror -I"$headers" "${link[@]}" "$work/receipt.c" -o "$extension"
prove "$extension" >"$work/proof.bean"
grep -q 'use receipt' "$work/proof.bean"
receipt=examples/plugins/shipping.bean reject 'expected receipt goal' "$extension"
reject 'cannot run executable plugins' "$extension" --offline
reject 'already has' "$extension" --plugin-worker "matching_fact=$bean"
rm "$extension"
PATH="" "$bean" replay "$receipt" "$work/proof.bean"

prove examples/plugins/matching_fact.py >"$work/local.bean"
cmp "$work/local.bean" "$work/proof.bean"
module="$work/helper #1.py"
echo 'async def prove(goal): return ["use receipt"]' >"$module"
prove "$module" >"$work/async.bean"
cmp "$work/async.bean" "$work/proof.bean"
echo 'def prove(goal): return ["use paid"]' >"$module"
reject 'type mismatch' "$module"
echo 'def prove(goal): return ["use receipt\nsolve"]' >"$module"
reject 'one proof step' "$module"
echo 'def prove(goal): return True' >"$module"
reject 'expected proof text' "$module"
echo 'def prove(goal): print("use receipt"); raise ValueError("failed after writing")' >"$module"
reject 'failed after writing' "$module"
echo 'CPython extension, Python source, async proofs and offline replay passed.'
