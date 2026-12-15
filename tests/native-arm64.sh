#!/usr/bin/env bash
# Native ARM64 Linux verification for Bean (local host or manual CI).
# Usage: bash tests/native-arm64.sh  (optional: CC, CARGO_TARGET_DIR)
set -euo pipefail
ulimit -c 0

_work=""
cleanup() { if [[ -n ${_work:-} ]]; then rm -rf "$_work"; fi; }

check_host() {
  local os arch cc host libffi libm
  os=$(uname -s)
  arch=$(uname -m)
  if [[ $os != Linux || $arch != aarch64 ]]; then
    echo "Native ARM64 verification requires Linux aarch64; got ${os} ${arch}." >&2
    return 1
  fi
  if [[ -n ${RUNNER_ARCH:-} && $RUNNER_ARCH != ARM64 ]]; then
    echo "Expected RUNNER_ARCH=ARM64, got ${RUNNER_ARCH}." >&2
    return 1
  fi
  cc=${CC:-cc}
  for tool in "$cc" rustc cargo; do
    command -v "$tool" >/dev/null 2>&1 || { echo "Missing required tool: $tool" >&2; return 1; }
  done
  host=$(rustc -vV | awk '/^host: / { print $2 }')
  [[ $host == aarch64-unknown-linux-gnu ]] || { echo "Expected rustc host aarch64-unknown-linux-gnu, got ${host:-unknown}." >&2; return 1; }
  libffi=$("$cc" -print-file-name=libffi.so.8)
  libm=$("$cc" -print-file-name=libm.so.6)
  [[ $libffi == /* && -f $libffi ]] || { echo "Missing libffi.so.8 via ${cc} (got '${libffi}')." >&2; return 1; }
  [[ $libm == /* && -f $libm ]] || { echo "Missing libm.so.6 via ${cc} (got '${libm}')." >&2; return 1; }
  echo "Host: $(uname -srm) | $(rustc -V) | libffi=$libffi | libm=$libm"
}

check_elf_aarch64() {
  local file=$1 header
  [[ -f $file ]] || { echo "Missing ELF file: $file" >&2; return 1; }
  header=$(od -An -tx1 -N20 "$file" | tr -s ' \n' ' ' | sed 's/^ //; s/ $//')
  # shellcheck disable=SC2086
  set -- $header
  if [[ $# -lt 20 || $1$2$3$4 != 7f454c46 || $5 != 02 || $6 != 01 || ${19}${20} != b700 ]]; then
    echo "Expected 64-bit little-endian AArch64 ELF for $file; got: $header" >&2
    return 1
  fi
}

check_examples() {
  local bean=$1 file count=0
  while IFS= read -r file; do
    if grep -q '^theory ' "$file"; then
      env PATH="" "$bean" verdict "$file" --offline >/dev/null
      count=$((count + 1))
    fi
  done < <(find examples -name '*.bean' | LC_ALL=C sort)
  [[ $count -gt 0 ]] || { echo 'No theory examples found under examples/.' >&2; return 1; }
  env PATH="" "$bean" verdict --emit-proof-terms examples/impossible/fermat_frontier.bean >/dev/null
  echo "Verified ${count} offline theory examples and examples/impossible/fermat_frontier.bean."
}

main() {
  local repo_root bean
  repo_root=$(CDPATH="" cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
  cd "$repo_root"
  check_host
  _work=$(mktemp -d)
  trap cleanup EXIT
  cargo test --locked --offline
  cargo build --locked --offline
  bean="${CARGO_TARGET_DIR:-target}/debug/bean"
  check_elf_aarch64 "$bean"
  bash tests/native.sh | tee "$_work/native.log"
  grep -Fq 'System hypot, mixed arguments, narrow types and offline replay passed.' "$_work/native.log"
  check_examples "$bean"
  echo 'Native ARM64 Linux verification passed.'
}

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then
  main "$@"
fi
