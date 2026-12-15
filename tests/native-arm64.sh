#!/usr/bin/env bash
# Native ARM64 verification on Apple silicon or Linux.
# Usage: bash tests/native-arm64.sh  (optional: CC, CARGO_TARGET_DIR)
set -euo pipefail
ulimit -c 0

_work=""
cleanup() { if [[ -n ${_work:-} ]]; then rm -rf "$_work"; fi; }

check_host() {
  local os arch cc host expected libffi libm
  os=$(uname -s)
  arch=$(uname -m)
  case "$os $arch" in
    'Linux aarch64') expected=aarch64-unknown-linux-gnu ;;
    'Darwin arm64') expected=aarch64-apple-darwin ;;
    *) echo "Native ARM64 verification requires Linux aarch64 or Darwin arm64. Got $os $arch." >&2
       return 1 ;;
  esac
  if [[ -n ${RUNNER_ARCH:-} && $RUNNER_ARCH != ARM64 ]]; then
    echo "Expected RUNNER_ARCH=ARM64, got ${RUNNER_ARCH}." >&2
    return 1
  fi
  cc=${CC:-cc}
  for tool in "$cc" rustc cargo; do
    command -v "$tool" >/dev/null 2>&1 || { echo "Missing required tool: $tool" >&2; return 1; }
  done
  host=$(rustc -vV | awk '/^host: / { print $2 }')
  [[ $host == "$expected" ]] || { echo "Expected rustc host $expected, got ${host:-unknown}." >&2; return 1; }
  echo "Host: $(uname -srm) | $(rustc -V) | $host"
  if [[ $os == Darwin ]]; then
    [[ $(sysctl -n hw.optional.arm64) == 1 ]] || { echo 'Apple silicon required.' >&2; return 1; }
    return 0
  fi
  libffi=$("$cc" -print-file-name=libffi.so.8)
  libm=$("$cc" -print-file-name=libm.so.6)
  [[ $libffi == /* && -f $libffi ]] || { echo "Missing libffi.so.8 via ${cc} (got '${libffi}')." >&2; return 1; }
  [[ $libm == /* && -f $libm ]] || { echo "Missing libm.so.6 via ${cc} (got '${libm}')." >&2; return 1; }
  echo "libffi=$libffi | libm=$libm"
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
  cargo build --locked --offline
  bean="${CARGO_TARGET_DIR:-target}/debug/bean"
  if [[ $(uname -s) == Darwin ]]; then
    [[ $(lipo -archs "$bean") == arm64 ]] || { echo "Expected a native arm64 Mach-O executable at $bean" >&2; exit 1; }
    file "$bean"
  else
    check_elf_aarch64 "$bean"
  fi
  cargo test --locked --offline
  bash tests/native.sh | tee "$_work/native.log"
  grep -Fq 'Callback proof replay and rejection of partial or invalid answers passed.' "$_work/native.log"
  if [[ $(uname -s) == Linux ]]; then
    grep -Fq 'System hypot, mixed arguments, narrow types and offline replay passed.' "$_work/native.log"
  fi
  check_examples "$bean"
  echo "Native ARM64 $(uname -s) verification passed."
}

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then
  main "$@"
fi
