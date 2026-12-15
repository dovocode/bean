#!/usr/bin/env bash
# A01, G17. Verify exactly the commit under test in an independent checkout.
set -euo pipefail
revision=$(git rev-parse --verify HEAD)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git clone --quiet --no-local --no-checkout . "$work/bean"
cd "$work/bean"
git checkout -q --detach "$revision"
unset RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
export CARGO_HOME="$work/cargo" CARGO_TARGET_DIR="$work/build" CARGO_NET_OFFLINE=true
mkdir "$CARGO_HOME"
cargo build --locked --offline
cargo test --locked --offline --quiet
bean="$CARGO_TARGET_DIR/debug/bean"
# Vary the bound between runs. The invalid twin must fail on the second root.
bound=$((RANDOM + 1))
cat > "$work/fresh.bean" <<MODEL
model Offline check
  seats = 0
  also start with seats = $bound
  rule reset
    then seats = 0
  always seats <= $bound
MODEL
env -i PATH="" "$bean" prove "$work/fresh.bean" | grep -F 'Proved Offline check'
sed 's/<=/</' "$work/fresh.bean" > "$work/broken.bean"
if env -i PATH="" "$bean" prove "$work/broken.bean" > "$work/out" 2> "$work/error"; then
  echo 'Bean accepted a broken bound' >&2
  exit 1
fi
test ! -s "$work/out"
grep -F 'disproved after 0 steps' "$work/error"
grep -F "initial: seats = $bound" "$work/error"
env -i PATH="" "$bean" verdict --emit-proof-terms examples/order_policies.bean
test -z "$(git status --porcelain)"
echo "Independent offline checkout passed at $revision"
