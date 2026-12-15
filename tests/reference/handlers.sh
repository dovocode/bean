#!/usr/bin/env bash
# Run the pinned Bend handlers unchanged in small deterministic hosts.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
base=${BEND_EFFECTS:-$(dirname "$(realpath "$(command -v bend)")")/../bend2/effs}
for name in sleep.c sleep.js audio_open.js audio_write.js audio_close.js window_frame.js window_close.js; do
  cp "$base/$name" "$work/"
  expected=$(awk -v path="bend2/effs/$name" '$1=="BendLang/Bend" && $3==path {print $4}' target/parity-inventory/files.tsv)
  test "$(git hash-object "$work/$name")" = "$expected"
done
cp tests/reference/handlers/* "$work"
bean="${CARGO_TARGET_DIR:-target}/debug/bean"
"$bean" verdict examples/frames.bean
"$bean" emit typescript examples/frames.bean >"$work/app.ts"
sed 's/focus_lost => open(false/focus_lost => open(true/' examples/frames.bean >"$work/stuck.bean"
if "$bean" verdict "$work/stuck.bean" >"$work/out" 2>&1; then exit 1; fi
grep -q losing_focus_releases_the_key "$work/out"
cd "$work"
"${CC:-cc}" -std=c11 -O2 sleep_host.c -o sleep_host
./sleep_host
tsc --target es2022 --module es2022 --strict app.ts
mv app.js app.mjs
node frame_host.mjs
echo 'Checked Bend sleep registration in C and JS, headless frames and silent audio with Bean.'
