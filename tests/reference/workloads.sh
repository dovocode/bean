#!/usr/bin/env bash
# The timing includes process startup. Run the same generated tree through
# two sequential, optimized native builds. Numbers apply to this host only.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
base=target/reference/projects/Bend/tests
for case in cost/shared_tree_walk rfc/drop_spine run/f32_read_round_once run/f32_fixed_text run/f32_neg_const_js; do
  path=$base/$case.bend
  if [[ ! -f $path ]]; then echo "Missing Bend reference: $path" >&2; exit 2; fi
  expected=$(awk -v path="tests/$case.bend" '$1=="BendLang/Bend" && $3==path {print $4}' target/parity-inventory/files.tsv)
  test "$(git hash-object "$path")" = "$expected"
  cp "$path" "$work/"
done
"${CARGO_TARGET_DIR:-target}/debug/bean" emit rust examples/tariffs.bean >"$work/tree.rs"
cd "$work"
for file in *.bend; do
  sed -n 's/^#|//p' "$file" >expected
  test -s expected
  bend "$file" -o native
  bend "$file" -o app.js
  ./native >got
  diff expected got
  node app.js >got
  diff expected got
  echo "Bend native and JS agreed with the pinned $file output."
done
cat >>tree.rs <<'RS'
fn tree(depth:u32, n:i64) -> std::sync::Arc<Parcel> {
    if depth == 0 { single(n) }
    else { group(tree(depth-1, n*2),tree(depth-1,n*2+1)) }
}
fn main() {
    let root = tree(15,1);
    println!("{}n", price(root.clone()) + price(root));
}
RS
rustc -C opt-level=2 tree.rs -o bean_tree
sed 's/gen(4n, 1)/gen(15n, 1)/' shared_tree_walk.bend >large.bend
bend large.bend -o large.c
"${CC:-clang}" -O2 large.c -pthread -lm -o bend_tree
# Sum of [2^15, 2^16) twice. This fits both U32 and Int.
expected=$((32768 * (32768 + 65535)))n
export OMP_NUM_THREADS=1
for prog in bean_tree bend_tree; do test "$(./"$prog")" = "$expected"; done
uname -sm
rustc --version
"${CC:-clang}" --version | head -1
failures=0
for round in 1 2 3 4 5; do
  order="bean_tree bend_tree"
  if ((round % 2 == 0)); then order="bend_tree bean_tree"; fi
  for prog in $order; do
    start=$EPOCHREALTIME
    if /usr/bin/time -f "%M" -o sample "./$prog" >got && [[ $(cat got) = "$expected" ]]; then
      stop=$EPOCHREALTIME
      elapsed=$(awk -v start="$start" -v stop="$stop" 'BEGIN {printf "%.6f",stop-start}')
      read -r rss <sample
      echo "$prog round $round: $elapsed s $rss KiB"
      echo "$elapsed $rss" >>"$prog.samples"
      if ((rss > 262144)); then failures=$((failures+1)); fi
    else
      failures=$((failures+1))
    fi
  done
done
echo "$failures failures across 10 runs (256 MiB budget per process)"
test "$failures" = 0
for prog in bean_tree bend_tree; do
  echo "$prog seconds min/median/max: $(sort -n "$prog.samples" | awk 'NR==1||NR==3||NR==5{printf "%s ",$1}')"
done
