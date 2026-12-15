#!/usr/bin/env bash
# Run in the repo root. Compare Bean instance resolution with Lean's own
# typeclass search, then recheck Bean's exported steps in Lean and Rocq.
# Set BEAN to an already built binary to skip 'cargo run'.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
bean=${BEAN:-cargo run --quiet --}

cat > "$work/Reference.lean" <<'LEAN'
inductive Crate (T : Type) : Type where
  | wrap (item : T) : Crate T
class inductive Sortable : Type → Prop where
  | by_number : Sortable Nat
  | by_crate (T : Type) (inner : Sortable T) : Sortable (Crate T)
class inductive Weighed : Type → Prop where
  | on_scale : Weighed Nat
class inductive Shippable : Type → Prop where
  | by_weight (T : Type) (weight : Weighed T) : Shippable T
  | by_sorting (T : Type) (order : Sortable T) : Shippable T
instance numbers_sort : Sortable Nat := .by_number
instance crates_sort {T : Type} [inner : Sortable T] : Sortable (Crate T) := .by_crate T inner
instance numbers_weigh : Weighed Nat := .on_scale
instance ship_by_sorting {T : Type} [order : Sortable T] : Shippable T := .by_sorting T order
instance (priority := 2000) ship_by_weight {T : Type} [weight : Weighed T] : Shippable T := .by_weight T weight
#synth Sortable (Crate (Crate Nat))
#synth Shippable Nat
#synth Shippable (Crate Nat)
example (Item : Type) [Sortable Item] : Shippable (Crate Item) := inferInstance
LEAN

# The first instance Lean selects for each goal, in order.
lean "$work/Reference.lean" > "$work/lean_choices"
grep -o '^@\?[a-z_]*' "$work/lean_choices" | tr -d '@' > "$work/lean_first"

$bean emit bean examples/instances.bean > "$work/saved.bean"
for law in nested_crates_sort numbers_ship crates_ship; do
  sed -n "/^  law $law\$/,/^\$/p" "$work/saved.bean" | sed -n 's/^    apply //p' | head -n 1
done > "$work/bean_first"
diff "$work/lean_first" "$work/bean_first"
test "$(wc -l < "$work/bean_first")" = 3
echo "Lean and Bean select the same first instance for 3 goals: $(tr '\n' ' ' < "$work/bean_first")"

# Without the crate instance both searches must fail on the crate goals.
sed '/^instance crates_sort/d' "$work/Reference.lean" > "$work/Removed.lean"
if lean "$work/Removed.lean" > "$work/error" 2>&1; then
  echo "Lean resolved a crate goal without crates_sort" >&2
  exit 1
fi
grep -q 'failed to synthesize' "$work/error" || { cat "$work/error" >&2; exit 1; }
sed '/^  instance crates_sort$/d; /^  remove instance crates_sort$/d' examples/instances.bean > "$work/removed.bean"
for mode in verdict 'emit bean' 'emit lean' 'emit rocq'; do
  if $bean $mode "$work/removed.bean" > "$work/out" 2> "$work/error"; then
    echo "bean $mode resolved a crate goal without crates_sort" >&2
    exit 1
  fi
  test ! -s "$work/out"
  grep -q '(nested_crates_sort): line 56: find instance found no instance' "$work/error" || { cat "$work/error" >&2; exit 1; }
done
echo "Lean and Bean both reject the crate goals after removing crates_sort."

# The saved steps replay without any search.
$bean replay examples/instances.bean "$work/saved.bean" | grep -q 'ALL PROOFS CHECK (replayed 10 laws)'
if grep -q 'instance' "$work/saved.bean"; then
  echo "the saved proof still contains an instance search" >&2
  exit 1
fi

# Lean rechecks the exported steps. A wrong step must fail there too.
$bean emit lean examples/instances.bean > "$work/Instances.lean"
lean -DwarningAsError=true "$work/Instances.lean" > "$work/report"
test "$(grep -c 'does not depend on any axioms' "$work/report")" = 10
sed '0,/apply ship_by_sorting/s//apply ship_by_weight/' "$work/Instances.lean" > "$work/Wrong.lean"
! cmp -s "$work/Instances.lean" "$work/Wrong.lean"
if lean "$work/Wrong.lean" > "$work/error" 2>&1; then
  echo "Lean accepted the weight route for a crate" >&2
  exit 1
fi
echo "Lean checked 10 exported laws without axioms and rejected a changed step."

$bean emit rocq examples/instances.bean > "$work/Instances.v"
(cd "$work" && rocq compile Instances.v > rocq_report)
if grep -v 'Closed under the global context' "$work/rocq_report" | grep -q .; then
  cat "$work/rocq_report" >&2
  exit 1
fi
echo "Rocq checked the exported laws without assumptions."
