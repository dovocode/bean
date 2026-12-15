#!/usr/bin/env bash
# Run from the repository root with cargo, rustc, go, tsc, and node on PATH.
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
emit_targets() {
  local model=$1 output=$2
  cargo run --quiet -- emit rust "$model" > "$output.rs"
  cargo run --quiet -- emit go "$model" > "$output.go"
  cargo run --quiet -- emit typescript "$model" > "$output.ts"
}

compile_ts() {
  tsc --strict --noUncheckedIndexedAccess --exactOptionalPropertyTypes \
    --target es2022 --module commonjs "$@"
}

emit_targets examples/seats.bean "$work/seats"

cat > "$work/main.rs" <<'RS'
mod seats;
fn main() {
    let empty = seats::State::start();
    assert_eq!(empty.value("seats taken"), Some(0));
    assert!(empty.step("cancel").is_none());
    let full = empty.step("reserve").unwrap().step("reserve").unwrap();
    assert_eq!(full.value("seats taken"), Some(2));
    assert!(full.step("reserve").is_none());
    assert_eq!(full.step("cancel").unwrap().value("seats taken"), Some(1));
    assert_eq!(empty.value("seats taken"), Some(0));
    assert!(empty.step("unknown").is_none());
    assert!(empty.value("unknown").is_none());
}
RS
rustc --edition 2021 "$work/main.rs" -o "$work/booking"
"$work/booking"

cat > "$work/seats_test.go" <<'GO'
package bean
import "testing"

func TestBooking(t *testing.T) {
    empty := Start()
    if v, ok := empty.Value("seats taken"); !ok || v != 0 { t.Fatal("initial count") }
    if _, ok := empty.Step("cancel"); ok { t.Fatal("cancel on empty") }
    one, ok := empty.Step("reserve")
    if !ok { t.Fatal("first reservation") }
    full, ok := one.Step("reserve")
    if !ok { t.Fatal("second reservation") }
    if v, ok := full.Value("seats taken"); !ok || v != 2 { t.Fatal("full count") }
    if _, ok := full.Step("reserve"); ok { t.Fatal("reserve on full") }
    again, ok := full.Step("cancel")
    if !ok { t.Fatal("cancel on full") }
    if v, ok := again.Value("seats taken"); !ok || v != 1 { t.Fatal("cancel count") }
    if v, _ := empty.Value("seats taken"); v != 0 { t.Fatal("modified original") }
    if _, ok := empty.Step("unknown"); ok { t.Fatal("unknown action") }
    if _, ok := empty.Value("unknown"); ok { t.Fatal("unknown field") }
}
GO
go test "$work/seats.go" "$work/seats_test.go"

cat > "$work/booking.ts" <<'TS'
import { State } from "./seats";
const empty = State.start();
const full = empty.step("reserve")?.step("reserve");
if (empty.step("cancel") !== undefined || full?.value("seats taken") !== 2
    || full.step("reserve") !== undefined || full.step("cancel")?.value("seats taken") !== 1
    || empty.value("seats taken") !== 0 || empty.step("unknown") !== undefined
    || empty.value("unknown") !== undefined) {
    throw new Error("booking transitions disagree with the model");
}
TS
compile_ts --outDir "$work/js" "$work/booking.ts"
node "$work/js/booking.js"
echo "Booking transitions passed in Rust, Go, and TypeScript."

fixtures="$PWD/tests/targets"
# Each table lists fields, actions, then state | values | destinations.
# Rows follow discovery order and "-" marks a disabled action.
for model in workflow idle inbox; do
  output="$work/$model"
  expected="$fixtures/$model.txt"
  mkdir "$output"
  emit_targets "$fixtures/$model.bean" "$output/graph"
  cp "$fixtures"/graph_check* "$output/"

  rustc --edition 2021 "$output/graph_check.rs" -o "$output/graph_check"
  "$output/graph_check" "$expected"
  go test -count=1 "$output/graph.go" "$output/graph_check_test.go" -args "$expected"
  compile_ts --outDir "$output/js" "$output/graph_check.ts"
  node -e 'require(process.argv[1]).checkGraph(require("node:fs").readFileSync(process.argv[2], "utf8"))' \
    "$output/js/graph_check.js" "$expected"
  echo "$model graph matched the expected table in Rust, Go, and TypeScript."
done

cargo run --quiet -- emit typescript "$fixtures/grid.bean" > "$work/grid.ts"
compile_ts --noEmit "$work/grid.ts"
echo "The 16,384-state grid compiled under strict TypeScript settings."

# Unbounded parameterized model (proved symbolically, emitted with runtime parameter validation)
mkdir "$work/bank"
emit_targets examples/unbounded_bank.bean "$work/bank/bank"

cat > "$work/bank/main.rs" <<'RS'
mod bank;
fn main() {
    assert!(bank::State::start(-1, 5).is_none());
    let s0 = bank::State::start(10, 5).expect("valid balances");
    let s1 = s0.step("lock alice").unwrap();
    let s2 = s1.step("release to bob").unwrap();
    assert_eq!(s2.value("alice"), Some(9));
    assert_eq!(s2.value("bob"), Some(6));
    assert_eq!(s2.value("escrow"), Some(0));
    assert!(s2.step("release to bob").is_none());
}
RS
rustc --edition 2021 "$work/bank/main.rs" -o "$work/bank/run"
"$work/bank/run"

cat > "$work/bank/bank_test.go" <<'GO'
package bean
import "testing"

func TestUnboundedBank(t *testing.T) {
    if _, ok := Start(-1, 5); ok { t.Fatal("negative initial balance allowed") }
    s0, ok := Start(10, 5)
    if !ok { t.Fatal("valid start failed") }
    s1, ok := s0.Step("lock alice")
    if !ok { t.Fatal("lock failed") }
    s2, ok := s1.Step("release to bob")
    if !ok { t.Fatal("release failed") }
    a, _ := s2.Value("alice")
    b, _ := s2.Value("bob")
    e, _ := s2.Value("escrow")
    if a != 9 || b != 6 || e != 0 { t.Fatalf("unexpected balances %d %d %d", a, b, e) }
    if _, ok := s2.Step("release to bob"); ok { t.Fatal("empty escrow released") }
}
GO
go test -count=1 "$work/bank/bank.go" "$work/bank/bank_test.go"

cat > "$work/bank/check.ts" <<'TS'
import { State } from "./bank";
if (State.start(-1, 5) !== undefined) throw new Error("negative balance allowed");
const s0 = State.start(10, 5);
if (!s0) throw new Error("valid start failed");
const s2 = s0.step("lock alice")?.step("release to bob");
if (s2?.value("alice") !== 9 || s2.value("bob") !== 6 || s2.value("escrow") !== 0
    || s2.step("release to bob") !== undefined) {
  throw new Error("unbounded bank mismatch");
}
TS
compile_ts --outDir "$work/bank/js" "$work/bank/check.ts"
node "$work/bank/js/check.js"
echo "Symbolically proved Unbounded Escrow Ledger passed in Rust, Go, and TypeScript."

# Distributed protocol with enums and groups: Raft Leader Election
mkdir "$work/raft"
emit_targets examples/raft_election.bean "$work/raft/raft"

cat > "$work/raft/main.rs" <<'RS'
mod raft;
fn main() {
    let s = raft::State::start();
    assert_eq!(s.value_name("nodes 1 role"), Some("follower"));
    let s = s.step("start election (1)").unwrap();
    assert_eq!(s.value_name("nodes 1 role"), Some("candidate"));
    assert!(s.step("win election (1)").is_none());
    let s = s.step("grant vote (2, 1)").unwrap();
    let s = s.step("win election (1)").unwrap();
    assert_eq!(s.value_name("nodes 1 role"), Some("leader"));
    assert_eq!(s.value("nodes 1 term"), Some(1));
}
RS
rustc --edition 2021 "$work/raft/main.rs" -o "$work/raft/run"
"$work/raft/run"

cat > "$work/raft/raft_test.go" <<'GO'
package bean
import "testing"

func TestRaft(t *testing.T) {
    s := Start()
    if r, ok := s.ValueName("nodes 1 role"); !ok || r != "follower" { t.Fatal("initial role") }
    s, ok := s.Step("start election (1)")
    if !ok { t.Fatal("start election") }
    if _, ok := s.Step("win election (1)"); ok { t.Fatal("won without majority") }
    s, ok = s.Step("grant vote (2, 1)")
    if !ok { t.Fatal("grant vote") }
    s, ok = s.Step("win election (1)")
    if !ok { t.Fatal("win election") }
    if r, ok := s.ValueName("nodes 1 role"); !ok || r != "leader" { t.Fatal("expected leader") }
}
GO
go test -count=1 "$work/raft/raft.go" "$work/raft/raft_test.go"

cat > "$work/raft/check.ts" <<'TS'
import { State } from "./raft";
const s0 = State.start();
if (s0.valueName("nodes 1 role") !== "follower") throw new Error("initial role");
const s1 = s0.step("start election (1)");
if (!s1 || s1.step("win election (1)") !== undefined) throw new Error("won without quorum");
const s3 = s1.step("grant vote (2, 1)")?.step("win election (1)");
if (s3?.valueName("nodes 1 role") !== "leader" || s3.value("nodes 1 term") !== 1) {
  throw new Error("expected leader in term 1");
}
TS
compile_ts --outDir "$work/raft/js" "$work/raft/check.ts"
node "$work/raft/js/check.js"
echo "Raft Leader Election compiled and passed in Rust, Go, and TypeScript."

# Lean + Bend parallel program: Parallel Trees (parallel bend/fold in Rust, Go, and strict TS!)
mkdir "$work/trees"
emit_targets examples/parallel_trees.bean "$work/trees/trees"

cat > "$work/trees/main.rs" <<'RS'
mod trees;
fn main() {
    let t = trees::range_tree(1, 4096);
    assert_eq!(trees::tree_size(t.clone()), 4096);
    assert_eq!(trees::tree_sum(t.clone()), 4096 * 4097 / 2);
    let m = trees::tree_mirror(t.clone());
    assert_eq!(trees::tree_sum(m.clone()), 4096 * 4097 / 2);
    assert_eq!(trees::tree_mirror(m), t);
    let inc = trees::tree_inc(t);
    assert_eq!(trees::tree_sum(inc), 4096 * 4097 / 2 + 4096);
}
RS
rustc --edition 2021 "$work/trees/main.rs" -o "$work/trees/run"
"$work/trees/run"

cat > "$work/trees/trees_test.go" <<'GO'
package bean
import "testing"

func TestParallelTrees(t *testing.T) {
    tr := RangeTree(1, 4096)
    want := int64(4096 * 4097 / 2)
    if s := TreeSize(tr); s != 4096 { t.Fatalf("size = %d", s) }
    if sum := TreeSum(tr); sum != want { t.Fatalf("sum = %d, want %d", sum, want) }
    m := TreeMirror(tr)
    if sum := TreeSum(m); sum != want { t.Fatalf("mirror sum = %d", sum) }
    if sum := TreeSum(TreeInc(tr)); sum != want+4096 { t.Fatalf("inc sum = %d", sum) }
}
GO
go test -count=1 "$work/trees/trees.go" "$work/trees/trees_test.go"

cat > "$work/trees/check.ts" <<'TS'
import { range_tree, tree_sum, tree_size, tree_mirror, tree_inc } from "./trees";
const tr = range_tree(1, 4096);
const want = (4096 * 4097) / 2;
if (tree_size(tr) !== 4096 || tree_sum(tr) !== want
    || tree_sum(tree_mirror(tr)) !== want
    || tree_sum(tree_inc(tr)) !== want + 4096) {
  throw new Error("parallel trees mismatch");
}
TS
compile_ts --outDir "$work/trees/js" "$work/trees/check.ts"
node "$work/trees/js/check.js"
echo "Parallel Trees (Lean + Bend) compiled and passed in Rust, Go, and TypeScript."

# Lean + Bend verified compiler pass: Expression Optimizer
mkdir "$work/opt"
emit_targets examples/expr_optimizer.bean "$work/opt/opt"

cat > "$work/opt/main.rs" <<'RS'
mod opt;
fn main() {
    let e = opt::add(opt::lit(0), opt::neg(opt::neg(opt::add(opt::lit(7), opt::lit(5)))));
    let s = opt::simplify(e.clone());
    assert_eq!(s, opt::lit(12));
    assert_eq!(opt::eval(s), opt::eval(e));
}
RS
rustc --edition 2021 "$work/opt/main.rs" -o "$work/opt/run"
"$work/opt/run"

cat > "$work/opt/opt_test.go" <<'GO'
package bean
import "testing"

func TestExprOptimizer(t *testing.T) {
    e := NewAdd(NewLit(0), NewNeg(NewNeg(NewAdd(NewLit(7), NewLit(5)))))
    s := Simplify(e)
    if s != NewLit(12) { t.Fatalf("expected lit(12), got %#v", s) }
    if Eval(s) != Eval(e) { t.Fatal("eval mismatch") }
}
GO
go test -count=1 "$work/opt/opt.go" "$work/opt/opt_test.go"

cat > "$work/opt/check.ts" <<'TS'
import { lit, add, neg, eval as evalExpr, simplify } from "./opt";
const e = add(lit(0), neg(neg(add(lit(7), lit(5)))));
const s = simplify(e);
if (s.tag !== "lit" || s.val !== 12 || evalExpr(s) !== evalExpr(e)) {
  throw new Error("expr optimizer mismatch");
}
TS
compile_ts --outDir "$work/opt/js" "$work/opt/check.ts"
node "$work/opt/js/check.js"
echo "Expression Optimizer (Lean + Bend) compiled and passed in Rust, Go, and TypeScript."

# Lean + Bend verified bytecode compiler & stack VM
mkdir "$work/compiler"
emit_targets examples/stack_compiler.bean "$work/compiler/compiler"

cat > "$work/compiler/main.rs" <<'RS'
mod compiler;
fn main() {
    let e = compiler::expr_sub(
        compiler::expr_add(compiler::lit(10), compiler::lit(32)),
        compiler::expr_neg(compiler::lit(8)),
    );
    let code = compiler::compile(e.clone());
    let out = compiler::exec(code, compiler::stack_empty());
    assert_eq!(out, compiler::stack_push(compiler::eval(e), compiler::stack_empty()));
    assert_eq!(out, compiler::stack_push(50, compiler::stack_empty()));
}
RS
rustc --edition 2021 "$work/compiler/main.rs" -o "$work/compiler/run"
"$work/compiler/run"

cat > "$work/compiler/compiler_test.go" <<'GO'
package bean
import "testing"

func TestStackCompiler(t *testing.T) {
    e := NewExprSub(NewExprAdd(NewLit(10), NewLit(32)), NewExprNeg(NewLit(8)))
    out := Exec(Compile(e), NewStackEmpty())
    want := NewStackPush(Eval(e), NewStackEmpty())
    if out != want || out != NewStackPush(50, NewStackEmpty()) {
        t.Fatalf("got %#v, want %#v", out, want)
    }
}
GO
go test -count=1 "$work/compiler/compiler.go" "$work/compiler/compiler_test.go"

cat > "$work/compiler/check.ts" <<'TS'
import { lit, expr_add, expr_sub, expr_neg, eval as evalExpr, compile, exec, stack_empty } from "./compiler";
const e = expr_sub(expr_add(lit(10), lit(32)), expr_neg(lit(8)));
const out = exec(compile(e), stack_empty());
if (out.tag !== "push" || out.top !== 50 || out.top !== evalExpr(e) || out.rest.tag !== "empty") {
  throw new Error("stack compiler mismatch");
}
TS
compile_ts --outDir "$work/compiler/js" "$work/compiler/check.ts"
node "$work/compiler/js/check.js"
echo "Verified Stack Compiler compiled and passed in Rust, Go, and TypeScript."

# Unbounded Token Bucket rate limiter
mkdir "$work/bucket"
emit_targets examples/token_bucket.bean "$work/bucket/bucket"

cat > "$work/bucket/main.rs" <<'RS'
mod bucket;
fn main() {
    assert!(bucket::State::start(0, 1).is_none());
    assert!(bucket::State::start(3, 5).is_none());
    let s = bucket::State::start(3, 2).unwrap();
    let s = s.step("allow request").unwrap().step("allow request").unwrap().step("allow request").unwrap();
    assert!(s.step("allow request").is_none());
    let s = s.step("refill tick").unwrap();
    assert_eq!(s.value("tokens"), Some(2));
    assert_eq!(s.value("served"), Some(3));
}
RS
rustc --edition 2021 "$work/bucket/main.rs" -o "$work/bucket/run"
"$work/bucket/run"

cat > "$work/bucket/bucket_test.go" <<'GO'
package bean
import "testing"

func TestTokenBucket(t *testing.T) {
    if _, ok := Start(3, 5); ok { t.Fatal("refill > burst allowed") }
    s, ok := Start(3, 2)
    if !ok { t.Fatal("valid start failed") }
    for i := 0; i < 3; i++ {
        s, ok = s.Step("allow request")
        if !ok { t.Fatal("allow failed") }
    }
    if _, ok := s.Step("allow request"); ok { t.Fatal("empty bucket allowed") }
    s, ok = s.Step("refill tick")
    if !ok { t.Fatal("refill failed") }
    if tok, _ := s.Value("tokens"); tok != 2 { t.Fatalf("tokens=%d", tok) }
}
GO
go test -count=1 "$work/bucket/bucket.go" "$work/bucket/bucket_test.go"

cat > "$work/bucket/check.ts" <<'TS'
import { State } from "./bucket";
if (State.start(3, 5) !== undefined) throw new Error("refill > burst allowed");
const s0 = State.start(3, 2);
const s3 = s0?.step("allow request")?.step("allow request")?.step("allow request");
if (!s3 || s3.step("allow request") !== undefined) throw new Error("bucket exhaustion failed");
const s4 = s3.step("refill tick");
if (s4?.value("tokens") !== 2 || s4.value("served") !== 3) throw new Error("refill mismatch");
TS
compile_ts --outDir "$work/bucket/js" "$work/bucket/check.ts"
node "$work/bucket/js/check.js"
echo "Unbounded Token Bucket compiled and passed in Rust, Go, and TypeScript."

# Lean + Coq + Bend edges: well-founded GCD + higher-order parallel tree_map(square) in Rust, Go, and strict TS!
mkdir "$work/edges"
emit_targets examples/solved/lean_coq_bend_edges.bean "$work/edges/edges"

cat > "$work/edges/main.rs" <<'RS'
mod edges;
fn main() {
    assert_eq!(edges::gcd(1071, 462), 21);
    assert_eq!(edges::sum_to(100), 5050);
    let t = edges::range_tree(1, 1000);
    let sq = edges::tree_map(&edges::square, t);
    assert_eq!(edges::tree_sum(sq), 333833500);
}
RS
rustc --edition 2021 "$work/edges/main.rs" -o "$work/edges/run"
"$work/edges/run"

cat > "$work/edges/edges_test.go" <<'GO'
package bean
import "testing"

func TestLeanCoqBendEdges(t *testing.T) {
    if g := Gcd(1071, 462); g != 21 { t.Fatalf("gcd=%d", g) }
    if s := SumTo(100); s != 5050 { t.Fatalf("sum_to=%d", s) }
    tr := RangeTree(1, 1000)
    sq := TreeMap(Square, tr)
    if sum := TreeSum(sq); sum != 333833500 { t.Fatalf("sum=%d", sum) }
}
GO
go test -count=1 "$work/edges/edges.go" "$work/edges/edges_test.go"

cat > "$work/edges/check.ts" <<'TS'
import { gcd, sum_to, range_tree, tree_map, square, tree_sum } from "./edges";
if (gcd(1071, 462) !== 21 || sum_to(100) !== 5050) {
  throw new Error("well-founded recursion mismatch");
}
const sum = tree_sum(tree_map(square, range_tree(1, 1000)));
if (sum !== 333833500) {
  throw new Error(`higher-order tree_map mismatch: ${sum}`);
}
TS
compile_ts --outDir "$work/edges/js" "$work/edges/check.ts"
node "$work/edges/js/check.js"
echo "Lean + Coq + Bend edges (GCD + higher-order parallel tree_map) passed in Rust, Go, and TypeScript."

# Polymorphic Generics + Capturing Closures + Contracts in Rust, Go, and strict TypeScript!
mkdir "$work/showcase"
emit_targets examples/solved/all_edges_showcase.bean "$work/showcase/showcase"

cat > "$work/showcase/main.rs" <<'RS'
mod showcase;
fn main() {
    assert_eq!(showcase::abs(-42), 42);
    assert_eq!(showcase::safe_add(10, 25), 35);
    let xs = showcase::cons(1, showcase::cons(2, showcase::cons(3, showcase::nil::<i64>())));
    let doubled = showcase::list_map(&(move |x: i64| x * 10), xs);
    assert_eq!(showcase::list_len(doubled.clone()), 3);
    assert_eq!(showcase::head_or(doubled, 0), 10);
    let offset = 7i64;
    let t = showcase::range_tree(1, 1000);
    let mapped = showcase::tree_map(&(move |x: i64| x * 2 + offset), t);
    // sum_{x=1..1000} (2x + 7) = 2 * 500500 + 7000 = 1008000
    assert_eq!(showcase::tree_sum(mapped), 1_008_000);
}
RS
rustc --edition 2021 "$work/showcase/main.rs" -o "$work/showcase/run"
"$work/showcase/run"

cat > "$work/showcase/showcase_test.go" <<'GO'
package bean
import "testing"

func TestAllEdgesShowcase(t *testing.T) {
    if Abs(-42) != 42 { t.Fatalf("abs failed") }
    if SafeAdd(10, 25) != 35 { t.Fatalf("safe_add failed") }
    xs := NewCons[int64](1, NewCons[int64](2, NewCons[int64](3, NewNil[int64]())))
    doubled := ListMap(func(x int64) int64 { return x * 10 }, xs)
    if ListLen(doubled) != 3 || HeadOr(doubled, 0) != 10 { t.Fatalf("generic list failed") }
    var offset int64 = 7
    tr := RangeTree(1, 1000)
    mapped := TreeMap(func(x int64) int64 { return x*2 + offset }, tr)
    if sum := TreeSum(mapped); sum != 1008000 { t.Fatalf("sum=%d", sum) }
}
GO
go test -count=1 "$work/showcase/showcase.go" "$work/showcase/showcase_test.go"

cat > "$work/showcase/check.ts" <<'TS'
import { abs, safe_add, cons, nil, list_map, list_len, head_or, range_tree, tree_map, tree_sum } from "./showcase";
if (abs(-42) !== 42 || safe_add(10, 25) !== 35) throw new Error("contract fn mismatch");
const xs = cons(1, cons(2, cons(3, nil<number>())));
const doubled = list_map((x) => x * 10, xs);
if (list_len(doubled) !== 3 || head_or(doubled, 0) !== 10) throw new Error("generic list mismatch");
const offset = 7;
const sum = tree_sum(tree_map((x) => x * 2 + offset, range_tree(1, 1000)));
if (sum !== 1008000) throw new Error(`generic parallel tree_map mismatch: ${sum}`);
TS
compile_ts --outDir "$work/showcase/js" "$work/showcase/check.ts"
node "$work/showcase/js/check.js"
echo "All Edges Showcase (generics + capturing closures + contracts) passed in Rust, Go, and TypeScript."

# Bend v2 Parity App: refinement boundary validators, move-only `unique enum Ticket`, and `parallel(a, b)` in Rust, Go, and strict TS!
mkdir "$work/bendv2"
emit_targets examples/bend_v2_laws/app.bean "$work/bendv2/app"

# Bean's own constructors must not shadow the Rust wrapper's Option variants.
cat > "$work/bendv2/payment.bean" <<'BEAN'
program Payment
  type Positive = Int where it is greater than 0
  enum Option
    Some(amount: Int)
    None
  fn payment(amount: Positive) -> Option
    Some(amount)
BEAN
cargo run --quiet -- emit rust "$work/bendv2/payment.bean" > "$work/bendv2/payment.rs"

cat > "$work/bendv2/main.rs" <<'RS'
mod app;
mod payment;
fn main() {
    assert_eq!(payment::try_payment(4), Some(payment::Some(4)));
    assert_eq!(payment::try_payment(0), None);
    assert_eq!(payment::check_positive(4), Some(4));
    assert_eq!(app::check_positive(5), Some(5));
    assert_eq!(app::check_positive(0), None);
    assert_eq!(app::add_positive(3, 4), 7);
    assert_eq!(app::try_add_positive(3, 4), Some(7));
    assert_eq!(app::try_add_positive(3, 0), None);
    let t = app::fresh(42);
    let t2 = app::redeem(t);
    assert_eq!(app::ticket_id(t2), 42);
    assert_eq!(app::parallel_double_sum(50), 2550);
}
RS
rustc --edition 2021 "$work/bendv2/main.rs" -o "$work/bendv2/run"
"$work/bendv2/run"

cat > "$work/bendv2/app_test.go" <<'GO'
package bean
import "testing"

func TestBendV2ParityApp(t *testing.T) {
    if v, ok := CheckPositive(5); !ok || v != 5 { t.Fatalf("check_positive(5) failed") }
    if _, ok := CheckPositive(0); ok { t.Fatalf("check_positive(0) should fail") }
    if AddPositive(3, 4) != 7 { t.Fatalf("add_positive failed") }
    if v, ok := TryAddPositive(3, 4); !ok || v != 7 { t.Fatal("valid positive sum") }
    if _, ok := TryAddPositive(0, 3); ok { t.Fatal("zero is not positive") }
    tk := Redeem(NewFresh(42))
    if TicketId(tk) != 42 { t.Fatalf("ticket_id failed") }
    if ParallelDoubleSum(50) != 2550 { t.Fatalf("parallel_double_sum failed") }
}
GO
go test -count=1 "$work/bendv2/app.go" "$work/bendv2/app_test.go"

cat > "$work/bendv2/check.ts" <<'TS'
import { check_positive, add_positive, try_add_positive, fresh, redeem, ticket_id, parallel_double_sum } from "./app";
if (check_positive(5) !== 5 || check_positive(0) !== undefined) throw new Error("refinement check mismatch");
if (add_positive(3, 4) !== 7) throw new Error("add_positive mismatch");
if (try_add_positive(3, 4) !== 7 || try_add_positive(0, 3) !== undefined ||
    try_add_positive(1.5, 1) !== undefined) throw new Error("positive inputs");
if (ticket_id(redeem(fresh(42))) !== 42) throw new Error("ticket mismatch");
if (parallel_double_sum(50) !== 2550) throw new Error("parallel_double_sum mismatch");
TS
compile_ts --outDir "$work/bendv2/js" "$work/bendv2/check.ts"
node "$work/bendv2/js/check.js"
echo "Bend v2 Parity App (refinement validators + move-only unique enum + parallel(a, b)) passed in Rust, Go, and TypeScript."

# Full Parity Showcase: value-indexed dependent type validators, mutual recursion, isolated io fn, and WGSL shaders!
mkdir "$work/fullparity"
emit_targets examples/solved/full_parity_showcase.bean "$work/fullparity/fp"
cargo run --quiet -- emit wgsl examples/solved/full_parity_showcase.bean > "$work/fullparity/fp.wgsl"
grep -q "@compute @workgroup_size(64)" "$work/fullparity/fp.wgsl"
grep -q "fn map_double_plus_one(" "$work/fullparity/fp.wgsl"
grep -q "fn reduce_sum_pair(" "$work/fullparity/fp.wgsl"

cat > "$work/fullparity/main.rs" <<'RS'
mod fp;
fn main() {
    assert_eq!(fp::check_inrange(0, 10, 5), Some(5));
    assert_eq!(fp::check_inrange(0, 10, 11), None);
    assert_eq!(fp::try_clamp(0, 10, 99), Some(10));
    assert_eq!(fp::try_clamp(10, 0, 99), None);
    assert_eq!(fp::clamp(0, 10, 99), 10);
    assert_eq!(fp::clamp(0, 10, -5), 0);

    let xs = fp::Cons(1i64, fp::Cons(2i64, fp::Nil::<i64>()));
    let ys = fp::Cons(3i64, fp::Nil::<i64>());
    assert!(fp::check_sizedlist(2, xs.clone()).is_some());
    assert!(fp::check_sizedlist(3, xs.clone()).is_none());
    assert!(fp::try_vec_append(3, 1, xs.clone(), ys.clone()).is_none());
    assert!(fp::try_vec_append(2, 1, xs.clone(), ys.clone()).is_some());
    let zs = fp::vec_append(2, 1, xs, ys);
    assert!(fp::check_sizedlist(3, zs).is_some());

    let n4 = fp::Succ(fp::Succ(fp::Succ(fp::Succ(fp::Zero()))));
    let n3 = fp::Succ(fp::Succ(fp::Succ(fp::Zero())));
    assert!(fp::is_even(n4.clone()));
    assert!(!fp::is_odd(n4));
    assert!(!fp::is_even(n3.clone()));
    assert!(fp::is_odd(n3));

    assert_eq!(fp::report_metrics(10), 44);
}
RS
rustc --edition 2021 "$work/fullparity/main.rs" -o "$work/fullparity/run"
"$work/fullparity/run" > /dev/null

cat > "$work/fullparity/fp_test.go" <<'GO'
package bean
import "testing"

func TestFullParityShowcase(t *testing.T) {
    if v, ok := CheckInRange(0, 10, 5); !ok || v != 5 { t.Fatalf("CheckInRange(5) failed") }
    if _, ok := CheckInRange(0, 10, 11); ok { t.Fatalf("CheckInRange(11) should fail") }
    if v, ok := TryClamp(0, 10, 99); !ok || v != 10 { t.Fatal("valid range") }
    if _, ok := TryClamp(10, 0, 99); ok { t.Fatal("reversed range") }
    if Clamp(0, 10, 99) != 10 || Clamp(0, 10, -5) != 0 { t.Fatalf("Clamp failed") }

    xs := NewCons[int64](1, NewCons[int64](2, NewNil[int64]()))
    ys := NewCons[int64](3, NewNil[int64]())
    if _, ok := CheckSizedList[int64](2, xs); !ok { t.Fatalf("CheckSizedList(2) failed") }
    if _, ok := CheckSizedList[int64](3, xs); ok { t.Fatalf("CheckSizedList(3) should fail") }
    if _, ok := TryVecAppend[int64](2, 2, xs, ys); ok { t.Fatal("wrong list size") }
    if _, ok := TryVecAppend[int64](2, 1, xs, ys); !ok { t.Fatal("matching list sizes") }
    zs := VecAppend[int64](2, 1, xs, ys)
    if _, ok := CheckSizedList[int64](3, zs); !ok { t.Fatalf("VecAppend sized check failed") }

    n4 := NewSucc(NewSucc(NewSucc(NewSucc(NewZero()))))
    n3 := NewSucc(NewSucc(NewSucc(NewZero())))
    if !IsEven(n4) || IsOdd(n4) || IsEven(n3) || !IsOdd(n3) { t.Fatalf("mutual is_even/is_odd failed") }
    if ReportMetrics(10) != 44 { t.Fatalf("ReportMetrics(10) failed") }
}
GO
go test -count=1 "$work/fullparity/fp.go" "$work/fullparity/fp_test.go" > /dev/null

cat > "$work/fullparity/check.ts" <<'TS'
import {
  check_inrange, clamp, Cons, Nil, check_sizedlist, vec_append, try_clamp, try_vec_append,
  Zero, Succ, is_even, is_odd, report_metrics,
} from "./fp";
if (check_inrange(0, 10, 5) !== 5 || check_inrange(0, 10, 11) !== undefined) throw new Error("InRange mismatch");
if (clamp(0, 10, 99) !== 10 || clamp(0, 10, -5) !== 0) throw new Error("clamp mismatch");
const xs = Cons(1, Cons(2, Nil<number>()));
const ys = Cons(3, Nil<number>());
if (!check_sizedlist(2, xs) || check_sizedlist(3, xs)) throw new Error("SizedList mismatch");
if (try_clamp(0, 10, 99) !== 10 || try_clamp(10, 0, 99) !== undefined) throw new Error("range inputs");
if (!try_vec_append(2, 1, xs, ys) || try_vec_append(2, 2, xs, ys) !== undefined) throw new Error("list sizes");
const zs = vec_append(2, 1, xs, ys);
if (!check_sizedlist(3, zs)) throw new Error("vec_append SizedList mismatch");
const n4 = Succ(Succ(Succ(Succ(Zero()))));
const n3 = Succ(Succ(Succ(Zero())));
if (!is_even(n4) || is_odd(n4) || is_even(n3) || !is_odd(n3)) throw new Error("mutual is_even/is_odd mismatch");
if (report_metrics(10) !== 44) throw new Error("report_metrics mismatch");
TS
compile_ts --outDir "$work/fullparity/js" "$work/fullparity/check.ts"
node "$work/fullparity/js/check.js" > /dev/null
echo "Indexed types, mutual recursion and IO passed in Rust, Go and TypeScript. WGSL entry points found."

mkdir "$work/tickets"
emit_targets examples/tickets.bean "$work/tickets/app"
(
  cd "$work/tickets"
  cat > main.rs <<'RS'
mod app;
fn main() {
    let envelope = app::sealed(app::fresh(7));
    assert_eq!(app::use_once(envelope), 7);
}
RS
  rustc --edition 2021 main.rs
  ./main
  sed '/assert_eq!/a\    app::redeem(envelope);' main.rs > twice.rs
  if rustc --edition 2021 twice.rs 2> error; then exit 1; fi
  grep -q 'use of moved value' error
  cat > app_test.go <<'GO'
package bean
import "testing"
func TestTicket(t *testing.T) {
    if UseOnce(NewSealed(NewFresh(7))) != 7 { t.Fatal("wrong ticket") }
}
GO
  go test app.go app_test.go
  cat > check.ts <<'TS'
import { use_once, sealed, fresh } from "./app";
if (use_once(sealed(fresh(7))) !== 7) throw new Error("wrong ticket");
TS
  compile_ts check.ts
  node check.js
)

mkdir "$work/batches"
emit_targets examples/ticket_batches.bean "$work/batches/app"
(
  cd "$work/batches"
  cat > main.rs <<'RS'
mod app;
use app::*;
fn main() {
    let result = collect(both(one(fresh(7)), one(fresh(2))));
    assert_eq!(redeem(result), 9);
}
RS
  rustc --edition 2021 main.rs
  ./main
  cat > app_test.go <<'GO'
package bean
import "testing"
func TestBatch(t *testing.T) {
    result := Collect(NewBoth(NewOne(NewFresh(7)), NewOne(NewFresh(2))))
    if Redeem(result) != 9 { t.Fatal("wrong total") }
}
GO
  go test app.go app_test.go
  cat > check.ts <<'TS'
import { collect, both, one, redeem, fresh } from "./app";
const result = collect(both(one(fresh(7)), one(fresh(2))));
if (redeem(result) !== 9) throw new Error("wrong total");
TS
  compile_ts check.ts
  node check.js
)
echo "Single-use ticket batches passed in Rust, Go and TypeScript."

mkdir "$work/fees"
emit_targets examples/ticket_fees.bean "$work/fees/app"
(
  cd "$work/fees"
  cat > main.rs <<'RS'
mod app;
use app::*;
fn main() {
    let finish = prepare(fresh(7));
    assert_eq!(finish(2), 9);
    assert_eq!(total(fresh(7)), 9);
    assert_eq!(pay_later(fresh(7)), 9);
}
RS
  rustc --edition 2021 main.rs
  ./main
  sed '/assert_eq!(finish(2)/p' main.rs > twice.rs
  if rustc --edition 2021 twice.rs 2> error; then exit 1; fi
  grep -q 'use of moved value' error
  cat > app_test.go <<'GO'
package bean
import "testing"
func TestFees(t *testing.T) {
    if Total(NewFresh(7)) != 9 || PayLater(NewFresh(7)) != 9 { t.Fatal("wrong total") }
    finish := Prepare(NewFresh(7))
    results := make(chan any, 2)
    for i := 0; i < 2; i++ {
        go func() {
            defer func() {
                if err := recover(); err != nil { results <- err }
            }()
            results <- finish(2)
        }()
    }
    first, second := <-results, <-results
    if second == int64(9) { first, second = second, first }
    if first != int64(9) || second != "single-use callback already called" {
        t.Fatalf("competing calls returned %v and %v", first, second)
    }
}
GO
  go test app.go app_test.go
  cat > check.ts <<'TS'
import { fresh, total, pay_later, prepare } from "./app";
if (total(fresh(7)) !== 9 || pay_later(fresh(7)) !== 9) throw new Error("wrong total");
const finish = prepare(fresh(7));
const alias = finish;
if (finish(2) !== 9) throw new Error("wrong fee");
try {
  alias(1);
  throw new Error("spent the ticket twice");
} catch (error) {
  if (!(error instanceof Error && error.message === "single-use callback already called")) throw error;
}
TS
  compile_ts check.ts
  node check.js
)
echo "Single-use callbacks passed in Rust, Go and TypeScript."

mkdir "$work/pending"
emit_targets examples/pending.bean "$work/pending/app"
(
  cd "$work/pending"
  cat > main.rs <<'RS'
mod app;
use app::*;
fn main() {
    let payment = deliver(schedule(fresh(7)));
    assert_eq!(collect(payment), 9);
    assert_eq!(collect(cancelled()), 0);
}
RS
  rustc --edition 2021 main.rs
  ./main
  sed '/assert_eq!(collect(payment)/p' main.rs > twice.rs
  if rustc --edition 2021 twice.rs 2> error; then exit 1; fi
  grep -q 'use of moved value' error
  cat > app_test.go <<'GO'
package bean
import "testing"

func TestStoredCallback(t *testing.T) {
    if Collect(NewCancelled()) != 0 { t.Fatal("charged a cancelled ticket") }
    payment := Deliver(Schedule(NewFresh(7)))
    alias := payment
    if Collect(payment) != 9 { t.Fatal("wrong total") }
    defer func() {
        if err := recover(); err != "single-use value already consumed" {
            t.Fatalf("expected a second call to fail, got %v", err)
        }
    }()
    Collect(alias)
}
GO
  go test app.go app_test.go
  cat > check.ts <<'TS'
import { fresh, cancelled, collect, schedule, deliver } from "./app";
if (collect(cancelled()) !== 0) throw new Error("charged a cancelled ticket");
const payment = deliver(schedule(fresh(7)));
const copy = { ...payment };
if (collect(payment) !== 9) throw new Error("wrong total");
try {
  collect(copy);
  throw new Error("used a copy to pay twice");
} catch (error) {
  if (!(error instanceof Error && error.message === "invalid or consumed single-use value")) throw error;
}
TS
  compile_ts check.ts
  node check.js
)
echo "Stored single-use payments passed in Rust, Go and TypeScript."

mkdir "$work/callbacks"
emit_targets examples/callbacks.bean "$work/callbacks/app"
(
  cd "$work/callbacks"
  cat > main.rs <<'RS'
mod app;
fn main() {
    assert_eq!(app::try_pay(1), None);
    assert_eq!(app::try_pay(2), Some(1));
    assert_eq!(app::try_pay_later(2), None);
    assert_eq!(app::try_pay_later(3), Some(1));
    let tip = 3;
    assert_eq!(app::after_fee(&|amount| app::charge(amount + tip), 2), 4);
}
RS
  rustc --edition 2021 main.rs
  ./main
  cat > app_test.go <<'GO'
package bean
import "testing"
func TestFee(t *testing.T) {
    if _, ok := TryPay(1); ok { t.Fatal("charge of zero") }
    if paid, ok := TryPay(2); !ok || paid != 1 { t.Fatal("wrong payment") }
    if _, ok := TryPayLater(2); ok { t.Fatal("accepted zero payment") }
    if v, ok := TryPayLater(3); !ok || v != 1 { t.Fatal("wrong payment") }
    tip := int64(3)
    if AfterFee(func(amount int64) int64 { return Charge(amount + tip) }, 2) != 4 { t.Fatal("wrong tip") }
}
GO
  go test app.go app_test.go
  cat > check.ts <<'TS'
import { try_pay, try_pay_later, after_fee, charge } from "./app";
if (try_pay(1) !== undefined || try_pay(2) !== 1) throw new Error("payment");
if (try_pay_later(2) !== undefined || try_pay_later(3) !== 1) throw new Error("wrong payment");
const tip = 3;
if (after_fee(amount => charge(amount + tip), 2) !== 4) throw new Error("tip");
TS
  compile_ts check.ts
  node check.js
)
echo "Payment callbacks passed in Rust, Go and TypeScript."

mkdir "$work/orders"
emit_targets examples/orders.bean "$work/orders/app"
(
  cd "$work/orders"
  cat > main.rs <<'RS'
mod app;
use app::*;
fn main() {
    let orders = item(1, item(-1, empty()));
    let paid = update(&|amount| amount > 0, orders);
    assert_eq!(count(paid.clone()), 2);
    assert_eq!(paid, item(true, item(false, empty())));
}
RS
  rustc --edition 2021 main.rs
  ./main
  cat > app_test.go <<'GO'
package bean
import (
    "reflect"
    "testing"
)
func TestOrders(t *testing.T) {
    orders := NewItem(1, NewItem(-1, NewEmpty[int]()))
    paid := Update(func(amount int) bool { return amount > 0 }, orders)
    if Count(paid) != 2 || !reflect.DeepEqual(paid, NewItem(true, NewItem(false, NewEmpty[bool]()))) {
        t.Fatal("wrong orders")
    }
}
GO
  go test app.go app_test.go
  cat > check.ts <<'TS'
import { count, empty, item, update } from "./app";
const orders = item(1, item(-1, empty<number>()));
const paid = update(amount => amount > 0, orders);
if (count(paid) !== 2 || paid.tag !== "item" || !paid.value ||
    paid.rest.tag !== "item" || paid.rest.value) throw new Error("wrong orders");
TS
  compile_ts check.ts
  node check.js
)
echo "Generic order updates passed in Rust, Go and TypeScript."

mkdir "$work/recursion"
emit_targets examples/recursion.bean "$work/recursion/app"
(
  cd "$work/recursion"
  cat > main.rs <<'RS'
mod app;
use app::*;
fn main() {
    assert!(even(one_more(one_more(zero()))));
    assert!(odd(one_more(zero())));
    assert_eq!(total(-1), 0);
    assert_eq!(total(3), 6);
    assert_eq!(common_divisor(6, 4), 2);
}
RS
  rustc --edition 2021 main.rs
  ./main
  cat > app_test.go <<'GO'
package bean
import "testing"
func TestCounting(t *testing.T) {
    if !Even(NewOneMore(NewOneMore(NewZero()))) || !Odd(NewOneMore(NewZero())) {
        t.Fatal("wrong parity")
    }
    if Total(-1) != 0 || Total(3) != 6 || CommonDivisor(6, 4) != 2 {
        t.Fatal("wrong total or common divisor")
    }
}
GO
  go test app.go app_test.go
  cat > check.ts <<'TS'
import { even, odd, one_more, zero, total, common_divisor } from "./app";
if (!even(one_more(one_more(zero()))) || !odd(one_more(zero()))) throw new Error("parity");
if (total(-1) !== 0 || total(3) !== 6 || common_divisor(6, 4) !== 2) throw new Error("counting");
TS
  compile_ts check.ts
  node check.js
)
echo "Mutual and measured recursion passed in Rust, Go and TypeScript."

mkdir "$work/optional"
emit_targets examples/optional_payments.bean "$work/optional/app"
(
  cd "$work/optional"
  cat > main.rs <<'RS'
mod app;
use app::*;
fn main() {
    assert_eq!(pay(some(7)), 7);
    assert_eq!(pay(some(0)), 0);
    assert_eq!(pay(none()), 0);
    assert_eq!(pay_if_approved(some(true)), 1);
    assert_eq!(pay_if_approved(some(false)), 0);
}
RS
  rustc --edition 2021 main.rs
  ./main
  cat > app_test.go <<'GO'
package bean
import "testing"
func TestOptionalPayments(t *testing.T) {
    if Pay(NewSome[int64](7)) != 7 || Pay(NewSome[int64](0)) != 0 || Pay(NewNone[int64]()) != 0 {
        t.Fatal("wrong amount")
    }
    if PayIfApproved(NewSome(true)) != 1 || PayIfApproved(NewSome(false)) != 0 {
        t.Fatal("wrong approval")
    }
}
GO
  go test app.go app_test.go
  cat > check.ts <<'TS'
import { pay, some, none, pay_if_approved } from "./app";
if (pay(some(7)) !== 7 || pay(some(0)) !== 0 || pay(none()) !== 0) throw new Error("amount");
if (pay_if_approved(some(true)) !== 1 || pay_if_approved(some(false)) !== 0) throw new Error("approval");
TS
  compile_ts check.ts
  node check.js
)
echo "Generic payment matches passed in Rust, Go and TypeScript."

mkdir "$work/payment_batches"
emit_targets examples/payment_receipts.bean "$work/payment_batches/app"
(
  cd "$work/payment_batches"
  cat > main.rs <<'RS'
mod app;
use app::*;
fn main() {
    assert_eq!(pay_batch(both(one(0), one(7))), 7);
    assert_eq!(try_pay_countdown(3), Some(6));
    assert_eq!(try_pay_countdown(-1), None);
    assert_eq!(receipt(0), 0);
    assert_eq!(receipt(7), 7);
}
RS
  rustc --edition 2021 main.rs
  receipt=$(./main)
  test "$receipt" = "Paid 7"
  cat > app_test.go <<'GO'
package bean
import "testing"
func TestPaymentBatches(t *testing.T) {
    if PayBatch(NewBoth(NewOne[int64](0), NewOne[int64](7))) != 7 { t.Fatal("wrong total") }
    if n, ok := TryPayCountdown(3); !ok || n != 6 { t.Fatal("wrong countdown") }
    if _, ok := TryPayCountdown(-1); ok { t.Fatal("negative start accepted") }
    if Receipt(0) != 0 || Receipt(7) != 7 { t.Fatal("wrong receipt") }
}
GO
  go test -v app.go app_test.go > receipt.log
  test "$(grep '^Paid' receipt.log)" = "Paid 7"
  cat > check.ts <<'TS'
import { pay_batch, both, one, try_pay_countdown, receipt } from "./app";
if (pay_batch(both(one(0), one(7))) !== 7) throw new Error("total");
if (try_pay_countdown(3) !== 6 || try_pay_countdown(-1) !== undefined) throw new Error("countdown");
if (receipt(0) !== 0 || receipt(7) !== 7) throw new Error("receipt");
TS
  compile_ts check.ts
  receipt=$(node check.js)
  test "$receipt" = "Paid 7"
)
echo "Payment batches, countdowns and receipts passed in Rust, Go and TypeScript."

mkdir "$work/templates"
emit_targets tests/reference/TemplateTargets.bean "$work/templates/app"
(
  cd "$work/templates"
  cat > main.rs <<'RS'
mod app;
use app::*;
fn main() {
    assert_eq!(pay_every_second(bill(3, bill(7, bill(9, bill(2, done()))))), 9);
    assert_eq!(pay_every_second(bill(3, bill(0, done()))), 0);
    assert_eq!(adjacent_pairs(statement(5, statement(7, statement(2, end_of_year())))), 21);
    assert_eq!(adjacent_pairs(statement(5, statement(0, statement(2, end_of_year())))), 7);
    assert_eq!(trial(quoted(7)), 16);
    assert_eq!(trial(quoted(0)), 0);
    assert_eq!(try_three_months(7), Some(16));
    assert_eq!(try_three_months(0), None);
    assert_eq!(first_invoice_free(invoice(5, invoice(7, invoice(2, finished())))), 9);
    assert_eq!(pay_thirds(six_bills(true)), 18);
    assert_eq!(pay_thirds(six_bills(false)), 11);
    assert_eq!(add_two(40), 42);
    assert_eq!(quadruple(3), 12);
    assert_eq!(sixteen_times(3), 48);
    assert_eq!(shadow_test(7), 14);
    assert_eq!(with_fees(both(one(0), one(7))), 9);
    assert_eq!(same(5), 5);
    assert!(toggle_twice(true));
    assert_eq!(total(3), 9);
}
RS
  rustc --edition 2021 main.rs
  ./main
  cat > app_test.go <<'GO'
package bean
import "testing"
func TestTemplates(t *testing.T) {
    if AdjacentPairs(NewStatement(5, NewStatement(7, NewStatement(2, NewEndOfYear())))) != 21 { t.Fatal("wrong pairs") }
    if AdjacentPairs(NewStatement(5, NewStatement(0, NewStatement(2, NewEndOfYear())))) != 7 { t.Fatal("zero reset the last bill") }
    if Trial(NewQuoted[int64](7)) != 16 || Trial(NewQuoted[int64](0)) != 0 { t.Fatal("wrong quote") }
    if n, ok := TryThreeMonths(7); !ok || n != 16 { t.Fatal("wrong renewals") }
    if _, ok := TryThreeMonths(0); ok { t.Fatal("zero rate accepted") }
    if FirstInvoiceFree(NewInvoice(5, NewInvoice(7, NewInvoice(2, NewFinished())))) != 9 { t.Fatal("wrong discount") }
    if PayThirds(SixBills(true)) != 18 || PayThirds(SixBills(false)) != 11 { t.Fatal("wrong third bill") }
    if PayEverySecond(NewBill(3, NewBill(7, NewBill(9, NewBill(2, NewDone()))))) != 9 { t.Fatal("wrong bills") }
    if PayEverySecond(NewBill(3, NewBill(0, NewDone()))) != 0 { t.Fatal("zero bill") }
    if WithFees(NewBoth(NewOne[int64](0), NewOne[int64](7))) != 9 { t.Fatal("wrong fees") }
    if AddTwo(40) != 42 || Quadruple(3) != 12 || SixteenTimes(3) != 48 || ShadowTest(7) != 14 { t.Fatal("wrong callback") }
    if Same(5) != 5 || !ToggleTwice(true) || Total(3) != 9 { t.Fatal("wrong specialization") }
}
GO
  go test app.go app_test.go
  cat > check.ts <<'TS'
import {
  adjacent_pairs, statement, end_of_year, trial, quoted,
  pay_thirds, six_bills, pay_every_second, bill, done, first_invoice_free, invoice, finished, try_three_months,
  add_two, quadruple, sixteen_times, shadow_test, with_fees, both, one, same, toggle_twice, total
} from "./app";
if (adjacent_pairs(statement(5, statement(7, statement(2, end_of_year())))) !== 21) throw new Error("pairs");
if (adjacent_pairs(statement(5, statement(0, statement(2, end_of_year())))) !== 7) throw new Error("zero reset the last bill");
if (trial(quoted(7)) !== 16 || trial(quoted(0)) !== 0) throw new Error("quote");
if (try_three_months(7) !== 16 || try_three_months(0) !== undefined) throw new Error("renewals");
if (first_invoice_free(invoice(5, invoice(7, invoice(2, finished())))) !== 9) throw new Error("discount");
if (pay_thirds(six_bills(true)) !== 18 || pay_thirds(six_bills(false)) !== 11) throw new Error("third bill");
if (pay_every_second(bill(3, bill(7, bill(9, bill(2, done()))))) !== 9) throw new Error("bills");
if (pay_every_second(bill(3, bill(0, done()))) !== 0) throw new Error("zero bill");
if (with_fees(both(one(0), one(7))) !== 9) throw new Error("fees");
if (add_two(40) !== 42 || quadruple(3) !== 12 || sixteen_times(3) !== 48 || shadow_test(7) !== 14) throw new Error("callback");
if (same(5) !== 5 || !toggle_twice(true) || total(3) !== 9) throw new Error("specialization");
TS
  compile_ts check.ts
  node check.js
)
echo "Template callbacks passed in Rust, Go and TypeScript."
