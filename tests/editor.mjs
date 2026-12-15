import assert from "node:assert/strict";
import { execFileSync, spawn, spawnSync } from "node:child_process";
import { once } from "node:events";
import { createInterface } from "node:readline";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

const bean = resolve(process.env.CARGO_TARGET_DIR ?? "target", "debug/bean");
const work = mkdtempSync(join(tmpdir(), "bean-editor-"));
const options = {encoding: "utf8", env: { ...process.env, PATH: "" }};
try {
  const outputs = [];
  for (const dir of ["first", "second"]) {
    const base = join(work, dir);
    mkdirSync(base);
    const input = join(base, "door.bean");
    const messy = readFileSync("examples/choices.bean", "utf8").replaceAll("\n", "   \r\n");
    writeFileSync(input, messy);
    const run = (...args) => execFileSync(bean, args, options);
    const emit = () => ["rust", "go", "typescript"].map(target => run("emit", target, input));
    const previous = emit();
    const clean = run("format", input);
    assert.equal(readFileSync(input, "utf8"), messy);
    writeFileSync(input, clean);
    assert.equal(run("format", input), clean);
    assert.deepEqual(emit(), previous);
    outputs.push(previous);
  }
  assert.deepEqual(outputs[0], outputs[1]);

  const child = join(work, "stock.bean");
  const root = join(work, 'root "quoted".bean');
  writeFileSync(child, `theory Stock
  # The first law is false.
  law needs_stock
    for any stock: Nat
    then stock is greater than 0
    solve
`);
  writeFileSync(root, `theory Main
  import "stock.bean"
  law next
    then True
    solve
`);
  const result = spawnSync(bean, ["verdict", root, "--all", "--json", "--show-proof"], options);
  assert.equal(result.status, 3, result.stderr);
  const {laws} = JSON.parse(result.stdout);
  assert.deepEqual(laws.map(l => [l.file, l.line, l.status]),
    [[child, 3, "disproved"], [root, 3, "verified"]]);
  assert.match(laws[0].reason, /counterexample: stock = 0/);
  assert.equal(laws[1].reason, null);
  assert(laws[1].trace.join("\n").includes("⊢ True"));
  const session = spawn(bean, ["editor", root], {...options, timeout: 30_000});
  const closed = once(session, "close");
  const replies = createInterface({input: session.stdout})[Symbol.asyncIterator]();
  async function edit(revision) {
    session.stdin.write(revision + "\n");
    const reply = JSON.parse((await replies.next()).value);
    assert.equal(reply.revision, revision);
    return reply;
  }
  try {
    assert.deepEqual((await edit(1)).report.laws, laws);
    const fixed = readFileSync(child, "utf8").replace("greater than", "at least");
    writeFileSync(child, fixed);
    const fresh = (await edit(2)).report;
    assert.equal(fresh.verified, 2);
    assert.equal(fresh.laws[0].reason, null);
    assert(!JSON.stringify(fresh).includes("counterexample:"));
    rmSync(child);
    const missing = await edit(3);
    assert.match(missing.error, /cannot find import/);
    assert(!("report" in missing));
    writeFileSync(child, fixed);
    assert.deepEqual((await edit(4)).report, fresh);
  } finally {
    session.stdin.end();
    assert.deepEqual(await closed, [0, null]);
  }
  const duplicate = spawnSync(bean, ["editor", root], {...options, input: "2\n2\n"});
  assert.equal(duplicate.status, 1);
  assert.match(duplicate.stderr, /increasing positive/);

  const model = readFileSync("examples/checkout_process.bean", "utf8");
  const saved = join(work, "checkout.bean");
  function reopen(source) {
    writeFileSync(saved, source);
    return JSON.parse(execFileSync(bean, ["editor", saved], {...options, input: "1\n"}));
  }
  const checkout = reopen(model);
  assert.equal(checkout.report.states, 9);
  const failed = reopen(model.replace("waiting is 0 or ", ""));
  assert.match(failed.error, /step 2: customer leave \[line 9\]/);
  assert.match(failed.error, /line 15 in cashier check payment/);
  assert.deepEqual(reopen(model), checkout);
  console.log("Rechecked edits, deletion and recovery in one live editor session.");
  console.log("Imported JSON verdicts and byte-identical Rust, Go and TypeScript exports passed.");
} finally {
  rmSync(work, {recursive: true, force: true});
}
