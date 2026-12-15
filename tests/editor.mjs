import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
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
  console.log("Imported JSON verdicts and byte-identical Rust, Go and TypeScript exports passed.");
} finally {
  rmSync(work, {recursive: true, force: true});
}
