import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import {
  existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import {
  initRegistry, publish, resolveProject, updateDependency,
} from "../tools/packages.mjs";

const bean = resolve(process.env.BEAN_BIN ?? "target/debug/bean");
const cliScript = resolve("tools/packages.mjs");
const work = mkdtempSync(join(tmpdir(), "bean-packages-"));
const runOpts = { encoding: "utf8", env: { ...process.env, PATH: "" } };

function writeFiles(root, files) {
  for (const [rel, content] of Object.entries(files)) {
    const full = join(root, rel);
    mkdirSync(dirname(full), { recursive: true });
    writeFileSync(full, content);
  }
}

try {
  const registryDir = join(work, "registry");
  initRegistry(registryDir, { acme: ["alice"] });

  // 0. initRegistry refuses to replace existing metadata or write through a symlink.
  assert.throws(
    () => initRegistry(registryDir, { acme: ["mallory"] }),
    /refusing to overwrite existing registry metadata/,
  );
  const symRegLink = join(work, "registry-symlink");
  symlinkSync(registryDir, symRegLink);
  assert.throws(
    () => initRegistry(symRegLink, { acme: ["alice"] }),
    /symlink not allowed/,
  );

  // 1. Publish acme/math@1.0.0 and acme/pricing@1.0.0 (depends on acme/math@1.0.0)
  const mathV1Dir = join(work, "src-math-1.0.0");
  writeFiles(mathV1Dir, {
    "bean.pkg.json": JSON.stringify({
      name: "acme/math",
      version: "1.0.0",
      entry: "src/math.bean",
      files: ["src/math.bean"],
    }, null, 2),
    "src/math.bean": `program Math
  function add_fee
    takes amount: Int
    returns Int
    amount + 5

  law fee_increases_amount
    for any amount: Int
    then add_fee(amount) is amount + 5
`,
  });

  const pubMath1 = publish({ registryDir, packageDir: mathV1Dir, actor: "alice" });
  assert.match(pubMath1.sha256, /^[0-9a-f]{64}$/);

  // 2. Unauthorized actor is rejected without touching registry.
  const unauthDir = join(work, "src-unauth");
  writeFiles(unauthDir, {
    "bean.pkg.json": JSON.stringify({
      name: "acme/evil",
      version: "1.0.0",
      entry: "src/evil.bean",
      files: ["src/evil.bean"],
    }),
    "src/evil.bean": "program Evil\n  fn f(x: Int) -> Int\n    x\n",
  });
  assert.throws(
    () => publish({ registryDir, packageDir: unauthDir, actor: "mallory" }),
    /unauthorized publish/,
  );

  // 3. No overwrite of an already-published release.
  assert.throws(
    () => publish({ registryDir, packageDir: mathV1Dir, actor: "alice" }),
    /refusing to overwrite/,
  );

  // 4. Case-insensitive package name collision is rejected.
  const collideDir = join(work, "src-collide");
  writeFiles(collideDir, {
    "bean.pkg.json": JSON.stringify({
      name: "acme/Math",
      version: "1.0.0",
      entry: "src/math.bean",
      files: ["src/math.bean"],
    }),
    "src/math.bean": "program Collide\n  fn f(x: Int) -> Int\n    x\n",
  });
  assert.throws(
    () => publish({ registryDir, packageDir: collideDir, actor: "alice" }),
    /package name collision/,
  );

  // 5. Path escape, colon drive prefix, and symlink attacks are rejected.
  const escapeDir = join(work, "src-escape");
  writeFiles(escapeDir, {
    "bean.pkg.json": JSON.stringify({
      name: "acme/escape",
      version: "1.0.0",
      entry: "src/ok.bean",
      files: ["src/ok.bean", "../secret.bean"],
    }),
    "src/ok.bean": "program Ok\n  fn f(x: Int) -> Int\n    x\n",
  });
  assert.throws(
    () => publish({ registryDir, packageDir: escapeDir, actor: "alice" }),
    /path escape/,
  );

  const driveDir = join(work, "src-drive");
  writeFiles(driveDir, {
    "bean.pkg.json": JSON.stringify({
      name: "acme/drive",
      version: "1.0.0",
      entry: "C:bad.bean",
      files: ["C:bad.bean"],
    }),
  });
  assert.throws(
    () => publish({ registryDir, packageDir: driveDir, actor: "alice" }),
    /unsafe entry/,
  );

  const secretFile = join(work, "outside-secret.bean");
  writeFileSync(secretFile, "program Secret\n  fn s(x: Int) -> Int\n    x\n");
  const symDir = join(work, "src-symlink");
  writeFiles(symDir, {
    "bean.pkg.json": JSON.stringify({
      name: "acme/sym",
      version: "1.0.0",
      entry: "src/link.bean",
      files: ["src/link.bean"],
    }),
  });
  mkdirSync(join(symDir, "src"), { recursive: true });
  symlinkSync(secretFile, join(symDir, "src/link.bean"));
  assert.throws(
    () => publish({ registryDir, packageDir: symDir, actor: "alice" }),
    /symlink not allowed/,
  );

  // 6. Inconsistent manifests are rejected (entry missing from files, missing file, self-dep).
  const badEntryDir = join(work, "src-bad-entry");
  writeFiles(badEntryDir, {
    "bean.pkg.json": JSON.stringify({
      name: "acme/badentry",
      version: "1.0.0",
      entry: "src/main.bean",
      files: ["src/other.bean"],
    }),
    "src/other.bean": "program Other\n  fn f(x: Int) -> Int\n    x\n",
  });
  assert.throws(
    () => publish({ registryDir, packageDir: badEntryDir, actor: "alice" }),
    /inconsistent manifest/,
  );

  const selfDepDir = join(work, "src-self-dep");
  writeFiles(selfDepDir, {
    "bean.pkg.json": JSON.stringify({
      name: "acme/loop",
      version: "1.0.0",
      entry: "src/loop.bean",
      files: ["src/loop.bean"],
      dependencies: { "acme/loop": "1.0.0" },
    }),
    "src/loop.bean": "program Loop\n  fn f(x: Int) -> Int\n    x\n",
  });
  assert.throws(
    () => publish({ registryDir, packageDir: selfDepDir, actor: "alice" }),
    /cannot depend on itself/,
  );

  // 7. Publish acme/pricing@1.0.0 (transitive dependency on acme/math@1.0.0) & acme/math@1.1.0.
  const pricingDir = join(work, "src-pricing-1.0.0");
  writeFiles(pricingDir, {
    "bean.pkg.json": JSON.stringify({
      name: "acme/pricing",
      version: "1.0.0",
      entry: "src/pricing.bean",
      files: ["src/pricing.bean"],
      dependencies: { "acme/math": { version: "1.0.0", sha256: pubMath1.sha256 } },
    }, null, 2),
    "src/pricing.bean": `program Pricing
  import "../../math/src/math.bean"

  function total_with_fee
    takes base: Int
    returns Int
    add_fee(base * 2)

  law doubled_then_fee
    for any base: Int
    then total_with_fee(base) is base * 2 + 5
`,
  });
  const pubPricing = publish({ registryDir, packageDir: pricingDir, actor: "alice" });

  const mathV2Dir = join(work, "src-math-1.1.0");
  writeFiles(mathV2Dir, {
    "bean.pkg.json": JSON.stringify({
      name: "acme/math",
      version: "1.1.0",
      entry: "src/math.bean",
      files: ["src/math.bean"],
    }, null, 2),
    "src/math.bean": `program Math
  function add_fee
    takes amount: Int
    returns Int
    amount + 10

  law fee_increases_amount
    for any amount: Int
    then add_fee(amount) is amount + 10
`,
  });
  // Exercise CLI publish as well.
  const cliPub = JSON.parse(
    execFileSync(process.execPath, [cliScript, "publish", registryDir, mathV2Dir, "alice"], runOpts),
  );
  assert.equal(cliPub.version, "1.1.0");
  assert.notEqual(cliPub.sha256, pubMath1.sha256);

  // 8. Resolve a consumer project with transitive deps & actually import + verify in Bean!
  const appDir = join(work, "app");
  writeFiles(appDir, {
    "bean.pkg.json": JSON.stringify({
      name: "demo/app",
      version: "1.0.0",
      dependencies: {
        "acme/pricing": { version: "1.0.0", sha256: pubPricing.sha256 },
      },
    }, null, 2),
    "app.bean": `program Checkout App
  import "bean_packages/acme/pricing/src/pricing.bean"

  function quote
    takes base: Int
    returns Int
    total_with_fee(base)

  law quote_matches_pricing
    for any base: Int
    then quote(base) is base * 2 + 5
`,
  });

  const lock1 = resolveProject({ registryDir, projectDir: appDir });
  assert.equal(lock1["acme/math"].sha256, pubMath1.sha256);
  assert.equal(lock1["acme/pricing"].sha256, pubPricing.sha256);

  const appFile = join(appDir, "app.bean");
  const verdict1 = execFileSync(bean, ["verdict", appFile], runOpts);
  assert.match(verdict1, /ALL PROOFS CHECK/);
  const run1 = execFileSync(bean, ["run", appFile, "quote(10)"], runOpts);
  assert.ok(run1.startsWith("25 : Int"), `expected 25 : Int, got ${run1}`);

  // 9. Direct consumer update by SHA-256: wrong hash must fail atomically, right hash updates Bean behavior.
  const directDir = join(work, "direct-app");
  writeFiles(directDir, {
    "bean.pkg.json": JSON.stringify({
      name: "demo/direct",
      version: "1.0.0",
      dependencies: {
        "acme/math": { version: "1.0.0", sha256: pubMath1.sha256 },
      },
    }, null, 2),
    "main.bean": `program Direct App
  import "bean_packages/acme/math/src/math.bean"

  function bill
    takes x: Int
    returns Int
    add_fee(x)

  law bill_adds_fee
    for any x: Int
    then bill(x) is add_fee(x)
`,
  });
  resolveProject({ registryDir, projectDir: directDir });
  const mainFile = join(directDir, "main.bean");
  assert.ok(execFileSync(bean, ["run", mainFile, "bill(10)"], runOpts).startsWith("15 : Int"));

  const wrongHash = "0".repeat(64);
  assert.throws(
    () => updateDependency({ registryDir, projectDir: directDir, name: "acme/math", version: "1.1.0", sha256: wrongHash }),
    /wrong hash/,
  );
  // Failed update must leave manifest, lockfile, and installed package untouched at 1.0.0.
  assert.equal(JSON.parse(readFileSync(join(directDir, "bean.lock.json"), "utf8")).packages["acme/math"].version, "1.0.0");
  assert.ok(execFileSync(bean, ["run", mainFile, "bill(10)"], runOpts).startsWith("15 : Int"));

  // Valid update by exact SHA-256 switches to 1.1.0 and Bean immediately verifies + runs the updated code.
  const lock2 = updateDependency({
    registryDir,
    projectDir: directDir,
    name: "acme/math",
    version: "1.1.0",
    sha256: cliPub.sha256,
  });
  assert.equal(lock2["acme/math"].version, "1.1.0");
  assert.equal(lock2["acme/math"].sha256, cliPub.sha256);
  assert.match(execFileSync(bean, ["verdict", mainFile], runOpts), /ALL PROOFS CHECK/);
  assert.ok(execFileSync(bean, ["run", mainFile, "bill(10)"], runOpts).startsWith("20 : Int"));

  // 10. Tampered lockfile hash, tampered registry file, and inconsistent registry manifest are rejected.
  const lockPath = join(directDir, "bean.lock.json");
  const validLockRaw = readFileSync(lockPath, "utf8");
  const badLock = JSON.parse(validLockRaw);
  badLock.packages["acme/math"].sha256 = "f".repeat(64);
  writeFileSync(lockPath, JSON.stringify(badLock, null, 2));
  assert.throws(
    () => resolveProject({ registryDir, projectDir: directDir }),
    /wrong hash for locked/,
  );
  writeFileSync(lockPath, validLockRaw);

  // 11. Untracked file or local edit inside bean_packages is rejected without deleting user data.
  const untrackedFile = join(directDir, "bean_packages/notes.txt");
  writeFileSync(untrackedFile, "user local notes\n");
  assert.throws(
    () => resolveProject({ registryDir, projectDir: directDir }),
    /untracked file in bean_packages/,
  );
  assert.equal(readFileSync(untrackedFile, "utf8"), "user local notes\n");
  rmSync(untrackedFile);

  const installedMath = join(directDir, "bean_packages/acme/math/src/math.bean");
  const installedOrig = readFileSync(installedMath, "utf8");
  writeFileSync(installedMath, installedOrig + "# local edit\n");
  assert.throws(
    () => updateDependency({ registryDir, projectDir: directDir, name: "acme/math", version: "1.0.0", sha256: pubMath1.sha256 }),
    /local edit detected/,
  );
  assert.equal(readFileSync(installedMath, "utf8"), installedOrig + "# local edit\n");
  assert.equal(JSON.parse(readFileSync(join(directDir, "bean.pkg.json"), "utf8")).dependencies["acme/math"].version, "1.1.0");
  writeFileSync(installedMath, installedOrig);

  // 12. Install swap rollback restores previous bean_packages, bean.lock.json, and bean.pkg.json.
  assert.throws(
    () => updateDependency({
      registryDir,
      projectDir: directDir,
      name: "acme/math",
      version: "1.0.0",
      sha256: pubMath1.sha256,
      _faultAfterBackup: true,
    }),
    /injected install swap failure/,
  );
  assert.equal(readFileSync(installedMath, "utf8"), installedOrig);
  assert.equal(JSON.parse(readFileSync(lockPath, "utf8")).packages["acme/math"].version, "1.1.0");
  assert.equal(JSON.parse(readFileSync(join(directDir, "bean.pkg.json"), "utf8")).dependencies["acme/math"].version, "1.1.0");

  // 13. Publish metadata rollback removes newly staged package directory and preserves registry.json.
  const mathV3Dir = join(work, "src-math-1.2.0");
  writeFiles(mathV3Dir, {
    "bean.pkg.json": JSON.stringify({
      name: "acme/math",
      version: "1.2.0",
      entry: "src/math.bean",
      files: ["src/math.bean"],
    }, null, 2),
    "src/math.bean": "program Math\n  fn add_fee(amount: Int) -> Int\n    amount + 15\n",
  });
  assert.throws(
    () => publish({ registryDir, packageDir: mathV3Dir, actor: "alice", _faultMetadataWrite: true }),
    /injected publish metadata failure/,
  );
  assert.equal(existsSync(join(registryDir, "packages/acme/math/1.2.0")), false);
  assert.equal(JSON.parse(readFileSync(join(registryDir, "registry.json"), "utf8")).packages["acme/math"].versions["1.2.0"], undefined);

  // Dependency collision inside project manifest is rejected.
  const depCollideDir = join(work, "dep-collide");
  writeFiles(depCollideDir, {
    "bean.pkg.json": JSON.stringify({
      name: "demo/collide",
      version: "1.0.0",
      dependencies: { "acme/math": "1.0.0", "acme/Math": "1.0.0" },
    }),
  });
  assert.throws(
    () => resolveProject({ registryDir, projectDir: depCollideDir }),
    /dependency name collision/,
  );

  // Tampering with registry file content is caught by SHA-256 check.
  const storedMath = join(registryDir, "packages/acme/math/1.1.0/src/math.bean");
  const origMath = readFileSync(storedMath, "utf8");
  writeFileSync(storedMath, origMath + "# tampered\n");
  assert.throws(
    () => resolveProject({ registryDir, projectDir: directDir }),
    /wrong hash/,
  );
  writeFileSync(storedMath, origMath);

  // Tampering with registry bundle's bean.pkg.json is caught as inconsistent manifest.
  const storedManifest = join(registryDir, "packages/acme/math/1.1.0/bean.pkg.json");
  const origManifest = readFileSync(storedManifest, "utf8");
  writeFileSync(storedManifest, origManifest.replace("1.1.0", "9.9.9"));
  assert.throws(
    () => resolveProject({ registryDir, projectDir: directDir }),
    /inconsistent manifest/,
  );
  writeFileSync(storedManifest, origManifest);

  // Planting a symlink at project's bean_packages install root OR nested directory symlink pointing
  // at registryDir is rejected without touching or deleting registryDir.
  const symAppDir = join(work, "sym-app");
  writeFiles(symAppDir, {
    "bean.pkg.json": JSON.stringify({
      name: "demo/symapp",
      version: "1.0.0",
      dependencies: { "acme/math": "1.0.0" },
    }),
  });
  symlinkSync(registryDir, join(symAppDir, "bean_packages"));
  assert.throws(
    () => resolveProject({ registryDir, projectDir: symAppDir }),
    /symlink not allowed/,
  );
  assert.equal(existsSync(join(registryDir, "registry.json")), true);

  const nestedSymDir = join(work, "nested-sym-app");
  writeFiles(nestedSymDir, {
    "bean.pkg.json": JSON.stringify({
      name: "demo/nestedsym",
      version: "1.0.0",
      dependencies: { "acme/math": "1.0.0" },
    }),
  });
  mkdirSync(join(nestedSymDir, "bean_packages"), { recursive: true });
  symlinkSync(registryDir, join(nestedSymDir, "bean_packages/acme"));
  assert.throws(
    () => resolveProject({ registryDir, projectDir: nestedSymDir }),
    /symlink not allowed inside bean_packages/,
  );
  assert.equal(existsSync(join(registryDir, "registry.json")), true);

  // Unmanaged existing bean_packages without a lockfile is rejected without deleting its file.
  const unmanagedDir = join(work, "unmanaged-app");
  writeFiles(unmanagedDir, {
    "bean.pkg.json": JSON.stringify({
      name: "demo/unmanaged",
      version: "1.0.0",
      dependencies: { "acme/math": "1.0.0" },
    }),
    "bean_packages/precious.txt": "do not delete\n",
  });
  assert.throws(
    () => resolveProject({ registryDir, projectDir: unmanagedDir }),
    /untracked file in bean_packages/,
  );
  assert.equal(readFileSync(join(unmanagedDir, "bean_packages/precious.txt"), "utf8"), "do not delete\n");

  // Symlink ancestor pointing into registryDir is caught as overlapping dirs before any write.
  const ancestorLink = join(work, "ancestor-to-registry");
  symlinkSync(registryDir, ancestorLink);
  const subInRegistry = join(registryDir, "packages/acme");
  assert.throws(
    () => resolveProject({ registryDir, projectDir: join(ancestorLink, "packages/acme") }),
    /must not overlap/,
  );
  assert.equal(existsSync(subInRegistry), true);
  assert.equal(existsSync(join(registryDir, "registry.json")), true);

  console.log("B42 package registry tests passed (publish, auth, no-overwrite, collisions, symlink/escape, manifest checks, staged swap, rollback, untracked/edit protection, Bean verdict/run).");
} finally {
  rmSync(work, { recursive: true, force: true });
}
