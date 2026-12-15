import { createHash } from "node:crypto";
import {
  cpSync, existsSync, lstatSync, mkdirSync, readdirSync, readFileSync,
  realpathSync, renameSync, rmSync, writeFileSync,
} from "node:fs";
import { dirname, isAbsolute, join, relative, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const NAME_RE = /^[A-Za-z][A-Za-z0-9_-]{0,31}\/[A-Za-z][A-Za-z0-9_-]{0,31}$/;
const VER_RE = /^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)$/;
const HASH_RE = /^[0-9a-f]{64}$/;
let tempSeq = 0;
const uniqueName = (prefix) => `${prefix}-${process.pid}-${Date.now()}-${++tempSeq}`;

function assertRealDir(dir, label) {
  if (!existsSync(dir)) throw new Error(`missing ${label}: ${dir}`);
  const st = lstatSync(dir);
  if (st.isSymbolicLink()) throw new Error(`symlink not allowed for ${label}: ${dir}`);
  if (!st.isDirectory()) throw new Error(`${label} is not a directory: ${dir}`);
  return realpathSync(dir);
}

function assertDisjointDirs(aReal, bReal, labelA, labelB) {
  const relAB = relative(aReal, bReal);
  const relBA = relative(bReal, aReal);
  if (aReal === bReal || (relAB && !relAB.startsWith("..") && !isAbsolute(relAB)) || (relBA && !relBA.startsWith("..") && !isAbsolute(relBA)))
    throw new Error(`${labelA} and ${labelB} must not overlap`);
}

function assertNotSymlinkIfExists(file, label) {
  if (!existsSync(file)) return;
  if (lstatSync(file).isSymbolicLink()) throw new Error(`symlink not allowed for ${label}: ${file}`);
}

function readJson(file, label) {
  if (!existsSync(file)) throw new Error(`missing ${label}: ${file}`);
  const st = lstatSync(file);
  if (st.isSymbolicLink()) throw new Error(`symlink not allowed for ${label}: ${file}`);
  if (!st.isFile()) throw new Error(`${label} is not a regular file: ${file}`);
  let data;
  try { data = JSON.parse(readFileSync(file, "utf8")); }
  catch (e) { throw new Error(`invalid JSON in ${label}: ${e.message}`); }
  if (!data || typeof data !== "object" || Array.isArray(data))
    throw new Error(`${label} must be a JSON object`);
  return data;
}

function writeAtomicJson(targetFile, data, label) {
  const parent = dirname(targetFile);
  assertRealDir(parent, `${label} parent`);
  assertNotSymlinkIfExists(targetFile, label);
  const tmp = join(parent, uniqueName(".bean-tmp"));
  try {
    writeFileSync(tmp, JSON.stringify(data, null, 2) + "\n", { flag: "wx" });
    renameSync(tmp, targetFile);
  } catch (err) {
    rmSync(tmp, { force: true });
    throw err;
  }
}

export function assertSafeRelPath(rel, label = "path") {
  if (typeof rel !== "string" || !rel || rel.includes("\0") || rel.includes("\\") || rel.includes(":") || isAbsolute(rel))
    throw new Error(`unsafe ${label}: ${JSON.stringify(rel)}`);
  const parts = rel.split("/");
  if (parts.some((p) => !p || p === "." || p === ".."))
    throw new Error(`path escape in ${label}: ${JSON.stringify(rel)}`);
  return parts;
}

function ensureNoSymlinkDirs(rootDir, relParts) {
  let cur = assertRealDir(rootDir, "root directory");
  for (const part of relParts) {
    cur = join(cur, part);
    if (existsSync(cur)) {
      const st = lstatSync(cur);
      if (st.isSymbolicLink()) throw new Error(`symlink directory not allowed: ${cur}`);
      if (!st.isDirectory()) throw new Error(`expected directory, found file: ${cur}`);
    } else {
      mkdirSync(cur, { recursive: false });
    }
  }
  return cur;
}

function assertNoSymlinkPath(rootDir, relParts) {
  let cur = assertRealDir(rootDir, "root directory");
  for (const part of relParts) {
    cur = join(cur, part);
    if (!existsSync(cur)) throw new Error(`missing directory: ${cur}`);
    const st = lstatSync(cur);
    if (st.isSymbolicLink()) throw new Error(`symlink directory not allowed: ${cur}`);
    if (!st.isDirectory()) throw new Error(`expected directory, found file: ${cur}`);
  }
  return cur;
}

function assertContainedRegularFile(rootDir, rel) {
  const parts = assertSafeRelPath(rel, "file path");
  const rootReal = assertRealDir(rootDir, "package root");
  let cur = rootReal;
  for (const part of parts) {
    cur = join(cur, part);
    if (!existsSync(cur)) throw new Error(`missing declared file: ${rel}`);
    if (lstatSync(cur).isSymbolicLink()) throw new Error(`symlink not allowed: ${rel}`);
  }
  if (!lstatSync(cur).isFile()) throw new Error(`declared path is not a regular file: ${rel}`);
  const fileReal = realpathSync(cur);
  const back = relative(rootReal, fileReal);
  if (!back || back.startsWith("..") || isAbsolute(back))
    throw new Error(`path escapes package root: ${rel}`);
  return fileReal;
}

export function hashPackageFiles(rootDir, files) {
  const unique = [...new Set(files)].sort();
  if (unique.length !== files.length) throw new Error("duplicate file entries in manifest");
  const hash = createHash("sha256");
  for (const rel of unique) {
    const content = readFileSync(assertContainedRegularFile(rootDir, rel));
    hash.update(rel, "utf8").update("\0").update(String(content.length)).update("\0").update(content);
  }
  return hash.digest("hex");
}

function walkManagedTree(rootDir) {
  assertRealDir(rootDir, "bean_packages");
  const files = [];
  function walk(dir, prefix) {
    for (const entry of readdirSync(dir)) {
      const full = join(dir, entry);
      const rel = prefix ? `${prefix}/${entry}` : entry;
      const st = lstatSync(full);
      if (st.isSymbolicLink()) throw new Error(`symlink not allowed inside bean_packages: ${rel}`);
      if (st.isDirectory()) walk(full, rel);
      else if (st.isFile()) files.push(rel);
      else throw new Error(`unsupported entry inside bean_packages: ${rel}`);
    }
  }
  walk(rootDir, "");
  return files.sort();
}

function verifyExistingInstallMatchesLock(installRoot, lockPackages) {
  if (!existsSync(installRoot)) return;
  const actualFiles = walkManagedTree(installRoot);
  const expectedFiles = [];
  for (const [name, rec] of Object.entries(lockPackages)) {
    if (!NAME_RE.test(name) || !Array.isArray(rec?.files) || !HASH_RE.test(rec?.sha256 ?? ""))
      throw new Error(`invalid lockfile entry for ${name}`);
    for (const rel of rec.files) {
      assertSafeRelPath(rel, "locked file");
      expectedFiles.push(`${name}/${rel}`);
    }
  }
  expectedFiles.sort();
  if (actualFiles.length !== expectedFiles.length || actualFiles.some((f, i) => f !== expectedFiles[i])) {
    const expectedSet = new Set(expectedFiles);
    const extra = actualFiles.find((f) => !expectedSet.has(f));
    if (extra) throw new Error(`untracked file in bean_packages: ${extra}`);
    throw new Error("managed file missing in bean_packages; refusing to replace");
  }
  for (const [name, rec] of Object.entries(lockPackages)) {
    const pkgDir = join(installRoot, ...name.split("/"));
    const actualSha = hashPackageFiles(pkgDir, rec.files);
    if (actualSha !== rec.sha256)
      throw new Error(`local edit detected in managed package ${name}; refusing to overwrite`);
  }
}

function parseDeps(raw, selfName = null) {
  if (raw === undefined) return {};
  if (!raw || typeof raw !== "object" || Array.isArray(raw))
    throw new Error("manifest dependencies must be an object");
  const out = {};
  const seenLower = new Map();
  for (const [dep, spec] of Object.entries(raw)) {
    if (!NAME_RE.test(dep)) throw new Error(`invalid dependency name: ${dep}`);
    const lower = dep.toLowerCase();
    if (seenLower.has(lower)) throw new Error(`dependency name collision: ${seenLower.get(lower)} vs ${dep}`);
    seenLower.set(lower, dep);
    if (selfName && lower === selfName.toLowerCase()) throw new Error(`package cannot depend on itself: ${dep}`);
    const norm = typeof spec === "string" ? { version: spec } : spec;
    if (!norm || typeof norm !== "object" || !VER_RE.test(norm.version ?? ""))
      throw new Error(`invalid version for dependency ${dep}`);
    if (norm.sha256 !== undefined && !HASH_RE.test(norm.sha256))
      throw new Error(`invalid sha256 for dependency ${dep}`);
    out[dep] = norm.sha256 ? { version: norm.version, sha256: norm.sha256 } : { version: norm.version };
  }
  return out;
}

function validateManifest(manifest, requirePackageFields = true) {
  if (!NAME_RE.test(manifest.name ?? "")) throw new Error(`invalid package name: ${manifest.name}`);
  if (!VER_RE.test(manifest.version ?? "")) throw new Error(`invalid package version: ${manifest.version}`);
  const dependencies = parseDeps(manifest.dependencies, manifest.name);
  if (!requirePackageFields) return { name: manifest.name, version: manifest.version, dependencies };
  if (typeof manifest.entry !== "string" || !manifest.entry.endsWith(".bean"))
    throw new Error(`manifest entry must be a .bean file: ${manifest.entry}`);
  assertSafeRelPath(manifest.entry, "entry");
  if (!Array.isArray(manifest.files) || manifest.files.length === 0)
    throw new Error("manifest files must be a non-empty array");
  for (const f of manifest.files) assertSafeRelPath(f, "file");
  if (!manifest.files.includes(manifest.entry))
    throw new Error(`inconsistent manifest: entry '${manifest.entry}' is not listed in files`);
  return { name: manifest.name, version: manifest.version, entry: manifest.entry, files: [...manifest.files].sort(), dependencies };
}

export function initRegistry(registryDir, owners) {
  assertNotSymlinkIfExists(registryDir, "registry directory");
  if (!existsSync(registryDir)) {
    assertRealDir(dirname(resolve(registryDir)), "registry parent directory");
    mkdirSync(registryDir, { recursive: false });
  }
  assertRealDir(registryDir, "registry directory");
  const regPath = join(registryDir, "registry.json");
  assertNotSymlinkIfExists(regPath, "registry.json");
  if (existsSync(regPath)) throw new Error(`refusing to overwrite existing registry metadata: ${regPath}`);
  const pkgsDir = join(registryDir, "packages");
  assertNotSymlinkIfExists(pkgsDir, "registry packages directory");
  if (!existsSync(pkgsDir)) mkdirSync(pkgsDir, { recursive: false });
  else assertRealDir(pkgsDir, "registry packages directory");
  writeFileSync(regPath, JSON.stringify({ owners, packages: {} }, null, 2) + "\n", { flag: "wx" });
}

export function publish({ registryDir, packageDir, actor, _faultMetadataWrite = false }) {
  const regReal = assertRealDir(registryDir, "registry directory");
  const pkgReal = assertRealDir(packageDir, "package directory");
  assertDisjointDirs(regReal, pkgReal, "registry directory", "package directory");
  const regPath = join(registryDir, "registry.json");
  const reg = readJson(regPath, "registry.json");
  const manifest = validateManifest(readJson(join(packageDir, "bean.pkg.json"), "bean.pkg.json"), true);
  const [owner, pkgName] = manifest.name.split("/");
  const allowed = reg.owners?.[owner];
  if (!Array.isArray(allowed) || !allowed.includes(actor))
    throw new Error(`unauthorized publish: actor '${actor}' is not authorized for '${owner}'`);

  const lower = manifest.name.toLowerCase();
  for (const existing of Object.keys(reg.packages)) {
    if (existing.toLowerCase() === lower && existing !== manifest.name)
      throw new Error(`package name collision: '${manifest.name}' conflicts with '${existing}'`);
  }
  const entry = reg.packages[manifest.name] ?? { owner, versions: {} };
  if (entry.versions[manifest.version])
    throw new Error(`refusing to overwrite existing release ${manifest.name}@${manifest.version}`);
  for (const [dep, spec] of Object.entries(manifest.dependencies)) {
    const depRec = reg.packages[dep]?.versions?.[spec.version];
    if (!depRec) throw new Error(`missing dependency in registry: ${dep}@${spec.version}`);
    if (spec.sha256 && depRec.sha256 !== spec.sha256)
      throw new Error(`hash mismatch for dependency ${dep}@${spec.version}`);
  }
  const sha256 = hashPackageFiles(packageDir, manifest.files);
  const parentDir = ensureNoSymlinkDirs(registryDir, ["packages", owner, pkgName]);
  const destDir = join(parentDir, manifest.version);
  if (existsSync(destDir))
    throw new Error(`refusing to overwrite existing package directory ${manifest.name}@${manifest.version}`);
  mkdirSync(destDir, { recursive: false });
  try {
    for (const rel of manifest.files) {
      const src = assertContainedRegularFile(packageDir, rel);
      const parts = assertSafeRelPath(rel, "file");
      const dstParent = ensureNoSymlinkDirs(destDir, parts.slice(0, -1));
      cpSync(src, join(dstParent, parts[parts.length - 1]), { dereference: false, errorOnExist: true, force: false });
    }
    writeFileSync(join(destDir, "bean.pkg.json"), JSON.stringify(manifest, null, 2) + "\n", { flag: "wx" });
    const nextReg = structuredClone(reg);
    const nextEntry = nextReg.packages[manifest.name] ?? { owner, versions: {} };
    nextEntry.versions[manifest.version] = { sha256, entry: manifest.entry, files: manifest.files, dependencies: manifest.dependencies };
    nextReg.packages[manifest.name] = nextEntry;
    if (_faultMetadataWrite) throw new Error("injected publish metadata failure");
    writeAtomicJson(regPath, nextReg, "registry.json");
  } catch (err) {
    rmSync(destDir, { recursive: true, force: true });
    throw err;
  }
  return { name: manifest.name, version: manifest.version, sha256 };
}

function resolveGraph(reg, registryDir, rootDeps, lockPackages = {}) {
  const resolved = new Map();
  const seenLower = new Map();
  const visiting = new Set();

  function visit(name, spec) {
    const lower = name.toLowerCase();
    if (seenLower.has(lower) && seenLower.get(lower) !== name)
      throw new Error(`name collision in dependency graph: '${name}' vs '${seenLower.get(lower)}'`);
    seenLower.set(lower, name);
    if (visiting.has(name)) throw new Error(`cyclic dependency involving ${name}`);
    const rec = reg.packages[name]?.versions?.[spec.version];
    if (!rec) throw new Error(`package not found in registry: ${name}@${spec.version}`);

    const pkgDir = assertNoSymlinkPath(registryDir, ["packages", ...name.split("/"), spec.version]);
    const pkgManifest = validateManifest(readJson(join(pkgDir, "bean.pkg.json"), `${name}@${spec.version} manifest`), true);
    if (pkgManifest.name !== name || pkgManifest.version !== spec.version || pkgManifest.entry !== rec.entry
        || JSON.stringify(pkgManifest.files) !== JSON.stringify(rec.files)
        || JSON.stringify(pkgManifest.dependencies) !== JSON.stringify(rec.dependencies))
      throw new Error(`inconsistent manifest for ${name}@${spec.version}`);

    const actualSha = hashPackageFiles(pkgDir, rec.files);
    if (actualSha !== rec.sha256)
      throw new Error(`wrong hash for ${name}@${spec.version}: registry expected ${rec.sha256}, computed ${actualSha}`);
    if (spec.sha256 && actualSha !== spec.sha256)
      throw new Error(`wrong hash for ${name}@${spec.version}: expected ${spec.sha256}, got ${actualSha}`);
    const locked = lockPackages[name];
    if (locked && locked.version === spec.version && locked.sha256 !== actualSha)
      throw new Error(`wrong hash for locked ${name}@${spec.version}: lockfile has ${locked.sha256}, got ${actualSha}`);

    const prev = resolved.get(name);
    if (prev) {
      if (prev.version !== spec.version || prev.sha256 !== actualSha)
        throw new Error(`version conflict for ${name}: ${prev.version} vs ${spec.version}`);
      return;
    }
    visiting.add(name);
    for (const [depName, depSpec] of Object.entries(pkgManifest.dependencies)) visit(depName, depSpec);
    visiting.delete(name);
    resolved.set(name, { name, version: spec.version, sha256: actualSha, entry: rec.entry, files: rec.files, dependencies: pkgManifest.dependencies, srcDir: pkgDir });
  }
  for (const [name, spec] of Object.entries(rootDeps)) visit(name, spec);
  return resolved;
}

export function resolveProject({ registryDir, projectDir, ignoreLockFor = null, overrideDeps = null, nextManifest = null, _faultAfterBackup = false }) {
  const regReal = assertRealDir(registryDir, "registry directory");
  const projReal = assertRealDir(projectDir, "project directory");
  assertDisjointDirs(regReal, projReal, "registry directory", "project directory");
  const reg = readJson(join(registryDir, "registry.json"), "registry.json");
  const projPath = join(projectDir, "bean.pkg.json");
  const proj = validateManifest(readJson(projPath, "project bean.pkg.json"), false);
  const lockPath = join(projectDir, "bean.lock.json");
  assertNotSymlinkIfExists(lockPath, "bean.lock.json");
  const priorLockRaw = existsSync(lockPath) ? readFileSync(lockPath, "utf8") : null;
  const lock = priorLockRaw !== null ? readJson(lockPath, "bean.lock.json") : { packages: {} };
  const priorLockPackages = lock.packages ?? {};
  const checkLockPackages = { ...priorLockPackages };
  if (ignoreLockFor) delete checkLockPackages[ignoreLockFor];

  const graph = resolveGraph(reg, registryDir, overrideDeps ?? proj.dependencies, checkLockPackages);
  const installRoot = join(projectDir, "bean_packages");
  verifyExistingInstallMatchesLock(installRoot, priorLockPackages);

  const stageDir = join(projectDir, uniqueName(".bean_packages.stage"));
  const backupDir = join(projectDir, uniqueName(".bean_packages.bak"));
  const lockTmp = join(projectDir, uniqueName(".bean.lock.tmp"));
  const projTmp = nextManifest ? join(projectDir, uniqueName(".bean.pkg.tmp")) : null;
  let movedBackup = false;
  let movedStage = false;
  let swappedLock = false;
  mkdirSync(stageDir, { recursive: false });
  try {
    const nextLock = {};
    for (const pkg of [...graph.values()].sort((a, b) => a.name.localeCompare(b.name))) {
      const targetDir = ensureNoSymlinkDirs(stageDir, pkg.name.split("/"));
      for (const rel of pkg.files) {
        const src = assertContainedRegularFile(pkg.srcDir, rel);
        const parts = assertSafeRelPath(rel, "file");
        const dstParent = ensureNoSymlinkDirs(targetDir, parts.slice(0, -1));
        cpSync(src, join(dstParent, parts[parts.length - 1]), { dereference: false, errorOnExist: true, force: false });
      }
      if (hashPackageFiles(targetDir, pkg.files) !== pkg.sha256)
        throw new Error(`staged hash mismatch for ${pkg.name}@${pkg.version}`);
      nextLock[pkg.name] = { version: pkg.version, sha256: pkg.sha256, entry: pkg.entry, files: pkg.files, dependencies: pkg.dependencies };
    }
    assertNotSymlinkIfExists(lockPath, "bean.lock.json");
    writeFileSync(lockTmp, JSON.stringify({ packages: nextLock }, null, 2) + "\n", { flag: "wx" });
    if (projTmp) {
      assertNotSymlinkIfExists(projPath, "project bean.pkg.json");
      writeFileSync(projTmp, JSON.stringify(nextManifest, null, 2) + "\n", { flag: "wx" });
    }

    if (existsSync(installRoot)) {
      renameSync(installRoot, backupDir);
      movedBackup = true;
    }
    if (_faultAfterBackup) throw new Error("injected install swap failure");
    renameSync(stageDir, installRoot);
    movedStage = true;
    renameSync(lockTmp, lockPath);
    swappedLock = true;
    if (projTmp) renameSync(projTmp, projPath);
    if (movedBackup) rmSync(backupDir, { recursive: true, force: true });
    return nextLock;
  } catch (err) {
    if (swappedLock) {
      if (priorLockRaw !== null) writeAtomicJson(lockPath, JSON.parse(priorLockRaw), "bean.lock.json");
      else rmSync(lockPath, { force: true });
    }
    if (movedStage) rmSync(installRoot, { recursive: true, force: true });
    if (movedBackup && existsSync(backupDir) && !existsSync(installRoot)) renameSync(backupDir, installRoot);
    rmSync(stageDir, { recursive: true, force: true });
    rmSync(lockTmp, { force: true });
    if (projTmp) rmSync(projTmp, { force: true });
    throw err;
  }
}

export function updateDependency({ registryDir, projectDir, name, version, sha256, _faultAfterBackup = false }) {
  assertRealDir(projectDir, "project directory");
  const projPath = join(projectDir, "bean.pkg.json");
  const rawProj = readJson(projPath, "project bean.pkg.json");
  const proj = validateManifest(rawProj, false);
  if (!NAME_RE.test(name) || !VER_RE.test(version)) throw new Error(`invalid update target ${name}@${version}`);
  if (sha256 !== undefined && !HASH_RE.test(sha256)) throw new Error(`invalid sha256: ${sha256}`);
  if (!proj.dependencies[name]) throw new Error(`dependency '${name}' is not declared in project manifest`);
  const nextDeps = { ...proj.dependencies, [name]: sha256 ? { version, sha256 } : { version } };
  return resolveProject({
    registryDir,
    projectDir,
    ignoreLockFor: name,
    overrideDeps: nextDeps,
    nextManifest: { ...rawProj, dependencies: nextDeps },
    _faultAfterBackup,
  });
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const [cmd, ...args] = process.argv.slice(2);
  if (cmd === "publish") console.log(JSON.stringify(publish({ registryDir: args[0], packageDir: args[1], actor: args[2] })));
  else if (cmd === "resolve") console.log(JSON.stringify(resolveProject({ registryDir: args[0], projectDir: args[1] })));
  else if (cmd === "update") console.log(JSON.stringify(updateDependency({ registryDir: args[0], projectDir: args[1], name: args[2], version: args[3], sha256: args[4] })));
  else { console.error("Usage: packages.mjs <publish|resolve|update> ..."); process.exit(2); }
}
