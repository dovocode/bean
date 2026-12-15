// Download only on request. Stage the reviewed files in a clean tree and
// recheck every Git blob before running any upstream build commands.
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {execFileSync} from "node:child_process";
import {existsSync, lstatSync, mkdirSync, mkdtempSync, readFileSync, readlinkSync, writeFileSync} from "node:fs";
import {dirname, join, resolve} from "node:path";

const mode = process.argv[2];
assert(["fetch", "audit", "test", "rocq"].includes(mode), "Choose fetch, audit or test");
const inventory = readFileSync("target/parity-inventory/files.tsv");
assert.equal(createHash("sha256").update(inventory).digest("hex"),
  "5b6ae3b101489849e3afc1c818dd2b6d494d8ffeeca929f6aeba53a64d7af861", "Unreviewed source inventory");
const base = resolve("target/reference/projects");
const projects = new Map();
for (const line of inventory.toString().trimEnd().split("\n").slice(1)) {
  const [repo, revision, path, sha] = line.split("\t");
  const name = repo.split("/")[1];
  if (["lean4", "reference-manual", "tlaplus"].includes(name)) continue;
  if (!projects.has(name)) projects.set(name, {repo, revision, files:new Map()});
  projects.get(name).files.set(path, sha);
}
mkdirSync(base, {recursive:true});
const work = mkdtempSync(resolve("target/reference/audit-"));
console.log("Reference directory", work);
const commands = ["plugin\tpath\tline\tregistration\trelated"];
const modules = ["project\tmodule\tgit_blob\timports"];
for (const [name, {repo,revision,files}] of projects) {
  const dir = join(base, name);
  if (!existsSync(dir) && mode === "fetch") {
    const bytes = execFileSync("gh", ["api", "repos/" + repo + "/tarball/" + revision], {maxBuffer:128*1024*1024});
    mkdirSync(dir);
    execFileSync("tar", ["xzf", "-", "--strip-components=1", "-C", dir], {input:bytes});
  }
  if (!existsSync(dir)) {
    console.error("Missing pinned source:", name);
    process.exit(2);
  }
  const lake = files.has("lake-manifest.json");
  for (const [path, sha] of files) {
    const file = join(dir, path);
    // A Git archive may omit export-ignore entries such as Rocq's .mailmap.
    if (mode === "fetch" && !lstatSync(file, {throwIfNoEntry:false})) {
      const blob = execFileSync("gh", ["api","repos/" + repo + "/git/blobs/" + sha, "-H", "Accept: application/vnd.github.raw+json"]);
      mkdirSync(dirname(file), {recursive:true});
      writeFileSync(file, blob, {flag:"wx"});
    }
    const link = lstatSync(file).isSymbolicLink();
    const data = link ? Buffer.from(readlinkSync(file)) : readFileSync(file);
    const actual = createHash("sha1").update("blob " + data.length + "\0").update(data).digest("hex");
    assert.equal(actual, sha, name + "/" + path);
    if (link) continue; // Do not follow upstream symlinks in a build tree.
    if (path.endsWith(".lean") || path.endsWith(".v")) {
      const imports = [...data.toString().matchAll(/^(?:(?:public|meta|private) )*(?:import |(?:From \S+ )?Require (?:Import |Export )?)([^\n]+)/gm)];
      modules.push([name,path,sha,imports.map(m => m[1].trim().replaceAll("\t"," ")).join(",")].join("\t"));
    }
    if (name === "rocq" && path.startsWith("plugins/")) {
      const plugin = path.split("/")[1];
      const related = {funind:"R10",extraction:"R37",ltac2:"R46",ssr:"R29"}[plugin] ?? "R31";
      const entries = data.toString().split("\n").entries();
      let count = 0;
      for (const [index,line] of entries) {
        if (!/\b(EXTEND|DECLARE PLUGIN|register_[a-z_]+)\b/.test(line)) continue;
        commands.push([plugin,path,index+1,line.trim().replaceAll("\t"," "),related].join("\t"));
        count++;
      }
      if (!count) commands.push([plugin,path,"","needs review",related].join("\t"));
    }
    const buildRocq = ["hierarchy-builder","math-comp"].includes(name) || (name === "tlapm" && path.startsWith("zenon/"));
    if ((mode === "test" && lake) || (mode === "rocq" && buildRocq)) {
      const out = join(work,name,path);
      mkdirSync(dirname(out),{recursive:true});
      writeFileSync(out,data,{flag:"wx"});
    }
  }
  console.log(name, revision, files.size, "verified blobs");
}
writeFileSync(join(work,"plugins.tsv"),commands.join("\n")+"\n");
writeFileSync(join(work,"modules.tsv"),modules.join("\n")+"\n");
const manifest = name => JSON.parse(readFileSync(join(mode === "test" ? work : base,name,"lake-manifest.json")));
const packages = manifest("mathlib4").packages.map(entry => {
  const name = entry.url.split("/").at(-1);
  assert.equal(entry.rev,projects.get(name).revision);
  assert.equal(entry.name,manifest(name).name);
  return {...entry, type:"path", dir:join(work,name)};
});
assert.equal(packages.length,8);
if (mode === "test") {
  for (const name of ["lean4-cli","plausible","quote4","LeanSearchClient","import-graph","batteries","aesop"]) {
    const cwd = join(work,name);
    const deps = manifest(name).packages.map(e => {
      const dep = packages.find(p => p.name === e.name && p.rev === e.rev);
      assert(dep, "Missing " + e.name);
      return dep;
    });
    writeFileSync(join(cwd,"pins.json"),JSON.stringify({version:"1.2.0",packages:deps}));
    for (const task of ["build","test"]) {
      console.log(name, task);
      execFileSync("lake",["--no-cache","--packages=pins.json",task],{cwd,stdio:"inherit"});
    }
  }

  const cwd = join(work,"mathlib4");
  writeFileSync(join(cwd,"pins.json"),JSON.stringify({version:"1.2.0",packages}));
  const lake = (...args) => execFileSync("lake",["--no-cache","--packages=pins.json",...args],
    {cwd,stdio:"inherit",env:{...process.env,LEAN_PATH:"."}});
  lake("build","Mathlib.Tactic.ToAdditive","Mathlib.Tactic.ToDual");
  for (const file of ["Receipt.lean","Shop.lean"]) {
    writeFileSync(join(cwd,file),readFileSync(join("tests/reference/projects",file)),{flag:"wx"});
    lake("env","lean","-o",file.replace(".lean",".olean"),file);
  }
} else if (mode === "rocq") {
  execFileSync("bash",["tests/reference/projects/compare.sh",work],{stdio:"inherit"});
}
