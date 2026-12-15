// Build the upstream file list for planning. This does not run or score tests.
const sources = [
  ["leanprover/lean4", "293d5d0c0c3f3dded4688b3ccd6a33939ac5102b", 13319],
  ["leanprover/reference-manual", "a6451f0647eb4dc46fce2dd0532331c59351f87c", 643],
  ["leanprover-community/mathlib4", "5ed2965256430c3649e86755f9576b54eca72435", 9293],
  ["rocq-prover/rocq", "adfbf1855c348766beb4b790dcc8ebc02f908f63", 5430],
  ["rocq-prover/stdlib", "8dd155bc10529814202f8f4c643e5ae6c2c88fa6", 1099],
  ["math-comp/math-comp", "7cde45afa55ead3410e17081d9ab4bdd53def3e7", 244],
  ["BendLang/Bend", "624dd9f4607cd29b0871a9b96d413bfb11e92f52", 2353],
  ["tlaplus/tlaplus", "5a47802b5c391f59ecdd44117981f4ff8c0656ba", 4875],
  ["tlaplus/tlapm", "c26e34795928f107bd208768e0b9df4d9659e53d", 1183],
  ["leanprover-community/plausible", "118aa17ee84656b8bd727fef7c458ee8c833385c", 35],
  ["leanprover-community/LeanSearchClient", "ddf04cf3949fa556442341e87d47f9f6e6074707", 15],
  ["leanprover-community/import-graph", "e928b72544873815af278d38681b31c0293588e3", 73],
  ["leanprover-community/ProofWidgets4", "106ff4fafc74ef4ac99d81dbf3ab399118f497a5", 111],
  ["leanprover-community/aesop", "355695d523e41d0554926416cba2a2b3544fbbc9", 258],
  ["leanprover-community/quote4", "6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259", 35],
  ["leanprover-community/batteries", "f2effa3d803fda822b1f97b806c47cf2adfbcbc2", 290],
  ["leanprover/lean4-cli", "e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204", 12],
  ["math-comp/hierarchy-builder", "241b3683f7d3fa582900e7f6e1c65bccfb0bdd4e", 168],
  ["LPCIC/coq-elpi", "7cfc65b1822e30ef8668f14c44f2218c2cb0fd6e", 569],
  ["LPCIC/elpi", "631d14a63489ed0e8359ad036f7a8580bb373f33", 1260],
];

const rows = ["repository\trevision\tpath\tgit_blob"];
for (const [repo, revision, count] of sources) {
  const url = `https://api.github.com/repos/${repo}/git/trees/${revision}?recursive=1`;
  const response = await fetch(url, { signal: AbortSignal.timeout(60000) });
  if (!response.ok) throw new Error(`${repo} returned HTTP ${response.status}`);
  const result = await response.json();
  if (result.sha !== revision || result.truncated !== false) {
    throw new Error(`Incomplete or unexpected revision for ${repo}`);
  }
  const paths = new Set();
  for (const { type, path, sha } of result.tree) {
    if (type === "tree") continue;
    if (type !== "blob" || paths.has(path) || /[\t\r\n]/.test(path)) {
      throw new Error(`Review ${repo}/${path} before counting it`);
    }
    paths.add(path);
    rows.push([repo, revision, path, sha].join("\t"));
  }
  if (paths.size !== count) throw new Error(`Unexpected file count for ${repo}`);
}
console.log(rows.join("\n"));
