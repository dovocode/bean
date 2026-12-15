// The plugin path is an argument, even when it contains spaces or quotes.
const { readFileSync } = require("node:fs");
const { pathToFileURL } = require("node:url");

async function main() {
  const goal = readFileSync(0, "utf8");
  const file = process.argv[1];
  const plugin = file.endsWith(".node") || file.endsWith(".cjs")
    ? require(file)
    : await import(pathToFileURL(file).href);
  if (typeof plugin.prove !== "function") {
    throw new Error("expected a module exporting prove(goal)");
  }
  const reply = await plugin.prove(goal);
  if (typeof reply === "string") {
    process.stdout.write(reply);
    return;
  }
  if (!Array.isArray(reply)) throw new Error("expected proof text or a list of steps");
  for (const step of reply) {
    if (typeof step !== "string" || /[\r\n]/.test(step)) {
      throw new Error("expected one proof step per list item");
    }
  }
  process.stdout.write(reply.join("\n"));
}

main().catch(error => {
  console.error(error);
  process.exitCode = 1;
});
