export async function prove(goal) {
  const lines = goal.trimEnd().split("\n");
  const target = lines.pop().split("⊢ ")[1];
  for (const line of lines) {
    const [name, type] = line.trim().split(" : ");
    if (type === target) return [`use ${name}`];
  }
  return [];
}
