import { State } from "./graph";

function words(text: string): string[] {
  return text.match(/\S+/g) ?? [];
}

function checkValues(
  state: State, fields: string[], expected: string, context: string,
): void {
  const values = words(expected);
  for (const [i, field] of fields.entries()) {
    const actual = state.value(field);
    if (actual !== Number(values[i])) {
      throw new Error(`${context}: ${field} = ${actual}, expected ${values[i]}`);
    }
  }
  if (state.value("constructor") !== undefined) {
    throw new Error(`${context}: unknown field found`);
  }
}

export function checkGraph(source: string): void {
  const [fieldLine = "", actionLine = "", ...lines] = source.trimEnd().split("\n");
  const fields = fieldLine.split("|");
  const actions = (actionLine ? actionLine.split("|") : []).concat("constructor");
  const rows = lines.map((line) => {
    const [name, expected, steps] = line.split("|");
    if (name === undefined || expected === undefined || steps === undefined
        || words(expected).length !== fields.length || words(steps).length + 1 !== actions.length) {
      throw new Error(`Invalid row: ${line}`);
    }
    return { name: name.trim(), expected, destinations: words(steps).concat("-") };
  });
  const values = new Map(rows.map(({ name, expected }) => [name, expected]));
  const reached = new Map([["start", State.start()]]);
  for (const { name, expected, destinations } of rows) {
    const state = reached.get(name);
    if (state === undefined) {
      throw new Error(`State ${name} was not reached`);
    }
    checkValues(state, fields, expected, name);
    for (const [i, action] of actions.entries()) {
      const destination = destinations[i];
      const context = `${name} / ${action} -> ${destination}`;
      if (destination === undefined) throw new Error(`${context}: missing destination`);
      const next = state.step(action);
      if (destination === "-") {
        if (next !== undefined) throw new Error(`${context}: unexpected step`);
      } else {
        const nextValues = values.get(destination);
        if (next === undefined || nextValues === undefined) {
          throw new Error(`${context}: missing step or expected values`);
        }
        checkValues(next, fields, nextValues, context);
        if (!reached.has(destination)) reached.set(destination, next);
      }
      checkValues(state, fields, expected, context);
    }
  }
}
