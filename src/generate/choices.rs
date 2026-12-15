// Initial choices and action branches are independent. Never pick the first
// outcome on behalf of a client that expects one deterministic step.
use super::*;
use std::collections::BTreeMap;

fn branches(model: &Model) -> BTreeMap<&str, Vec<usize>> {
    let mut groups = BTreeMap::new();
    for (id, action) in model.actions.iter().enumerate() {
        groups
            .entry(action.name.as_str())
            .or_insert_with(Vec::new)
            .push(id);
    }
    groups
}

fn fields(model: &Model) -> String {
    model
        .fields
        .iter()
        .map(|f| format!("\"{}\"", escape_str(&f.name)))
        .collect::<Vec<_>>()
        .join(", ")
}

fn labels(groups: &BTreeMap<&str, Vec<usize>>) -> String {
    groups
        .keys()
        .map(|name| format!("\"{}\"", escape_str(name)))
        .collect::<Vec<_>>()
        .join(", ")
}

pub(super) fn rust_steps(model: &Model, out: &mut String) -> bool {
    let groups = branches(model);
    writeln!(
        out,
        r#"    pub fn snapshot(&self) -> String {{
        let fields: &[&str] = &[{}];
        fields.iter().enumerate().map(|(i, name)| {{
            let value = self.value_name(name).map(str::to_owned).unwrap_or_else(|| self.fields[i].to_string());
            format!("{{name}} = {{value}}")
        }}).collect::<Vec<_>>().join(", ")
    }}
    pub fn enabled_actions(&self) -> Vec<&'static str> {{
        let actions: &[&str] = &[{}];
        actions.iter().copied().filter(|name| !self.successors(name).is_empty()).collect()
    }}"#,
        fields(model), labels(&groups)
    )
    .unwrap();

    if groups.len() == model.actions.len() {
        out.push_str(
            "    pub fn successors(&self, action: &str) -> Vec<Self> {
        self.step(action).into_iter().collect()
    }
    pub fn step(&self, action: &str) -> Option<Self> {\n",
        );
        return false;
    }
    out.push_str(
        "    pub fn successors(&self, action: &str) -> Vec<Self> {
        let branches: &[usize] = match action {\n",
    );
    for (name, ids) in groups {
        writeln!(out, "            \"{}\" => &{ids:?},", escape_str(name)).unwrap();
    }
    out.push_str(
        "            _ => &[],
        };
        branches.iter().filter_map(|&id| self.branch(id)).collect()
    }
    fn branch(&self, action: usize) -> Option<Self> {\n",
    );
    true
}

pub(super) fn go_steps(model: &Model, out: &mut String) -> bool {
    let groups = branches(model);
    writeln!(
        out,
        r#"func (s State) Snapshot() string {{
    fields := []string{{{}}}
    for i, name := range fields {{
        value, ok := s.ValueName(name)
        if !ok {{ value = strconv.Itoa(int(s.fields[i])) }}
        fields[i] = name + " = " + value
    }}
    return strings.Join(fields, ", ")
}}
func (s State) EnabledActions() []string {{
    var enabled []string
    for _, action := range []string{{{}}} {{
        if len(s.Successors(action)) > 0 {{ enabled = append(enabled, action) }}
    }}
    return enabled
}}"#,
        fields(model),
        labels(&groups)
    )
    .unwrap();

    if groups.len() == model.actions.len() {
        out.push_str(
            "func (s State) Successors(action string) []State {
    if next, ok := s.Step(action); ok { return []State{next} }
    return nil
}
func (s State) Step(action string) (State, bool) {\n",
        );
        return false;
    }
    out.push_str(
        "func (s State) Successors(action string) []State {
    var states []State
    switch action {\n",
    );
    for (name, ids) in groups {
        writeln!(out, "    case \"{}\":", escape_str(name)).unwrap();
        for id in ids {
            writeln!(
                out,
                "        if next, ok := s.branch({id}); ok {{ states = append(states, next) }}"
            )
            .unwrap();
        }
    }
    out.push_str(
        "    }
    return states
}
func (s State) branch(action int) (State, bool) {\n",
    );
    true
}

pub(super) fn ts_steps(model: &Model, out: &mut String) -> bool {
    let groups = branches(model);
    writeln!(
        out,
        r#"  snapshot(): string {{
    const fields: string[] = [{}];
    return fields.map(name => name + " = " + (this.valueName(name) ?? this.value(name))).join(", ");
  }}
  enabledActions(): string[] {{
    const actions: string[] = [{}];
    return actions.filter(name => this.successors(name).length > 0);
  }}"#,
        fields(model),
        labels(&groups)
    )
    .unwrap();

    if groups.len() == model.actions.len() {
        out.push_str(
            "  successors(action: string): State[] {
    const next = this.step(action);
    return next === undefined ? [] : [next];
  }
  step(action: string): State | undefined {\n",
        );
        return false;
    }
    out.push_str(
        "  successors(action: string): State[] {
    let branches: number[];
    switch (action) {\n",
    );
    for (name, ids) in groups {
        writeln!(
            out,
            "      case \"{}\": branches = {ids:?}; break;",
            escape_str(name)
        )
        .unwrap();
    }
    out.push_str(
        "      default: return [];
    }
    const states: State[] = [];
    for (const id of branches) {
      const next = this.#branch(id);
      if (next !== undefined) states.push(next);
    }
    return states;
  }
  #branch(action: number): State | undefined {\n",
    );
    true
}

pub(super) fn key(by_index: bool, id: usize, action: &Action) -> String {
    if by_index {
        id.to_string()
    } else {
        format!("\"{}\"", escape_str(&action.name))
    }
}
