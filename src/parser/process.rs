//! Each label is one atomic rule. Keep the original line numbers for diagnostics.
use super::{parse_name, ParseCtx};
use std::collections::{HashMap, HashSet};

type Line = (usize, usize, String);

pub(super) fn expand(lines: Vec<Line>, ctx: &mut ParseCtx) -> Result<Vec<Line>, String> {
    let header = |(_, indent, text): &Line| {
        *indent == 2 && text.starts_with("process ") && text.ends_with(':')
    };
    if !lines.iter().any(header) {
        return Ok(lines);
    }
    let mut fields = Vec::new();
    let mut output = Vec::new();
    let mut assertions = Vec::new();
    let mut cursor = 0;
    while let Some(entry @ (line, _, text)) = lines.get(cursor) {
        cursor += 1;
        if !header(entry) {
            output.push(entry.clone());
            continue;
        }
        let name = parse_name(&text[8..text.len() - 1], *line, "process name", true)?;
        let pc = format!("{name} position");
        if ctx.process_writes.contains_key(&pc) {
            return Err(format!("line {line}: duplicate process '{name}'"));
        }
        let mut labels = HashMap::new();
        let mut steps = Vec::new();
        while let Some((number, indent, step)) = lines.get(cursor) {
            if *indent <= 2 {
                break;
            }
            let label = step
                .strip_prefix("step ")
                .filter(|_| *indent == 4)
                .ok_or_else(|| {
                    format!("line {number}: expected 'step NAME' inside process '{name}'")
                })?;
            let label = parse_name(label.trim_end_matches(':'), *number, "step name", true)?;
            if labels.insert(label.clone(), steps.len() + 1).is_some() {
                return Err(format!(
                    "line {number}: duplicate step '{label}' in '{name}'"
                ));
            }
            cursor += 1;
            let start = cursor;
            while cursor < lines.len() && lines[cursor].1 > 4 {
                cursor += 1;
            }
            if cursor == start {
                return Err(format!(
                    "line {number}: empty step '{label}', use 'skip' to advance"
                ));
            }
            steps.push((*number, label, &lines[start..cursor]));
        }
        if steps.is_empty() {
            return Err(format!("line {line}: process '{name}' needs a step"));
        }
        fields.push((*line, 2, format!("{pc} = 1")));
        fields.push((*line, 2, format!("let {name} finished = {pc} == 0")));
        let mut writes = HashSet::new();
        for (index, (number, label, body)) in steps.iter().enumerate() {
            let rule = format!("{name} {label}");
            ctx.process_rules.insert(rule.clone(), *number);
            let current = index + 1;
            writes.insert(*number);
            fields.push((
                *number,
                2,
                format!("let {name} at {label} = {pc} == {current}"),
            ));
            let mut updates = Vec::new();
            let mut targets = vec![if current == steps.len() {
                0
            } else {
                current + 1
            }];
            for (i, (at, indent, text)) in body.iter().enumerate() {
                if *indent == 6 {
                    if text == "finish" || text.starts_with("go to ") {
                        if i + 1 != body.len() {
                            return Err(format!("line {at}: a jump must end the step"));
                        }
                        targets.clear();
                        if text == "finish" {
                            targets.push(0);
                        } else {
                            for target in text[6..].split(" or ") {
                                let target = parse_name(target, *at, "jump target", true)?;
                                targets.push(*labels.get(&target).ok_or_else(|| {
                                    format!("line {at}: unknown step '{target}' in '{name}'")
                                })?);
                            }
                        }
                        continue;
                    }
                    if text == "skip" {
                        continue;
                    }
                    if let Some(condition) = text.strip_prefix("assert ") {
                        ctx.process_assertions
                            .insert(*at, format!("line {at} in {rule}: {text}"));
                        assertions.push((
                            *at,
                            2,
                            format!("always (enabled({rule}) implies ({condition}))"),
                        ));
                        continue;
                    }
                    if let Some(condition) = text.strip_prefix("await ") {
                        updates.push((*at, 4, format!("when {condition}")));
                        continue;
                    }
                }
                updates.push((*at, *indent - 2, text.clone()));
            }
            for (i, target) in targets.into_iter().enumerate() {
                let prefix = if i == 0 { "rule" } else { "or rule" };
                output.push((*number, 2, format!("{prefix} {rule}")));
                output.push((*number, 4, format!("when {pc} == {current}")));
                output.extend_from_slice(&updates);
                output.push((*number, 4, format!("set {pc} to {target}")));
            }
        }
        ctx.process_writes.insert(pc, writes);
    }
    // A second process can appear after the first process's rules. All counters
    // must exist before the first rule or alternative initial state is resolved.
    let start = usize::from(output.first().is_some_and(|entry| entry.1 == 0));
    output.splice(start..start, fields);
    output.extend(assertions);
    Ok(output)
}
