mod graph;

use graph::State;
use std::collections::HashMap;

fn check_values(state: &State, fields: &[&str], values: &str, context: &str) {
    for (field, expected) in fields.iter().zip(values.split_whitespace()) {
        assert_eq!(
            state.value(field),
            Some(expected.parse::<i32>().unwrap()),
            "{context}: {field}"
        );
    }
    assert_eq!(state.value("constructor"), None, "{context}: unknown field");
}

fn main() {
    let source = std::fs::read_to_string(std::env::args_os().nth(1).unwrap()).unwrap();
    let mut lines = source.lines();
    let fields: Vec<_> = lines.next().unwrap().split('|').collect();
    let actions: Vec<_> = lines
        .next()
        .unwrap()
        .split('|')
        .filter(|action| !action.is_empty())
        .chain(["constructor"])
        .collect();
    let rows: Vec<_> = lines
        .map(|line| {
            let parts: Vec<_> = line.split('|').collect();
            let [name, values, steps] = parts[..] else {
                panic!("invalid row: {line}");
            };
            assert_eq!(values.split_whitespace().count(), fields.len(), "{name}");
            assert_eq!(
                steps.split_whitespace().count() + 1,
                actions.len(),
                "{name}"
            );
            (name.trim(), values, steps)
        })
        .collect();
    let values: HashMap<_, _> = rows
        .iter()
        .map(|&(name, values, _)| (name, values))
        .collect();
    let mut reached = HashMap::from([("start", State::start())]);
    for (name, expected, steps) in rows {
        let state = reached[name].clone();
        check_values(&state, &fields, expected, name);
        for (&action, destination) in actions.iter().zip(steps.split_whitespace().chain(["-"])) {
            let context = format!("{name} / {action} -> {destination}");
            match state.step(action) {
                None => assert_eq!(destination, "-", "{context}: missing step"),
                Some(next) => {
                    assert_ne!(destination, "-", "{context}: unexpected step");
                    check_values(&next, &fields, values[destination], &context);
                    reached.entry(destination).or_insert(next);
                }
            }
            check_values(&state, &fields, expected, &context);
        }
    }
}
