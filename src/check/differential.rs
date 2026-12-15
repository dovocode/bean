//! Compares `verify` with a separate breadth-first search over generated Bean models.
//!
//! The reference search has its own evaluator: it compares and adds in `i64` and calls a
//! result outside `i32` an overflow. It never calls the production `step` or `eval`.

use std::collections::HashSet;

use super::verify;
use crate::model::*;

type State = Vec<i32>;
type Edge = (State, usize, State);

const BOX: i32 = 3;

#[derive(Debug)]
enum Expected {
    Holds {
        states: HashSet<State>,
        edges: HashSet<Edge>,
    },
    Fails {
        steps: usize,
        cause: String,
        discovered: usize,
    },
}

#[test]
fn verify_agrees_with_an_independent_search() {
    let mut rng = Lcg(2026);
    let (mut holds, mut fails) = (0, 0);
    for _ in 0..1500 {
        let model = generated_model(&mut rng);
        match reference_search(&model) {
            Expected::Holds { states, edges } => {
                holds += 1;
                check_holds(&model, &states, &edges);
            }
            Expected::Fails {
                steps,
                cause,
                discovered,
            } => {
                fails += 1;
                check_fails(&model, steps, &cause, discovered);
            }
        }
    }
    assert!(holds >= 200 && fails >= 200, "holds {holds}, fails {fails}");
}

fn check_holds(model: &Model, states: &HashSet<State>, edges: &HashSet<Edge>) {
    let graph = verify(model, states.len()).unwrap();
    assert_eq!(graph.states.len(), states.len());
    assert_eq!(
        &graph.states.iter().cloned().collect::<HashSet<_>>(),
        states
    );
    let graph_edges: HashSet<Edge> = graph
        .edges
        .iter()
        .enumerate()
        .flat_map(|(from, out)| out.iter().map(move |&(action, to)| (from, action, to)))
        .map(|(from, action, to)| (graph.states[from].clone(), action, graph.states[to].clone()))
        .collect();
    assert_eq!(&graph_edges, edges);
    for limit in 0..states.len() {
        let error = verify(model, limit).unwrap_err();
        assert!(error.starts_with("inconclusive:"), "{error}");
    }
}

fn check_fails(model: &Model, steps: usize, cause: &str, discovered: usize) {
    let report = verify(model, 10_000).unwrap_err();
    assert!(report.starts_with(cause), "expected {cause}\n{report}");
    assert_eq!(replay(model, &report), steps, "{report}");

    let mut decided = false;
    for limit in 0..=discovered {
        let result = verify(model, limit).unwrap_err();
        if result.starts_with("inconclusive:") {
            assert!(!decided, "budget {limit} lost the witness\n{report}");
        } else {
            decided = true;
            assert_eq!(result, report, "budget {limit}");
        }
    }
    assert!(decided, "budget {discovered} still inconclusive\n{report}");
}

fn reference_search(model: &Model) -> Expected {
    let initial: State = model
        .fields
        .iter()
        .map(|field| match field.initial {
            IntExpr::Literal(v) => v,
            _ => unreachable!(),
        })
        .collect();
    if let Some(label) = broken_claim(model, &initial) {
        return Expected::Fails {
            steps: 0,
            cause: format!("claim '{label}' violated after 0 steps"),
            discovered: 0,
        };
    }
    let mut seen = HashSet::from([initial.clone()]);
    let mut edges = HashSet::new();
    let mut layer = vec![initial];
    let mut depth = 0;
    while !layer.is_empty() {
        let mut next_layer = Vec::new();
        for state in &layer {
            for (index, action) in model.actions.iter().enumerate() {
                if !action.guards.iter().all(|guard| eval_bool_ref(guard, state)) {
                    continue;
                }
                let next = match apply(action, state) {
                    Ok(next) => next,
                    Err(field) => {
                        return Expected::Fails {
                            steps: depth + 1,
                            cause: format!(
                                "arithmetic overflow in action '{}' updating field '{}'",
                                action.name, model.fields[field].name
                            ),
                            discovered: seen.len(),
                        }
                    }
                };
                edges.insert((state.clone(), index, next.clone()));
                if seen.contains(&next) {
                    continue;
                }
                if let Some(label) = broken_claim(model, &next) {
                    return Expected::Fails {
                        steps: depth + 1,
                        cause: format!("claim '{label}' violated after {} steps", depth + 1),
                        discovered: seen.len(),
                    };
                }
                seen.insert(next.clone());
                next_layer.push(next);
            }
        }
        assert!(seen.len() < 300, "generator left its bounded ranges");
        layer = next_layer;
        depth += 1;
    }
    Expected::Holds {
        states: seen,
        edges,
    }
}

fn replay(model: &Model, report: &str) -> usize {
    let mut lines = report.lines().skip(1);
    let mut state: State = model
        .fields
        .iter()
        .map(|field| match field.initial {
            IntExpr::Literal(v) => v,
            _ => unreachable!(),
        })
        .collect();
    assert_eq!(
        lines.next(),
        Some(format!("  initial: {}", show(model, &state)).as_str())
    );
    let mut steps = 0;
    for line in lines {
        assert_eq!(
            broken_claim(model, &state),
            None,
            "trace passes a broken state"
        );
        steps += 1;
        let (name, outcome) = line
            .strip_prefix(&format!("  step {steps}: "))
            .and_then(|rest| rest.split_once(" -> "))
            .unwrap_or_else(|| panic!("malformed step {line:?}"));
        let action = model.actions.iter().find(|a| a.name == name).unwrap();
        assert!(action.guards.iter().all(|guard| eval_bool_ref(guard, &state)));
        match apply(action, &state) {
            Ok(next) => {
                assert_eq!(outcome, show(model, &next));
                state = next;
            }
            Err(_) => {
                assert_eq!(outcome, "overflow");
                return steps;
            }
        }
    }
    assert!(
        broken_claim(model, &state).is_some(),
        "trace ends in a valid state"
    );
    steps
}

fn eval_bool_ref(expr: &BoolExpr, state: &[i32]) -> bool {
    match expr {
        BoolExpr::Literal(b) => *b,
        BoolExpr::Compare { left, op, right } => {
            let (l, r) = (value(left, state), value(right, state));
            match op {
                Comparison::Eq => l == r,
                Comparison::Ne => l != r,
                Comparison::Lt => l < r,
                Comparison::Le => l <= r,
                Comparison::Gt => l > r,
                Comparison::Ge => l >= r,
            }
        }
        BoolExpr::Not(e) => !eval_bool_ref(e, state),
        BoolExpr::And(a, b) => eval_bool_ref(a, state) && eval_bool_ref(b, state),
        BoolExpr::Or(a, b) => eval_bool_ref(a, state) || eval_bool_ref(b, state),
        BoolExpr::Implies(a, b) => !eval_bool_ref(a, state) || eval_bool_ref(b, state),
    }
}

fn value(operand: &IntExpr, state: &[i32]) -> i64 {
    match operand {
        IntExpr::Field(index) => state[*index].into(),
        IntExpr::Literal(literal) => (*literal).into(),
        _ => unreachable!(),
    }
}

fn apply(action: &Action, state: &[i32]) -> Result<State, usize> {
    let mut next = state.to_vec();
    for update in &action.updates {
        let old = i64::from(state[update.field]);
        let amount = value(&update.value, state);
        let wide = match update.kind {
            UpdateKind::Set => amount,
            UpdateKind::Increase => old + amount,
            UpdateKind::Decrease => old - amount,
        };
        next[update.field] = i32::try_from(wide).map_err(|_| update.field)?;
    }
    Ok(next)
}

fn broken_claim<'a>(model: &'a Model, state: &[i32]) -> Option<&'a str> {
    model
        .claims
        .iter()
        .find(|claim| claim_fails(claim, state))
        .map(|claim| claim.label.as_str())
}

fn claim_fails(claim: &Claim, state: &[i32]) -> bool {
    match &claim.kind {
        ClaimKind::Invariant(expr) => !eval_bool_ref(expr, state),
        _ => false,
    }
}

fn show(model: &Model, state: &[i32]) -> String {
    let pairs: Vec<String> = model
        .fields
        .iter()
        .zip(state)
        .map(|(field, value)| format!("{} = {value}", field.name))
        .collect();
    pairs.join(", ")
}

fn generated_model(rng: &mut Lcg) -> Model {
    let fields = ["x", "y"]
        .map(|name| Field {
            name: name.into(),
            initial: IntExpr::Literal(rng.pick(&[-2, -1, 0, 1, 2, i32::MAX])),
            ty: FieldType::Int,
        })
        .to_vec();
    let actions = (0..2 + rng.below(3))
        .map(|index| {
            let mut guards = Vec::new();
            if rng.below(2) == 0 {
                guards.push(rng.predicate());
            }
            let targets = match rng.below(3) {
                0 => vec![0, 1],
                _ => vec![rng.below(2)],
            };
            let updates = targets
                .into_iter()
                .map(|field| rng.update(field, &mut guards))
                .collect();
            Action {
                name: format!("act{index}"),
                fairness: Fairness::None,
                guards,
                updates,
            }
        })
        .collect();
    let initial: State = fields
        .iter()
        .map(|field| match field.initial {
            IntExpr::Literal(v) => v,
            _ => unreachable!(),
        })
        .collect();
    let claims = (0..1 + rng.below(2))
        .map(|index| rng.claim_holding_in(format!("claim{index}"), &initial))
        .collect();
    let model = Model {
        name: "Generated".into(),
        enums: Vec::new(),
        params: Vec::new(),
        param_assumptions: Vec::new(),
        fields,
        actions,
        claims,
        additional_starts: Vec::new(),
        symmetric_groups: Vec::new(),
    };
    assert_valid(&model);
    model
}

fn assert_valid(model: &Model) {
    assert!(!model.claims.is_empty());
    for action in &model.actions {
        let written: HashSet<usize> = action.updates.iter().map(|u| u.field).collect();
        assert!(!action.updates.is_empty() && written.len() == action.updates.len());
    }
}

struct Lcg(u64);

impl Lcg {
    fn below(&mut self, bound: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.0 >> 33) % bound as u64) as usize
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len())]
    }

    fn predicate(&mut self) -> BoolExpr {
        use Comparison::*;
        BoolExpr::Compare {
            left: IntExpr::Field(self.below(2)),
            op: self.pick(&[Eq, Ne, Lt, Le, Gt, Ge]),
            right: IntExpr::Literal(self.pick(&[-3, -2, -1, 0, 1, 2, 3])),
        }
    }

    fn claim_holding_in(&mut self, label: String, initial: &[i32]) -> Claim {
        loop {
            let condition = (self.below(2) == 0).then(|| self.predicate());
            let predicate = self.predicate();
            let expr = match condition {
                Some(c) => BoolExpr::Implies(Box::new(c), Box::new(predicate)),
                None => predicate,
            };
            let claim = Claim {
                label: label.clone(),
                kind: ClaimKind::Invariant(expr),
            };
            if !claim_fails(&claim, initial) {
                return claim;
            }
        }
    }

    fn update(&mut self, field: usize, guards: &mut Vec<BoolExpr>) -> Update {
        let kind = self.pick(&[UpdateKind::Set, UpdateKind::Increase, UpdateKind::Decrease]);
        let value = match kind {
            UpdateKind::Set if self.below(3) == 0 => IntExpr::Field(1 - field),
            UpdateKind::Set => IntExpr::Literal(self.pick(&[-2, 0, 1, 2, i32::MAX])),
            _ => {
                guards.push(BoolExpr::Compare {
                    left: IntExpr::Field(field),
                    op: Comparison::Gt,
                    right: IntExpr::Literal(-BOX),
                });
                guards.push(BoolExpr::Compare {
                    left: IntExpr::Field(field),
                    op: Comparison::Lt,
                    right: IntExpr::Literal(BOX),
                });
                IntExpr::Literal(self.pick(&[1, 1, 2, i32::MAX]))
            }
        };
        Update { field, kind, value }
    }
}
