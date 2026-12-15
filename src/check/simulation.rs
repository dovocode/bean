//! A sample never supplies a Graph or a proof to an exporter.
use super::*;
use std::fmt::Write;

pub struct Sample {
    pub seed: u64,
    pub depth: usize,
    pub traces: usize,
}

// SplitMix64 keeps schedules reproducible across machines and Rust releases.
struct Schedule(u64);
impl Schedule {
    fn choose(&mut self, count: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        (((x ^ (x >> 31)) as u128 * count as u128) >> 64) as usize
    }
}

pub fn coverage(model: &Model, counts: &[usize]) -> String {
    let mut text = String::from("Action coverage\n");
    for (i, action) in model.actions.iter().enumerate() {
        writeln!(text, "  {} [{}]: {}", action.name, i + 1, counts[i]).unwrap();
    }
    text
}

pub fn simulate(model: &Model, params: &[i32], sample: &Sample) -> Result<(), String> {
    validate_params(model, params)?;
    if model.claims.iter().any(Claim::is_temporal) {
        return Err("simulation checks safety only. Use 'bean check' for temporal claims".into());
    }
    let mut roots = Vec::new();
    for start in model.starts() {
        let root = initial_state(model, start, params)?;
        if !roots.contains(&root) {
            roots.push(root);
        }
    }

    let deadlocks = model
        .claims
        .iter()
        .any(|c| matches!(c.kind, ClaimKind::NoDeadlock { .. }));
    let mut counts = vec![0; model.actions.len()];
    for index in 0..sample.traces {
        let seed = sample.seed.wrapping_add(index as u64);
        let mut rng = Schedule(seed);
        let mut state = roots[rng.choose(roots.len())].clone();
        let mut trace = format!("seed {seed}\n  initial: {}\n", model.describe_state(&state));
        for depth in 0..=sample.depth {
            if let Some(claim) = violated_invariant(model, &state, params)
                .map_err(|why| format!("{why}\n{trace}"))?
            {
                return Err(format!(
                    "claim '{}' violated after {depth} steps\n{trace}",
                    claim.label
                ));
            }
            // At the last state evaluate enabledness for deadlock claims only.
            let at_limit = depth == sample.depth;
            if at_limit && !deadlocks {
                break;
            }
            let mut choices = Vec::new();
            for (id, action) in model.actions.iter().enumerate() {
                if enabled(action, &state, params).ok_or_else(|| {
                    format!(
                        "arithmetic overflow while evaluating guard of action '{}'\n{trace}",
                        action.name
                    )
                })? {
                    choices.push(id);
                }
            }
            if choices.is_empty() {
                if let Some(claim) = violated_deadlock(model, &state, params)
                    .map_err(|why| format!("{why}\n{trace}"))?
                {
                    return Err(format!(
                        "claim '{}' violated: deadlock after {depth} steps\n{trace}",
                        claim.label
                    ));
                }
                break;
            }
            if at_limit {
                break;
            }
            let id = choices[rng.choose(choices.len())];
            let action = &model.actions[id];
            let next = step(action, &state, params).map_err(|f| {
                format!(
                    "arithmetic overflow in action '{}' updating field '{}'\n{trace}",
                    action.name, model.fields[f].name
                )
            })?;
            counts[id] += 1;
            writeln!(
                trace,
                "  step {}: {} [{}] -> {}",
                depth + 1,
                action.name,
                id + 1,
                model.describe_state(&next)
            )
            .unwrap();
            if let Some(claim) = violated_transition(model, &state, &next, params)
                .map_err(|why| format!("{why}\n{trace}"))?
            {
                return Err(format!(
                    "transition claim '{}' violated after {} steps\n{trace}",
                    claim.label,
                    depth + 1
                ));
            }
            state = next;
        }
        print!("{trace}");
    }
    print!("{}", coverage(model, &counts));
    let noun = if sample.traces == 1 {
        "trace"
    } else {
        "traces"
    };
    println!(
        "{} sampled {noun}. No violation found in this sample. This is not a proof.",
        sample.traces
    );
    Ok(())
}
