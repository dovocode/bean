use std::collections::HashMap;
use std::thread;

use crate::liveness;
use crate::model::*;

type State = Vec<i32>;

const PARALLEL_THRESHOLD: usize = 1024;

enum StepOutcome {
    Disabled,
    GuardOverflow,
    UpdateOverflow(usize),
    Next(State),
}

/// Explores every reachable state breadth-first and checks every claim in each one.
///
/// Succeeds only when the full state space fits within `limit` retained states and all
/// invariant, transition, deadlock, and temporal liveness claims hold.
#[cfg(test)]
pub fn verify(model: &Model, limit: usize) -> Result<Graph, String> {
    verify_with_params(model, limit, &[])
}

fn keep_members(model: &Model, required: bool) -> std::borrow::Cow<'_, Model> {
    let mut result = std::borrow::Cow::Borrowed(model);
    if required && !model.symmetric_groups.is_empty() {
        result.to_mut().symmetric_groups.clear();
    }
    result
}

pub mod simulation;
pub mod checkpoint;
mod hiding;

fn validate_params(model: &Model, params: &[i32]) -> Result<(), String> {
    if model.params.len() != params.len() {
        let names: Vec<&str> = model.params.iter().map(|p| p.name.as_str()).collect();
        return Err(format!(
            "model '{}' declares parameters [{}]; pass --param name=value for finite checking, or use 'bean prove' for an unbounded proof",
            model.name,
            names.join(", ")
        ));
    }

    for assumption in &model.param_assumptions {
        let holds = assumption
            .eval(&[], None, params)
            .ok_or_else(|| "arithmetic overflow while checking parameter assumptions".to_string())?;
        if !holds {
            return Err("supplied parameters violate model 'parameter'/'assume' constraints".to_string());
        }
    }

    Ok(())
}

fn initial_state(model: &Model, start: Vec<&IntExpr>, params: &[i32]) -> Result<State, String> {
    let mut initial = Vec::with_capacity(model.fields.len());
    for (expr, field) in start.iter().zip(&model.fields) {
        let val = expr.eval(&[], None, params).ok_or_else(|| {
            format!("arithmetic overflow while computing initial value of field '{}'", field.name)
        })?;
        initial.push(val);
    }
    Ok(initial)
}

/// Verifies a model with concrete parameter values.
pub fn verify_with_params(model: &Model, limit: usize, params: &[i32]) -> Result<Graph, String> {
    verify_with_checkpoint(model, limit, params, &checkpoint::Options::default())
}

pub fn verify_with_checkpoint(
    model: &Model, limit: usize, params: &[i32], options: &checkpoint::Options,
) -> Result<Graph, String> {
    // Fair actions follow a specific member for the entire execution.
    // Sorting members after a step would change which action ran.
    let model = &*keep_members(model, model.claims.iter().any(Claim::is_temporal));

    validate_params(model, params)?;

    let mut graph = Graph::default();
    let mut parents = Vec::new();
    let mut ids = HashMap::new();
    let mut skipped_a_state = false;
    for start in model.starts() {
        let initial = initial_state(model, start, params)?;
        if let Some(claim) = violated_invariant(model, &initial, params)? {
            return Err(format!(
                "claim '{}' violated after 0 steps\n  initial: {}",
                claim.label,
                model.describe_state(&initial)
            ));
        }
        let initial = canonicalize_state(model, initial);
        if ids.contains_key(&initial) {
            continue;
        }
        if graph.states.len() >= limit {
            skipped_a_state = true;
            continue;
        }
        let root = retain(initial, None, &mut graph, &mut parents, &mut ids);
        graph.initials.push(root);
    }

    let mut journal = checkpoint::Journal::open(options, model, params)?;
    let mut layer_start = 0usize;
    while layer_start < graph.states.len() {
        let layer_end = graph.states.len();
        let layer_len = layer_end - layer_start;

        if layer_len >= PARALLEL_THRESHOLD && !model.actions.is_empty() {
            // Level-synchronous parallel expansion: evaluate transitions across threads,
            // then integrate in deterministic (state_id, action_index) order!
            let workers = thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(1)
                .min(layer_len / 256)
                .max(1);
            let chunk_size = layer_len.div_ceil(workers);
            let states_slice = &graph.states[layer_start..layer_end];

            let chunks_results: Vec<Vec<(usize, Vec<(usize, StepOutcome)>)>> =
                thread::scope(|scope| {
                    let mut handles = Vec::with_capacity(workers);
                    for (chunk_idx, chunk) in states_slice.chunks(chunk_size).enumerate() {
                        let base_id = layer_start + chunk_idx * chunk_size;
                        handles.push(scope.spawn(move || {
                            let mut local = Vec::with_capacity(chunk.len());
                            for (offset, state) in chunk.iter().enumerate() {
                                let id = base_id + offset;
                                let mut outcomes = Vec::new();
                                for (action_index, action) in model.actions.iter().enumerate() {
                                    let outcome = evaluate_action(action, state, params);
                                    if !matches!(outcome, StepOutcome::Disabled) {
                                        outcomes.push((action_index, outcome));
                                    }
                                }
                                local.push((id, outcomes));
                            }
                            local
                        }));
                    }
                    handles
                        .into_iter()
                        .map(|h| h.join().expect("worker thread panicked"))
                        .collect()
                });

            for chunk_out in chunks_results {
                for (id, outcomes) in chunk_out {
                    let mut had_enabled = false;
                    for (action_index, outcome) in outcomes {
                        had_enabled = true;
                        process_step_outcome(
                            model,
                            params,
                            limit,
                            id,
                            action_index,
                            outcome,
                            &mut graph,
                            &mut parents,
                            &mut ids,
                            &mut skipped_a_state,
                        )?;
                    }
                    if !had_enabled {
                        check_deadlock_at(model, &graph.states, &parents, id, params)?;
                    }
                }
            }
        } else {
            for id in layer_start..layer_end {
                let mut had_enabled = false;
                for action_index in 0..model.actions.len() {
                    let outcome = evaluate_action(&model.actions[action_index], &graph.states[id], params);
                    if matches!(outcome, StepOutcome::Disabled) {
                        continue;
                    }
                    had_enabled = true;
                    process_step_outcome(
                        model,
                        params,
                        limit,
                        id,
                        action_index,
                        outcome,
                        &mut graph,
                        &mut parents,
                        &mut ids,
                        &mut skipped_a_state,
                    )?;
                }
                if !had_enabled {
                    check_deadlock_at(model, &graph.states, &parents, id, params)?;
                }
            }
        }

        if !skipped_a_state {
            if let Some(log) = journal.as_mut() {
                log.record(&graph, layer_start, layer_end)?;
            }
        }
        layer_start = layer_end;
    }

    if skipped_a_state {
        return Err(format!(
            "inconclusive: model '{}' has more than {} reachable states; raise the state limit",
            model.name, limit
        ));
    }

    if let Some(log) = journal {
        log.finish()?;
    }

    // Check temporal liveness claims over the complete reachable graph.
    liveness::check_liveness(model, &graph, &parents, params, limit)?;

    Ok(graph)
}

#[allow(clippy::too_many_arguments)]
fn process_step_outcome(
    model: &Model,
    params: &[i32],
    limit: usize,
    id: usize,
    action_index: usize,
    outcome: StepOutcome,
    graph: &mut Graph,
    parents: &mut Vec<Option<(usize, usize)>>,
    ids: &mut HashMap<State, usize>,
    skipped_a_state: &mut bool,
) -> Result<(), String> {
    let action = &model.actions[action_index];
    let next = match outcome {
        StepOutcome::Disabled => return Ok(()),
        StepOutcome::GuardOverflow => {
            let (_, trace) = trace_with_step(model, &graph.states, parents, id, action, "overflow");
            return Err(format!(
                "arithmetic overflow while evaluating guard of action '{}'\n{trace}",
                action.name
            ));
        }
        StepOutcome::UpdateOverflow(field) => {
            let (_, trace) = trace_with_step(model, &graph.states, parents, id, action, "overflow");
            return Err(format!(
                "arithmetic overflow in action '{}' updating field '{}'\n{trace}",
                action.name, model.fields[field].name,
            ));
        }
        StepOutcome::Next(next) => next,
    };

    // Check transition invariants on EVERY enabled edge `(state -> next)` BEFORE canonicalization
    // so per-member pre/post pairs stay aligned.
    if let Some(claim) = violated_transition(model, &graph.states[id], &next, params)? {
        let outcome_str = model.describe_state(&next);
        let (steps, trace) =
            trace_with_step(model, &graph.states, parents, id, action, &outcome_str);
        return Err(format!(
            "transition claim '{}' violated after {steps} steps\n{trace}",
            claim.label
        ));
    }

    let canon = canonicalize_state(model, next);
    let next_id = match ids.get(&canon) {
        Some(&existing) => existing,
        None => {
            if let Some(claim) = violated_invariant(model, &canon, params)? {
                let outcome_str = model.describe_state(&canon);
                let (steps, trace) =
                    trace_with_step(model, &graph.states, parents, id, action, &outcome_str);
                return Err(format!(
                    "claim '{}' violated after {steps} steps\n{trace}",
                    claim.label
                ));
            }
            if graph.states.len() >= limit {
                *skipped_a_state = true;
                return Ok(());
            }
            retain(canon, Some((id, action_index)), graph, parents, ids)
        }
    };
    graph.edges[id].push((action_index, next_id));
    Ok(())
}

fn canonicalize_state(model: &Model, mut state: State) -> State {
    if model.symmetric_groups.is_empty() {
        return state;
    }
    for group_members in &model.symmetric_groups {
        let mut tuples: Vec<Vec<i32>> = group_members
            .iter()
            .map(|fields| fields.iter().map(|&f| state[f]).collect())
            .collect();
        tuples.sort_unstable();
        for (fields, tuple) in group_members.iter().zip(tuples.iter()) {
            for (&f, &v) in fields.iter().zip(tuple.iter()) {
                state[f] = v;
            }
        }
    }
    state
}

fn check_deadlock_at(
    model: &Model,
    states: &[State],
    parents: &[Option<(usize, usize)>],
    id: usize,
    params: &[i32],
) -> Result<(), String> {
    if let Some(claim) = violated_deadlock(model, &states[id], params)? {
        let (steps, trace) = trace_to_state(model, states, parents, id);
        return Err(format!("claim '{}' violated: deadlock after {steps} steps\n{trace}", claim.label));
    }
    Ok(())
}

fn violated_deadlock<'a>(model: &'a Model, state: &[i32], params: &[i32]) -> Result<Option<&'a Claim>, String> {
    for claim in &model.claims {
        if let ClaimKind::NoDeadlock { unless } = &claim.kind {
            let excused = match unless {
                None => false,
                Some(expr) => expr.eval(state, None, params).ok_or_else(|| {
                    format!(
                        "arithmetic overflow while evaluating claim '{}'",
                        claim.label
                    )
                })?,
            };
            if !excused {
                return Ok(Some(claim));
            }
        }
    }
    Ok(None)
}

fn enabled(action: &Action, state: &[i32], params: &[i32]) -> Option<bool> {
    for guard in &action.guards {
        if !guard.eval(state, None, params)? {
            return Some(false);
        }
    }
    Some(true)
}

fn evaluate_action(action: &Action, state: &[i32], params: &[i32]) -> StepOutcome {
    match enabled(action, state, params) {
        Some(true) => {}
        Some(false) => return StepOutcome::Disabled,
        None => return StepOutcome::GuardOverflow,
    }
    match step(action, state, params) {
        Ok(next) => StepOutcome::Next(next),
        Err(field) => StepOutcome::UpdateOverflow(field),
    }
}

fn retain(
    state: State,
    parent: Option<(usize, usize)>,
    graph: &mut Graph,
    parents: &mut Vec<Option<(usize, usize)>>,
    ids: &mut HashMap<State, usize>,
) -> usize {
    let id = graph.states.len();
    ids.insert(state.clone(), id);
    graph.states.push(state);
    graph.edges.push(Vec::new());
    parents.push(parent);
    id
}

fn violated_invariant<'a>(
    model: &'a Model,
    state: &[i32],
    params: &[i32],
) -> Result<Option<&'a Claim>, String> {
    for claim in &model.claims {
        if let ClaimKind::Invariant(expr) = &claim.kind {
            let holds = expr.eval(state, None, params).ok_or_else(|| {
                format!(
                    "arithmetic overflow while evaluating claim '{}'",
                    claim.label
                )
            })?;
            if !holds {
                return Ok(Some(claim));
            }
        }
    }
    Ok(None)
}

fn violated_transition<'a>(
    model: &'a Model,
    pre: &[i32],
    post: &[i32],
    params: &[i32],
) -> Result<Option<&'a Claim>, String> {
    for claim in &model.claims {
        if let ClaimKind::Transition(expr) = &claim.kind {
            let holds = expr.eval(pre, Some(post), params).ok_or_else(|| {
                format!(
                    "arithmetic overflow while evaluating transition claim '{}'",
                    claim.label
                )
            })?;
            if !holds {
                return Ok(Some(claim));
            }
        }
    }
    Ok(None)
}

/// Applies all updates simultaneously against the old state. Returns the index of
/// the first field whose update overflows `i32`.
fn step(action: &Action, state: &[i32], params: &[i32]) -> Result<State, usize> {
    let mut next = state.to_vec();
    for update in &action.updates {
        let old = state[update.field];
        let value = update
            .value
            .eval(state, None, params)
            .ok_or(update.field)?;
        next[update.field] = match update.kind {
            UpdateKind::Set => Some(value),
            UpdateKind::Increase => old.checked_add(value),
            UpdateKind::Decrease => old.checked_sub(value),
        }
        .ok_or(update.field)?;
    }
    Ok(next)
}

fn trace_to_state(
    model: &Model,
    states: &[State],
    parents: &[Option<(usize, usize)>],
    target: usize,
) -> (usize, String) {
    let mut path = Vec::new();
    let mut current = target;
    while let Some((parent, action_index)) = parents[current] {
        path.push((action_index, current));
        current = parent;
    }
    path.reverse();

    let mut lines = vec![format!(
        "  initial: {}",
        model.describe_state(&states[current])
    )];
    for (index, (action_index, state)) in path.iter().enumerate() {
        lines.push(format!(
            "  step {}: {} -> {}",
            index + 1,
            model.actions[*action_index].name,
            model.describe_state(&states[*state])
        ));
    }
    (path.len(), lines.join("\n"))
}

fn trace_with_step(
    model: &Model,
    states: &[State],
    parents: &[Option<(usize, usize)>],
    from: usize,
    action: &Action,
    outcome: &str,
) -> (usize, String) {
    let (prefix_steps, mut rendered) = trace_to_state(model, states, parents, from);
    let steps = prefix_steps + 1;
    rendered.push_str(&format!("\n  step {steps}: {} -> {outcome}", action.name));
    (steps, rendered)
}

#[derive(Debug, Clone)]
pub struct RefinementSummary {
    pub concrete_states: usize,
    pub concrete_transitions: usize,
    pub abstract_steps: usize,
    pub stuttering_steps: usize,
}

/// Checks true TLA+ refinement (`Concrete => Abstract` up to stuttering):
/// every reachable state of `concrete` projects to a valid state of `abstract_model`,
/// initial states match, and every concrete transition projects to either a stuttering
/// step (`proj(s) == proj(s')`) or an enabled transition in `abstract_model`.
pub fn verify_refinement(
    concrete: &Model,
    conc_params: &[i32],
    abstract_model: &Model,
    abs_params: &[i32],
    custom_maps: &HashMap<String, RefinementMapExpr>,
    hidden: &[String],
    check_liveness: bool,
    limit: usize,
) -> Result<RefinementSummary, String> {
    // A projection may distinguish members even when the concrete model
    // itself has only symmetric safety claims.
    let concrete = &*keep_members(concrete, true);
    let abstract_model = &*keep_members(abstract_model, true);
    let conc_graph = verify_with_params(concrete, limit, conc_params)
        .map_err(|e| format!("concrete model '{}': {e}", concrete.name))?;
    let abs_graph = verify_with_params(abstract_model, limit, abs_params)
        .map_err(|e| format!("abstract model '{}': {e}", abstract_model.name))?;

    // Build projection mapping from each abstract field to its matching concrete field or custom --map expression.
    enum FieldProj {
        Int(usize),
        IntExpr(IntExpr),
        Enum {
            conc_field: usize,
            variant_map: Vec<Option<i32>>,
        },
        EnumExpr {
            expr: IntExpr,
            conc_enum: usize,
            variant_map: Vec<Option<i32>>,
        },
    }

    for name in hidden {
        if !abstract_model.fields.iter().any(|f| f.name == *name) || custom_maps.contains_key(name) {
            return Err(format!("--hide needs an unmapped abstract field, got '{name}'"));
        }
    }
    let mut proj_map = Vec::with_capacity(abstract_model.fields.len());
    let mut visible = Vec::new();
    for (index, af) in abstract_model.fields.iter().enumerate() {
        if hidden.contains(&af.name) {
            continue;
        }
        visible.push(index);
        if let Some(custom) = custom_maps.get(&af.name) {
            match (af.ty, custom) {
                (FieldType::Int, RefinementMapExpr::Int(expr)) => {
                    proj_map.push(FieldProj::IntExpr(expr.clone()));
                }
                (FieldType::Enum(ae), RefinementMapExpr::Enum { expr, conc_enum }) => {
                    let mut variant_map = Vec::new();
                    for cv in &concrete.enums[*conc_enum].variants {
                        let mapped = abstract_model.enums[ae]
                            .variants
                            .iter()
                            .position(|av| av == cv)
                            .map(|i| i as i32);
                        variant_map.push(mapped);
                    }
                    proj_map.push(FieldProj::EnumExpr {
                        expr: expr.clone(),
                        conc_enum: *conc_enum,
                        variant_map,
                    });
                }
                _ => {
                    return Err(format!(
                        "refinement mapping error: custom --map for field '{}' does not match its type in abstract model '{}'",
                        af.name, abstract_model.name
                    ));
                }
            }
            continue;
        }
        let Some((c_idx, cf)) = concrete
            .fields
            .iter()
            .enumerate()
            .find(|(_, f)| f.name == af.name)
        else {
            return Err(format!(
                "refinement mapping error: abstract field '{}' does not exist in concrete model '{}' (hint: pass --map \"{}=<expr>\")",
                af.name, concrete.name, af.name
            ));
        };
        match (af.ty, cf.ty) {
            (FieldType::Int, FieldType::Int) => proj_map.push(FieldProj::Int(c_idx)),
            (FieldType::Enum(ae), FieldType::Enum(ce)) => {
                let mut variant_map = Vec::new();
                for cv in &concrete.enums[ce].variants {
                    let mapped = abstract_model.enums[ae]
                        .variants
                        .iter()
                        .position(|av| av == cv)
                        .map(|i| i as i32);
                    variant_map.push(mapped);
                }
                proj_map.push(FieldProj::Enum {
                    conc_field: c_idx,
                    variant_map,
                });
            }
            _ => {
                return Err(format!(
                    "refinement mapping error: field '{}' has incompatible types between concrete '{}' and abstract '{}'",
                    af.name, concrete.name, abstract_model.name
                ));
            }
        }
    }

    let project = |c_state: &[i32]| -> Result<Vec<i32>, String> {
        let mut out = Vec::with_capacity(proj_map.len());
        for (&a_idx, pm) in visible.iter().zip(&proj_map) {
            match pm {
                FieldProj::Int(c_idx) => out.push(c_state[*c_idx]),
                FieldProj::IntExpr(expr) => {
                    let val = expr.eval(c_state, None, conc_params).ok_or_else(|| {
                        format!(
                            "arithmetic overflow while evaluating --map for abstract field '{}'",
                            abstract_model.fields[a_idx].name
                        )
                    })?;
                    out.push(val);
                }
                FieldProj::Enum {
                    conc_field,
                    variant_map,
                } => {
                    let cv = c_state[*conc_field] as usize;
                    let Some(av) = variant_map.get(cv).copied().flatten() else {
                        return Err(format!(
                            "concrete value '{}' of field '{}' has no counterpart in abstract model '{}'",
                            concrete.format_value(*conc_field, c_state[*conc_field]),
                            abstract_model.fields[a_idx].name,
                            abstract_model.name
                        ));
                    };
                    out.push(av);
                }
                FieldProj::EnumExpr {
                    expr,
                    conc_enum,
                    variant_map,
                } => {
                    let cv = expr.eval(c_state, None, conc_params).ok_or_else(|| {
                        format!(
                            "arithmetic overflow while evaluating --map for abstract field '{}'",
                            abstract_model.fields[a_idx].name
                        )
                    })? as usize;
                    let Some(av) = variant_map.get(cv).copied().flatten() else {
                        let cv_name = concrete.enums[*conc_enum]
                            .variants
                            .get(cv)
                            .map(String::as_str)
                            .unwrap_or("<invalid>");
                        return Err(format!(
                            "mapped value '{cv_name}' for field '{}' has no counterpart in abstract model '{}'",
                            abstract_model.fields[a_idx].name,
                            abstract_model.name
                        ));
                    };
                    out.push(av);
                }
            }
        }
        Ok(out)
    };

    if !hidden.is_empty() {
        if visible.is_empty() || check_liveness {
            return Err("hiding needs at least one visible field and supports safety only".into());
        }
        let observations = conc_graph.states.iter().map(|s| project(s)).collect::<Result<Vec<_>, _>>()?;
        return hiding::verify(concrete, &conc_graph, &abs_graph, &visible, &observations, limit);
    }
    // Index all reachable states and edges in the abstract model
    let mut abs_state_to_idx: HashMap<Vec<i32>, usize> = HashMap::new();
    for (idx, st) in abs_graph.states.iter().enumerate() {
        abs_state_to_idx.insert(st.clone(), idx);
    }
    let mut abs_edges: std::collections::HashSet<(usize, usize)> = std::collections::HashSet::new();
    for (from, outgoing) in abs_graph.edges.iter().enumerate() {
        for &(_, to) in outgoing {
            abs_edges.insert((from, to));
        }
    }

    // BFS parents in concrete graph for shortest refinement counterexample traces
    let mut parents: Vec<Option<(usize, usize)>> = vec![None; conc_graph.states.len()];
    let mut seen = vec![false; conc_graph.states.len()];
    let mut queue = std::collections::VecDeque::new();
    for &root in &conc_graph.initials {
        seen[root] = true;
        queue.push_back(root);
    }
    while let Some(u) = queue.pop_front() {
        for &(act, v) in &conc_graph.edges[u] {
            if !seen[v] {
                seen[v] = true;
                parents[v] = Some((u, act));
                queue.push_back(v);
            }
        }
    }

    // 1. Check initial state refinement
    for &root in &conc_graph.initials {
        let projected = project(&conc_graph.states[root])?;
        if !abs_graph.initials.iter().any(|&i| abs_graph.states[i] == projected) {
            return Err(format!(
                "refinement failed at initial state: concrete projection ({}) is not an abstract initial state",
                abstract_model.describe_state(&projected)
            ));
        }
    }

    // 2. Check every reachable concrete transition against abstract [Next]_vars
    let mut abstract_steps = 0usize;
    let mut stuttering_steps = 0usize;
    let mut concrete_transitions = 0usize;
    let mut proj_idx: Vec<usize> = vec![0; conc_graph.states.len()];

    for (from_idx, outgoing) in conc_graph.edges.iter().enumerate() {
        let a_from = project(&conc_graph.states[from_idx])?;
        let Some(&abs_from_idx) = abs_state_to_idx.get(&a_from) else {
            let (steps, trace) = trace_to_state(concrete, &conc_graph.states, &parents, from_idx);
            return Err(format!(
                "refinement failed after {steps} steps: concrete state projects to unreachable abstract state ({})\n{trace}",
                abstract_model.describe_state(&a_from)
            ));
        };
        proj_idx[from_idx] = abs_from_idx;
        for &(act_idx, to_idx) in outgoing {
            concrete_transitions += 1;
            let a_to = project(&conc_graph.states[to_idx])?;
            if a_from == a_to {
                stuttering_steps += 1;
                continue;
            }
            let valid = abs_state_to_idx
                .get(&a_to)
                .is_some_and(|&abs_to_idx| abs_edges.contains(&(abs_from_idx, abs_to_idx)));
            if !valid {
                let outcome = concrete.describe_state(&conc_graph.states[to_idx]);
                let (steps, trace) = trace_with_step(
                    concrete,
                    &conc_graph.states,
                    &parents,
                    from_idx,
                    &concrete.actions[act_idx],
                    &outcome,
                );
                return Err(format!(
                    "refinement failed after {steps} steps: concrete action '{}' induces an illegal abstract transition\n  abstract before: {}\n  abstract after:  {}\n{trace}",
                    concrete.actions[act_idx].name,
                    abstract_model.describe_state(&a_from),
                    abstract_model.describe_state(&a_to),
                ));
            }
            abstract_steps += 1;
        }
    }

    if check_liveness {
        liveness::check_refinement_liveness(
            concrete,
            &conc_graph,
            &parents,
            abstract_model,
            &abs_graph,
            abs_params,
            &proj_idx,
            limit,
        )?;
    }

    Ok(RefinementSummary {
        concrete_states: conc_graph.states.len(),
        concrete_transitions,
        abstract_steps,
        stuttering_steps,
    })
}

#[cfg(test)]
mod differential;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse;

    fn field(name: &str, initial: i32) -> Field {
        Field {
            name: name.into(),
            initial: IntExpr::Literal(initial),
            ty: FieldType::Int,
        }
    }

    fn pred(left: IntExpr, op: Comparison, right: IntExpr) -> BoolExpr {
        BoolExpr::Compare { left, op, right }
    }

    fn update(field: usize, kind: UpdateKind, value: IntExpr) -> Update {
        Update { field, kind, value }
    }

    fn action(name: &str, guards: Vec<BoolExpr>, updates: Vec<Update>) -> Action {
        Action {
            name: name.into(),
            fairness: Fairness::None,
            guards,
            updates,
        }
    }

    fn claim(label: &str, predicate: BoolExpr) -> Claim {
        Claim {
            label: label.into(),
            kind: ClaimKind::Invariant(predicate),
        }
    }

    fn claim_when(label: &str, condition: BoolExpr, predicate: BoolExpr) -> Claim {
        Claim {
            label: label.into(),
            kind: ClaimKind::Invariant(BoolExpr::Implies(
                Box::new(condition),
                Box::new(predicate),
            )),
        }
    }

    fn model(fields: Vec<Field>, actions: Vec<Action>, claims: Vec<Claim>) -> Model {
        Model {
            name: "Test".into(),
            enums: Vec::new(),
            params: Vec::new(),
            param_assumptions: Vec::new(),
            fields,
            actions,
            claims,
            additional_starts: Vec::new(),
            symmetric_groups: Vec::new(),
        }
    }

    use Comparison::*;
    use IntExpr::{Field as F, Literal as L};
    use UpdateKind::*;

    fn counter(claims: Vec<Claim>) -> Model {
        model(
            vec![field("x", 0)],
            vec![action(
                "tick",
                vec![pred(F(0), Lt, L(3))],
                vec![update(0, Increase, L(1))],
            )],
            claims,
        )
    }

    #[test]
    fn explores_all_states_with_edges() {
        let graph = verify(&counter(vec![]), 10).unwrap();
        assert_eq!(graph.states, vec![vec![0], vec![1], vec![2], vec![3]]);
        assert_eq!(
            graph.edges,
            vec![vec![(0, 1)], vec![(0, 2)], vec![(0, 3)], vec![]]
        );
    }

    #[test]
    fn violated_claim_reports_shortest_trace() {
        let m = model(
            vec![field("x", 0), field("y", 7)],
            vec![
                action("slow", vec![], vec![update(0, Increase, L(1))]),
                action(
                    "jump",
                    vec![pred(F(0), Eq, L(0))],
                    vec![update(0, Set, L(2))],
                ),
            ],
            vec![claim("small", pred(F(0), Lt, L(2)))],
        );
        let error = verify(&m, 100).unwrap_err();
        assert_eq!(
            error,
            "claim 'small' violated after 1 steps\n  initial: x = 0, y = 7\n  step 1: jump -> x = 2, y = 7"
        );
    }

    #[test]
    fn initial_state_violation_has_empty_trace() {
        let error =
            verify(&counter(vec![claim("positive", pred(F(0), Gt, L(0)))]), 10).unwrap_err();
        assert_eq!(
            error,
            "claim 'positive' violated after 0 steps\n  initial: x = 0"
        );
    }

    #[test]
    fn all_guards_must_hold() {
        let m = model(
            vec![field("x", 0), field("y", 0)],
            vec![action(
                "both",
                vec![pred(F(0), Eq, L(0)), pred(F(1), Eq, L(1))],
                vec![update(0, Set, L(5))],
            )],
            vec![],
        );
        let graph = verify(&m, 10).unwrap();
        assert_eq!(graph.states, vec![vec![0, 0]]);
        assert_eq!(graph.edges, vec![vec![]]);
    }

    #[test]
    fn updates_read_the_old_state() {
        let m = model(
            vec![field("a", 1), field("b", 2)],
            vec![action(
                "swap",
                vec![],
                vec![update(0, Set, F(1)), update(1, Set, F(0))],
            )],
            vec![],
        );
        let graph = verify(&m, 10).unwrap();
        assert_eq!(graph.states, vec![vec![1, 2], vec![2, 1]]);
        assert_eq!(graph.edges, vec![vec![(0, 1)], vec![(0, 0)]]);
    }

    #[test]
    fn self_loops_and_cycles_terminate() {
        let m = model(
            vec![field("x", 0)],
            vec![
                action("stay", vec![], vec![]),
                action("flip", vec![], vec![update(0, Set, L(1))]),
                action(
                    "back",
                    vec![pred(F(0), Eq, L(1))],
                    vec![update(0, Decrease, L(1))],
                ),
            ],
            vec![],
        );
        let graph = verify(&m, 2).unwrap();
        assert_eq!(graph.states, vec![vec![0], vec![1]]);
        assert_eq!(
            graph.edges,
            vec![vec![(0, 0), (1, 1)], vec![(0, 1), (1, 1), (2, 0)]]
        );
    }

    #[test]
    fn overflow_fails_with_trace_and_action() {
        let m = model(
            vec![field("x", i32::MAX - 1)],
            vec![action("bump", vec![], vec![update(0, Increase, L(1))])],
            vec![],
        );
        let error = verify(&m, 100).unwrap_err();
        assert_eq!(
            error,
            format!(
                "arithmetic overflow in action 'bump' updating field 'x'\n  initial: x = {}\n  step 1: bump -> x = {}\n  step 2: bump -> overflow",
                i32::MAX - 1,
                i32::MAX
            )
        );
    }

    #[test]
    fn decrease_underflow_fails() {
        let m = model(
            vec![field("x", i32::MIN)],
            vec![action("drop", vec![], vec![update(0, Decrease, L(1))])],
            vec![],
        );
        assert!(verify(&m, 100)
            .unwrap_err()
            .starts_with("arithmetic overflow in action 'drop'"));
    }

    #[test]
    fn state_limit_is_inconclusive_not_partial_success() {
        let m = counter(vec![]);
        assert!(verify(&m, 4).is_ok());
        let error = verify(&m, 3).unwrap_err();
        assert!(error.starts_with("inconclusive:"), "{error}");
        assert!(verify(&m, 0).unwrap_err().starts_with("inconclusive:"));
    }

    fn counter_up_to(bound: i32, claims: Vec<Claim>) -> Model {
        model(
            vec![field("x", 0)],
            vec![action(
                "tick",
                vec![pred(F(0), Lt, L(bound))],
                vec![update(0, Increase, L(1))],
            )],
            claims,
        )
    }

    fn armed_counter(claims: Vec<Claim>) -> Model {
        model(
            vec![field("x", 0), field("armed", 0)],
            vec![
                action(
                    "tick",
                    vec![pred(F(0), Lt, L(3))],
                    vec![update(0, Increase, L(1))],
                ),
                action(
                    "arm",
                    vec![pred(F(1), Eq, L(0))],
                    vec![update(1, Set, L(1))],
                ),
            ],
            claims,
        )
    }

    #[test]
    fn a_conditional_claim_fails_only_where_its_condition_holds() {
        let capped = claim_when("capped", pred(F(1), Eq, L(1)), pred(F(0), Lt, L(2)));
        assert_eq!(
            verify(&armed_counter(vec![capped]), 100).unwrap_err(),
            "claim 'capped' violated after 3 steps\n  initial: x = 0, armed = 0\n  step 1: tick -> x = 1, armed = 0\n  step 2: tick -> x = 2, armed = 0\n  step 3: arm -> x = 2, armed = 1"
        );
        let unconditional = claim("capped", pred(F(0), Lt, L(2)));
        assert!(verify(&armed_counter(vec![unconditional]), 100)
            .unwrap_err()
            .starts_with("claim 'capped' violated after 2 steps"));
    }

    #[test]
    fn a_conditional_claim_whose_condition_never_holds_is_verified() {
        let vacuous = claim_when("vacuous", pred(F(1), Eq, L(5)), pred(F(0), Lt, L(0)));
        assert_eq!(
            verify(&armed_counter(vec![vacuous]), 8)
                .unwrap()
                .states
                .len(),
            8
        );
    }

    #[test]
    fn a_conditional_claim_is_checked_in_the_initial_state() {
        let armed_at_start = claim_when("armed", pred(F(0), Eq, L(0)), pred(F(1), Eq, L(1)));
        assert_eq!(
            verify(&armed_counter(vec![armed_at_start]), 0).unwrap_err(),
            "claim 'armed' violated after 0 steps\n  initial: x = 0, armed = 0"
        );
    }

    #[test]
    fn tight_budget_reports_a_violating_successor_it_cannot_retain() {
        let m = counter_up_to(5, vec![claim("small", pred(F(0), Lt, L(3)))]);
        let unlimited = verify(&m, 100).unwrap_err();
        assert_eq!(
            unlimited,
            "claim 'small' violated after 3 steps\n  initial: x = 0\n  step 1: tick -> x = 1\n  step 2: tick -> x = 2\n  step 3: tick -> x = 3"
        );
        assert_eq!(verify(&m, 3).unwrap_err(), unlimited);
    }

    #[test]
    fn violation_behind_a_skipped_state_stays_inconclusive() {
        let m = counter_up_to(5, vec![claim("small", pred(F(0), Lt, L(3)))]);
        let error = verify(&m, 2).unwrap_err();
        assert!(error.starts_with("inconclusive:"), "{error}");
    }

    #[test]
    fn tight_budget_still_expands_retained_states_after_skipping_one() {
        let m = model(
            vec![field("x", 0)],
            vec![
                action(
                    "high",
                    vec![pred(F(0), Eq, L(0))],
                    vec![update(0, Set, L(i32::MAX))],
                ),
                action(
                    "low",
                    vec![pred(F(0), Eq, L(0))],
                    vec![update(0, Set, L(1))],
                ),
                action(
                    "bump",
                    vec![pred(F(0), Eq, L(i32::MAX))],
                    vec![update(0, Increase, L(1))],
                ),
            ],
            vec![],
        );
        let unlimited = verify(&m, 100).unwrap_err();
        assert_eq!(
            unlimited,
            format!(
                "arithmetic overflow in action 'bump' updating field 'x'\n  initial: x = 0\n  step 1: high -> x = {}\n  step 2: bump -> overflow",
                i32::MAX
            )
        );
        assert_eq!(verify(&m, 2).unwrap_err(), unlimited);
        assert!(verify(&m, 1).unwrap_err().starts_with("inconclusive:"));
    }

    #[test]
    fn zero_budget_still_checks_the_initial_state() {
        let m = counter(vec![claim("positive", pred(F(0), Gt, L(0)))]);
        assert_eq!(
            verify(&m, 0).unwrap_err(),
            "claim 'positive' violated after 0 steps\n  initial: x = 0"
        );
        assert!(verify(&counter(vec![]), 0)
            .unwrap_err()
            .starts_with("inconclusive:"));
    }

    #[test]
    fn ties_go_to_the_earliest_state_then_the_earliest_action() {
        let m = model(
            vec![field("x", 0)],
            vec![
                action(
                    "left",
                    vec![pred(F(0), Eq, L(0))],
                    vec![update(0, Set, L(1))],
                ),
                action(
                    "right",
                    vec![pred(F(0), Eq, L(0))],
                    vec![update(0, Set, L(2))],
                ),
                action(
                    "worse",
                    vec![pred(F(0), Eq, L(2))],
                    vec![update(0, Set, L(10))],
                ),
                action(
                    "bad",
                    vec![pred(F(0), Eq, L(1))],
                    vec![update(0, Set, L(10))],
                ),
                action(
                    "bad2",
                    vec![pred(F(0), Eq, L(1))],
                    vec![update(0, Set, L(11))],
                ),
            ],
            vec![claim("under ten", pred(F(0), Lt, L(10)))],
        );
        let expected =
            "claim 'under ten' violated after 2 steps\n  initial: x = 0\n  step 1: left -> x = 1\n  step 2: bad -> x = 10";
        for limit in [3, 100] {
            assert_eq!(verify(&m, limit).unwrap_err(), expected);
        }
        assert_eq!(verify(&m, 2).unwrap_err(), expected);
    }

    #[test]
    fn overflow_and_violation_at_the_same_depth_follow_exploration_order() {
        let overflow_first = model(
            vec![field("x", i32::MAX)],
            vec![
                action("bump", vec![], vec![update(0, Increase, L(1))]),
                action("zero", vec![], vec![update(0, Set, L(0))]),
            ],
            vec![claim("nonzero", pred(F(0), Ne, L(0)))],
        );
        assert!(verify(&overflow_first, 0)
            .unwrap_err()
            .starts_with("inconclusive:"));
        assert!(verify(&overflow_first, 1)
            .unwrap_err()
            .starts_with("arithmetic overflow in action 'bump'"));

        let violation_first = model(
            vec![field("x", i32::MAX)],
            vec![
                action("zero", vec![], vec![update(0, Set, L(0))]),
                action("bump", vec![], vec![update(0, Increase, L(1))]),
            ],
            vec![claim("nonzero", pred(F(0), Ne, L(0)))],
        );
        assert!(verify(&violation_first, 1)
            .unwrap_err()
            .starts_with("claim 'nonzero' violated after 1 steps"));
    }

    #[test]
    fn an_overflowing_update_discards_the_whole_step() {
        let m = model(
            vec![field("x", i32::MAX), field("y", 0)],
            vec![action(
                "spill",
                vec![],
                vec![update(1, Set, L(5)), update(0, Increase, L(1))],
            )],
            vec![],
        );
        assert_eq!(
            verify(&m, 10).unwrap_err(),
            format!(
                "arithmetic overflow in action 'spill' updating field 'x'\n  initial: x = {}, y = 0\n  step 1: spill -> overflow",
                i32::MAX
            )
        );
        assert_eq!(step(&m.actions[0], &[i32::MAX, 0], &[]), Err(0));
    }

    #[test]
    fn a_false_guard_prevents_overflow() {
        let m = model(
            vec![field("x", i32::MAX - 1)],
            vec![action(
                "bump",
                vec![pred(F(0), Lt, L(i32::MAX))],
                vec![update(0, Increase, L(1))],
            )],
            vec![],
        );
        let graph = verify(&m, 2).unwrap();
        assert_eq!(graph.states, vec![vec![i32::MAX - 1], vec![i32::MAX]]);
        assert!(verify(&m, 1).unwrap_err().starts_with("inconclusive:"));
    }

    #[test]
    fn extreme_operands_use_checked_arithmetic() {
        let m = model(
            vec![field("x", 0)],
            vec![action(
                "sink",
                vec![],
                vec![update(0, Decrease, L(i32::MIN))],
            )],
            vec![],
        );
        assert!(verify(&m, 10)
            .unwrap_err()
            .starts_with("arithmetic overflow in action 'sink' updating field 'x'"));
        let lifted = model(
            vec![field("x", -1)],
            vec![action(
                "lift",
                vec![pred(F(0), Eq, L(-1))],
                vec![update(0, Decrease, L(i32::MIN))],
            )],
            vec![],
        );
        assert_eq!(
            verify(&lifted, 10).unwrap().states,
            vec![vec![-1], vec![i32::MAX]]
        );
    }

    #[test]
    fn transition_invariant_and_deadlock_checks() {
        let src = r#"
model Monotone
  x starts at 0
  action up
    when x < 3
    increase x by 1
  action down
    when x == 3
    decrease x by 1
  always x never decreases
"#;
        let m = parse(src).unwrap();
        let err = verify(&m, 100).unwrap_err();
        assert!(err.contains("transition claim 'x never decreases' violated"), "{err}");

        let deadlock_src = r#"
model Stuck
  x starts at 0
  action step
    when x < 2
    increase x by 1
  never deadlocks
"#;
        let m2 = parse(deadlock_src).unwrap();
        let err2 = verify(&m2, 100).unwrap_err();
        assert!(err2.contains("deadlock after 2 steps"), "{err2}");

        let excused_src = deadlock_src.replace("never deadlocks", "never deadlocks unless x == 2");
        assert!(verify(&parse(&excused_src).unwrap(), 100).is_ok());
    }

    #[test]
    fn liveness_distinguishes_unfair_weak_fair_and_strong_fair() {
        // Without fairness, the system can stutter forever at flag=0, done=0.
        let unfair = r#"
model Toggle
  flag starts at 0
  done starts at 0
  action toggle
    when done == 0
    set flag to 1 - flag
  action finish
    when flag == 1 and done == 0
    set done to 1
  eventually done == 1
"#;
        let err = verify(&parse(unfair).unwrap(), 100).unwrap_err();
        assert!(err.contains("stuttering"), "{err}");

        // With WEAK fairness on BOTH `toggle` and `finish`: `toggle` flips flag 0 <-> 1,
        // so `finish` is NOT continuously enabled! Weak fairness still allows a fair lasso!
        let weak = unfair
            .replace("action toggle", "fair action toggle")
            .replace("action finish", "fair action finish");
        let err_wf = verify(&parse(&weak).unwrap(), 100).unwrap_err();
        assert!(err_wf.contains("lasso"), "WF should still fail with lasso: {err_wf}");

        // With WEAK fairness on `toggle` and STRONG fairness on `finish`:
        // `toggle` prevents stuttering, and `finish` is enabled infinitely often -> VERIFIED!
        let strong = weak.replace("fair action finish", "strongly fair action finish");
        assert!(verify(&parse(&strong).unwrap(), 100).is_ok());
    }
}
