pub(crate) mod temporal;
pub(crate) use temporal::signal_witness;

use std::collections::{HashMap, HashSet, VecDeque};

use crate::model::{BoolExpr, ClaimKind, Fairness, Graph, Model};

/// Checks temporal claims on a complete finite
/// state graph under the model's declared Weak Fairness (`fair action`) and Strong Fairness
/// (`strongly fair action`) constraints.
///
/// Uses Tarjan's SCC decomposition with Emerson-Lei fair-SCC pruning:
/// - Sound: every reported counterexample is a concrete finite deadlock path or a concrete
///   fair lasso (stem + repeating loop) that satisfies every WF/SF constraint while violating
///   the claim.
/// - Complete: if any fair execution violates the claim, a fair SCC or deadlock is guaranteed
///   to be found.
pub fn check_liveness(
    model: &Model,
    graph: &Graph,
    parents: &[Option<(usize, usize)>],
    params: &[i32],
    limit: usize,
) -> Result<(), String> {
    let mut liveness_claims = model.claims.iter().filter(|c| c.is_temporal()).peekable();
    if liveness_claims.peek().is_none() {
        return Ok(());
    }

    let wf_actions: Vec<usize> = model
        .actions
        .iter()
        .enumerate()
        .filter_map(|(i, a)| (a.fairness == Fairness::Weak).then_some(i))
        .collect();
    let sf_actions: Vec<usize> = model
        .actions
        .iter()
        .enumerate()
        .filter_map(|(i, a)| (a.fairness == Fairness::Strong).then_some(i))
        .collect();

    // Precompute enabled action bitsets/sets per state from graph edges
    let enabled: Vec<HashSet<usize>> = graph
        .edges
        .iter()
        .map(|edges| edges.iter().map(|&(a, _)| a).collect())
        .collect();

    for claim in liveness_claims {
        match &claim.kind {
            ClaimKind::EveryRun(formula) => temporal::check(
                model, graph, |s| &graph.states[s], params, formula, &claim.label,
                &enabled, &wf_actions, &sf_actions, limit,
            )?,
            ClaimKind::Eventually { target, before } => {
                let goal = eval_on_all(target, graph, params, &claim.label)?;
                let required = before.as_ref()
                    .map(|expr| eval_on_all(expr, graph, params, &claim.label))
                    .transpose()?;
                check_avoidance(
                    model, graph, parents, &enabled, &wf_actions, &sf_actions,
                    &claim.label, &[0], &goal, required.as_deref(),
                )?;
            }
            ClaimKind::LeadsTo { trigger, target } => {
                check_leads_to(
                    model,
                    graph,
                    parents,
                    params,
                    &enabled,
                    &wf_actions,
                    &sf_actions,
                    &claim.label,
                    trigger,
                    target,
                )?;
            }
            ClaimKind::AlwaysEventually(target) => {
                check_always_eventually(
                    model,
                    graph,
                    parents,
                    params,
                    &enabled,
                    &wf_actions,
                    &sf_actions,
                    &claim.label,
                    target,
                )?;
            }
            ClaimKind::EventuallyAlways(target) => {
                check_eventually_always(
                    model,
                    graph,
                    parents,
                    params,
                    &enabled,
                    &wf_actions,
                    &sf_actions,
                    &claim.label,
                    target,
                )?;
            }
            ClaimKind::LeadsToAlways { trigger, target } => {
                check_leads_to_always(
                    model,
                    graph,
                    parents,
                    params,
                    &enabled,
                    &wf_actions,
                    &sf_actions,
                    &claim.label,
                    trigger,
                    target,
                )?;
            }
            _ => {}
        }
    }
    Ok(())
}

fn eval_on_all(
    expr: &BoolExpr,
    graph: &Graph,
    params: &[i32],
    label: &str,
) -> Result<Vec<bool>, String> {
    let mut out = Vec::with_capacity(graph.states.len());
    for state in &graph.states {
        let val = expr
            .eval(state, None, params)
            .ok_or_else(|| format!("arithmetic overflow while evaluating claim '{label}'"))?;
        out.push(val);
    }
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn check_leads_to(
    model: &Model,
    graph: &Graph,
    parents: &[Option<(usize, usize)>],
    params: &[i32],
    enabled: &[HashSet<usize>],
    wf_actions: &[usize],
    sf_actions: &[usize],
    label: &str,
    trigger: &BoolExpr,
    target: &BoolExpr,
) -> Result<(), String> {
    let trigger_holds = eval_on_all(trigger, graph, params, label)?;
    let target_holds = eval_on_all(target, graph, params, label)?;

    let seeds: Vec<usize> = (0..graph.states.len())
        .filter(|&s| trigger_holds[s] && !target_holds[s])
        .collect();
    if seeds.is_empty() {
        return Ok(());
    }
    check_avoidance(
        model,
        graph,
        parents,
        enabled,
        wf_actions,
        sf_actions,
        label,
        &seeds,
        &target_holds,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn check_always_eventually(
    model: &Model,
    graph: &Graph,
    parents: &[Option<(usize, usize)>],
    params: &[i32],
    enabled: &[HashSet<usize>],
    wf_actions: &[usize],
    sf_actions: &[usize],
    label: &str,
    target: &BoolExpr,
) -> Result<(), String> {
    let target_holds = eval_on_all(target, graph, params, label)?;
    let seeds: Vec<usize> = (0..graph.states.len())
        .filter(|&s| !target_holds[s])
        .collect();
    if seeds.is_empty() {
        return Ok(());
    }
    check_avoidance(
        model,
        graph,
        parents,
        enabled,
        wf_actions,
        sf_actions,
        label,
        &seeds,
        &target_holds,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn check_eventually_always(
    model: &Model,
    graph: &Graph,
    parents: &[Option<(usize, usize)>],
    params: &[i32],
    enabled: &[HashSet<usize>],
    wf_actions: &[usize],
    sf_actions: &[usize],
    label: &str,
    target: &BoolExpr,
) -> Result<(), String> {
    let target_holds = eval_on_all(target, graph, params, label)?;
    let all_nodes: Vec<usize> = (0..graph.states.len()).collect();
    let empty_avoid: HashMap<usize, Option<(usize, usize)>> = HashMap::new();
    check_eventually_always_on_nodes(
        model,
        graph,
        parents,
        &empty_avoid,
        &all_nodes,
        enabled,
        wf_actions,
        sf_actions,
        label,
        &target_holds,
    )
}

#[allow(clippy::too_many_arguments)]
fn check_leads_to_always(
    model: &Model,
    graph: &Graph,
    parents: &[Option<(usize, usize)>],
    params: &[i32],
    enabled: &[HashSet<usize>],
    wf_actions: &[usize],
    sf_actions: &[usize],
    label: &str,
    trigger: &BoolExpr,
    target: &BoolExpr,
) -> Result<(), String> {
    let trigger_holds = eval_on_all(trigger, graph, params, label)?;
    let target_holds = eval_on_all(target, graph, params, label)?;
    check_leads_to_always_bools(
        model,
        graph,
        parents,
        enabled,
        wf_actions,
        sf_actions,
        label,
        &trigger_holds,
        &target_holds,
    )
}

#[allow(clippy::too_many_arguments)]
fn check_leads_to_always_bools(
    model: &Model,
    graph: &Graph,
    parents: &[Option<(usize, usize)>],
    enabled: &[HashSet<usize>],
    wf_actions: &[usize],
    sf_actions: &[usize],
    label: &str,
    trigger_holds: &[bool],
    target_holds: &[bool],
) -> Result<(), String> {
    let mut trigger_parent: HashMap<usize, Option<(usize, usize)>> = HashMap::new();
    let mut queue = VecDeque::new();
    for (s, &is_trig) in trigger_holds.iter().enumerate() {
        if is_trig && !trigger_parent.contains_key(&s) {
            trigger_parent.insert(s, None);
            queue.push_back(s);
        }
    }
    let mut reachable = Vec::new();
    while let Some(u) = queue.pop_front() {
        reachable.push(u);
        for &(act, v) in &graph.edges[u] {
            if !trigger_parent.contains_key(&v) {
                trigger_parent.insert(v, Some((u, act)));
                queue.push_back(v);
            }
        }
    }
    if reachable.is_empty() {
        return Ok(());
    }
    check_eventually_always_on_nodes(
        model,
        graph,
        parents,
        &trigger_parent,
        &reachable,
        enabled,
        wf_actions,
        sf_actions,
        label,
        target_holds,
    )
}

#[allow(clippy::too_many_arguments)]
fn check_eventually_always_on_nodes(
    model: &Model,
    graph: &Graph,
    parents: &[Option<(usize, usize)>],
    avoid_parent: &HashMap<usize, Option<(usize, usize)>>,
    nodes: &[usize],
    enabled: &[HashSet<usize>],
    wf_actions: &[usize],
    sf_actions: &[usize],
    label: &str,
    target_holds: &[bool],
) -> Result<(), String> {
    // 1. Check for any reachable deadlock or fair stuttering state in `nodes` where `target` does NOT hold.
    for &u in nodes {
        if target_holds[u] {
            continue;
        }
        if graph.edges[u].is_empty() {
            let trace = format_deadlock_liveness_trace(model, graph, parents, avoid_parent, u);
            return Err(format!(
                "persistence claim '{label}' violated by a deadlocking execution\n{trace}"
            ));
        }
        let has_fair_enabled = wf_actions.iter().any(|a| enabled[u].contains(a))
            || sf_actions.iter().any(|a| enabled[u].contains(a));
        if !has_fair_enabled {
            let trace = format_stutter_liveness_trace(model, graph, parents, avoid_parent, u);
            return Err(format!(
                "persistence claim '{label}' violated by a fair stuttering cycle (no fair action enabled)\n{trace}"
            ));
        }
    }

    if let Some((anchor, steps)) = find_fair_cycle(
        graph, nodes.to_vec(), enabled, wf_actions, sf_actions, |s| !target_holds[s],
    ) {
        let trace = format_lasso_trace(model, graph, parents, avoid_parent, anchor, &steps);
        return Err(format!(
            "persistence claim '{label}' violated by a fair cycle (lasso)\n{trace}"
        ));
    }
    Ok(())
}

/// Checks liveness-preserving refinement (`C => A` under fairness):
/// 1. No concrete fair stuttering divergence (deadlock, fair stutter, or fair SCC) may stay inside
///    a single abstract state where the abstract model has an enabled non-stuttering fair action.
/// 2. Every temporal liveness claim declared on `abstract_model` must hold on every fair execution
///    of `concrete` when lifted through `proj_idx`.
#[allow(clippy::too_many_arguments)]
pub fn check_refinement_liveness(
    concrete: &Model,
    conc_graph: &Graph,
    parents: &[Option<(usize, usize)>],
    abstract_model: &Model,
    abs_graph: &Graph,
    abs_params: &[i32],
    proj_idx: &[usize],
    limit: usize,
) -> Result<(), String> {
    let wf_actions: Vec<usize> = concrete
        .actions
        .iter()
        .enumerate()
        .filter_map(|(i, a)| (a.fairness == Fairness::Weak).then_some(i))
        .collect();
    let sf_actions: Vec<usize> = concrete
        .actions
        .iter()
        .enumerate()
        .filter_map(|(i, a)| (a.fairness == Fairness::Strong).then_some(i))
        .collect();
    let enabled: Vec<HashSet<usize>> = conc_graph
        .edges
        .iter()
        .map(|edges| edges.iter().map(|&(a, _)| a).collect())
        .collect();
    let empty_avoid: HashMap<usize, Option<(usize, usize)>> = HashMap::new();

    // 1. Check stuttering divergence inside every abstract state where `abstract_model` requires fair progress.
    let abs_fair: HashSet<usize> = abstract_model
        .actions
        .iter()
        .enumerate()
        .filter_map(|(i, a)| (a.fairness != Fairness::None).then_some(i))
        .collect();

    let mut fibers: HashMap<usize, Vec<usize>> = HashMap::new();
    for (c_idx, &a_idx) in proj_idx.iter().enumerate() {
        fibers.entry(a_idx).or_default().push(c_idx);
    }

    for (a_idx, abs_edges) in abs_graph.edges.iter().enumerate() {
        let abs_must_progress = abs_edges
            .iter()
            .any(|&(act, a_next)| abs_fair.contains(&act) && a_next != a_idx);
        if !abs_must_progress {
            continue;
        }
        let Some(fiber) = fibers.get(&a_idx) else {
            continue;
        };
        let abs_desc = abstract_model.describe_state(&abs_graph.states[a_idx]);
        for &c in fiber {
            if conc_graph.edges[c].is_empty() {
                let trace =
                    format_deadlock_liveness_trace(concrete, conc_graph, parents, &empty_avoid, c);
                return Err(format!(
                    "liveness refinement failed: concrete model '{}' deadlocks in abstract state ({abs_desc}) where '{}' requires fair progress\n{trace}",
                    concrete.name, abstract_model.name
                ));
            }
            let has_fair_enabled = wf_actions.iter().any(|a| enabled[c].contains(a))
                || sf_actions.iter().any(|a| enabled[c].contains(a));
            if !has_fair_enabled {
                let trace =
                    format_stutter_liveness_trace(concrete, conc_graph, parents, &empty_avoid, c);
                return Err(format!(
                    "liveness refinement failed: concrete model '{}' can stutter forever in abstract state ({abs_desc}) (no concrete fair action enabled) while '{}' requires fair progress\n{trace}",
                    concrete.name, abstract_model.name
                ));
            }
        }
        if let Some((anchor, steps)) = find_fair_cycle(
            conc_graph, fiber.clone(), &enabled, &wf_actions, &sf_actions, |_| true,
        ) {
            let trace = format_lasso_trace(concrete, conc_graph, parents, &empty_avoid, anchor, &steps);
            return Err(format!(
                "liveness refinement failed: concrete model '{}' has a fair stuttering loop inside abstract state ({abs_desc}) while '{}' requires fair progress\n{trace}",
                concrete.name, abstract_model.name
            ));
        }
    }

    // 2. Lift every temporal liveness claim of `abstract_model` onto `conc_graph` via `proj_idx`.
    let lift = |abs_bools: &[bool]| -> Vec<bool> {
        proj_idx.iter().map(|&a_idx| abs_bools[a_idx]).collect()
    };
    let all_conc_nodes: Vec<usize> = (0..conc_graph.states.len()).collect();

    for claim in &abstract_model.claims {
        let res = match &claim.kind {
            ClaimKind::EveryRun(formula) => temporal::check(
                concrete, conc_graph, |s| &abs_graph.states[proj_idx[s]], abs_params,
                formula, &claim.label, &enabled, &wf_actions, &sf_actions, limit,
            ),
            ClaimKind::Eventually { target, before } => {
                let abs_t = eval_on_all(target, abs_graph, abs_params, &claim.label)?;
                let conc_t = lift(&abs_t);
                let required = before.as_ref()
                    .map(|expr| eval_on_all(expr, abs_graph, abs_params, &claim.label))
                    .transpose()?
                    .map(|values| lift(&values));
                check_avoidance(
                    concrete, conc_graph, parents, &enabled, &wf_actions, &sf_actions,
                    &claim.label, &[0], &conc_t, required.as_deref(),
                )
            }
            ClaimKind::LeadsTo { trigger, target } => {
                let abs_tr = eval_on_all(trigger, abs_graph, abs_params, &claim.label)?;
                let abs_ta = eval_on_all(target, abs_graph, abs_params, &claim.label)?;
                let conc_tr = lift(&abs_tr);
                let conc_ta = lift(&abs_ta);
                let seeds: Vec<usize> = (0..conc_graph.states.len())
                    .filter(|&s| conc_tr[s] && !conc_ta[s])
                    .collect();
                if seeds.is_empty() {
                    Ok(())
                } else {
                    check_avoidance(
                        concrete,
                        conc_graph,
                        parents,
                        &enabled,
                        &wf_actions,
                        &sf_actions,
                        &claim.label,
                        &seeds,
                        &conc_ta,
                        None,
                    )
                }
            }
            ClaimKind::AlwaysEventually(target) => {
                let abs_t = eval_on_all(target, abs_graph, abs_params, &claim.label)?;
                let conc_t = lift(&abs_t);
                let seeds: Vec<usize> = (0..conc_graph.states.len())
                    .filter(|&s| !conc_t[s])
                    .collect();
                if seeds.is_empty() {
                    Ok(())
                } else {
                    check_avoidance(
                        concrete,
                        conc_graph,
                        parents,
                        &enabled,
                        &wf_actions,
                        &sf_actions,
                        &claim.label,
                        &seeds,
                        &conc_t,
                        None,
                    )
                }
            }
            ClaimKind::EventuallyAlways(target) => {
                let abs_t = eval_on_all(target, abs_graph, abs_params, &claim.label)?;
                let conc_t = lift(&abs_t);
                check_eventually_always_on_nodes(
                    concrete,
                    conc_graph,
                    parents,
                    &empty_avoid,
                    &all_conc_nodes,
                    &enabled,
                    &wf_actions,
                    &sf_actions,
                    &claim.label,
                    &conc_t,
                )
            }
            ClaimKind::LeadsToAlways { trigger, target } => {
                let abs_tr = eval_on_all(trigger, abs_graph, abs_params, &claim.label)?;
                let abs_ta = eval_on_all(target, abs_graph, abs_params, &claim.label)?;
                let conc_tr = lift(&abs_tr);
                let conc_ta = lift(&abs_ta);
                check_leads_to_always_bools(
                    concrete,
                    conc_graph,
                    parents,
                    &enabled,
                    &wf_actions,
                    &sf_actions,
                    &claim.label,
                    &conc_tr,
                    &conc_ta,
                )
            }
            _ => Ok(()),
        };
        if let Err(err) = res {
            return Err(format!(
                "liveness refinement failed: abstract claim '{}' from '{}' is not preserved by '{}'\n{err}",
                claim.label, abstract_model.name, concrete.name
            ));
        }
    }

    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn check_avoidance(
    model: &Model,
    graph: &Graph,
    parents: &[Option<(usize, usize)>],
    enabled: &[HashSet<usize>],
    wf_actions: &[usize],
    sf_actions: &[usize],
    label: &str,
    seeds: &[usize],
    target_holds: &[bool],
    before: Option<&[bool]>,
) -> Result<(), String> {
    // BFS inside `!target_holds` starting from all `seeds` to find all states reachable
    // while continuously avoiding `target`.
    let mut avoid_parent: HashMap<usize, Option<(usize, usize)>> = HashMap::new();
    let mut queue = VecDeque::new();
    for &seed in seeds {
        if !target_holds[seed] && !avoid_parent.contains_key(&seed) {
            avoid_parent.insert(seed, None);
            queue.push_back(seed);
        }
    }

    let mut avoid_nodes = Vec::new();
    while let Some(u) = queue.pop_front() {
        avoid_nodes.push(u);
        if before.is_some_and(|required| !required[u]) {
            let trace = format_prefix(model, graph, parents, &avoid_parent, u);
            return Err(format!(
                "claim '{label}' failed before the target was reached\n{trace}"
            ));
        }
        if graph.edges[u].is_empty() {
            // Finite maximal path ending in a deadlock without ever reaching target!
            let trace = format_deadlock_liveness_trace(model, graph, parents, &avoid_parent, u);
            return Err(format!(
                "liveness claim '{label}' violated by a deadlocked execution\n{trace}"
            ));
        }
        // Under TLA+ stuttering semantics, staying forever in a state where no fair (WF/SF)
        // action is enabled is a fair infinite execution (stuttering cycle).
        let has_fair_enabled = wf_actions.iter().any(|a| enabled[u].contains(a))
            || sf_actions.iter().any(|a| enabled[u].contains(a));
        if !has_fair_enabled {
            let trace = format_stutter_liveness_trace(model, graph, parents, &avoid_parent, u);
            return Err(format!(
                "liveness claim '{label}' violated by a fair stuttering cycle (no fair action enabled)\n{trace}"
            ));
        }
        for &(action, v) in &graph.edges[u] {
            if !target_holds[v] && !avoid_parent.contains_key(&v) {
                avoid_parent.insert(v, Some((u, action)));
                queue.push_back(v);
            }
        }
    }

    if let Some((anchor, steps)) = find_fair_cycle(
        graph, avoid_nodes, enabled, wf_actions, sf_actions, |_| true,
    ) {
        let trace = format_lasso_trace(model, graph, parents, &avoid_parent, anchor, &steps);
        return Err(format!(
            "liveness claim '{label}' violated by a fair cycle (lasso)\n{trace}"
        ));
    }
    Ok(())
}

fn find_fair_cycle(
    graph: &Graph,
    nodes: Vec<usize>,
    enabled: &[HashSet<usize>],
    wf_actions: &[usize],
    sf_actions: &[usize],
    can_anchor: impl Fn(usize) -> bool,
) -> Option<(usize, Vec<(usize, usize)>)> {
    let mut worklist: Vec<Vec<usize>> = vec![nodes];
    while let Some(nodes) = worklist.pop() {
        let sccs = tarjan_sccs(graph, &nodes);
        for comp in sccs {
            if !has_internal_edge(graph, &comp) {
                continue;
            }
            let Some(anchor) = comp.iter().copied().find(|&s| can_anchor(s)) else {
                continue;
            };
            let comp_set: HashSet<usize> = comp.iter().copied().collect();
            let mut taken_actions = HashSet::new();
            for &u in &comp {
                for &(action, v) in &graph.edges[u] {
                    if comp_set.contains(&v) {
                        taken_actions.insert(action);
                    }
                }
            }

            // Weak Fairness check: if any WF action is enabled in EVERY state of `comp`
            // and never taken inside `comp`, then NO sub-cycle of `comp` can be WF-fair.
            let wf_violated = wf_actions.iter().any(|&a| {
                !taken_actions.contains(&a) && comp.iter().all(|&s| enabled[s].contains(&a))
            });
            if wf_violated {
                continue;
            }

            // Strong Fairness check: if any SF action is never taken inside `comp`,
            // no fair cycle can visit any state where that SF action is enabled.
            let mut bad_states = HashSet::new();
            for &a in sf_actions {
                if !taken_actions.contains(&a) {
                    for &s in &comp {
                        if enabled[s].contains(&a) {
                            bad_states.insert(s);
                        }
                    }
                }
            }
            if !bad_states.is_empty() {
                let remaining: Vec<usize> = comp
                    .into_iter()
                    .filter(|s| !bad_states.contains(s))
                    .collect();
                if !remaining.is_empty() {
                    worklist.push(remaining);
                }
                continue;
            }

            // `comp` is a genuine fair SCC! Build a concrete fair lasso counterexample.
            let loop_steps =
                build_fair_cycle(graph, &comp, &comp_set, anchor, enabled, wf_actions, sf_actions);
            verify_lasso_fairness(
                &comp_set,
                anchor,
                &loop_steps,
                enabled,
                wf_actions,
                sf_actions,
            );
            return Some((anchor, loop_steps));
        }
    }
    None
}

/// Iterative Tarjan's Strongly Connected Components algorithm on the subgraph induced by `nodes`.
fn tarjan_sccs(graph: &Graph, nodes: &[usize]) -> Vec<Vec<usize>> {
    let node_set: HashSet<usize> = nodes.iter().copied().collect();
    let mut index_counter = 0usize;
    let mut indices: HashMap<usize, usize> = HashMap::with_capacity(nodes.len());
    let mut lowlink: HashMap<usize, usize> = HashMap::with_capacity(nodes.len());
    let mut on_stack: HashSet<usize> = HashSet::with_capacity(nodes.len());
    let mut stack: Vec<usize> = Vec::new();
    let mut sccs: Vec<Vec<usize>> = Vec::new();

    // Explicit DFS frame: (node, next_edge_index)
    for &start in nodes {
        if indices.contains_key(&start) {
            continue;
        }
        let mut call_stack: Vec<(usize, usize)> = vec![(start, 0)];
        indices.insert(start, index_counter);
        lowlink.insert(start, index_counter);
        index_counter += 1;
        stack.push(start);
        on_stack.insert(start);

        while let Some((v, edge_idx)) = call_stack.pop() {
            let edges = &graph.edges[v];
            if edge_idx < edges.len() {
                call_stack.push((v, edge_idx + 1));
                let w = edges[edge_idx].1;
                if !node_set.contains(&w) {
                    continue;
                }
                if !indices.contains_key(&w) {
                    indices.insert(w, index_counter);
                    lowlink.insert(w, index_counter);
                    index_counter += 1;
                    stack.push(w);
                    on_stack.insert(w);
                    call_stack.push((w, 0));
                } else if on_stack.contains(&w) {
                    let lw = indices[&w];
                    let lv = lowlink.get_mut(&v).unwrap();
                    if lw < *lv {
                        *lv = lw;
                    }
                }
            } else {
                // Finished exploring `v`
                if let Some(&(parent, _)) = call_stack.last() {
                    let lv = lowlink[&v];
                    let lp = lowlink.get_mut(&parent).unwrap();
                    if lv < *lp {
                        *lp = lv;
                    }
                }
                if lowlink[&v] == indices[&v] {
                    let mut comp = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack.remove(&w);
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
            }
        }
    }
    sccs
}

fn has_internal_edge(graph: &Graph, comp: &[usize]) -> bool {
    if comp.len() > 1 {
        return true;
    }
    let u = comp[0];
    graph.edges[u].iter().any(|&(_, v)| v == u)
}

/// Constructs a closed fair walk inside `comp` starting and ending at `anchor`.
/// Returns `Vec<(action_index, next_state)>`.
fn build_fair_cycle(
    graph: &Graph,
    comp: &[usize],
    comp_set: &HashSet<usize>,
    anchor: usize,
    enabled: &[HashSet<usize>],
    wf_actions: &[usize],
    sf_actions: &[usize],
) -> Vec<(usize, usize)> {
    let mut walk: Vec<(usize, usize)> = Vec::new();
    let mut visited_states: HashSet<usize> = HashSet::from([anchor]);
    let mut taken_actions: HashSet<usize> = HashSet::new();
    let mut cur = anchor;

    // Take at least one internal edge from anchor so the cycle is non-empty.
    let &(first_act, first_next) = graph.edges[cur]
        .iter()
        .find(|&&(_, v)| comp_set.contains(&v))
        .expect("non-trivial SCC must have an internal edge");
    walk.push((first_act, first_next));
    taken_actions.insert(first_act);
    visited_states.insert(first_next);
    cur = first_next;

    // Satisfy every WF action: either visit a state where it is disabled or execute it.
    for &a in wf_actions {
        if taken_actions.contains(&a) || visited_states.iter().any(|&s| !enabled[s].contains(&a)) {
            continue;
        }
        if let Some(&disabled_state) = comp.iter().find(|&&s| !enabled[s].contains(&a)) {
            append_shortest_path(
                graph,
                comp_set,
                &mut cur,
                disabled_state,
                &mut walk,
                &mut visited_states,
                &mut taken_actions,
            );
        } else {
            let (u, v) = find_internal_action_edge(graph, comp, comp_set, a)
                .expect("fair SCC must execute or disable every WF action");
            append_shortest_path(
                graph,
                comp_set,
                &mut cur,
                u,
                &mut walk,
                &mut visited_states,
                &mut taken_actions,
            );
            walk.push((a, v));
            taken_actions.insert(a);
            visited_states.insert(v);
            cur = v;
        }
    }

    // Satisfy every SF action: if enabled anywhere in `comp`, execute it.
    for &a in sf_actions {
        if taken_actions.contains(&a) {
            continue;
        }
        if comp.iter().any(|&s| enabled[s].contains(&a)) {
            let (u, v) = find_internal_action_edge(graph, comp, comp_set, a)
                .expect("fair SCC must execute any SF action enabled inside it");
            append_shortest_path(
                graph,
                comp_set,
                &mut cur,
                u,
                &mut walk,
                &mut visited_states,
                &mut taken_actions,
            );
            walk.push((a, v));
            taken_actions.insert(a);
            visited_states.insert(v);
            cur = v;
        }
    }

    // Close the cycle back to `anchor`.
    append_shortest_path(
        graph,
        comp_set,
        &mut cur,
        anchor,
        &mut walk,
        &mut visited_states,
        &mut taken_actions,
    );

    walk
}

fn find_internal_action_edge(
    graph: &Graph,
    comp: &[usize],
    comp_set: &HashSet<usize>,
    action: usize,
) -> Option<(usize, usize)> {
    for &u in comp {
        for &(a, v) in &graph.edges[u] {
            if a == action && comp_set.contains(&v) {
                return Some((u, v));
            }
        }
    }
    None
}

fn append_shortest_path(
    graph: &Graph,
    comp_set: &HashSet<usize>,
    cur: &mut usize,
    target: usize,
    walk: &mut Vec<(usize, usize)>,
    visited_states: &mut HashSet<usize>,
    taken_actions: &mut HashSet<usize>,
) {
    if *cur == target {
        return;
    }
    let mut prev: HashMap<usize, (usize, usize)> = HashMap::new();
    let mut queue = VecDeque::from([*cur]);
    let mut seen = HashSet::from([*cur]);
    while let Some(u) = queue.pop_front() {
        if u == target {
            break;
        }
        for &(a, v) in &graph.edges[u] {
            if comp_set.contains(&v) && seen.insert(v) {
                prev.insert(v, (u, a));
                queue.push_back(v);
            }
        }
    }
    let mut segment = Vec::new();
    let mut node = target;
    while node != *cur {
        let (p, a) = prev[&node];
        segment.push((a, node));
        node = p;
    }
    segment.reverse();
    for (a, next) in segment {
        walk.push((a, next));
        taken_actions.insert(a);
        visited_states.insert(next);
        *cur = next;
    }
}

/// Self-check: verifies that the constructed lasso actually satisfies every WF and SF constraint.
fn verify_lasso_fairness(
    comp_set: &HashSet<usize>,
    anchor: usize,
    loop_steps: &[(usize, usize)],
    enabled: &[HashSet<usize>],
    wf_actions: &[usize],
    sf_actions: &[usize],
) {
    debug_assert!(!loop_steps.is_empty());
    debug_assert_eq!(loop_steps.last().unwrap().1, anchor);
    let mut states = HashSet::from([anchor]);
    let mut actions = HashSet::new();
    for &(a, s) in loop_steps {
        debug_assert!(comp_set.contains(&s));
        actions.insert(a);
        states.insert(s);
    }
    for &a in wf_actions {
        debug_assert!(
            actions.contains(&a) || states.iter().any(|&s| !enabled[s].contains(&a)),
            "constructed lasso violated WF({a})"
        );
    }
    for &a in sf_actions {
        debug_assert!(
            actions.contains(&a) || states.iter().all(|&s| !enabled[s].contains(&a)),
            "constructed lasso violated SF({a})"
        );
    }
}

fn reconstruct_stem(
    parents: &[Option<(usize, usize)>],
    avoid_parent: &HashMap<usize, Option<(usize, usize)>>,
    end_state: usize,
) -> (Vec<(usize, usize)>, usize) {
    // Backtrack inside avoid_parent to the trigger seed
    let mut after_trigger = Vec::new();
    let mut cur = end_state;
    while let Some(&Some((p, a))) = avoid_parent.get(&cur) {
        after_trigger.push((a, cur));
        cur = p;
    }
    after_trigger.reverse();
    let trigger_state = cur;

    // Backtrack from trigger_state to initial state (0) via BFS `parents`
    let mut to_trigger = Vec::new();
    let mut node = trigger_state;
    while let Some((p, a)) = parents[node] {
        to_trigger.push((a, node));
        node = p;
    }
    to_trigger.reverse();

    let trigger_step_idx = to_trigger.len();
    to_trigger.extend(after_trigger);
    (to_trigger, trigger_step_idx)
}

fn format_prefix(
    model: &Model,
    graph: &Graph,
    parents: &[Option<(usize, usize)>],
    avoid_parent: &HashMap<usize, Option<(usize, usize)>>,
    state: usize,
) -> String {
    let (stem, _trigger_idx) = reconstruct_stem(parents, avoid_parent, state);
    let mut lines = vec![format!(
        "  initial: {}",
        model.describe_state(&graph.states[0])
    )];
    for (idx, &(action, state)) in stem.iter().enumerate() {
        lines.push(format!(
            "  step {}: {} -> {}",
            idx + 1,
            model.actions[action].name,
            model.describe_state(&graph.states[state])
        ));
    }
    lines.join("\n")
}

fn format_deadlock_liveness_trace(
    model: &Model,
    graph: &Graph,
    parents: &[Option<(usize, usize)>],
    avoid_parent: &HashMap<usize, Option<(usize, usize)>>,
    deadlock_state: usize,
) -> String {
    let trace = format_prefix(model, graph, parents, avoid_parent, deadlock_state);
    format!("{trace}\n  deadlock: no enabled actions")
}

fn format_stutter_liveness_trace(
    model: &Model,
    graph: &Graph,
    parents: &[Option<(usize, usize)>],
    avoid_parent: &HashMap<usize, Option<(usize, usize)>>,
    stutter_state: usize,
) -> String {
    let trace = format_prefix(model, graph, parents, avoid_parent, stutter_state);
    format!(
        "{trace}\n  stutters forever at: {} (no fair action enabled)",
        model.describe_state(&graph.states[stutter_state])
    )
}

fn format_lasso_trace(
    model: &Model,
    graph: &Graph,
    parents: &[Option<(usize, usize)>],
    avoid_parent: &HashMap<usize, Option<(usize, usize)>>,
    anchor: usize,
    loop_steps: &[(usize, usize)],
) -> String {
    let action_name = |action: usize| {
        if action == model.actions.len() {
            "stutter"
        } else {
            &model.actions[action].name
        }
    };
    let (stem, _trigger_idx) = reconstruct_stem(parents, avoid_parent, anchor);
    let mut lines = vec![format!(
        "  initial: {}",
        model.describe_state(&graph.states[0])
    )];
    let mut step_no = 0usize;
    for &(action, state) in &stem {
        step_no += 1;
        lines.push(format!(
            "  step {step_no}: {} -> {}",
            action_name(action),
            model.describe_state(&graph.states[state])
        ));
    }
    let loop_start_step = step_no;
    lines.push(format!("  --- loop begins (repeats forever from step {loop_start_step}) ---"));
    for &(action, state) in loop_steps {
        step_no += 1;
        lines.push(format!(
            "  step {step_no}: {} -> {}",
            action_name(action),
            model.describe_state(&graph.states[state])
        ));
    }
    lines.push(format!(
        "  --- repeats back to step {loop_start_step}: {} ---",
        model.describe_state(&graph.states[anchor])
    ));
    lines.join("\n")
}
