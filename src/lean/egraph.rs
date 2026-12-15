//! Pure-Rust E-Graph with Congruence Closure, E-Matching, Definitional Unfolding,
//! and Exact QF_LIA SMT Integer Discharge.

use std::collections::{HashMap, HashSet};

use super::ast::*;
use super::predicate::{Predicate, Predicates};
use crate::prove::rat::BigInt;
use crate::prove::smt::{solve, Formula, LinLe, SolveResult};

pub type Id = usize;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ENode {
    Int(i64),
    Bool(bool),
    Var(String),
    Ctor(usize, usize, Vec<Id>),
    Call(usize, Vec<Id>),
    FuncRef(usize),
    Closure(usize),
    Apply(Id, Vec<Id>),
    BinOp(BinOp, Id, Id),
    UnOp(UnOp, Id),
    If(Id, Id, Id),
}

impl ENode {
    fn canonicalize(&self, uf: &mut UnionFind) -> ENode {
        match self {
            ENode::Int(n) => ENode::Int(*n),
            ENode::Bool(b) => ENode::Bool(*b),
            ENode::Var(v) => ENode::Var(v.clone()),
            ENode::Ctor(d, c, args) => {
                ENode::Ctor(*d, *c, args.iter().map(|&a| uf.find(a)).collect())
            }
            ENode::Call(f, args) => ENode::Call(*f, args.iter().map(|&a| uf.find(a)).collect()),
            ENode::FuncRef(f) => ENode::FuncRef(*f),
            ENode::Closure(c) => ENode::Closure(*c),
            ENode::Apply(c, args) => {
                ENode::Apply(uf.find(*c), args.iter().map(|&a| uf.find(a)).collect())
            }
            ENode::BinOp(op, a, b) => ENode::BinOp(*op, uf.find(*a), uf.find(*b)),
            ENode::UnOp(op, a) => ENode::UnOp(*op, uf.find(*a)),
            ENode::If(c, t, e) => ENode::If(uf.find(*c), uf.find(*t), uf.find(*e)),
        }
    }
}

#[derive(Debug, Clone)]
struct UnionFind {
    parents: Vec<Id>,
}

impl UnionFind {
    fn new() -> Self {
        Self {
            parents: Vec::new(),
        }
    }

    fn make_set(&mut self) -> Id {
        let id = self.parents.len();
        self.parents.push(id);
        id
    }

    fn find(&mut self, mut id: Id) -> Id {
        while self.parents[id] != id {
            let p = self.parents[id];
            self.parents[id] = self.parents[p];
            id = p;
        }
        id
    }

    fn find_immut(&self, mut id: Id) -> Id {
        while self.parents[id] != id {
            id = self.parents[id];
        }
        id
    }

    fn union(&mut self, a: Id, b: Id) -> Id {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            self.parents[rb] = ra;
        }
        ra
    }
}

#[derive(Debug, Clone)]
pub struct EClass {
    pub nodes: Vec<ENode>,
    pub parents: Vec<(ENode, Id)>,
}

#[derive(Debug, Clone, PartialEq)]
struct Closure {
    single_use: bool,
    params: Vec<(String, Type)>,
    ret_ty: Type,
    body: Expr,
    env: HashMap<String, Id>,
}

#[derive(Debug, Clone)]
pub struct EGraph {
    uf: UnionFind,
    classes: HashMap<Id, EClass>,
    hashcons: HashMap<ENode, Id>,
    pending: Vec<Id>,
    closures: Vec<Closure>,
    pub total_nodes: usize,
}

impl EGraph {
    pub fn new() -> Self {
        Self {
            uf: UnionFind::new(),
            classes: HashMap::new(),
            hashcons: HashMap::new(),
            pending: Vec::new(),
            closures: Vec::new(),
            total_nodes: 0,
        }
    }

    pub fn find(&mut self, id: Id) -> Id {
        self.uf.find(id)
    }

    pub fn find_immut(&self, id: Id) -> Id {
        self.uf.find_immut(id)
    }

    pub fn add(&mut self, node: ENode) -> Id {
        let node = node.canonicalize(&mut self.uf);
        if let Some(&id) = self.hashcons.get(&node) {
            return self.uf.find(id);
        }
        let id = self.uf.make_set();
        for child in node_children(&node) {
            let c_root = self.uf.find(child);
            if let Some(cls) = self.classes.get_mut(&c_root) {
                cls.parents.push((node.clone(), id));
            }
        }
        self.hashcons.insert(node.clone(), id);
        self.classes.insert(
            id,
            EClass {
                nodes: vec![node],
                parents: Vec::new(),
            },
        );
        self.total_nodes += 1;
        id
    }

    pub fn union(&mut self, a: Id, b: Id) -> Id {
        let ra = self.uf.find(a);
        let rb = self.uf.find(b);
        if ra == rb {
            return ra;
        }
        let root = self.uf.union(ra, rb);
        let other = if root == ra { rb } else { ra };
        if let Some(other_cls) = self.classes.remove(&other) {
            let root_cls = self.classes.get_mut(&root).unwrap();
            root_cls.nodes.extend(other_cls.nodes);
            root_cls.parents.extend(other_cls.parents);
        }
        self.pending.push(root);
        root
    }

    pub fn rebuild(&mut self) {
        while !self.pending.is_empty() {
            let todo: Vec<Id> = self.pending.drain(..).collect();
            let mut visited = HashSet::new();
            for id in todo {
                let root = self.uf.find(id);
                if !visited.insert(root) {
                    continue;
                }
                self.repair(root);
            }
        }
    }

    fn repair(&mut self, id: Id) {
        let parents = match self.classes.get_mut(&id) {
            Some(cls) => std::mem::take(&mut cls.parents),
            None => return,
        };
        let mut new_parents: HashMap<ENode, Id> = HashMap::new();
        for (p_node, p_id) in parents {
            self.hashcons.remove(&p_node);
            let canon = p_node.canonicalize(&mut self.uf);
            let p_root = self.uf.find(p_id);
            if let Some(&existing) = self.hashcons.get(&canon) {
                let e_root = self.uf.find(existing);
                self.union(e_root, p_root);
            }
            let final_root = self.uf.find(p_root);
            self.hashcons.insert(canon.clone(), final_root);
            if let Some(&prev) = new_parents.get(&canon) {
                self.union(prev, final_root);
            }
            let merged = self.uf.find(final_root);
            new_parents.insert(canon, merged);
        }
        let root = self.uf.find(id);
        if let Some(cls) = self.classes.get_mut(&root) {
            cls.parents.extend(new_parents);
            // Deduplicate canonicalized nodes in this class
            let mut dedup = Vec::new();
            let mut seen = HashSet::new();
            for n in std::mem::take(&mut cls.nodes) {
                let c = n.canonicalize(&mut self.uf);
                if seen.insert(c.clone()) {
                    dedup.push(c);
                }
            }
            cls.nodes = dedup;
        }
    }

    pub fn class_ids(&self) -> Vec<Id> {
        let mut ids: Vec<Id> = self.classes.keys().copied().collect();
        ids.sort_unstable();
        ids
    }

    pub fn class_nodes(&self, id: Id) -> &[ENode] {
        let root = self.find_immut(id);
        self.classes
            .get(&root)
            .map(|c| c.nodes.as_slice())
            .unwrap_or(&[])
    }

    /// Inserts an AST `Expr` (with variable substitution `env`) into the E-Graph.
    /// Returns `None` if an unreduced `Expr::Match` cannot be immediately dispatched (handled
    /// via helper-function calls or top-level match expansion).
    pub fn add_expr(
        &mut self,
        expr: &Expr,
        env: &HashMap<String, Id>,
        program: &Program,
    ) -> Option<Id> {
        match expr {
            Expr::Int(n) => Some(self.add(ENode::Int(*n))),
            Expr::Bool(b) => Some(self.add(ENode::Bool(*b))),
            Expr::Var(v) => {
                if let Some(&id) = env.get(v) {
                    Some(self.find(id))
                } else {
                    Some(self.add(ENode::Var(v.clone())))
                }
            }
            Expr::Ctor {
                data_idx,
                ctor_idx,
                args,
                ..
            } => {
                let mut ids = Vec::with_capacity(args.len());
                for a in args {
                    ids.push(self.add_expr(a, env, program)?);
                }
                Some(self.add(ENode::Ctor(*data_idx, *ctor_idx, ids)))
            }
            Expr::Call { func_idx, args, .. } => {
                let mut ids = Vec::with_capacity(args.len());
                for a in args {
                    ids.push(self.add_expr(a, env, program)?);
                }
                Some(self.add(ENode::Call(*func_idx, ids)))
            }
            Expr::FuncRef(func_idx) => Some(self.add(ENode::FuncRef(*func_idx))),
            Expr::Lambda { single_use, params, ret_ty, body } => {
                let mut captured = env.clone();
                for (param, _) in params {
                    captured.remove(param);
                }
                let closure = Closure {
                    single_use: *single_use,
                    params: params.clone(),
                    ret_ty: *ret_ty,
                    body: body.as_ref().clone(),
                    env: captured,
                };
                // Unfolding the same call again must reach a fixed point.
                let idx = self.closures.iter().position(|c| *c == closure)
                    .unwrap_or_else(|| {
                        self.closures.push(closure);
                        self.closures.len() - 1
                    });
                Some(self.add(ENode::Closure(idx)))
            }
            Expr::Apply { callee, args } => {
                let cid = self.add_expr(callee, env, program)?;
                let mut ids = Vec::with_capacity(args.len());
                for a in args {
                    ids.push(self.add_expr(a, env, program)?);
                }
                Some(self.add(ENode::Apply(cid, ids)))
            }
            Expr::Fork { .. } => None,
            Expr::BinOp(op, a, b) => {
                let la = self.add_expr(a, env, program)?;
                let lb = self.add_expr(b, env, program)?;
                Some(self.add(ENode::BinOp(*op, la, lb)))
            }
            Expr::UnOp(op, a) => {
                let la = self.add_expr(a, env, program)?;
                Some(self.add(ENode::UnOp(*op, la)))
            }
            Expr::If {
                cond,
                then_br,
                else_br,
            } => {
                let lc = self.add_expr(cond, env, program)?;
                let lt = self.add_expr(then_br, env, program)?;
                let le = self.add_expr(else_br, env, program)?;
                Some(self.add(ENode::If(lc, lt, le)))
            }
            Expr::Let { .. } | Expr::ParLet { .. } => {
                let mut local = env.clone();
                let body = self.bind_locals(expr, &mut local, program)?;
                self.add_expr(body, &local, program)
            }
            Expr::Print { .. } => None,
            Expr::Match {
                scrutinee,
                data_idx,
                arms,
                ..
            } => {
                let scrut_id = self.add_expr(scrutinee, env, program)?;
                self.try_reduce_match(scrut_id, *data_idx, arms, env, program)
            }
        }
    }

    pub fn try_reduce_match(
        &mut self,
        scrut_id: Id,
        _data_idx: usize,
        arms: &[MatchArm],
        env: &HashMap<String, Id>,
        program: &Program,
    ) -> Option<Id> {
        let nodes = self.class_nodes(scrut_id).to_vec();
        for node in nodes {
            if let ENode::Ctor(d, c, fields) = node {
                for arm in arms {
                    match &arm.pattern {
                        Pattern::Ctor {
                            data_idx: pd,
                            ctor_idx: pc,
                            bindings,
                        } if *pd == d && *pc == c => {
                            let mut arm_env = env.clone();
                            for (b, &fid) in bindings.iter().zip(&fields) {
                                if b != "_" {
                                    arm_env.insert(b.clone(), fid);
                                }
                            }
                            return self.add_expr(&arm.body, &arm_env, program);
                        }
                        Pattern::Wildcard => {
                            return self.add_expr(&arm.body, env, program);
                        }
                        _ => {}
                    }
                }
            }
        }
        None
    }

    fn bind_locals<'a>(
        &mut self,
        mut expr: &'a Expr,
        env: &mut HashMap<String, Id>,
        program: &Program,
    ) -> Option<&'a Expr> {
        loop {
            match expr {
                Expr::Let { name, value, body, .. } => {
                    let value = self.add_expr(value, env, program)?;
                    env.insert(name.clone(), value);
                    expr = body;
                }
                Expr::ParLet { name1, val1, name2, val2, body, .. } => {
                    let left = self.add_expr(val1, env, program)?;
                    let right = self.add_expr(val2, env, program)?;
                    env.insert(name1.clone(), left);
                    env.insert(name2.clone(), right);
                    expr = body;
                }
                _ => return Some(expr),
            }
        }
    }

    // Once the first symbolic step has been exposed, follow only branches
    // selected by a known guard. Opening both paths would never terminate.
    fn measured_branch<'a>(
        &mut self,
        body: &'a Expr,
        env: &mut HashMap<String, Id>,
        program: &Program,
    ) -> Option<&'a Expr> {
        let mut body = self.bind_locals(body, env, program)?;
        if !matches!(body, Expr::If { .. }) {
            return None;
        }
        while let Expr::If { cond, then_br, else_br } = body {
            let test = self.add_expr(cond, env, program)?;
            let value = self.class_nodes(test).iter().find_map(|node| match node {
                ENode::Bool(b) => Some(*b),
                _ => None,
            })?;
            body = if value { then_br } else { else_br };
        }
        Some(body)
    }

    /// Performs one pass of definitional unfolding (`function` / `fold`) and constant/if folding.
    pub fn unfold_definitions(
        &mut self,
        program: &Program,
        node_limit: usize,
        open_symbolic_calls: bool,
    ) -> bool {
        let mut changed = false;
        let ids = self.class_ids();
        let mut unions: Vec<(Id, Id)> = Vec::new();

        for cid in ids {
            if self.total_nodes >= node_limit {
                break;
            }
            let nodes = self.class_nodes(cid).to_vec();
            for node in nodes {
                match node {
                    ENode::Call(func_idx, args) => {
                        let func = &program.functions[func_idx];
                        match &func.body {
                            FuncBody::Expr(body_expr) => {
                                let mut env = HashMap::new();
                                for ((pname, _), &aid) in func.params.iter().zip(&args) {
                                    env.insert(pname.clone(), aid);
                                }
                                let body = match &func.recursion {
                                    Recursion::Measured(_) if !open_symbolic_calls => {
                                        let before = self.total_nodes;
                                        let selected = self.measured_branch(body_expr, &mut env, program);
                                        changed |= self.total_nodes != before;
                                        let Some(selected) = selected else { continue };
                                        selected
                                    }
                                    Recursion::Structural | Recursion::Mutual { .. }
                                        if !matches!(body_expr, Expr::Match { .. }) => continue,
                                    _ => body_expr,
                                };
                                if let Some(res_id) = self.add_expr(body, &env, program) {
                                    if self.find(cid) != self.find(res_id) {
                                        unions.push((cid, res_id));
                                    }
                                }
                            }
                            FuncBody::Fold {
                                scrutinee,
                                data_idx,
                                arms,
                            } => {
                                let scrut_id = args[*scrutinee];
                                let scrut_nodes = self.class_nodes(scrut_id).to_vec();
                                for sn in scrut_nodes {
                                    if let ENode::Ctor(d, c, fields) = sn {
                                        if d != *data_idx {
                                            continue;
                                        }
                                        let arm = arms.iter().find(|a| a.ctor_idx == c).unwrap();
                                        let mut env = HashMap::new();
                                        for ((pname, _), &aid) in func.params.iter().zip(&args) {
                                            env.insert(pname.clone(), aid);
                                        }
                                        for ((b, &is_rec), &fid) in arm
                                            .bindings
                                            .iter()
                                            .zip(&arm.is_recursive_field)
                                            .zip(&fields)
                                        {
                                            if b == "_" {
                                                continue;
                                            }
                                            let bound_id = if is_rec {
                                                let mut rec_args = args.clone();
                                                rec_args[*scrutinee] = fid;
                                                self.add(ENode::Call(func_idx, rec_args))
                                            } else {
                                                fid
                                            };
                                            env.insert(b.clone(), bound_id);
                                        }
                                        if let Some(res_id) =
                                            self.add_expr(&arm.body, &env, program)
                                        {
                                            if self.find(cid) != self.find(res_id) {
                                                unions.push((cid, res_id));
                                            }
                                        }
                                    }
                                }
                            }
                            FuncBody::Bend { .. } => {}
                        }
                    }
                    ENode::Apply(callee_id, args) => {
                        let c_nodes = self.class_nodes(callee_id).to_vec();
                        for cn in c_nodes {
                            match cn {
                                ENode::FuncRef(func_idx) => {
                                    let call_id = self.add(ENode::Call(func_idx, args.clone()));
                                    if self.find(cid) != self.find(call_id) {
                                        unions.push((cid, call_id));
                                    }
                                }
                                ENode::Closure(cl_idx) => {
                                    let closure = self.closures[cl_idx].clone();
                                    let mut call_env = closure.env;
                                    for ((p, _), &aid) in closure.params.iter().zip(&args) {
                                        call_env.insert(p.clone(), aid);
                                    }
                                    if let Some(res_id) = self.add_expr(&closure.body, &call_env, program) {
                                        if self.find(cid) != self.find(res_id) {
                                            unions.push((cid, res_id));
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    ENode::If(c, t, e) => {
                        let c_nodes = self.class_nodes(c).to_vec();
                        for cn in c_nodes {
                            if let ENode::Bool(b) = cn {
                                let target = if b { t } else { e };
                                if self.find(cid) != self.find(target) {
                                    unions.push((cid, target));
                                }
                            }
                        }
                        // Also if both branches are already equal!
                        if self.find(t) == self.find(e) && self.find(cid) != self.find(t) {
                            unions.push((cid, t));
                        }
                    }
                    ENode::BinOp(op, a, b) => {
                        let a_nodes = self.class_nodes(a).to_vec();
                        let b_nodes = self.class_nodes(b).to_vec();
                        for an in &a_nodes {
                            for bn in &b_nodes {
                                if let (ENode::Int(x), ENode::Int(y)) = (an, bn) {
                                    let folded = match op {
                                        BinOp::Add => x.checked_add(*y).map(ENode::Int),
                                        BinOp::Sub => x.checked_sub(*y).map(ENode::Int),
                                        BinOp::Mul => x.checked_mul(*y).map(ENode::Int),
                                        BinOp::Div if *y != 0 => x.checked_div(*y).map(ENode::Int),
                                        BinOp::Mod if *y != 0 => x.checked_rem(*y).map(ENode::Int),
                                        BinOp::Eq => Some(ENode::Bool(x == y)),
                                        BinOp::Ne => Some(ENode::Bool(x != y)),
                                        BinOp::Lt => Some(ENode::Bool(x < y)),
                                        BinOp::Le => Some(ENode::Bool(x <= y)),
                                        BinOp::Gt => Some(ENode::Bool(x > y)),
                                        BinOp::Ge => Some(ENode::Bool(x >= y)),
                                        _ => None,
                                    };
                                    if let Some(fnode) = folded {
                                        let fid = self.add(fnode);
                                        if self.find(cid) != self.find(fid) {
                                            unions.push((cid, fid));
                                        }
                                    }
                                } else if let (ENode::Bool(x), ENode::Bool(y)) = (an, bn) {
                                    let folded = match op {
                                        BinOp::And => Some(ENode::Bool(*x && *y)),
                                        BinOp::Or => Some(ENode::Bool(*x || *y)),
                                        BinOp::Eq => Some(ENode::Bool(x == y)),
                                        BinOp::Ne => Some(ENode::Bool(x != y)),
                                        _ => None,
                                    };
                                    if let Some(fnode) = folded {
                                        let fid = self.add(fnode);
                                        if self.find(cid) != self.find(fid) {
                                            unions.push((cid, fid));
                                        }
                                    }
                                }
                            }
                        }
                        if op.comparison(true).is_some() && self.find(a) == self.find(b) {
                            let holds = matches!(op, BinOp::Eq | BinOp::Le | BinOp::Ge);
                            let result = self.add(ENode::Bool(holds));
                            if self.find(cid) != self.find(result) {
                                unions.push((cid, result));
                            }
                        }
                        // Standard boolean absorption / identity laws
                        if matches!(op, BinOp::And | BinOp::Or) {
                            let a_bool = a_nodes.iter().find_map(|n| match n {
                                ENode::Bool(v) => Some(*v),
                                _ => None,
                            });
                            let b_bool = b_nodes.iter().find_map(|n| match n {
                                ENode::Bool(v) => Some(*v),
                                _ => None,
                            });
                            let simplified = match (op, a_bool, b_bool) {
                                (BinOp::And, Some(true), _) => Some(b),
                                (BinOp::And, Some(false), _) => Some(self.add(ENode::Bool(false))),
                                (BinOp::And, _, Some(true)) => Some(a),
                                (BinOp::And, _, Some(false)) => Some(self.add(ENode::Bool(false))),
                                (BinOp::Or, Some(false), _) => Some(b),
                                (BinOp::Or, Some(true), _) => Some(self.add(ENode::Bool(true))),
                                (BinOp::Or, _, Some(false)) => Some(a),
                                (BinOp::Or, _, Some(true)) => Some(self.add(ENode::Bool(true))),
                                _ => None,
                            };
                            if let Some(target) = simplified {
                                if self.find(cid) != self.find(target) {
                                    unions.push((cid, target));
                                }
                            }
                        }
                        // Constant-factor distributivity: k * (x +- y) == k * x +- k * y
                        // Exposes subterms like `2 * sum_nat(k)` for inductive-hypothesis E-matching.
                        if op == BinOp::Mul && self.total_nodes < 1_500 {
                            let a_is_const = a_nodes.iter().any(|n| matches!(n, ENode::Int(_)));
                            let b_is_const = b_nodes.iter().any(|n| matches!(n, ENode::Int(_)));
                            if a_is_const {
                                for bn in &b_nodes {
                                    if let ENode::BinOp(inner_op @ (BinOp::Add | BinOp::Sub), x, y) = *bn {
                                        let lx = self.add(ENode::BinOp(BinOp::Mul, a, x));
                                        let ly = self.add(ENode::BinOp(BinOp::Mul, a, y));
                                        let dist = self.add(ENode::BinOp(inner_op, lx, ly));
                                        if self.find(cid) != self.find(dist) {
                                            unions.push((cid, dist));
                                        }
                                    }
                                }
                            } else if b_is_const {
                                for an in &a_nodes {
                                    if let ENode::BinOp(inner_op @ (BinOp::Add | BinOp::Sub), x, y) = *an {
                                        let lx = self.add(ENode::BinOp(BinOp::Mul, x, b));
                                        let ly = self.add(ENode::BinOp(BinOp::Mul, y, b));
                                        let dist = self.add(ENode::BinOp(inner_op, lx, ly));
                                        if self.find(cid) != self.find(dist) {
                                            unions.push((cid, dist));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    ENode::UnOp(op, a) => {
                        let a_nodes = self.class_nodes(a).to_vec();
                        for an in a_nodes {
                            match (op, an) {
                                (UnOp::Neg, ENode::Int(x)) => {
                                    if let Some(nx) = x.checked_neg() {
                                        let nid = self.add(ENode::Int(nx));
                                        if self.find(cid) != self.find(nid) {
                                            unions.push((cid, nid));
                                        }
                                    }
                                }
                                (UnOp::Not, ENode::Bool(b)) => {
                                    let nid = self.add(ENode::Bool(!b));
                                    if self.find(cid) != self.find(nid) {
                                        unions.push((cid, nid));
                                    }
                                }
                                (UnOp::Not, ENode::UnOp(UnOp::Not, inner)) => {
                                    if self.find(cid) != self.find(inner) {
                                        unions.push((cid, inner));
                                    }
                                }
                                (UnOp::Neg, ENode::UnOp(UnOp::Neg, inner)) => {
                                    if self.find(cid) != self.find(inner) {
                                        unions.push((cid, inner));
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        for (a, b) in unions {
            if self.find(a) != self.find(b) {
                self.union(a, b);
                changed = true;
            }
        }
        if changed {
            self.rebuild();
        }
        changed
    }

    /// E-matches a pattern expression (with quantified variables `qvars`) against every e-class
    /// in the E-Graph and returns `(matched_eclass_id, substitution)`.
    pub fn ematch(
        &self,
        pat: &Expr,
        qvars: &HashSet<String>,
    ) -> Vec<(Id, HashMap<String, Id>)> {
        let mut results = Vec::new();
        for cid in self.class_ids() {
            let mut substs = Vec::new();
            self.ematch_at(pat, cid, qvars, HashMap::new(), &mut substs);
            for s in substs {
                results.push((cid, s));
            }
        }
        results
    }

    fn ematch_at(
        &self,
        pat: &Expr,
        cid: Id,
        qvars: &HashSet<String>,
        mut subst: HashMap<String, Id>,
        out: &mut Vec<HashMap<String, Id>>,
    ) {
        let root = self.find_immut(cid);
        match pat {
            Expr::Var(v) if qvars.contains(v) => {
                if let Some(&prev) = subst.get(v) {
                    if self.find_immut(prev) == root {
                        out.push(subst);
                    }
                } else {
                    subst.insert(v.clone(), root);
                    out.push(subst);
                }
            }
            Expr::Var(v) => {
                if self
                    .class_nodes(root)
                    .iter()
                    .any(|n| matches!(n, ENode::Var(w) if w == v))
                {
                    out.push(subst);
                }
            }
            Expr::Int(k) => {
                if self
                    .class_nodes(root)
                    .iter()
                    .any(|n| matches!(n, ENode::Int(x) if x == k))
                {
                    out.push(subst);
                }
            }
            Expr::Bool(b) => {
                if self
                    .class_nodes(root)
                    .iter()
                    .any(|n| matches!(n, ENode::Bool(x) if x == b))
                {
                    out.push(subst);
                }
            }
            Expr::Ctor {
                data_idx,
                ctor_idx,
                args,
                ..
            } => {
                for node in self.class_nodes(root) {
                    if let ENode::Ctor(d, c, n_args) = node {
                        if d == data_idx && c == ctor_idx && n_args.len() == args.len() {
                            self.ematch_list(args, n_args, qvars, subst.clone(), out);
                        }
                    }
                }
            }
            Expr::Call { func_idx, args, .. } => {
                for node in self.class_nodes(root) {
                    if let ENode::Call(f, n_args) = node {
                        if f == func_idx && n_args.len() == args.len() {
                            self.ematch_list(args, n_args, qvars, subst.clone(), out);
                        }
                    }
                }
            }
            Expr::FuncRef(f) => {
                if self
                    .class_nodes(root)
                    .iter()
                    .any(|n| matches!(n, ENode::FuncRef(x) if x == f))
                {
                    out.push(subst);
                }
            }
            Expr::Apply { callee, args } => {
                for node in self.class_nodes(root) {
                    if let ENode::Apply(nc, n_args) = node {
                        if n_args.len() == args.len() {
                            let mut pats = Vec::with_capacity(1 + args.len());
                            pats.push(callee.as_ref().clone());
                            pats.extend(args.iter().cloned());
                            let mut ids = Vec::with_capacity(1 + n_args.len());
                            ids.push(*nc);
                            ids.extend(n_args.iter().copied());
                            self.ematch_list(&pats, &ids, qvars, subst.clone(), out);
                        }
                    }
                }
            }
            Expr::BinOp(op, a, b) => {
                for node in self.class_nodes(root) {
                    if let ENode::BinOp(nop, na, nb) = node {
                        if nop == op {
                            self.ematch_list(
                                &[a.as_ref().clone(), b.as_ref().clone()],
                                &[*na, *nb],
                                qvars,
                                subst.clone(),
                                out,
                            );
                        }
                    }
                }
            }
            Expr::UnOp(op, a) => {
                for node in self.class_nodes(root) {
                    if let ENode::UnOp(nop, na) = node {
                        if nop == op {
                            self.ematch_at(a, *na, qvars, subst.clone(), out);
                        }
                    }
                }
            }
            Expr::If {
                cond,
                then_br,
                else_br,
            } => {
                for node in self.class_nodes(root) {
                    if let ENode::If(nc, nt, ne) = node {
                        self.ematch_list(
                            &[
                                cond.as_ref().clone(),
                                then_br.as_ref().clone(),
                                else_br.as_ref().clone(),
                            ],
                            &[*nc, *nt, *ne],
                            qvars,
                            subst.clone(),
                            out,
                        );
                    }
                }
            }
            Expr::Lambda { single_use, params, ret_ty, body } => {
                for node in self.class_nodes(root) {
                    if let ENode::Closure(cl_idx) = node {
                        let closure = &self.closures[*cl_idx];
                        if closure.single_use == *single_use && closure.params == *params
                            && closure.ret_ty == *ret_ty && closure.body == **body
                        {
                            let mut next_subst = subst.clone();
                            let mut ok = true;
                            for (k, &v_id) in &closure.env {
                                if qvars.contains(k) {
                                    let rv = self.find_immut(v_id);
                                    if let Some(&prev) = next_subst.get(k) {
                                        if self.find_immut(prev) != rv {
                                            ok = false;
                                            break;
                                        }
                                    } else {
                                        next_subst.insert(k.clone(), rv);
                                    }
                                }
                            }
                            if ok {
                                out.push(next_subst);
                            }
                        }
                    }
                }
            }
            Expr::Fork { .. }
            | Expr::Match { .. }
            | Expr::Let { .. }
            | Expr::ParLet { .. }
            | Expr::Print { .. } => {}
        }
    }

    fn ematch_list(
        &self,
        pats: &[Expr],
        ids: &[Id],
        qvars: &HashSet<String>,
        subst: HashMap<String, Id>,
        out: &mut Vec<HashMap<String, Id>>,
    ) {
        if pats.is_empty() {
            out.push(subst);
            return;
        }
        let mut partial = Vec::new();
        self.ematch_at(&pats[0], ids[0], qvars, subst, &mut partial);
        for s in partial {
            self.ematch_list(&pats[1..], &ids[1..], qvars, s, out);
        }
    }

    /// Checks whether `a <op> b` is provably true using E-Graph equivalence, structural
    /// constructor/boolean disjointness, and exact QF_LIA SMT with relational assumptions.
    pub fn proves_goal(
        &mut self,
        a: Id,
        op: GoalOp,
        b: Id,
        assumptions: &[(Id, GoalOp, Id)],
    ) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        match op {
            GoalOp::Eq => {
                if ra == rb {
                    return true;
                }
                if super::ring::ring_proves_equal(self, ra, rb) {
                    return true;
                }
                if self.smt_proves_goal(ra, GoalOp::Eq, rb, assumptions) {
                    return true;
                }
                let mut visited = HashSet::new();
                self.are_equal_ctor_rec(ra, rb, assumptions, &mut visited)
            }
            GoalOp::Ne => {
                let a_nodes = self.class_nodes(ra);
                let b_nodes = self.class_nodes(rb);
                for an in a_nodes {
                    for bn in b_nodes {
                        match (an, bn) {
                            (ENode::Bool(x), ENode::Bool(y)) if x != y => return true,
                            (ENode::Ctor(da, ca, _), ENode::Ctor(db, cb, _))
                                if da == db && ca != cb =>
                            {
                                return true;
                            }
                            (ENode::Int(x), ENode::Int(y)) if x != y => return true,
                            _ => {}
                        }
                    }
                }
                self.smt_proves_goal(ra, GoalOp::Ne, rb, assumptions)
            }
            GoalOp::Lt | GoalOp::Le | GoalOp::Gt | GoalOp::Ge => {
                self.smt_proves_goal(ra, op, rb, assumptions)
            }
        }
    }

    fn are_equal_ctor_rec(
        &mut self,
        a: Id,
        b: Id,
        assumptions: &[(Id, GoalOp, Id)],
        visited: &mut HashSet<(Id, Id)>,
    ) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return true;
        }
        let pair = if ra <= rb { (ra, rb) } else { (rb, ra) };
        if !visited.insert(pair) {
            return false;
        }
        if self.smt_proves_goal(ra, GoalOp::Eq, rb, assumptions) {
            return true;
        }
        let a_nodes = self.class_nodes(ra).to_vec();
        let b_nodes = self.class_nodes(rb).to_vec();
        for an in &a_nodes {
            if let ENode::Ctor(da, ca, a_args) = an {
                for bn in &b_nodes {
                    if let ENode::Ctor(db, cb, b_args) = bn {
                        if da == db
                            && ca == cb
                            && a_args.len() == b_args.len()
                            && a_args
                                .iter()
                                .zip(b_args)
                                .all(|(&x, &y)| self.are_equal_ctor_rec(x, y, assumptions, visited))
                        {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    /// Translates all linear integer relations in the E-Graph plus relational `assumptions`
    /// into QF_LIA SMT constraints and checks whether the negation of `a <op> b` is UNSAT.
    fn smt_proves_goal(
        &self,
        a: Id,
        op: GoalOp,
        b: Id,
        assumptions: &[(Id, GoalOp, Id)],
    ) -> bool {
        let ids = self.class_ids();
        let mut var_of: HashMap<Id, usize> = HashMap::new();
        for (idx, &cid) in ids.iter().enumerate() {
            var_of.insert(cid, idx);
        }
        let (&va, &vb) = match (var_of.get(&a), var_of.get(&b)) {
            (Some(x), Some(y)) => (x, y),
            _ => return false,
        };

        let mut const_of: HashMap<Id, i64> = HashMap::new();
        for &cid in &ids {
            for node in self.class_nodes(cid) {
                if let ENode::Int(k) = node {
                    const_of.insert(cid, *k);
                    break;
                }
            }
        }

        let mut predicates = Predicates::new(ids.len(), encode_rel_formula);
        let variable = |id| var_of[&self.find_immut(id)];
        let mut constraints = Vec::new();

        for &cid in &ids {
            // A guard may become a comparison only after a callback unfolds.
            let nodes = self.class_nodes(cid);
            let result = nodes.iter().find_map(|node| match node {
                ENode::Bool(b) => Some(*b),
                _ => None,
            });
            let vc = var_of[&cid];
            for node in nodes {
                match node {
                    ENode::Int(k) => {
                        constraints.push(eq_terms(vec![(vc, 1)], *k));
                    }
                    ENode::BinOp(BinOp::Add, x, y) => {
                        let vx = var_of[&self.find_immut(*x)];
                        let vy = var_of[&self.find_immut(*y)];
                        constraints.push(eq_terms(vec![(vc, 1), (vx, -1), (vy, -1)], 0));
                    }
                    ENode::BinOp(BinOp::Sub, x, y) => {
                        let vx = var_of[&self.find_immut(*x)];
                        let vy = var_of[&self.find_immut(*y)];
                        constraints.push(eq_terms(vec![(vc, 1), (vx, -1), (vy, 1)], 0));
                    }
                    ENode::UnOp(UnOp::Neg, x) => {
                        let vx = var_of[&self.find_immut(*x)];
                        constraints.push(eq_terms(vec![(vc, 1), (vx, 1)], 0));
                    }
                    ENode::BinOp(BinOp::Mul, x, y) => {
                        let rx = self.find_immut(*x);
                        let ry = self.find_immut(*y);
                        if let Some(&k) = const_of.get(&rx) {
                            let vy = var_of[&ry];
                            constraints.push(eq_terms(vec![(vc, 1), (vy, -k)], 0));
                        } else if let Some(&k) = const_of.get(&ry) {
                            let vx = var_of[&rx];
                            constraints.push(eq_terms(vec![(vc, 1), (vx, -k)], 0));
                        }
                    }
                    ENode::Bool(b) if result != Some(*b) => return true, // Unreachable branch.
                    ENode::Bool(b) => predicates.define(vc, Predicate::Literal(*b), result),
                    ENode::UnOp(UnOp::Not, x) => {
                        predicates.define(vc, Predicate::Not(variable(*x)), result);
                    }
                    ENode::BinOp(op, x, y) => {
                        predicates.binary(vc, *op, variable(*x), variable(*y), result);
                    }
                    _ => {}
                }
            }
        }

        for &(al, aop, ar) in assumptions {
            let ral = self.find_immut(al);
            let rar = self.find_immut(ar);
            if let (Some(&vl), Some(&vr)) = (var_of.get(&ral), var_of.get(&rar)) {
                constraints.push(encode_rel_formula(vl, aop, vr));
            }
        }

        predicates.add_premises(&mut constraints);
        let violation = predicates.violation(va, op, vb);
        constraints.push(violation.unwrap_or_else(|| Formula::not(encode_rel_formula(va, op, vb))));
        let formula = Formula::and(constraints);
        matches!(solve(ids.len(), &formula, 2_000), SolveResult::Unsat)
    }

    /// Finds an `If(cond, then, else)` node whose `cond` is not yet known to be `true`/`false`.
    pub fn find_symbolic_if(&self) -> Option<Id> {
        for cid in self.class_ids() {
            for node in self.class_nodes(cid) {
                if let ENode::If(cond, t, e) = node {
                    if self.find_immut(*t) == self.find_immut(*e) {
                        continue;
                    }
                    let c_root = self.find_immut(*cond);
                    let is_const = self
                        .class_nodes(c_root)
                        .iter()
                        .any(|n| matches!(n, ENode::Bool(_)));
                    if !is_const {
                        return Some(c_root);
                    }
                }
            }
        }
        None
    }

    // A named premise can unfold to a compound expression after it has
    // been joined to true or false. Its operands can still be unknown.
    pub(super) fn premise_comparison(&self) -> Option<Id> {
        [true, false].into_iter().find_map(|value| {
            let id = *self.hashcons.get(&ENode::Bool(value))?;
            self.class_nodes(id).iter().find_map(|node| match *node {
                ENode::BinOp(BinOp::And | BinOp::Or, x, y) => {
                    self.guard_comparison(x).or_else(|| self.guard_comparison(y))
                }
                ENode::UnOp(UnOp::Not, x) => self.guard_comparison(x),
                _ => None,
            })
        })
    }

    // Split a compound condition on one comparison at a time. Both outcomes
    // are replayed by the kernel, including when a comparison sits under not.
    pub(super) fn guard_comparison(&self, root: Id) -> Option<Id> {
        let mut pending = vec![root];
        let mut seen = HashSet::new();
        while let Some(id) = pending.pop() {
            let id = self.find_immut(id);
            if !seen.insert(id) || self.class_nodes(id).iter().any(|n| matches!(n, ENode::Bool(_))) {
                continue;
            }
            for node in self.class_nodes(id) {
                match node {
                    ENode::BinOp(BinOp::And | BinOp::Or, x, y) => pending.extend([*y, *x]),
                    ENode::UnOp(UnOp::Not, x) => pending.push(*x),
                    ENode::BinOp(op, ..) if op.comparison(true).is_some() => return Some(id),
                    _ => {}
                }
            }
        }
        None
    }

    /// Finds a `Call(f, args)` whose body is a `Match` or `Fold` stuck on a symbolic (non-Ctor)
    /// scrutinee argument of type `Data(d)`. Handles nested `match` expressions too!
    pub fn find_stuck_scrutinee(&self, program: &Program) -> Option<(Id, usize)> {
        for cid in self.class_ids() {
            for node in self.class_nodes(cid) {
                if let ENode::Call(func_idx, args) = node {
                    let func = &program.functions[*func_idx];
                    match &func.body {
                        FuncBody::Expr(expr) => {
                            let mut env = HashMap::new();
                            for ((pname, _), &aid) in func.params.iter().zip(args) {
                                env.insert(pname.clone(), self.find_immut(aid));
                            }
                            if let Some(found) = self.find_stuck_in_expr(expr, &env) {
                                return Some(found);
                            }
                        }
                        FuncBody::Fold {
                            scrutinee,
                            data_idx,
                            ..
                        } => {
                            let arg_root = self.find_immut(args[*scrutinee]);
                            let has_ctor = self
                                .class_nodes(arg_root)
                                .iter()
                                .any(|n| matches!(n, ENode::Ctor(..)));
                            if !has_ctor {
                                return Some((arg_root, *data_idx));
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        None
    }

    fn find_stuck_in_expr(
        &self,
        expr: &Expr,
        env: &HashMap<String, Id>,
    ) -> Option<(Id, usize)> {
        let Expr::Match {
            scrutinee,
            data_idx,
            arms,
            ..
        } = expr
        else {
            return None;
        };
        let Expr::Var(vname) = scrutinee.as_ref() else {
            return None;
        };
        let &scrut_id = env.get(vname)?;
        let scrut_root = self.find_immut(scrut_id);
        let nodes = self.class_nodes(scrut_root);
        let mut found_ctor = false;
        for node in nodes {
            if let ENode::Ctor(d, c, fields) = node {
                found_ctor = true;
                for arm in arms {
                    match &arm.pattern {
                        Pattern::Ctor {
                            data_idx: pd,
                            ctor_idx: pc,
                            bindings,
                        } if pd == d && pc == c => {
                            let mut arm_env = env.clone();
                            for (b, &fid) in bindings.iter().zip(fields) {
                                if b != "_" {
                                    arm_env.insert(b.clone(), self.find_immut(fid));
                                }
                            }
                            if let Some(inner) = self.find_stuck_in_expr(&arm.body, &arm_env) {
                                return Some(inner);
                            }
                            break;
                        }
                        Pattern::Wildcard => {
                            if let Some(inner) = self.find_stuck_in_expr(&arm.body, env) {
                                return Some(inner);
                            }
                            break;
                        }
                        _ => {}
                    }
                }
            }
        }
        if !found_ctor {
            Some((scrut_root, *data_idx))
        } else {
            None
        }
    }

    /// Extracts a concrete AST `Expr` representative for e-class `id` (used to emit explicit
    /// `IfSplit` / `DataSplit` conditions into kernel-checked `ProofTerm`s).
    pub fn extract_expr(&self, id: Id) -> Option<Expr> {
        let mut visiting = HashSet::new();
        self.extract_expr_inner(id, &mut visiting, 10)
    }

    fn extract_expr_inner(&self, id: Id, visiting: &mut HashSet<Id>, depth: usize) -> Option<Expr> {
        let root = self.find_immut(id);
        if depth == 0 || !visiting.insert(root) {
            return None;
        }
        let nodes = self.class_nodes(root);
        // Prefer leaf/atomic nodes first (Int, Bool, Var, FuncRef) for compact readable proof terms.
        for node in nodes {
            match node {
                ENode::Int(k) => {
                    visiting.remove(&root);
                    return Some(Expr::Int(*k));
                }
                ENode::Bool(b) => {
                    visiting.remove(&root);
                    return Some(Expr::Bool(*b));
                }
                ENode::Var(v) => {
                    visiting.remove(&root);
                    return Some(Expr::Var(v.clone()));
                }
                ENode::FuncRef(f) => {
                    visiting.remove(&root);
                    return Some(Expr::FuncRef(*f));
                }
                _ => {}
            }
        }
        for node in nodes {
            let res = match node {
                ENode::Ctor(d, c, args) => {
                    let mut out = Vec::with_capacity(args.len());
                    let mut ok = true;
                    for &a in args {
                        if let Some(e) = self.extract_expr_inner(a, visiting, depth - 1) {
                            out.push(e);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    ok.then(|| Expr::Ctor {
                        data_idx: *d,
                        ctor_idx: *c,
                        type_args: Vec::new(),
                        args: out,
                    })
                }
                ENode::Call(f, args) => {
                    let mut out = Vec::with_capacity(args.len());
                    let mut ok = true;
                    for &a in args {
                        if let Some(e) = self.extract_expr_inner(a, visiting, depth - 1) {
                            out.push(e);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    ok.then(|| Expr::Call {
                        func_idx: *f,
                        type_args: Vec::new(),
                        args: out,
                    })
                }
                ENode::Apply(callee, args) => {
                    if let Some(ce) = self.extract_expr_inner(*callee, visiting, depth - 1) {
                        let mut out = Vec::with_capacity(args.len());
                        let mut ok = true;
                        for &a in args {
                            if let Some(e) = self.extract_expr_inner(a, visiting, depth - 1) {
                                out.push(e);
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        ok.then(|| Expr::Apply {
                            callee: Box::new(ce),
                            args: out,
                        })
                    } else {
                        None
                    }
                }
                ENode::BinOp(op, a, b) => {
                    match (
                        self.extract_expr_inner(*a, visiting, depth - 1),
                        self.extract_expr_inner(*b, visiting, depth - 1),
                    ) {
                        (Some(ea), Some(eb)) => Some(Expr::BinOp(*op, Box::new(ea), Box::new(eb))),
                        _ => None,
                    }
                }
                ENode::UnOp(op, a) => self
                    .extract_expr_inner(*a, visiting, depth - 1)
                    .map(|ea| Expr::UnOp(*op, Box::new(ea))),
                ENode::If(c, t, e) => {
                    match (
                        self.extract_expr_inner(*c, visiting, depth - 1),
                        self.extract_expr_inner(*t, visiting, depth - 1),
                        self.extract_expr_inner(*e, visiting, depth - 1),
                    ) {
                        (Some(ec), Some(et), Some(ee)) => Some(Expr::If {
                            cond: Box::new(ec),
                            then_br: Box::new(et),
                            else_br: Box::new(ee),
                        }),
                        _ => None,
                    }
                }
                ENode::Closure(cl_idx) => {
                    let closure = &self.closures[*cl_idx];
                    let mut sub_body = closure.body.clone();
                    let mut ok = true;
                    for (k, &vid) in &closure.env {
                        if let Some(ve) = self.extract_expr_inner(vid, visiting, depth - 1) {
                            sub_body = super::prover::subst_var_pub(&sub_body, k, &ve);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    ok.then(|| Expr::Lambda {
                        single_use: closure.single_use,
                        params: closure.params.clone(),
                        ret_ty: closure.ret_ty,
                        body: Box::new(sub_body),
                    })
                }
                _ => None,
            };
            if let Some(e) = res {
                visiting.remove(&root);
                return Some(e);
            }
        }
        visiting.remove(&root);
        None
    }
}

fn encode_rel_formula(va: usize, op: GoalOp, vb: usize) -> Formula {
    match op {
        GoalOp::Eq => eq_terms(vec![(va, 1), (vb, -1)], 0),
        GoalOp::Ne => Formula::or(vec![
            Formula::atom(LinLe::from_terms(
                vec![(va, BigInt::one()), (vb, BigInt::from_i64(-1))],
                BigInt::from_i64(-1),
            )),
            Formula::atom(LinLe::from_terms(
                vec![(vb, BigInt::one()), (va, BigInt::from_i64(-1))],
                BigInt::from_i64(-1),
            )),
        ]),
        GoalOp::Lt => Formula::atom(LinLe::from_terms(
            vec![(va, BigInt::one()), (vb, BigInt::from_i64(-1))],
            BigInt::from_i64(-1),
        )),
        GoalOp::Le => Formula::atom(LinLe::from_terms(
            vec![(va, BigInt::one()), (vb, BigInt::from_i64(-1))],
            BigInt::zero(),
        )),
        GoalOp::Gt => Formula::atom(LinLe::from_terms(
            vec![(vb, BigInt::one()), (va, BigInt::from_i64(-1))],
            BigInt::from_i64(-1),
        )),
        GoalOp::Ge => Formula::atom(LinLe::from_terms(
            vec![(vb, BigInt::one()), (va, BigInt::from_i64(-1))],
            BigInt::zero(),
        )),
    }
}

fn eq_terms(terms: Vec<(usize, i64)>, rhs: i64) -> Formula {
    let pos: Vec<(usize, BigInt)> = terms
        .iter()
        .map(|&(v, c)| (v, BigInt::from_i64(c)))
        .collect();
    let neg: Vec<(usize, BigInt)> = terms
        .iter()
        .map(|&(v, c)| (v, BigInt::from_i64(-c)))
        .collect();
    Formula::and(vec![
        Formula::atom(LinLe::from_terms(pos, BigInt::from_i64(rhs))),
        Formula::atom(LinLe::from_terms(neg, BigInt::from_i64(-rhs))),
    ])
}

fn node_children(node: &ENode) -> Vec<Id> {
    match node {
        ENode::Int(_) | ENode::Bool(_) | ENode::Var(_) | ENode::FuncRef(_) | ENode::Closure(_) => {
            Vec::new()
        }
        ENode::Ctor(_, _, args) | ENode::Call(_, args) => args.clone(),
        ENode::Apply(c, args) => {
            let mut v = Vec::with_capacity(1 + args.len());
            v.push(*c);
            v.extend_from_slice(args);
            v
        }
        ENode::BinOp(_, a, b) => vec![*a, *b],
        ENode::UnOp(_, a) => vec![*a],
        ENode::If(c, t, e) => vec![*c, *t, *e],
    }
}
