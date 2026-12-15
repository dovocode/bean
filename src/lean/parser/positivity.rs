//! An inductive value must not contain a callback that can consume that
//! same type. Follow both forward references and generic wrappers.
use super::{BuildCtx, HashSet, Type};

pub(super) fn check(ctx: &BuildCtx) -> Result<(), String> {
    if ctx.fn_types.is_empty() {
        return Ok(());
    }

    // Learn which generic parameters are used as callback inputs, including
    // through other wrappers. A callback input stays negative at any depth.
    let mut inputs = HashSet::new();
    let mut edges = vec![Vec::new(); ctx.types.len()];
    loop {
        let before = inputs.len();
        for (i, data) in ctx.types.iter().enumerate() {
            edges[i].clear();
            let mut fields: Vec<_> = data
                .constructors
                .iter()
                .flat_map(|ctor| &ctor.fields)
                .map(|&(_, ty)| (ty, false))
                .collect();
            while let Some((ty, input)) = fields.pop() {
                match ty {
                    Type::Int | Type::Bool => {}
                    Type::TypeVar(v) => {
                        if input {
                            inputs.insert((i, v));
                        }
                    }
                    Type::Fn(f) | Type::OnceFn(f) => {
                        let (args, ret) = &ctx.fn_types[f];
                        fields.push((*ret, input));
                        fields.extend(args.iter().map(|&arg| (arg, true)));
                    }
                    Type::Data(d) => edges[i].push((d, input)),
                    Type::App(a) => {
                        let (d, args) = &ctx.type_apps[a];
                        edges[i].push((*d, input));
                        for (&v, &arg) in ctx.types[*d].type_params.iter().zip(args) {
                            fields.push((arg, input || inputs.contains(&(*d, v))));
                        }
                    }
                }
            }
        }
        if before == inputs.len() {
            break;
        }
    }

    // Only cycles through a callback input violate strict positivity.
    for (owner, fields) in edges.iter().enumerate() {
        for &(arg, input) in fields {
            if !input {
                continue;
            }
            let mut seen = HashSet::new();
            let mut pending = vec![arg];
            while let Some(next) = pending.pop() {
                if next == owner {
                    return Err(format!(
                        "enum '{}' uses '{}' as a callback input, creating a recursive cycle. A callback may return the recursive type but cannot take it as input",
                        ctx.types[owner].name, ctx.types[arg].name
                    ));
                }
                if seen.insert(next) {
                    pending.extend(edges[next].iter().map(|&(d, _)| d));
                }
            }
        }
    }
    Ok(())
}
