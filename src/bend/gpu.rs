use super::eval::{eval_parallel, Value};
use crate::lean::{
    ast::{Expr, Program, Template, Type},
    codegen,
};
use std::io;
#[cfg(target_os = "linux")]
mod egl;
#[cfg(any(unix, windows))]
mod library;
#[cfg(any(unix, windows))]
mod opencl;

#[derive(Clone, Copy)]
pub enum Backend {
    Egl,
    OpenCl,
}

impl Backend {
    pub fn select(value: Option<&str>) -> Result<Self, String> {
        match value {
            Some("egl") if !cfg!(target_os = "linux") => Err("EGL dispatch requires Linux".into()),
            Some("egl") => Ok(Self::Egl),
            Some("opencl") => Ok(Self::OpenCl),
            Some(other) => Err(format!(
                "unknown GPU backend '{other}'. Choose egl or opencl"
            )),
            None if cfg!(target_os = "linux") => Ok(Self::Egl),
            None => Ok(Self::OpenCl),
        }
    }
    fn dispatch(self, shader: &str, mode: Mode, input: &[i32]) -> Result<Vec<i32>, String> {
        match self {
            #[cfg(target_os = "linux")]
            Self::Egl => egl::dispatch(shader, mode, input),
            #[cfg(any(unix, windows))]
            Self::OpenCl => opencl::dispatch(shader, mode, input),
            #[cfg(not(target_os = "linux"))]
            _ => Err("no native compute backend for this target. Use bean emit wgsl".into()),
        }
    }
}

#[derive(Clone, Copy)]
pub enum Mode {
    Map,
    Reduce,
}

fn parse_values(text: &str) -> Result<Vec<i32>, String> {
    text.split_whitespace()
        .map(|value| {
            value
                .parse()
                .map_err(|_| format!("expected a signed 32-bit integer, got '{value}'"))
        })
        .collect()
}

// The CPU reference uses the same ordered pairwise tree as the shader.
// Checking real calls also enforces refinements and requires before dispatch.
fn reference(
    program: &Program,
    func_idx: usize,
    mode: Mode,
    input: &[i32],
) -> Result<Vec<i32>, String> {
    let call = |items: &[i32]| {
        let args = items.iter().map(|&n| Expr::Int(i64::from(n))).collect();
        let expr = Expr::Call { func_idx, args, type_args: Vec::new() };
        let Value::Int(n) = eval_parallel(program, &expr, &Default::default())?.value else {
            return Err("GPU requires an integer result".to_string());
        };
        i32::try_from(n).map_err(|_| format!("result {n} is outside GPU's signed 32-bit range"))
    };
    match mode {
        Mode::Map => input.chunks(1).map(call).collect(),
        Mode::Reduce => {
            let mut values = input.to_vec();
            while values.len() > 1 {
                for (i, start) in (0..values.len()).step_by(2).enumerate() {
                    values[i] = if start + 1 == values.len() {
                        values[start]
                    } else {
                        call(&values[start..start + 2])?
                    };
                }
                values.truncate(values.len().div_ceil(2));
            }
            Ok(values)
        }
    }
}

pub fn run(program: &Program, mode: Mode, name: &str, backend: Backend) -> Result<(), String> {
    let arity = match mode {
        Mode::Map => 1,
        Mode::Reduce => 2,
    };
    let (idx, func) = program
        .functions
        .iter()
        .enumerate()
        .find(|(_, f)| f.name == name && f.template == Template::Source(0))
        .ok_or_else(|| format!("unknown function '{name}'"))?;
    let shader = match backend {
        Backend::Egl => codegen::generate_glsl(program, idx)?,
        Backend::OpenCl => codegen::generate_opencl(program, idx)?,
    };
    if func.ret_ty != Type::Int
        || func.params.len() != arity
        || !func.params.iter().all(|(_, ty)| *ty == Type::Int)
    {
        return Err(format!("'{name}' needs a GPU-compatible pure function with {arity} Int inputs and an Int result"));
    }
    let input = parse_values(&io::read_to_string(io::stdin()).map_err(|e| e.to_string())?)?;
    if input.is_empty() {
        return Err("pipe one or more space-separated integers into 'bean gpu'".into());
    }
    let expected = reference(program, idx, mode, &input)?;
    let actual = backend.dispatch(&shader, mode, &input)?;
    if actual != expected {
        return Err(
            "GPU result differs from the Bean CPU result; check for 32-bit overflow".into(),
        );
    }
    println!(
        "{}",
        actual
            .iter()
            .map(i32::to_string)
            .collect::<Vec<_>>()
            .join(" ")
    );
    Ok(())
}
