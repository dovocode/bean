//! Run a WASI command in a Bean child process. The parent applies the same
//! deadline, stream limits and proof replay as for native helpers.
use std::io::Read;
use std::process::Command;
use wasmi::{Engine, Linker, Module, Store, StoreLimitsBuilder};
use wasmi_wasi::WasiCtxBuilder;

const WORKER: &str = "--wasm-worker";

pub fn command(file: &std::path::Path) -> Result<Command, String> {
    let mut child = Command::new(std::env::current_exe().map_err(|e| e.to_string())?);
    child.arg(WORKER).arg(file);
    Ok(child)
}

pub fn worker(args: &[String]) -> Option<Result<(), String>> {
    let [flag, file] = args else { return None };
    (flag == WORKER).then(|| run(file).map_err(|e| format!("WASI helper '{file}': {e}")))
}

fn run(file: &str) -> Result<(), Box<dyn std::error::Error>> {
    const MAX_MODULE: u64 = 16 * 1024 * 1024;
    let mut bytes = Vec::new();
    std::fs::File::open(file)?
        .take(MAX_MODULE + 1)
        .read_to_end(&mut bytes)?;
    if bytes.len() as u64 > MAX_MODULE {
        return Err("module exceeds 16 MiB".into());
    }
    let engine = Engine::default();
    let module = Module::new(&engine, bytes.as_slice())?;
    let limits = StoreLimitsBuilder::new()
        .memory_size(64 * 1024 * 1024)
        .memories(1)
        .tables(1)
        .table_elements(100_000)
        .build();
    let wasi = WasiCtxBuilder::new().arg("helper")?.inherit_stdio().build();
    let mut store = Store::new(&engine, (wasi, limits));
    store.limiter(|state| &mut state.1);
    let mut linker = Linker::new(&engine);
    wasmi_wasi::add_to_linker(&mut linker, |state: &mut (_, _)| &mut state.0)?;
    let instance = linker.instantiate_and_start(&mut store, &module)?;
    let start = instance.get_typed_func::<(), ()>(&store, "_start")?;
    match start.call(&mut store, ()) {
        Ok(()) => Ok(()),
        Err(e) if e.i32_exit_status() == Some(0) => Ok(()),
        Err(e) => Err(e.into()),
    }
}
