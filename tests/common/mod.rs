use std::fs;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static NEXT_FILE: AtomicUsize = AtomicUsize::new(0);

pub fn bean(command: &[&str], source: &str, options: &[&str]) -> Output {
    let path = std::env::temp_dir().join(format!(
        "bean-cli-{}-{}.bean",
        std::process::id(),
        NEXT_FILE.fetch_add(1, Ordering::Relaxed)
    ));
    fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_bean"))
        .env("PATH", "")
        .args(command)
        .arg(&path)
        .args(options)
        .output()
        .unwrap();
    fs::remove_file(path).unwrap();
    output
}
