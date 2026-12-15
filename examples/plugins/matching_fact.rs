//! Suggest the first local fact whose type exactly matches the current goal.
use std::io::{self, Read};

fn main() -> io::Result<()> {
    let mut request = String::new();
    io::stdin().read_to_string(&mut request)?;
    let mut lines = request.lines();
    let target = lines.next_back().and_then(|line| line.strip_prefix("⊢ "));
    for line in lines {
        if let Some((name, ty)) = line.trim_start().split_once(" : ") {
            if Some(ty) == target {
                println!("use {name}");
                break;
            }
        }
    }
    Ok(())
}
