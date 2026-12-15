//! Recheck a saved theory or model on each revision. Never reuse old results.
use crate::{certify, text::quote, with_imports};
use std::io::{self, BufRead, Write};
use std::sync::mpsc::{self, Receiver};

fn report(path: &str) -> Result<String, String> {
    let source = std::fs::read_to_string(path).map_err(|error| format!("{path}: {error}"))?;
    if !certify::is_theory(&source) {
        let model = crate::parser::parse_for_editor(&source)?;
        let graph = crate::check::verify_with_params(&model, crate::DEFAULT_LIMIT, &[])?;
        let transitions: usize = graph.edges.iter().map(Vec::len).sum();
        return Ok(format!(
            r#"{{"file":{},"model":{},"states":{},"transitions":{transitions}}}"#,
            quote(path), quote(&model.name), graph.states.len()
        ));
    }
    let mut options = certify::TheoryOptions::default();
    options.use_offline_search()?;
    with_imports(path, &source, |text, locate| {
        certify::report(text, true, &options, locate).map(|result| result.json(path))
    })
}

// New requests can arrive during proof search. Keep the latest one and
// discard the previous diagnostics before they reach the editor.
fn respond(
    requests: Receiver<Result<u64, String>>,
    mut check: impl FnMut() -> Result<String, String>,
    mut out: impl Write,
) -> Result<(), String> {
    let mut pending = requests.recv().ok();
    while let Some(request) = pending {
        let revision = request?;
        let result = check();
        pending = requests.try_iter().last();
        if pending.is_some() {
            continue;
        }
        let fields = match result {
            Ok(report) => format!(r#""report":{report}"#),
            Err(error) => format!(r#""error":{}"#, quote(&error)),
        };
        writeln!(out, r#"{{"revision":{revision},{fields}}}"#)
            .and_then(|_| out.flush())
            .map_err(|err| err.to_string())?;
        pending = requests.recv().ok();
    }
    Ok(())
}

pub(super) fn serve(path: &str) -> Result<(), String> {
    let (send, requests) = mpsc::sync_channel(16);
    std::thread::spawn(move || {
        let mut last = 0;
        for line in io::stdin().lock().lines() {
            let revision = line.map_err(|e| e.to_string()).and_then(|line| {
                line.trim()
                    .parse::<u64>()
                    .ok()
                    .filter(|&n| n > last && n <= (1 << 53) - 1)
                    .ok_or_else(|| "send an increasing positive safe integer per line".to_string())
            });
            match revision {
                Ok(n) => last = n,
                Err(_) => {
                    let _ = send.send(revision);
                    return;
                }
            }
            if send.send(revision).is_err() {
                return;
            }
        }
    });
    respond(requests, || report(path), io::stdout().lock())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn edits_during_a_check_discard_stale_results() {
        let (send, requests) = mpsc::channel();
        send.send(Ok(1)).unwrap();
        let mut first = Some(send);
        let mut out = Vec::new();
        respond(
            requests,
            || {
                if let Some(send) = first.take() {
                    send.send(Ok(2)).unwrap();
                    send.send(Ok(3)).unwrap();
                    return Err("stale error".into());
                }
                Ok("{}".into())
            },
            &mut out,
        )
        .unwrap();
        assert_eq!(
            String::from_utf8(out).unwrap().trim(),
            r#"{"revision":3,"report":{}}"#
        );
    }
}
