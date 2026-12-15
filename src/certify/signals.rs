use super::{identifier, Line};
use crate::{liveness::signal_witness, parser::signal_formula};

pub(super) fn verify(lines: &[Line<'_>], budget: usize, show: bool) -> Result<(), String> {
    let mut signals = vec![];
    let mut assumptions = vec![];
    let mut claims = vec![];
    for line in lines {
        let (kind, text) = line
            .after(2, "")?
            .split_once(' ')
            .ok_or_else(|| format!("line {}: expected signal, assume or prove", line.number))?;
        match kind {
            "signal" => {
                identifier(text).map_err(|e| format!("line {}: {e}", line.number))?;
                if signals.contains(&text)
                    || matches!(
                        text,
                        "and"
                            | "or"
                            | "not"
                            | "always"
                            | "eventually"
                            | "next"
                            | "implies"
                            | "until"
                            | "unless"
                            | "releases"
                            | "true"
                            | "false"
                            | "every"
                            | "some"
                            | "any"
                    )
                {
                    return Err(format!(
                        "line {}: duplicate or reserved signal '{text}'",
                        line.number
                    ));
                }
                signals.push(text);
            }
            "assume" | "prove" => {
                let formula = signal_formula(text, line.number, &signals)?;
                if kind == "assume" {
                    if !claims.is_empty() {
                        return Err("put all assumptions before the first claim".into());
                    }
                    assumptions.push(formula);
                } else {
                    claims.push((line.number, text, formula));
                }
            }
            _ => {
                return Err(format!(
                    "line {}: expected signal, assume or prove",
                    line.number
                ))
            }
        }
    }
    if claims.is_empty() {
        return Err("add a 'prove' line to check".into());
    }
    if !assumptions.is_empty() && signal_witness(&signals, &assumptions, None, budget)?.is_none() {
        return Err("inconsistent assumptions: no infinite run satisfies them".into());
    }
    for (line, text, claim) in &claims {
        let counterexample = signal_witness(&signals, &assumptions, Some(claim), budget)
            .map_err(|e| format!("line {line}: {e}"))?;
        if let Some(trace) = counterexample {
            return Err(format!(
                "line {line}: '{text}' fails on this infinite run\n{trace}"
            ));
        }
    }
    let noun = if claims.len() == 1 { "claim" } else { "claims" };
    println!("ALL PROOFS CHECK ({} temporal {noun} over all infinite signal sequences satisfying the assumptions)", claims.len());
    if show {
        for (_, text, _) in claims {
            println!("  proved {text}");
        }
    }
    Ok(())
}
