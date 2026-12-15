//! An append-only journal of completed BFS layers. Treat saved data as untrusted.
//! Replay the prefix against today's rules and recompute liveness on the full graph.
use super::{Graph, Model};
use std::fs::File;
use std::io::{BufRead, BufReader, Read, Write};

#[derive(Default)]
pub struct Options {
    save: Option<String>,
    resume: Option<String>,
    pause: Option<usize>,
}

impl Options {
    pub fn active(&self) -> bool {
        self.save.is_some() || self.resume.is_some() || self.pause.is_some()
    }

    pub fn set(&mut self, flag: &str, value: &str) -> Result<(), String> {
        match flag {
            "--checkpoint" if self.save.is_none() => self.save = Some(value.into()),
            "--resume" if self.resume.is_none() => self.resume = Some(value.into()),
            "--pause-after" if self.pause.is_none() => {
                self.pause = Some(
                    value
                        .parse()
                        .ok()
                        .filter(|n| *n > 0)
                        .ok_or("--pause-after needs a positive layer count")?,
                );
            }
            _ => return Err(format!("duplicate option {flag}")),
        }
        Ok(())
    }
}

pub(super) struct Journal {
    previous: Option<BufReader<File>>,
    output: Option<File>,
    restored: usize,
    remaining: Option<usize>,
}

fn error(e: std::io::Error) -> String {
    format!("checkpoint: {e}")
}

impl Journal {
    pub(super) fn open(
        options: &Options,
        model: &Model,
        params: &[i32],
    ) -> Result<Option<Self>, String> {
        if !options.active() {
            return Ok(None);
        }
        if options.pause.is_some() && options.save.is_none() {
            return Err("--pause-after requires --checkpoint NEW_FILE".into());
        }
        let header = format!("Bean BFS 1 {params:?} {model:?}\n");
        let mut previous = None;
        if let Some(path) = &options.resume {
            let mut reader = BufReader::new(File::open(path).map_err(error)?);
            let mut stored = String::new();
            reader
                .by_ref()
                .take(header.len() as u64 + 1)
                .read_line(&mut stored)
                .map_err(error)?;
            if stored != header {
                return Err("checkpoint does not match this model, claims or parameters".into());
            }
            previous = Some(reader);
        }
        let mut output = None;
        if let Some(path) = &options.save {
            let mut file = File::create_new(path).map_err(error)?;
            file.write_all(header.as_bytes()).map_err(error)?;
            output = Some(file);
        }
        Ok(Some(Self {
            previous,
            output,
            restored: 0,
            remaining: options.pause,
        }))
    }

    fn next_record(&mut self, max: usize) -> Result<Option<String>, String> {
        let Some(reader) = self.previous.as_mut() else {
            return Ok(None);
        };
        let mut line = String::new();
        reader
            .by_ref()
            .take(max as u64 + 1)
            .read_line(&mut line)
            .map_err(error)?;
        if line.len() > max {
            return Err("invalid checkpoint: oversized layer".into());
        }
        if line.ends_with('\n') {
            return Ok(Some(line));
        }
        // A killed writer may have left an incomplete final layer.
        if self.restored == 0 {
            return Err("checkpoint has no complete layers".into());
        }
        eprintln!(
            "Replayed {} checked layers. Resuming exploration.",
            self.restored
        );
        self.previous = None;
        Ok(None)
    }

    pub(super) fn record(&mut self, graph: &Graph, start: usize, end: usize) -> Result<(), String> {
        let layer = format!(
            "{start} {end} {:?} {:?}\n",
            &graph.edges[start..end],
            &graph.states[end..]
        );
        let replaying = if let Some(saved) = self.next_record(layer.len())? {
            if saved != layer {
                return Err(format!("invalid checkpoint at layer {}", self.restored + 1));
            }
            self.restored += 1;
            true
        } else {
            false
        };
        if let Some(file) = &mut self.output {
            file.write_all(layer.as_bytes()).map_err(error)?;
        }
        if !replaying && end < graph.states.len() {
            if let Some(count) = &mut self.remaining {
                *count -= 1;
                if *count == 0 {
                    return Err(format!(
                        "inconclusive: paused after expanding {end} states. Continue with --resume"
                    ));
                }
            }
        }
        Ok(())
    }

    pub(super) fn finish(mut self) -> Result<(), String> {
        if self.next_record(0)?.is_some() {
            return Err("checkpoint has extra layers".into());
        }
        Ok(())
    }
}
