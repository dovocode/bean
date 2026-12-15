//! Lower enabledness to a state predicate shared by checking, proving and emission.
use super::*;

fn guards(action: &Action) -> BoolExpr {
    action
        .guards
        .iter()
        .cloned()
        .reduce(|a, b| BoolExpr::And(Box::new(a), Box::new(b)))
        .unwrap_or(BoolExpr::Literal(true))
}

// All right-hand sides read the same old state. Never substitute into an update twice.
fn after(action: &Action, field: usize) -> IntExpr {
    let old = IntExpr::Field(field);
    let Some(update) = action.updates.iter().find(|u| u.field == field) else {
        return old;
    };
    let value = update.value.clone();
    match update.kind {
        UpdateKind::Set => value,
        UpdateKind::Increase => IntExpr::Add(Box::new(old), Box::new(value)),
        UpdateKind::Decrease => IntExpr::Sub(Box::new(old), Box::new(value)),
    }
}

impl ExprParser<'_> {
    fn rule_name(&mut self) -> Result<String, String> {
        let start = self.pos;
        while matches!(self.peek(), Some(Token::Word(_) | Token::Int(_))) {
            self.next_tok();
        }
        let name = format_tokens(&self.tokens[start..self.pos]);
        if !self.ctx.rule_names.contains(&name) {
            return Err(format!("line {}: unknown rule '{name}'. Use enabled after all rules with a name without group bindings", self.line_no));
        }
        Ok(name)
    }

    pub(super) fn parse_enabled(&mut self) -> Result<BoolExpr, String> {
        self.require_state()?;
        self.pos += 2;
        let first = self.rule_name()?;
        let second = if matches!(self.peek(), Some(Token::Comma)) {
            self.next_tok();
            Some(self.rule_name()?)
        } else {
            None
        };
        if !matches!(self.next_tok(), Some(Token::RParen)) {
            return Err(format!(
                "line {}: expected enabled(rule) or enabled(first, second)",
                self.line_no
            ));
        }
        let any = |name: &str, then: Option<&BoolExpr>| {
            self.ctx
                .rules
                .iter()
                .filter(|a| a.name == name)
                .map(|action| {
                    let ready = guards(action);
                    match then {
                        None => ready,
                        Some(next) => BoolExpr::And(
                            Box::new(ready),
                            Box::new(next.map_fields(&|field| after(action, field))),
                        ),
                    }
                })
                .reduce(|a, b| BoolExpr::Or(Box::new(a), Box::new(b)))
                .unwrap_or(BoolExpr::Literal(false))
        };
        let next = second.map(|name| any(&name, None));
        Ok(any(&first, next.as_ref()))
    }
}
