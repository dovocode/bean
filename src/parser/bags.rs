//! Lower bags to one integer count per member. All right-hand sides read the
//! original counts, including when a collection is also the destination.
use super::*;

impl SetDef {
    pub(super) fn element(
        &self,
        value: TypedVal,
        line: usize,
        ctx: &ParseCtx,
    ) -> Result<(IntExpr, i32), String> {
        let (expr, offset) = match self.domain {
            SetDomain::Range(n) => match value {
                TypedVal::Int(x) => (x.simplify(), 1),
                _ => {
                    return Err(format!(
                        "line {line}: '{}' expects integers in 1..{n}",
                        self.name
                    ))
                }
            },
            SetDomain::Enum(id) => (value.resolve_as_enum(id, line, ctx)?.simplify(), 0),
        };
        if let IntExpr::Literal(v) = expr {
            if v < offset || (v - offset) as usize >= self.fields.len() {
                return Err(format!(
                    "line {line}: element '{v}' is out of range for set or bag '{}'",
                    self.name
                ));
            }
        }
        Ok((expr, offset))
    }

    pub(super) fn change(&self, field: usize, add: bool) -> IntExpr {
        if !self.bag {
            return IntExpr::Literal(i32::from(add));
        }
        let count = IntExpr::Field(field);
        if add {
            IntExpr::Add(Box::new(count), Box::new(IntExpr::Literal(1)))
        } else {
            difference(count, IntExpr::Literal(1))
        }
    }

    fn same_domain(&self, other: &Self, line: usize) -> Result<(), String> {
        if self.domain != other.domain {
            return Err(format!(
                "line {line}: '{}' and '{}' need the same element type",
                self.name, other.name
            ));
        }
        Ok(())
    }
}

fn difference(a: IntExpr, b: IntExpr) -> IntExpr {
    IntExpr::If {
        cond: Box::new(BoolExpr::Compare {
            left: a.clone(),
            op: Comparison::Gt,
            right: b.clone(),
        }),
        then_expr: Box::new(IntExpr::Sub(Box::new(a), Box::new(b))),
        else_expr: Box::new(IntExpr::Literal(0)),
    }
}

fn collection<'a>(ctx: &'a ParseCtx, name: &str, line: usize) -> Result<&'a SetDef, String> {
    ctx.set_names
        .get(name.trim())
        .map(|&id| &ctx.sets[id])
        .ok_or_else(|| format!("line {line}: unknown set or bag '{name}'"))
}

pub(super) fn update(line: &str, no: usize, ctx: &ParseCtx) -> Result<Vec<Update>, String> {
    let (verb, rest) = line
        .split_once(' ')
        .ok_or_else(|| format!("line {no}: missing collection"))?;
    let (source, target) = rest
        .split_once(" into ")
        .ok_or_else(|| format!("line {no}: expected 'into' and a destination"))?;
    let (target, mapping) = target
        .split_once(" using ")
        .map_or((target, None), |(name, list)| (name, Some(list)));
    let dest = collection(ctx, target, no)?;
    let mut values = Vec::new();
    if verb == "map" {
        let src = collection(ctx, source, no)?;
        let outputs: Vec<_> = mapping
            .ok_or_else(|| format!("line {no}: list one destination per member after 'using'"))?
            .split(',')
            .collect();
        if outputs.len() != src.fields.len() || !dest.bag {
            return Err(format!(
                "line {no}: mapping needs a destination bag and one output per source member"
            ));
        }
        values.resize(dest.fields.len(), IntExpr::Literal(0));
        for (&field, output) in src.fields.iter().zip(outputs) {
            let tokens = tokenize(output.trim(), no)?;
            let env = HashMap::new();
            let mut parser = ExprParser::new(&tokens, no, ctx, &env, false, true);
            let (expr, offset) = dest.element(parser.parse_int_expr()?, no, ctx)?;
            parser.expect_end()?;
            let IntExpr::Literal(n) = expr else {
                return Err(format!(
                    "line {no}: mapping needs fixed destination members"
                ));
            };
            let value = &mut values[(n - offset) as usize];
            *value =
                IntExpr::Add(Box::new(value.clone()), Box::new(IntExpr::Field(field))).simplify();
        }
    } else {
        if mapping.is_some() {
            return Err(format!("line {no}: only 'map' accepts 'using'"));
        }
        let (a, b) = match verb {
            "combine" => source.split_once(" and ").map(|(a, b)| (a, Some(b))),
            "subtract" => source.split_once(" from ").map(|(b, a)| (a, Some(b))),
            "copy" => Some((source, None)),
            _ => None,
        }
        .ok_or_else(|| {
            format!("line {no}: expected 'combine A and B into C' or 'subtract B from A into C'")
        })?;
        let left = collection(ctx, a, no)?;
        left.same_domain(dest, no)?;
        let right = b.map(|name| collection(ctx, name, no)).transpose()?;
        if let Some(other) = right {
            other.same_domain(dest, no)?;
            if !dest.bag {
                return Err(format!("line {no}: '{verb}' requires a destination bag"));
            }
        }
        for (i, &field) in left.fields.iter().enumerate() {
            let x = IntExpr::Field(field);
            let value = if let Some(other) = right {
                let y = IntExpr::Field(other.fields[i]);
                if verb == "combine" {
                    IntExpr::Add(Box::new(x), Box::new(y))
                } else {
                    difference(x, y)
                }
            } else if left.bag && !dest.bag {
                IntExpr::If {
                    cond: Box::new(BoolExpr::Compare {
                        left: x,
                        op: Comparison::Gt,
                        right: IntExpr::Literal(0),
                    }),
                    then_expr: Box::new(IntExpr::Literal(1)),
                    else_expr: Box::new(IntExpr::Literal(0)),
                }
            } else {
                x
            };
            values.push(value);
        }
    }
    Ok(dest
        .fields
        .iter()
        .zip(values)
        .map(|(&field, value)| Update {
            field,
            kind: UpdateKind::Set,
            value,
        })
        .collect())
}

impl ExprParser<'_> {
    pub(super) fn require_state(&self) -> Result<(), String> {
        if self.params_only {
            return Err(format!(
                "line {}: cannot read state in an initial value or parameter assumption",
                self.line_no
            ));
        }
        Ok(())
    }

    fn collection_name(&mut self) -> String {
        let mut words = Vec::new();
        while let Some(Token::Word(w)) = self.peek() {
            if EXPR_STOP_WORDS.contains(&w.as_str()) {
                break;
            }
            words.push(w.as_str());
            self.next_tok();
        }
        words.join(" ")
    }

    pub(super) fn copies(&mut self) -> Result<TypedVal, String> {
        self.require_state()?;
        self.pos += 2;
        let elem = self.parse_int_expr()?;
        if !self.next_tok().is_some_and(|t| t.is_word("in")) {
            return Err(format!(
                "line {}: expected 'copies of ITEM in BAG'",
                self.line_no
            ));
        }
        let name = self.collection_name();
        let bag = collection(self.ctx, &name, self.line_no)?;
        let (expr, offset) = bag.element(elem, self.line_no, self.ctx)?;
        if let IntExpr::Literal(n) = expr {
            return Ok(TypedVal::Int(IntExpr::Field(
                bag.fields[(n - offset) as usize],
            )));
        }
        let mut result = IntExpr::Literal(0);
        for (i, &field) in bag.fields.iter().enumerate() {
            result = IntExpr::If {
                cond: Box::new(BoolExpr::Compare {
                    left: expr.clone(),
                    op: Comparison::Eq,
                    right: IntExpr::Literal(i as i32 + offset),
                }),
                then_expr: Box::new(IntExpr::Field(field)),
                else_expr: Box::new(result),
            };
        }
        Ok(TypedVal::Int(result))
    }

    pub(super) fn subbag(&mut self, idx: usize, negated: bool) -> Result<BoolExpr, String> {
        self.require_state()?;
        self.pos += 3;
        let name = self.collection_name();
        let right = collection(self.ctx, &name, self.line_no)?;
        let left = &self.ctx.sets[idx];
        left.same_domain(right, self.line_no)?;
        let mut test = BoolExpr::Literal(true);
        for (&a, &b) in left.fields.iter().zip(&right.fields) {
            let item = BoolExpr::Compare {
                left: IntExpr::Field(a),
                op: Comparison::Le,
                right: IntExpr::Field(b),
            };
            test = BoolExpr::And(Box::new(test), Box::new(item));
        }
        Ok(if negated {
            BoolExpr::Not(Box::new(test))
        } else {
            test
        })
    }
}
