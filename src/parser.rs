mod bags;
mod enabled;
mod process;
use std::collections::{HashMap, HashSet};

use crate::model::{
    Action, BoolExpr, Claim, ClaimKind, Comparison, EnumType, Fairness, Field, FieldType, IntExpr,
    Model, Param, RefinementMapExpr, Temporal, TemporalTest, Update, UpdateKind,
};

const RESERVED_WORDS: &[&str] = &[
    "model", "action", "rule", "always", "when", "increase", "decrease", "set", "is", "by", "to",
    "states", "parameter", "param", "const", "define", "assume", "group", "fair", "strongly",
    "eventually", "never", "deadlocks", "unless", "step", "and", "or", "not", "implies", "true",
    "false", "if", "then", "else", "next", "count", "sum", "every", "some", "any", "of", "in",
    "where", "has", "leads", "decreases", "increases", "changes", "are", "as",
];

const EXPR_STOP_WORDS: &[&str] = &[
    "and", "or", "not", "implies", "true", "false", "if", "then", "else", "next", "count", "sum",
    "every", "some", "any", "of", "in", "where", "has", "when", "leads", "to", "never",
    "decreases", "increases", "changes", "unless", "by", "is",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Section {
    Header,
    Declarations,
    Body,
}

#[derive(Debug, Clone)]
enum Symbol {
    Field(usize, FieldType),
    Const(i32),
    Param(usize),
}

#[derive(Debug, Clone)]
struct GroupDef {
    name: String,
    members: Vec<GroupMember>,
    symmetric: bool,
    /// Field names belonging to each member -> per-member concrete field indices
    field_names: Vec<String>,
    /// Map from member field local name -> Vec<concrete field idx> (aligned with `members`)
    field_map: HashMap<String, Vec<usize>>,
}

#[derive(Debug, Clone)]
struct GroupMember {
    label: String,
    id: i32,
}

#[derive(Debug, Clone)]
struct Binding {
    group_idx: usize,
    member_idx: usize,
    member_id: i32,
    member_label: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SetDomain {
    Range(usize),
    Enum(usize),
}

#[derive(Debug, Clone)]
struct SetDef {
    bag: bool,
    name: String,
    domain: SetDomain,
    fields: Vec<usize>,
}

#[derive(Debug, Clone)]
struct QueueDef {
    name: String,
    elem_ty: FieldType,
    max_element: Option<i32>,
    capacity: usize,
    len_field: usize,
    slot_fields: Vec<usize>,
}

struct ParseCtx {
    rule_lines: Vec<usize>,
    process_rules: HashMap<String, usize>,
    process_writes: HashMap<String, HashSet<usize>>,
    process_assertions: HashMap<usize, String>,
    // Populate only after the last rule so a later alternative cannot change an earlier query.
    rules: Vec<Action>,
    rule_names: HashSet<String>,
    enums: Vec<EnumType>,
    enum_names: HashMap<String, usize>,
    /// variant name -> list of (enum_idx, variant_idx)
    variants: HashMap<String, Vec<(usize, usize)>>,
    params: Vec<Param>,
    param_assumptions: Vec<BoolExpr>,
    fields: Vec<Field>,
    symbols: HashMap<String, Symbol>,
    groups: Vec<GroupDef>,
    group_names: HashMap<String, usize>,
    field_sym_group: HashMap<usize, usize>,
    sets: Vec<SetDef>,
    set_names: HashMap<String, usize>,
    queues: Vec<QueueDef>,
    queue_names: HashMap<String, usize>,
    defines: HashMap<String, Vec<Token>>,
}

impl ParseCtx {
    fn new() -> Self {
        Self {
            rule_lines: Vec::new(),
            process_rules: HashMap::new(),
            process_writes: HashMap::new(),
            process_assertions: HashMap::new(),
            rules: Vec::new(),
            rule_names: HashSet::new(),
            enums: Vec::new(),
            enum_names: HashMap::new(),
            variants: HashMap::new(),
            params: Vec::new(),
            param_assumptions: Vec::new(),
            fields: Vec::new(),
            symbols: HashMap::new(),
            groups: Vec::new(),
            group_names: HashMap::new(),
            field_sym_group: HashMap::new(),
            sets: Vec::new(),
            set_names: HashMap::new(),
            queues: Vec::new(),
            queue_names: HashMap::new(),
            defines: HashMap::new(),
        }
    }

    fn register_enum(
        &mut self,
        name: String,
        variants: Vec<String>,
        line_no: usize,
    ) -> Result<usize, String> {
        if variants.len() < 2 {
            return Err(format!(
                "line {line_no}: state type '{name}' must have at least two states"
            ));
        }
        let mut seen = HashSet::new();
        for v in &variants {
            if !seen.insert(v.clone()) {
                return Err(format!(
                    "line {line_no}: duplicate state '{v}' in state type '{name}'"
                ));
            }
            if self.symbols.contains_key(v) {
                return Err(format!(
                    "line {line_no}: state name '{v}' conflicts with an existing field, constant, or parameter"
                ));
            }
        }
        let enum_idx = self.enums.len();
        for (v_idx, v) in variants.iter().enumerate() {
            self.variants
                .entry(v.clone())
                .or_default()
                .push((enum_idx, v_idx));
        }
        self.enum_names.insert(name.clone(), enum_idx);
        self.enums.push(EnumType { name, variants });
        Ok(enum_idx)
    }

    fn check_symbol_free(&self, name: &str, line_no: usize) -> Result<(), String> {
        if self.symbols.contains_key(name) {
            return Err(format!("line {line_no}: duplicate data name '{name}'"));
        }
        if self.variants.contains_key(name) {
            return Err(format!(
                "line {line_no}: data name '{name}' conflicts with an enum state name"
            ));
        }
        if self.group_names.contains_key(name) {
            return Err(format!(
                "line {line_no}: data name '{name}' conflicts with a group name"
            ));
        }
        Ok(())
    }

    fn add_field(
        &mut self,
        name: String,
        initial: IntExpr,
        ty: FieldType,
        line_no: usize,
    ) -> Result<usize, String> {
        self.check_symbol_free(&name, line_no)?;
        let idx = self.fields.len();
        self.fields.push(Field {
            name: name.clone(),
            initial,
            ty,
        });
        self.symbols.insert(name, Symbol::Field(idx, ty));
        Ok(idx)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RuleSection {
    Default,
    GuardIf,
    ThenUpdates,
}

struct PendingAction {
    alternative: bool,
    line_no: usize,
    name: String,
    fairness: Fairness,
    binders: Vec<(String, usize)>, // (var_name, group_idx)
    rule_section: RuleSection,
    body_lines: Vec<ActionBodyItem>,
}

enum ActionBodyItem {
    Line(usize, String),
    IfBlock {
        line_no: usize,
        cond: String,
        body: Vec<(usize, String)>,
    },
}

struct PendingGroup {
    line_no: usize,
    group_idx: usize,
    named_members: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Token {
    Word(String),
    Int(i64),
    LParen,
    RParen,
    Comma,
    Dot,
    Colon,
    Plus,
    Minus,
    Star,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Arrow, // =>
}

impl Token {
    fn is_word(&self, s: &str) -> bool {
        matches!(self, Token::Word(w) if w == s)
    }
}

fn tokenize(text: &str, line_no: usize) -> Result<Vec<Token>, String> {
    let mut tokens = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0;

    while i < text.len() {
        let slice = &text[i..];
        let ch = slice.chars().next().unwrap();
        if ch.is_whitespace() {
            i += ch.len_utf8();
            continue;
        }
        if slice.starts_with("==") {
            tokens.push(Token::Eq);
            i += 2;
        } else if slice.starts_with("!=") {
            tokens.push(Token::Ne);
            i += 2;
        } else if slice.starts_with("<=") {
            tokens.push(Token::Le);
            i += 2;
        } else if slice.starts_with(">=") {
            tokens.push(Token::Ge);
            i += 2;
        } else if slice.starts_with("=>") {
            tokens.push(Token::Arrow);
            i += 2;
        } else if ch == '<' {
            tokens.push(Token::Lt);
            i += 1;
        } else if ch == '>' {
            tokens.push(Token::Gt);
            i += 1;
        } else if ch == '(' {
            tokens.push(Token::LParen);
            i += 1;
        } else if ch == ')' {
            tokens.push(Token::RParen);
            i += 1;
        } else if ch == ',' {
            tokens.push(Token::Comma);
            i += 1;
        } else if ch == '.' {
            tokens.push(Token::Dot);
            i += 1;
        } else if ch == ':' {
            tokens.push(Token::Colon);
            i += 1;
        } else if ch == '+' {
            tokens.push(Token::Plus);
            i += 1;
        } else if ch == '-' {
            tokens.push(Token::Minus);
            i += 1;
        } else if ch == '*' {
            tokens.push(Token::Star);
            i += 1;
        } else if ch == '=' {
            return Err(format!(
                "line {line_no}: unexpected '=' in predicate; use '==' for equality"
            ));
        } else if ch == '!' {
            return Err(format!(
                "line {line_no}: unexpected '!' in predicate; use '!=' for inequality"
            ));
        } else if ch.is_ascii_digit() {
            let start = i;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i < bytes.len() && (bytes[i].is_ascii_alphabetic() || bytes[i] == b'_') {
                let mut end = i;
                while end < bytes.len() && !text[end..].chars().next().unwrap().is_whitespace() {
                    end += text[end..].chars().next().unwrap().len_utf8();
                }
                return Err(format!(
                    "line {line_no}: invalid token '{}'",
                    &text[start..end]
                ));
            }
            let num_str = &text[start..i];
            let val = num_str
                .parse::<i64>()
                .map_err(|_| format!("line {line_no}: invalid signed 32-bit integer '{num_str}'"))?;
            tokens.push(Token::Int(val));
        } else if ch.is_ascii_alphabetic() {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            tokens.push(Token::Word(text[start..i].to_string()));
        } else {
            return Err(format!(
                "line {line_no}: unexpected character '{ch}'"
            ));
        }
    }
    Ok(tokens)
}

fn format_tokens(tokens: &[Token]) -> String {
    let mut out = String::new();
    for (idx, tok) in tokens.iter().enumerate() {
        let need_space = if idx == 0 {
            false
        } else {
            let prev = &tokens[idx - 1];
            !matches!(prev, Token::LParen | Token::Dot)
                && !matches!(tok, Token::RParen | Token::Comma | Token::Dot | Token::Colon)
        };
        if need_space {
            out.push(' ');
        }
        match tok {
            Token::Word(w) => out.push_str(w),
            Token::Int(n) => out.push_str(&n.to_string()),
            Token::LParen => out.push('('),
            Token::RParen => out.push(')'),
            Token::Comma => out.push(','),
            Token::Dot => out.push('.'),
            Token::Colon => out.push(':'),
            Token::Plus => out.push('+'),
            Token::Minus => out.push('-'),
            Token::Star => out.push('*'),
            Token::Eq => out.push_str("=="),
            Token::Ne => out.push_str("!="),
            Token::Lt => out.push('<'),
            Token::Le => out.push_str("<="),
            Token::Gt => out.push('>'),
            Token::Ge => out.push_str(">="),
            Token::Arrow => out.push_str("=>"),
        }
    }
    out
}

pub fn parse(source: &str) -> Result<Model, String> {
    let (model, _) = parse_with_ctx(source)?;
    Ok(model)
}

#[cfg(not(feature = "wasm"))]
pub fn parse_for_editor(source: &str) -> Result<Model, String> {
    let (mut model, ctx) = parse_with_ctx(source)?;
    for (action, line) in model.actions.iter_mut().zip(ctx.rule_lines) {
        action.name.push_str(&format!(" [line {line}]"));
    }
    Ok(model)
}

/// Parses a concrete model together with custom `--map "abs_field = conc_expr"` refinement expressions.
pub fn parse_with_refinement_maps(
    source: &str,
    abs_model: &Model,
    raw_maps: &[(String, String)],
) -> Result<(Model, HashMap<String, RefinementMapExpr>), String> {
    let (mut model, mut ctx) = parse_with_ctx(source)?;
    ctx.rules = model.actions;
    let mut parsed = HashMap::new();
    let empty_env = HashMap::new();
    for (abs_name, expr_str) in raw_maps {
        let Some(af) = abs_model.fields.iter().find(|f| f.name == *abs_name) else {
            return Err(format!(
                "--map error: abstract model '{}' has no field '{abs_name}'",
                abs_model.name
            ));
        };
        let tokens = tokenize(expr_str, 1)
            .map_err(|e| format!("--map '{abs_name} = {expr_str}': {e}"))?;
        let mut ep = ExprParser::new(&tokens, 1, &ctx, &empty_env, false, false);
        let val = ep
            .parse_int_expr()
            .map_err(|e| format!("--map '{abs_name} = {expr_str}': {e}"))?;
        ep.expect_end()
            .map_err(|e| format!("--map '{abs_name} = {expr_str}': {e}"))?;
        let mapped = match (af.ty, val) {
            (FieldType::Int, TypedVal::Int(e)) => RefinementMapExpr::Int(e.simplify()),
            (FieldType::Enum(_), TypedVal::Enum(ce, e)) => RefinementMapExpr::Enum {
                expr: e.simplify(),
                conc_enum: ce,
            },
            (FieldType::Int, _) => {
                return Err(format!(
                    "--map '{abs_name} = {expr_str}': abstract field '{abs_name}' is an integer, but mapping expression is not an integer"
                ));
            }
            (FieldType::Enum(_), _) => {
                return Err(format!(
                    "--map '{abs_name} = {expr_str}': abstract field '{abs_name}' is a state enum, but mapping expression is not a state value"
                ));
            }
        };
        parsed.insert(abs_name.clone(), mapped);
    }
    model.actions = ctx.rules;
    Ok((model, parsed))
}

fn parse_with_ctx(source: &str) -> Result<(Model, ParseCtx), String> {
    let source = source.strip_prefix('\u{feff}').unwrap_or(source);
    let mut section = Section::Header;
    let mut model_name: Option<String> = None;
    let mut ctx = ParseCtx::new();
    let mut actions: Vec<Action> = Vec::new();
    let mut additional_starts = Vec::new();
    let mut action_names: HashSet<String> = HashSet::new();
    let mut claims: Vec<Claim> = Vec::new();

    let mut current_group: Option<PendingGroup> = None;
    let mut current_action: Option<PendingAction> = None;

    // Preprocess lines: validate line breaks & indentation, and join multi-line continuations
    // for clauses ending in `:` / `with` or followed by more-indented `and`/`or`/`implies`/`when`/`leads to`.
    let mut raw_entries: Vec<(usize, usize, String)> = Vec::new();
    for (idx, raw_line) in source.lines().enumerate() {
        let line_no = idx + 1;
        if let Some(ch) = raw_line.chars().find(|&c| {
            matches!(
                c,
                '\r' | '\u{000b}' | '\u{000c}' | '\u{0085}' | '\u{2028}' | '\u{2029}'
            )
        }) {
            return Err(format!(
                "line {line_no}: unsupported line break character U+{:04X}; use LF or CRLF line endings",
                ch as u32
            ));
        }
        let without_comment = strip_comment(raw_line).trim_end();
        if without_comment.trim().is_empty() {
            continue;
        }
        let indent = count_indent(without_comment, line_no)?;
        let content = without_comment[indent..].to_string();

        if let Some((_, prev_indent, prev_text)) = raw_entries.last_mut() {
            if *prev_indent == 2 && indent > 2
                && (prev_text == "on every run" || prev_text.starts_with("on every run "))
            {
                prev_text.push(' ');
                prev_text.push_str(&content);
                continue;
            }
            let is_claim_or_guard_or_def = prev_text.starts_with("when ")
                || prev_text.starts_with("always ")
                || prev_text.starts_with("never ")
                || prev_text.starts_with("eventually ")
                || prev_text.starts_with("until ")
                || prev_text.starts_with("whenever ")
                || prev_text.starts_with("once ")
                || prev_text.starts_with("for every ")
                || prev_text.starts_with("define ")
                || prev_text.starts_with("let ")
                || prev_text.starts_with("assume ")
                || (prev_text.starts_with("if ") && !prev_text.ends_with(':'));
            let is_continuation_word = content.starts_with("and ")
                || content.starts_with("or ")
                || content.starts_with("implies ")
                || content.starts_with("=> ")
                || content.starts_with("when ")
                || content.starts_with("leads to ");
            let prev_expects_body = is_claim_or_guard_or_def
                && (prev_text.ends_with(':')
                    || prev_text.ends_with(',')
                    || prev_text.ends_with(" with"));
            if indent > *prev_indent
                && is_claim_or_guard_or_def
                && (is_continuation_word || prev_expects_body)
            {
                prev_text.push(' ');
                prev_text.push_str(&content);
                continue;
            }
        }
        raw_entries.push((line_no, indent, content));
    }

    let raw_entries = process::expand(raw_entries, &mut ctx)?;
    let last_rule = raw_entries.iter().rposition(|(_, indent, text)| {
        *indent == 2 && (strip_action_header(text).is_some() || text.starts_with("or rule "))
    });

    for (index, (line_no, indent, content_str)) in raw_entries.into_iter().enumerate() {
        let content = content_str.as_str();
        match indent {
            0 => {
                if section != Section::Header {
                    return Err(format!(
                        "line {line_no}: unexpected top-level line; only one 'model NAME' header is allowed at the start"
                    ));
                }
                let rest = strip_keyword_prefix(content, "model")
                    .ok_or_else(|| format!("line {line_no}: expected 'model NAME' at top level"))?;
                let name = parse_name(rest, line_no, "model name", false)?;
                model_name = Some(name);
                section = Section::Declarations;
            }
            2 => {
                if section == Section::Header {
                    return Err(format!(
                        "line {line_no}: expected 'model NAME' header before indented lines"
                    ));
                }
                if let Some(g) = current_group.take() {
                    finalize_group(g, &ctx)?;
                }
                if let Some(act) = current_action.take() {
                    let last = last_rule.is_some_and(|last| index > last);
                    finalize_action(act, &mut ctx, &mut actions, &mut action_names)?;
                    if last {
                        ctx.rules = std::mem::take(&mut actions);
                        ctx.rule_names = std::mem::take(&mut action_names);
                    }
                }

                let alternate_rule = content.strip_prefix("or rule ");
                if let Some(rest) = content.strip_prefix("also start with ") {
                    section = Section::Body;
                    additional_starts.push(parse_start(rest, line_no, &ctx)?);
                } else if let Some((fairness, rest)) = strip_action_header(content)
                    .or_else(|| alternate_rule.map(|name| (Fairness::None, name)))
                {
                    section = Section::Body;
                    let (name, binders) = parse_action_header(rest, line_no, &ctx)?;
                    if alternate_rule.is_some() {
                        if ctx.process_rules.get(&name).is_some_and(|&step| step != line_no) {
                            return Err(format!("line {line_no}: add choices inside process step '{name}'"));
                        }
                        if !binders.is_empty() || !action_names.contains(&name) {
                            return Err(format!("line {line_no}: 'or rule' needs an earlier rule named '{name}' without group bindings"));
                        }
                    } else if binders.is_empty() && action_names.contains(&name) {
                        return Err(format!("line {line_no}: duplicate action name '{name}'"));
                    }
                    current_action = Some(PendingAction {
                        alternative: alternate_rule.is_some(),
                        line_no,
                        name,
                        fairness,
                        binders,
                        rule_section: RuleSection::Default,
                        body_lines: Vec::new(),
                    });
                } else if let Some(rest) = strip_keyword_prefix(content, "define")
                    .or_else(|| strip_keyword_prefix(content, "let"))
                {
                    parse_define(rest, line_no, &mut ctx)?;
                } else if content == "on every run" || content.starts_with("on every run ") {
                    section = Section::Body;
                    let tokens = tokenize(&content["on every run".len()..], line_no)?;
                    claims.push(Claim {
                        label: content.to_string(),
                        kind: ClaimKind::EveryRun(model_temporal(&tokens, line_no, &ctx, &HashMap::new(), 0)?),
                    });
                } else if let Some(rest) = strip_keyword_prefix(content, "always") {
                    section = Section::Body;
                    let mut parsed = parse_always_claim(rest, line_no, &ctx)?;
                    if let Some(label) = ctx.process_assertions.get(&line_no) {
                        for claim in &mut parsed { claim.label.clone_from(label); }
                    }
                    claims.extend(parsed);
                } else if let Some(rest) = strip_keyword_prefix(content, "repeatedly") {
                    section = Section::Body;
                    claims.push(parse_always_eventually_claim(rest, line_no, &ctx, "repeatedly")?);
                } else if let Some(rest) = strip_keyword_prefix(content, "until").filter(|s| s.contains(',')) {
                    section = Section::Body;
                    let (target, before) = split_top_level_comma(rest).ok_or_else(|| {
                        format!("line {line_no}: expected 'until <event>, <condition>'")
                    })?;
                    let parse = |text| {
                        let tokens = tokenize(text, line_no)?;
                        let env = HashMap::new();
                        let mut parser = ExprParser::new(&tokens, line_no, &ctx, &env, false, false);
                        let expr = parser.parse_bool_expr()?.simplify();
                        parser.expect_end()?;
                        Ok::<_, String>(expr)
                    };
                    claims.push(Claim {
                        label: content.to_string(),
                        kind: ClaimKind::Eventually {
                            target: parse(target)?,
                            before: Some(parse(before)?),
                        },
                    });
                } else if let Some(rest) = strip_keyword_prefix(content, "eventually") {
                    section = Section::Body;
                    claims.push(parse_eventually_claim(rest, line_no, &ctx)?);
                } else if let Some(rest) = strip_keyword_prefix(content, "never") {
                    section = Section::Body;
                    claims.push(parse_never_claim(rest, line_no, &ctx)?);
                } else if let Some(rest) = strip_keyword_prefix(content, "once") {
                    section = Section::Body;
                    claims.push(parse_once_claim(rest, line_no, &ctx, &HashMap::new(), None)?);
                } else if let Some(rest) = strip_keyword_prefix(content, "whenever") {
                    section = Section::Body;
                    claims.push(parse_whenever_claim(rest, line_no, &ctx, &HashMap::new(), None)?);
                } else if let Some(rest) = strip_two_word_prefix(content, "for", "every") {
                    section = Section::Body;
                    claims.extend(parse_for_every_claim(rest, line_no, &ctx)?);
                } else if is_bare_monotone_claim(content) {
                    section = Section::Body;
                    claims.extend(parse_always_claim(content, line_no, &ctx)?);
                } else {
                    if section != Section::Declarations {
                        return Err(format!(
                            "line {line_no}: declarations must appear before actions and claims"
                        ));
                    }
                    if let Some(after_sym) = strip_keyword_prefix(content, "symmetric") {
                        let Some(rest) = strip_keyword_prefix(after_sym, "group") else {
                            return Err(format!(
                                "line {line_no}: expected 'symmetric group NAME (1..N)' or 'symmetric group NAME: m1, m2, ...'"
                            ));
                        };
                        let pending = parse_group_header(rest, line_no, &mut ctx, true)?;
                        current_group = Some(pending);
                    } else if let Some(rest) = strip_keyword_prefix(content, "group") {
                        let pending = parse_group_header(rest, line_no, &mut ctx, false)?;
                        current_group = Some(pending);
                    } else if let Some(rest) = strip_keyword_prefix(content, "set") {
                        parse_set_declaration(rest, line_no, &mut ctx, false)?;
                    } else if let Some(rest) = strip_keyword_prefix(content, "bag").filter(|s| s.contains(" of ") && !s.contains('=')) {
                        parse_set_declaration(rest, line_no, &mut ctx, true)?;
                    } else if let Some(rest) = strip_keyword_prefix(content, "queue") {
                        parse_queue_declaration(rest, line_no, &mut ctx)?;
                    } else {
                        parse_declaration(content, line_no, &mut ctx)?;
                    }
                }
            }
            4 => {
                if let Some(ref g) = current_group {
                    parse_group_field(content, line_no, g, &mut ctx)?;
                } else if let Some(ref mut act) = current_action {
                    let trimmed = content.trim();
                    if trimmed == "must run eventually" || trimmed == "eventually runs" {
                        act.fairness = Fairness::Weak;
                        act.rule_section = RuleSection::Default;
                    } else if trimmed == "must run if repeatedly possible"
                        || trimmed == "always gets a turn"
                    {
                        act.fairness = Fairness::Strong;
                        act.rule_section = RuleSection::Default;
                    } else if trimmed == "if" || trimmed == "if:" || trimmed == "only if" || trimmed == "only if:" {
                        act.rule_section = RuleSection::GuardIf;
                    } else if trimmed == "then" || trimmed == "then:" || trimmed == "do" || trimmed == "do:" {
                        promote_trailing_empty_if_to_guard(&mut act.body_lines);
                        act.rule_section = RuleSection::ThenUpdates;
                    } else if let Some(rest) = strip_keyword_prefix(trimmed, "then")
                        .or_else(|| strip_keyword_prefix(trimmed, "do"))
                    {
                        promote_trailing_empty_if_to_guard(&mut act.body_lines);
                        act.rule_section = RuleSection::ThenUpdates;
                        act.body_lines
                            .push(ActionBodyItem::Line(line_no, rest.trim().to_string()));
                    } else if let Some(cond) = strip_two_word_prefix(trimmed, "only", "if") {
                        act.rule_section = RuleSection::Default;
                        act.body_lines.push(ActionBodyItem::Line(
                            line_no,
                            format!("when {}", cond.trim()),
                        ));
                    } else if let Some(cond) = strip_keyword_prefix(trimmed, "if") {
                        act.rule_section = RuleSection::Default;
                        act.body_lines.push(ActionBodyItem::IfBlock {
                            line_no,
                            cond: cond.trim_end_matches(':').trim().to_string(),
                            body: Vec::new(),
                        });
                    } else {
                        act.rule_section = RuleSection::Default;
                        act.body_lines
                            .push(ActionBodyItem::Line(line_no, content.to_string()));
                    }
                } else {
                    return Err(format!(
                        "line {line_no}: 4-space indented line is only valid inside a 'group' or 'action' block"
                    ));
                }
            }
            6 => {
                if let Some(ref mut act) = current_action {
                    match act.rule_section {
                        RuleSection::GuardIf => {
                            let guard_line = strip_keyword_prefix(content, "when")
                                .unwrap_or(content)
                                .trim();
                            act.body_lines.push(ActionBodyItem::Line(
                                line_no,
                                format!("when {guard_line}"),
                            ));
                        }
                        RuleSection::ThenUpdates => {
                            if let Some(cond) = strip_keyword_prefix(content, "if") {
                                act.body_lines.push(ActionBodyItem::IfBlock {
                                    line_no,
                                    cond: cond.trim_end_matches(':').trim().to_string(),
                                    body: Vec::new(),
                                });
                            } else {
                                act.body_lines
                                    .push(ActionBodyItem::Line(line_no, content.to_string()));
                            }
                        }
                        RuleSection::Default => {
                            if let Some(ActionBodyItem::IfBlock { body, .. }) =
                                act.body_lines.last_mut()
                            {
                                body.push((line_no, content.to_string()));
                            } else {
                                return Err(format!(
                                    "line {line_no}: 6-space indented line is only valid inside an 'if' or 'then' block"
                                ));
                            }
                        }
                    }
                } else {
                    return Err(format!(
                        "line {line_no}: invalid indentation (6 spaces)"
                    ));
                }
            }
            8 => {
                if let Some(ref mut act) = current_action {
                    if let Some(ActionBodyItem::IfBlock { body, .. }) = act.body_lines.last_mut() {
                        body.push((line_no, content.to_string()));
                    } else {
                        return Err(format!(
                            "line {line_no}: 8-space indented line is only valid inside a nested 'if' block"
                        ));
                    }
                } else {
                    return Err(format!(
                        "line {line_no}: invalid indentation (8 spaces)"
                    ));
                }
            }
            _ => {
                return Err(format!(
                    "line {line_no}: invalid indentation ({indent} spaces); expected 0, 2, 4, 6, or 8 spaces"
                ));
            }
        }
    }

    if let Some(g) = current_group.take() {
        finalize_group(g, &ctx)?;
    }
    if let Some(act) = current_action.take() {
        finalize_action(act, &mut ctx, &mut actions, &mut action_names)?;
        ctx.rules = actions;
        ctx.rule_names = action_names;
    }

    let name = model_name.ok_or_else(|| "missing 'model NAME' header".to_string())?;
    if ctx.fields.is_empty() {
        return Err("model must declare at least one field".to_string());
    }
    if claims.is_empty() {
        return Err("model must declare at least one claim".to_string());
    }

    let mut symmetric_groups = Vec::new();
    for group in &ctx.groups {
        if !group.symmetric {
            continue;
        }
        let mut members_fields = Vec::with_capacity(group.members.len());
        for m_idx in 0..group.members.len() {
            let mut m_fields = Vec::with_capacity(group.field_names.len());
            for fname in &group.field_names {
                m_fields.push(group.field_map[fname][m_idx]);
            }
            members_fields.push(m_fields);
        }
        symmetric_groups.push(members_fields);
    }

    let model = Model {
        name,
        enums: ctx.enums.clone(),
        params: ctx.params.clone(),
        param_assumptions: ctx.param_assumptions.clone(),
        fields: ctx.fields.clone(),
        additional_starts,
        actions: std::mem::take(&mut ctx.rules),
        claims,
        symmetric_groups,
    };
    Ok((model, ctx))
}

fn finalize_group(g: PendingGroup, ctx: &ParseCtx) -> Result<(), String> {
    if ctx.groups[g.group_idx].field_names.is_empty() {
        return Err(format!(
            "line {}: group '{}' must declare at least one field",
            g.line_no, ctx.groups[g.group_idx].name
        ));
    }
    Ok(())
}

fn strip_action_header(content: &str) -> Option<(Fairness, &str)> {
    fn strip_kw(s: &str) -> Option<&str> {
        strip_keyword_prefix(s, "action").or_else(|| strip_keyword_prefix(s, "rule"))
    }
    if let Some(rest) = strip_kw(content) {
        Some((Fairness::None, rest))
    } else if let Some(rest) = strip_keyword_prefix(content, "fair") {
        strip_kw(rest).map(|r| (Fairness::Weak, r))
    } else if let Some(rest) = strip_keyword_prefix(content, "strongly") {
        let rest = strip_keyword_prefix(rest, "fair")?;
        strip_kw(rest).map(|r| (Fairness::Strong, r))
    } else {
        None
    }
}

fn parse_action_header(
    rest: &str,
    line_no: usize,
    ctx: &ParseCtx,
) -> Result<(String, Vec<(String, usize)>), String> {
    let rest = rest.trim().trim_end_matches(':').trim();
    // Support optional `(for v1, v2 in group)` suffix
    if let Some(open) = rest.rfind("(for ") {
        if rest.ends_with(')') {
            let name_part = rest[..open].trim();
            let binder_part = &rest[open + 5..rest.len() - 1];
            let name = parse_name(name_part, line_no, "action name", false)?;
            let binders = parse_binder_list(binder_part, line_no, ctx)?;
            return Ok((name, binders));
        }
    }
    let words: Vec<&str> = rest.split_whitespace().collect();
    if let Some(for_pos) = find_action_for_clause(&words, ctx) {
        let name_part = words[..for_pos].join(" ");
        let name = parse_name(&name_part, line_no, "action name", false)?;
        let binder_str = words[for_pos + 1..].join(" ");
        let binders = parse_binder_list(&binder_str, line_no, ctx)?;
        Ok((name, binders))
    } else {
        let name = parse_name(rest, line_no, "action name", false)?;
        Ok((name, Vec::new()))
    }
}

fn find_action_for_clause(words: &[&str], ctx: &ParseCtx) -> Option<usize> {
    if ctx.groups.is_empty() {
        return None;
    }
    for i in (1..words.len()).rev() {
        if words[i] == "for" {
            // Find `in <group>` somewhere after `for`
            for j in (i + 2)..words.len().saturating_sub(1) {
                if words[j] == "in" {
                    let group_candidate = words[j + 1].trim_end_matches(',');
                    if ctx.group_names.contains_key(group_candidate) {
                        return Some(i);
                    }
                }
            }
        }
    }
    None
}

fn parse_binder_list(
    text: &str,
    line_no: usize,
    ctx: &ParseCtx,
) -> Result<Vec<(String, usize)>, String> {
    // Supports BOTH `a in nodes, b in nodes` AND shorthand `a, b in nodes`!
    let mut binders = Vec::new();
    let mut seen_vars = HashSet::new();
    let mut pending_vars: Vec<String> = Vec::new();
    for part in text.split(',') {
        let tokens: Vec<&str> = part.split_whitespace().collect();
        match tokens.as_slice() {
            [var, "in", group_tokens @ ..] if !group_tokens.is_empty() => {
                let var_name = validate_name_tokens(&[var], line_no, "binder variable", true)?;
                let group_name = group_tokens.join(" ");
                let &group_idx = ctx.group_names.get(&group_name).ok_or_else(|| {
                    format!("line {line_no}: unknown group '{group_name}'")
                })?;
                pending_vars.push(var_name);
                for v in pending_vars.drain(..) {
                    if !seen_vars.insert(v.clone()) {
                        return Err(format!(
                            "line {line_no}: duplicate binder variable '{v}'"
                        ));
                    }
                    binders.push((v, group_idx));
                }
            }
            [var] => {
                let var_name = validate_name_tokens(&[var], line_no, "binder variable", true)?;
                pending_vars.push(var_name);
            }
            _ => {
                return Err(format!(
                    "line {line_no}: expected '<var> in <group>' in binder list"
                ));
            }
        }
    }
    if !pending_vars.is_empty() || binders.is_empty() {
        return Err(format!(
            "line {line_no}: expected '<var> in <group>' in binder list"
        ));
    }
    Ok(binders)
}

fn parse_group_header(
    rest: &str,
    line_no: usize,
    ctx: &mut ParseCtx,
    symmetric: bool,
) -> Result<PendingGroup, String> {
    // Support `group NAME: m1, m2, ...` and `group NAME (1..N)` in addition to `of N` and `are m1, m2`.
    if let Some((left, right)) = rest.split_once(':') {
        let group_name = parse_name(left, line_no, "group name", true)?;
        return create_named_group(group_name, right, line_no, ctx, symmetric);
    }
    if let Some((left, right)) = rest.split_once("(1..") {
        if let Some(n_str) = right.trim().strip_suffix(')') {
            let group_name = parse_name(left, line_no, "group name", true)?;
            return create_counted_group(group_name, n_str.trim(), line_no, ctx, symmetric);
        }
    }
    let tokens: Vec<&str> = rest.split_whitespace().collect();
    if let Some(pos) = tokens.iter().position(|&t| t == "of") {
        let group_name = validate_name_tokens(&tokens[..pos], line_no, "group name", true)?;
        let count_tokens = &tokens[pos + 1..];
        if count_tokens.len() != 1 {
            return Err(format!(
                "line {line_no}: expected 'group NAME of COUNT'"
            ));
        }
        return create_counted_group(group_name, count_tokens[0], line_no, ctx, symmetric);
    } else if let Some(pos) = tokens.iter().position(|&t| t == "are") {
        let group_name = validate_name_tokens(&tokens[..pos], line_no, "group name", true)?;
        let rest_after_are = rest
            .split_once(" are ")
            .map(|(_, r)| r)
            .ok_or_else(|| format!("line {line_no}: expected 'group NAME are m1, m2, ...'"))?;
        return create_named_group(group_name, rest_after_are, line_no, ctx, symmetric);
    }
    Err(format!(
        "line {line_no}: expected 'group NAME of COUNT', 'group NAME (1..N)', or 'group NAME: m1, m2, ...'"
    ))
}

fn create_counted_group(
    group_name: String,
    count_str: &str,
    line_no: usize,
    ctx: &mut ParseCtx,
    symmetric: bool,
) -> Result<PendingGroup, String> {
    ctx.check_symbol_free(&group_name, line_no)?;
    let count: usize = count_str.parse().map_err(|_| {
        format!(
            "line {line_no}: invalid group size '{count_str}'; expected a positive integer"
        )
    })?;
    if count == 0 || count > 64 {
        return Err(format!(
            "line {line_no}: group size must be between 1 and 64"
        ));
    }
    let members = (1..=count)
        .map(|i| GroupMember {
            label: i.to_string(),
            id: i as i32,
        })
        .collect();
    let group_idx = ctx.groups.len();
    ctx.group_names.insert(group_name.clone(), group_idx);
    ctx.groups.push(GroupDef {
        name: group_name,
        members,
        symmetric,
        field_names: Vec::new(),
        field_map: HashMap::new(),
    });
    Ok(PendingGroup {
        line_no,
        group_idx,
        named_members: false,
    })
}

fn create_named_group(
    group_name: String,
    members_csv: &str,
    line_no: usize,
    ctx: &mut ParseCtx,
    symmetric: bool,
) -> Result<PendingGroup, String> {
    ctx.check_symbol_free(&group_name, line_no)?;
    let mut members = Vec::new();
    let mut seen = HashSet::new();
    for (idx, part) in members_csv.split(',').enumerate() {
        let member_name = parse_name(part, line_no, "group member", true)?;
        if !seen.insert(member_name.clone()) {
            return Err(format!(
                "line {line_no}: duplicate member '{member_name}' in group '{group_name}'"
            ));
        }
        ctx.check_symbol_free(&member_name, line_no)?;
        ctx.symbols
            .insert(member_name.clone(), Symbol::Const(idx as i32));
        members.push(GroupMember {
            label: member_name,
            id: idx as i32,
        });
    }
    if members.is_empty() {
        return Err(format!(
            "line {line_no}: group '{group_name}' must have at least one member"
        ));
    }
    let group_idx = ctx.groups.len();
    ctx.group_names.insert(group_name.clone(), group_idx);
    ctx.groups.push(GroupDef {
        name: group_name,
        members,
        symmetric,
        field_names: Vec::new(),
        field_map: HashMap::new(),
    });
    Ok(PendingGroup {
        line_no,
        group_idx,
        named_members: true,
    })
}

fn parse_group_field(
    content: &str,
    line_no: usize,
    pending: &PendingGroup,
    ctx: &mut ParseCtx,
) -> Result<(), String> {
    let (local_name, initial, ty) = parse_field_spec(content, line_no, ctx)?;
    if ctx.groups[pending.group_idx]
        .field_map
        .contains_key(&local_name)
    {
        return Err(format!(
            "line {line_no}: duplicate field '{local_name}' in group '{}'",
            ctx.groups[pending.group_idx].name
        ));
    }
    let group_name = ctx.groups[pending.group_idx].name.clone();
    let is_sym = ctx.groups[pending.group_idx].symmetric;
    let members = ctx.groups[pending.group_idx].members.clone();
    let mut indices = Vec::with_capacity(members.len());
    for member in &members {
        let concrete_name = if pending.named_members {
            format!("{} {local_name}", member.label)
        } else {
            format!("{group_name} {} {local_name}", member.label)
        };
        let idx = ctx.add_field(concrete_name, initial.clone(), ty, line_no)?;
        if is_sym {
            ctx.field_sym_group.insert(idx, pending.group_idx);
        }
        indices.push(idx);
    }
    ctx.groups[pending.group_idx].field_names.push(local_name.clone());
    ctx.groups[pending.group_idx]
        .field_map
        .insert(local_name, indices);
    Ok(())
}

fn parse_set_declaration(rest: &str, line_no: usize, ctx: &mut ParseCtx, bag: bool) -> Result<(), String> {
    let kind = if bag { "bag" } else { "set" };
    let Some((lhs, rhs)) = rest.split_once(" of ") else {
        return Err(format!(
            "line {line_no}: expected '{kind} NAME of (1..N)' or '{kind} NAME of EnumName'"
        ));
    };
    let set_name = parse_name(lhs, line_no, "set name", true)?;
    ctx.check_symbol_free(&set_name, line_no)?;
    if ctx.set_names.contains_key(&set_name) || ctx.queue_names.contains_key(&set_name) {
        return Err(format!("line {line_no}: duplicate {kind} '{set_name}'"));
    }
    let dom_str = rhs.trim();
    let (domain, labels): (SetDomain, Vec<String>) = if let Some(inner) = dom_str
        .strip_prefix("(1..")
        .and_then(|s| s.strip_suffix(')'))
    {
        let n: usize = inner.trim().parse().map_err(|_| {
            format!(
                "line {line_no}: invalid {kind} range '{dom_str}'; expected '(1..N)' with 1 <= N <= 64"
            )
        })?;
        if n == 0 || n > 64 {
            return Err(format!(
                "line {line_no}: {kind} size must be between 1 and 64"
            ));
        }
        (SetDomain::Range(n), (1..=n).map(|i| i.to_string()).collect())
    } else if let Some(&e_idx) = ctx.enum_names.get(dom_str) {
        let vars = ctx.enums[e_idx].variants.clone();
        (SetDomain::Enum(e_idx), vars)
    } else {
        return Err(format!(
            "line {line_no}: unknown {kind} domain '{dom_str}'; expected '(1..N)' or an enum name"
        ));
    };

    let mut fields = Vec::with_capacity(labels.len());
    for lbl in &labels {
        let fname = format!("{set_name} {lbl}");
        let idx = ctx.add_field(fname, IntExpr::Literal(0), FieldType::Int, line_no)?;
        fields.push(idx);
    }
    let set_idx = ctx.sets.len();
    ctx.set_names.insert(set_name.clone(), set_idx);
    ctx.sets.push(SetDef {
        bag,
        name: set_name,
        domain,
        fields,
    });
    Ok(())
}

/// Parses a plain-English bounded FIFO queue declaration:
///   `queue jobs of Job max 3`
///   `queue inbox of Int max 4`
///   `queue msgs of (1..4) max 3`
fn parse_queue_declaration(rest: &str, line_no: usize, ctx: &mut ParseCtx) -> Result<(), String> {
    let Some((lhs, rhs)) = rest.split_once(" of ") else {
        return Err(format!(
            "line {line_no}: expected 'queue NAME of <Type> max K' (e.g. 'queue jobs of Job max 3')"
        ));
    };
    let q_name = parse_name(lhs, line_no, "queue name", true)?;
    ctx.check_symbol_free(&q_name, line_no)?;
    if ctx.set_names.contains_key(&q_name) || ctx.queue_names.contains_key(&q_name) {
        return Err(format!("line {line_no}: duplicate queue/set '{q_name}'"));
    }
    let Some((dom_part, cap_part)) = rhs.split_once(" max ") else {
        return Err(format!(
            "line {line_no}: queue '{q_name}' requires a finite capacity 'max K' (1 <= K <= 16)"
        ));
    };
    let capacity: usize = cap_part.trim().parse().map_err(|_| {
        format!(
            "line {line_no}: invalid queue capacity '{}'; expected an integer between 1 and 16",
            cap_part.trim()
        )
    })?;
    if capacity == 0 || capacity > 16 {
        return Err(format!(
            "line {line_no}: queue capacity must be between 1 and 16"
        ));
    }
    let dom_str = dom_part.trim();
    let (elem_ty, max_element) = if dom_str.eq_ignore_ascii_case("Int") {
        (FieldType::Int, None)
    } else if let Some(end) = dom_str.strip_prefix("(1..").and_then(|s| s.strip_suffix(')')) {
        let max = end.parse::<i32>().ok().filter(|n| *n > 0).ok_or_else(|| {
            format!("line {line_no}: invalid queue range '{dom_str}', expected (1..N) with N >= 1")
        })?;
        (FieldType::Int, Some(max))
    } else if let Some(&e_idx) = ctx.enum_names.get(dom_str) {
        (FieldType::Enum(e_idx), None)
    } else {
        return Err(format!(
            "line {line_no}: unknown queue element type '{dom_str}'; expected 'Int', '(1..N)', or an enum name"
        ));
    };

    let len_field = ctx.add_field(
        format!("{q_name} len"),
        IntExpr::Literal(0),
        FieldType::Int,
        line_no,
    )?;
    let mut slot_fields = Vec::with_capacity(capacity);
    for i in 0..capacity {
        let sf = ctx.add_field(
            format!("{q_name} slot {i}"),
            IntExpr::Literal(0),
            elem_ty,
            line_no,
        )?;
        slot_fields.push(sf);
    }
    let q_idx = ctx.queues.len();
    ctx.queue_names.insert(q_name.clone(), q_idx);
    ctx.queues.push(QueueDef {
        name: q_name,
        elem_ty,
        max_element,
        capacity,
        len_field,
        slot_fields,
    });
    Ok(())
}

fn parse_define(rest: &str, line_no: usize, ctx: &mut ParseCtx) -> Result<(), String> {
    let Some((lhs, rhs)) = rest.split_once('=') else {
        return Err(format!(
            "line {line_no}: expected 'define NAME = <expression>'"
        ));
    };
    let name = parse_name(lhs, line_no, "definition name", true)?;
    ctx.check_symbol_free(&name, line_no)?;
    if ctx.defines.contains_key(&name) {
        return Err(format!("line {line_no}: duplicate definition '{name}'"));
    }
    let toks = tokenize(rhs.trim(), line_no)?;
    if toks.is_empty() {
        return Err(format!(
            "line {line_no}: missing expression in 'define {name}'"
        ));
    }
    // Validate the definition body eagerly before inserting so typos and self-recursion
    // are caught on the define line itself.
    let empty_env = HashMap::new();
    let int_ok = {
        let mut ep = ExprParser::new(&toks, line_no, ctx, &empty_env, false, false);
        ep.parse_int_expr().and_then(|_| ep.expect_end()).is_ok()
    };
    let bool_ok = if int_ok {
        true
    } else {
        let mut ep = ExprParser::new(&toks, line_no, ctx, &empty_env, false, false);
        ep.parse_bool_expr().and_then(|_| ep.expect_end()).is_ok()
    };
    if !int_ok && !bool_ok {
        // Re-run to surface a clear diagnostic.
        let mut ep = ExprParser::new(&toks, line_no, ctx, &empty_env, false, false);
        let err = ep
            .parse_bool_expr()
            .and_then(|_| ep.expect_end())
            .err()
            .unwrap_or_else(|| format!("line {line_no}: invalid expression in 'define {name}'"));
        return Err(err);
    }
    ctx.defines.insert(name, toks);
    Ok(())
}

fn parse_declaration(content: &str, line_no: usize, ctx: &mut ParseCtx) -> Result<(), String> {
    if let Some(rest) = strip_keyword_prefix(content, "states")
        .or_else(|| strip_keyword_prefix(content, "enum"))
    {
        let Some((name_part, variants_part)) =
            rest.split_once(" are ").or_else(|| rest.split_once(':'))
        else {
            return Err(format!(
                "line {line_no}: expected 'enum NAME: v1, v2, ...' or 'states NAME: v1, v2, ...'"
            ));
        };
        let enum_name = parse_name(name_part, line_no, "state type name", true)?;
        if ctx.enum_names.contains_key(&enum_name) {
            return Err(format!("line {line_no}: duplicate state type '{enum_name}'"));
        }
        let mut variants = Vec::new();
        for part in variants_part.split(',') {
            variants.push(parse_name(part, line_no, "state name", true)?);
        }
        ctx.register_enum(enum_name, variants, line_no)?;
        return Ok(());
    }

    if let Some(rest) = strip_keyword_prefix(content, "const") {
        let Some((lhs, rhs)) = rest.split_once('=') else {
            return Err(format!("line {line_no}: expected 'const NAME = INT'"));
        };
        let name = parse_name(lhs, line_no, "constant name", true)?;
        let value = parse_i32(rhs.trim(), line_no)?;
        ctx.check_symbol_free(&name, line_no)?;
        ctx.symbols.insert(name, Symbol::Const(value));
        return Ok(());
    }

    if let Some(rest) = strip_keyword_prefix(content, "parameter")
        .or_else(|| strip_keyword_prefix(content, "param"))
        .or_else(|| strip_two_word_prefix(content, "for", "any"))
    {
        let tokens = tokenize(rest, line_no)?;
        if tokens.is_empty() {
            return Err(format!("line {line_no}: missing parameter name"));
        }
        let op_pos = tokens.iter().position(|t| {
            matches!(
                t,
                Token::Eq | Token::Ne | Token::Lt | Token::Le | Token::Gt | Token::Ge
            )
        });
        let name_toks = match op_pos {
            Some(pos) => &tokens[..pos],
            None => &tokens[..],
        };
        let name_words: Vec<&str> = name_toks
            .iter()
            .map(|t| match t {
                Token::Word(w) => Ok(w.as_str()),
                _ => Err(format!("line {line_no}: invalid token in parameter name")),
            })
            .collect::<Result<_, _>>()?;
        let name = validate_name_tokens(&name_words, line_no, "parameter name", true)?;
        ctx.check_symbol_free(&name, line_no)?;
        let param_idx = ctx.params.len();
        ctx.params.push(Param { name: name.clone() });
        ctx.symbols.insert(name, Symbol::Param(param_idx));

        if op_pos.is_some() {
            let env = HashMap::new();
            let mut ep = ExprParser::new(&tokens, line_no, ctx, &env, false, true);
            let assumption = ep.parse_bool_expr()?;
            ep.expect_end()?;
            ctx.param_assumptions.push(assumption.simplify());
        }
        return Ok(());
    }

    if let Some(rest) = strip_keyword_prefix(content, "assume") {
        let tokens = tokenize(rest, line_no)?;
        let env = HashMap::new();
        let mut ep = ExprParser::new(&tokens, line_no, ctx, &env, false, true);
        let assumption = ep.parse_bool_expr()?;
        ep.expect_end()?;
        ctx.param_assumptions.push(assumption.simplify());
        return Ok(());
    }

    // Check field declarations: `<name> starts at/as ...`, `<name>: Type = val`, or `<name> = expr`
    if split_phrase(content, &["starts", "at"]).is_some()
        || split_phrase(content, &["starts", "as"]).is_some()
        || content.contains('=')
    {
        let (name, initial, ty) = parse_field_spec(content, line_no, ctx)?;
        ctx.add_field(name, initial, ty, line_no)?;
        return Ok(());
    }

    // Constant `<name> is <int>`
    let tokens: Vec<&str> = content.split_whitespace().collect();
    if let [name_tokens @ .., "is", val] = tokens.as_slice() {
        let name = validate_name_tokens(name_tokens, line_no, "constant name", true)?;
        let value = parse_i32(val, line_no)?;
        ctx.check_symbol_free(&name, line_no)?;
        ctx.symbols.insert(name, Symbol::Const(value));
        return Ok(());
    }

    Err(format!(
        "line {line_no}: expected declaration ('NAME is INT', 'NAME = EXPR', 'NAME: State = val', 'states ...', 'param ...', 'group ...'), 'rule/action NAME', or claim"
    ))
}

fn parse_field_spec(
    content: &str,
    line_no: usize,
    ctx: &mut ParseCtx,
) -> Result<(String, IntExpr, FieldType), String> {
    if let Some((left, right)) = split_phrase(content, &["starts", "at"]) {
        let name = parse_name(&left, line_no, "field name", true)?;
        let tokens = tokenize(&right, line_no)?;
        let env = HashMap::new();
        let mut ep = ExprParser::new(&tokens, line_no, ctx, &env, false, true);
        let typed = ep.parse_int_expr()?;
        ep.expect_end()?;
        let initial = match typed {
            TypedVal::Int(expr) => expr.simplify(),
            _ => {
                return Err(format!(
                    "line {line_no}: 'starts at' expects an integer expression (use 'starts as' for states)"
                ));
            }
        };
        return Ok((name, initial, FieldType::Int));
    }

    if let Some((left, right)) = split_phrase(content, &["starts", "as"]) {
        let name = parse_name(&left, line_no, "field name", true)?;
        if let Some((var_part, enum_part)) = right.split_once(" of ") {
            let var_name = parse_name(var_part, line_no, "initial state", true)?;
            let enum_name = parse_name(enum_part, line_no, "state type name", true)?;
            let &enum_idx = ctx.enum_names.get(&enum_name).ok_or_else(|| {
                format!("line {line_no}: unknown state type '{enum_name}'")
            })?;
            let var_idx = ctx.enums[enum_idx]
                .variants
                .iter()
                .position(|v| v == &var_name)
                .ok_or_else(|| {
                    format!(
                        "line {line_no}: '{var_name}' is not a state of '{enum_name}'"
                    )
                })?;
            return Ok((
                name,
                IntExpr::Literal(var_idx as i32),
                FieldType::Enum(enum_idx),
            ));
        } else if let Some((var_part, list_part)) = right.split_once(" in ") {
            let init_var = parse_name(var_part, line_no, "initial state", true)?;
            let mut variants = Vec::new();
            for part in list_part.split(',') {
                variants.push(parse_name(part, line_no, "state name", true)?);
            }
            let var_idx = variants.iter().position(|v| v == &init_var).ok_or_else(|| {
                format!(
                    "line {line_no}: initial state '{init_var}' is not in the listed states"
                )
            })?;
            let enum_name = format!("{name}_state_{line_no}");
            let enum_idx = ctx.register_enum(enum_name, variants, line_no)?;
            return Ok((
                name,
                IntExpr::Literal(var_idx as i32),
                FieldType::Enum(enum_idx),
            ));
        } else {
            return Err(format!(
                "line {line_no}: expected 'NAME starts as STATE of TYPE' or 'NAME starts as STATE in s1, s2, ...'"
            ));
        }
    }

    // Concise syntax: `name: EnumType = variant` or `name = int_expr`
    if let Some((lhs, rhs)) = content.split_once('=') {
        if let Some((field_part, type_part)) = lhs.split_once(':') {
            let name = parse_name(field_part, line_no, "field name", true)?;
            let enum_name = parse_name(type_part, line_no, "state type name", true)?;
            let &enum_idx = ctx.enum_names.get(&enum_name).ok_or_else(|| {
                format!("line {line_no}: unknown state type '{enum_name}'")
            })?;
            let var_name = parse_name(rhs, line_no, "initial state", true)?;
            let var_idx = ctx.enums[enum_idx]
                .variants
                .iter()
                .position(|v| v == &var_name)
                .ok_or_else(|| {
                    format!(
                        "line {line_no}: '{var_name}' is not a state of '{enum_name}'"
                    )
                })?;
            return Ok((
                name,
                IntExpr::Literal(var_idx as i32),
                FieldType::Enum(enum_idx),
            ));
        } else {
            let name = parse_name(lhs, line_no, "field name", true)?;
            let tokens = tokenize(rhs.trim(), line_no)?;
            let env = HashMap::new();
            let mut ep = ExprParser::new(&tokens, line_no, ctx, &env, false, true);
            let typed = ep.parse_int_expr()?;
            ep.expect_end()?;
            let initial = match typed {
                TypedVal::Int(expr) => expr.simplify(),
                _ => {
                    return Err(format!(
                        "line {line_no}: integer field requires an integer expression (use 'name: StateType = variant' for states)"
                    ));
                }
            };
            return Ok((name, initial, FieldType::Int));
        }
    }

    Err(format!(
        "line {line_no}: expected 'NAME = EXPR', 'NAME: State = VAL', 'NAME starts at EXPR', or 'NAME starts as STATE ...'"
    ))
}

fn split_phrase(content: &str, phrase: &[&str]) -> Option<(String, String)> {
    let words: Vec<&str> = content.split_whitespace().collect();
    for i in 0..words.len() {
        if i + phrase.len() <= words.len() && &words[i..i + phrase.len()] == phrase {
            let left = words[..i].join(" ");
            let right = words[i + phrase.len()..].join(" ");
            return Some((left, right));
        }
    }
    None
}

// Each additional root overrides the declared defaults, never the previous root.
fn parse_start(text: &str, line: usize, ctx: &ParseCtx) -> Result<Vec<IntExpr>, String> {
    let mut start: Vec<_> = ctx.fields.iter().map(|field| field.initial.clone()).collect();
    let mut written = HashSet::new();
    let mut rest = text;
    loop {
        let (assignment, tail) = split_top_level_comma(rest)
            .map_or((rest, None), |(head, tail)| (head, Some(tail)));
        let (name, value) = assignment.split_once('=')
            .ok_or_else(|| format!("line {line}: expected 'also start with FIELD = VALUE'"))?;
        let name = name.trim();
        let (index, ty) = resolve_target_field(name, line, ctx, &HashMap::new())?;
        if !written.insert(index) {
            return Err(format!("line {line}: duplicate initial field '{name}'"));
        }
        start[index] = match ty {
            FieldType::Int => {
                let tokens = tokenize(value.trim(), line)?;
                let env = HashMap::new();
                let mut parser = ExprParser::new(&tokens, line, ctx, &env, false, true);
                let TypedVal::Int(expr) = parser.parse_int_expr()? else {
                    return Err(format!("line {line}: '{name}' needs an integer"));
                };
                parser.expect_end()?;
                expr.simplify()
            }
            FieldType::Enum(id) => {
                let variant = parse_name(value, line, "initial state", true)?;
                let value = ctx.enums[id].variants.iter().position(|v| v == &variant)
                    .ok_or_else(|| format!("line {line}: '{variant}' is not a state of '{name}'"))?;
                IntExpr::Literal(value as i32)
            }
        };
        let Some(tail) = tail else { return Ok(start) };
        rest = tail;
    }
}

fn finalize_action(
    pending: PendingAction,
    ctx: &mut ParseCtx,
    actions: &mut Vec<Action>,
    action_names: &mut HashSet<String>,
) -> Result<(), String> {
    if pending.body_lines.is_empty() {
        return Err(format!(
            "line {}: action '{}' must have at least one update",
            pending.line_no, pending.name
        ));
    }

    let combos = binder_combinations(&pending.binders, ctx);
    for combo in combos {
        let mut env = HashMap::new();
        let mut label_parts = Vec::new();
        for (var, binding) in combo {
            label_parts.push(binding.member_label.clone());
            env.insert(var, binding);
        }
        let concrete_name = if label_parts.is_empty() {
            pending.name.clone()
        } else {
            format!("{} ({})", pending.name, label_parts.join(", "))
        };

        let mut guards = Vec::new();
        let mut updates = Vec::new();
        let mut written_fields = HashSet::new();
        let mut statically_disabled = false;

        for item in &pending.body_lines {
            match item {
                ActionBodyItem::Line(line_no, line) => {
                    if let Some(rest) = strip_keyword_prefix(line, "when") {
                        let tokens = tokenize(rest, *line_no)?;
                        let mut ep = ExprParser::new(&tokens, *line_no, ctx, &env, false, false);
                        let guard = ep.parse_bool_expr()?.simplify();
                        ep.expect_end()?;
                        match guard {
                            BoolExpr::Literal(true) => {}
                            BoolExpr::Literal(false) => statically_disabled = true,
                            other => guards.push(other),
                        }
                    } else {
                        if statically_disabled && !pending.binders.is_empty() {
                            continue;
                        }
                        let parsed_updates = parse_any_update(
                            line, *line_no, ctx, &env, &pending.name, &mut guards,
                        )?;
                        for update in parsed_updates {
                            if !written_fields.insert(update.field) {
                                return Err(format!(
                                    "line {line_no}: duplicate write to field '{}' in action '{}'",
                                    ctx.fields[update.field].name, concrete_name
                                ));
                            }
                            updates.push(update);
                        }
                    }
                }
                ActionBodyItem::IfBlock { line_no, cond, body } => {
                    if statically_disabled && !pending.binders.is_empty() {
                        continue;
                    }
                    if body.is_empty() {
                        return Err(format!(
                            "line {line_no}: 'if' block inside action '{}' must have at least one update",
                            pending.name
                        ));
                    }
                    let c_toks = tokenize(cond, *line_no)?;
                    let mut cep = ExprParser::new(&c_toks, *line_no, ctx, &env, false, false);
                    let cond_expr = cep.parse_bool_expr()?.simplify();
                    cep.expect_end()?;
                    if matches!(cond_expr, BoolExpr::Literal(false)) {
                        continue;
                    }
                    let mut requirements = Vec::new();
                    for (u_line, u_str) in body {
                        let parsed_updates = parse_any_update(
                            u_str, *u_line, ctx, &env, &pending.name, &mut requirements,
                        )?;
                        for update in parsed_updates {
                            if !written_fields.insert(update.field) {
                                return Err(format!(
                                    "line {u_line}: duplicate write to field '{}' in action '{}'",
                                    ctx.fields[update.field].name, concrete_name
                                ));
                            }
                            if matches!(cond_expr, BoolExpr::Literal(true)) {
                                updates.push(update);
                            } else {
                                let old_field = IntExpr::Field(update.field);
                                let new_val = match update.kind {
                                    UpdateKind::Set => update.value,
                                    UpdateKind::Increase => {
                                        IntExpr::Add(Box::new(old_field.clone()), Box::new(update.value))
                                    }
                                    UpdateKind::Decrease => {
                                        IntExpr::Sub(Box::new(old_field.clone()), Box::new(update.value))
                                    }
                                };
                                updates.push(Update {
                                    field: update.field,
                                    kind: UpdateKind::Set,
                                    value: IntExpr::If {
                                        cond: Box::new(cond_expr.clone()),
                                        then_expr: Box::new(new_val),
                                        else_expr: Box::new(old_field),
                                    }
                                    .simplify(),
                                });
                            }
                        }
                    }
                    guards.extend(requirements.into_iter().map(|requirement| {
                        BoolExpr::Implies(Box::new(cond_expr.clone()), Box::new(requirement)).simplify()
                    }));
                }
            }
        }

        if updates.is_empty() && !statically_disabled {
            return Err(format!(
                "line {}: action '{}' must have at least one update",
                pending.line_no, concrete_name
            ));
        }

        if pending.alternative {
            if pending.fairness != Fairness::None
                || actions.iter().any(|a| a.name == concrete_name && a.fairness != Fairness::None)
            {
                return Err(format!("line {}: fairness on alternative branches of '{concrete_name}' is not supported", pending.line_no));
            }
        } else if !action_names.insert(concrete_name.clone()) {
            return Err(format!(
                "line {}: duplicate action name '{concrete_name}'",
                pending.line_no
            ));
        }

        if statically_disabled {
            continue;
        }
        ctx.rule_lines.push(pending.line_no);
        actions.push(Action {
            name: concrete_name,
            fairness: pending.fairness,
            guards,
            updates,
        });
    }
    Ok(())
}

fn binder_combinations(
    binders: &[(String, usize)],
    ctx: &ParseCtx,
) -> Vec<Vec<(String, Binding)>> {
    let mut results = vec![Vec::new()];
    for (var, group_idx) in binders {
        let group = &ctx.groups[*group_idx];
        let mut next = Vec::new();
        for existing in &results {
            for (member_idx, member) in group.members.iter().enumerate() {
                let mut row = existing.clone();
                row.push((
                    var.clone(),
                    Binding {
                        group_idx: *group_idx,
                        member_idx,
                        member_id: member.id,
                        member_label: member.label.clone(),
                    },
                ));
                next.push(row);
            }
        }
        results = next;
    }
    results
}

fn parse_any_update(
    line: &str,
    line_no: usize,
    ctx: &ParseCtx,
    env: &HashMap<String, Binding>,
    action_name: &str,
    guards: &mut Vec<BoolExpr>,
) -> Result<Vec<Update>, String> {
    // Prefix loop form: `for each o in cores where o != c: o.line = invalid`
    if let Some(rest) = strip_two_word_prefix(line, "for", "each") {
        let Some((loop_hdr, inner_update)) = rest.split_once(':') else {
            return Err(format!(
                "line {line_no}: expected 'for each VAR in GROUP [where COND]: <update>'"
            ));
        };
        let rewritten = format!("{} for {}", inner_update.trim(), loop_hdr.trim());
        return parse_any_update(&rewritten, line_no, ctx, env, action_name, guards);
    }

    if !line.contains('=') && line.contains(" into ") && matches!(line.split_whitespace().next(), Some("copy" | "combine" | "subtract" | "map")) {
        return bags::update(line, line_no, ctx);
    }
    // Plain-English finite set & bounded FIFO queue updates:
    //   `add <elem> to <set>`, `remove <elem> from <set>`, `push <val> to <queue>`, `pop <queue>`, `clear <set|queue>`
    if let Some(rest) = strip_keyword_prefix(line, "add") {
        return parse_set_update(rest, " to ", true, line_no, ctx, env, guards);
    }
    if let Some(rest) = strip_keyword_prefix(line, "remove") {
        return parse_set_update(rest, " from ", false, line_no, ctx, env, guards);
    }
    if let Some(rest) = strip_keyword_prefix(line, "push") {
        return parse_queue_push(rest, line_no, ctx, env, guards);
    }
    if let Some(rest) = strip_keyword_prefix(line, "pop") {
        let q_name = rest
            .strip_prefix("from ")
            .unwrap_or(rest)
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ");
        let &q_idx = ctx.queue_names.get(&q_name).ok_or_else(|| {
            format!("line {line_no}: unknown queue '{q_name}' in 'pop'")
        })?;
        let q = &ctx.queues[q_idx];
        guards.push(BoolExpr::Compare {
            left: IntExpr::Field(q.len_field),
            op: Comparison::Gt,
            right: IntExpr::Literal(0),
        });
        let mut updates = Vec::with_capacity(q.capacity + 1);
        updates.push(Update {
            field: q.len_field,
            kind: UpdateKind::Decrease,
            value: IntExpr::Literal(1),
        });
        for i in 0..q.capacity {
            let next_val = if i + 1 < q.capacity {
                IntExpr::If {
                    cond: Box::new(BoolExpr::Compare {
                        left: IntExpr::Field(q.len_field),
                        op: Comparison::Gt,
                        right: IntExpr::Literal((i + 1) as i32),
                    }),
                    then_expr: Box::new(IntExpr::Field(q.slot_fields[i + 1])),
                    else_expr: Box::new(IntExpr::Literal(0)),
                }
            } else {
                IntExpr::Literal(0)
            };
            updates.push(Update {
                field: q.slot_fields[i],
                kind: UpdateKind::Set,
                value: next_val,
            });
        }
        return Ok(updates);
    }
    if let Some(rest) = strip_keyword_prefix(line, "clear") {
        let target_name = rest.split_whitespace().collect::<Vec<_>>().join(" ");
        if let Some(&s_idx) = ctx.set_names.get(&target_name) {
            return Ok(ctx.sets[s_idx]
                .fields
                .iter()
                .map(|&f| Update {
                    field: f,
                    kind: UpdateKind::Set,
                    value: IntExpr::Literal(0),
                })
                .collect());
        }
        if let Some(&q_idx) = ctx.queue_names.get(&target_name) {
            let q = &ctx.queues[q_idx];
            let mut updates = Vec::with_capacity(q.capacity + 1);
            updates.push(Update {
                field: q.len_field,
                kind: UpdateKind::Set,
                value: IntExpr::Literal(0),
            });
            for &sf in &q.slot_fields {
                updates.push(Update {
                    field: sf,
                    kind: UpdateKind::Set,
                    value: IntExpr::Literal(0),
                });
            }
            return Ok(updates);
        }
        return Err(format!(
            "line {line_no}: unknown set or queue '{target_name}' in 'clear'"
        ));
    }

    if let Some((rest, separator, kind)) = [
        ("increase", "by", UpdateKind::Increase),
        ("decrease", "by", UpdateKind::Decrease),
        ("set", "to", UpdateKind::Set),
    ]
    .into_iter()
    .find_map(|(verb, sep, kind)| strip_keyword_prefix(line, verb).map(|rest| (rest, sep, kind)))
    {
        return parse_update_line(rest, separator, kind, line_no, ctx, env);
    }

    // Concise assignment forms: `field += expr`, `field -= expr`, `field = expr`
    let (core_line, loop_spec) = split_update_for_clause(line, line_no, ctx)?;
    if let Some((lhs, rhs)) = core_line.split_once("+=") {
        return build_updates_from_parts(lhs.trim(), rhs.trim(), UpdateKind::Increase, loop_spec, line_no, ctx, env);
    }
    if let Some((lhs, rhs)) = core_line.split_once("-=") {
        return build_updates_from_parts(lhs.trim(), rhs.trim(), UpdateKind::Decrease, loop_spec, line_no, ctx, env);
    }
    if let Some((lhs, rhs)) = split_assignment_eq(&core_line) {
        return build_updates_from_parts(lhs.trim(), rhs.trim(), UpdateKind::Set, loop_spec, line_no, ctx, env);
    }

    Err(format!(
        "line {line_no}: expected 'when', 'if', assignment ('x = ...', 'x += ...', 'x -= ...'), or 'set/increase/decrease' inside action '{action_name}'"
    ))
}

/// Splits a statement at the first standalone `=` (not `==`, `!=`, `<=`, `>=`, `=>`).
fn split_assignment_eq(text: &str) -> Option<(&str, &str)> {
    let bytes = text.as_bytes();
    for i in 0..bytes.len() {
        if bytes[i] == b'=' {
            let prev = i.checked_sub(1).map(|p| bytes[p]);
            let next = bytes.get(i + 1).copied();
            let is_compound = matches!(prev, Some(b'=' | b'!' | b'<' | b'>' | b'+' | b'-'))
                || matches!(next, Some(b'=' | b'>'));
            if !is_compound {
                return Some((&text[..i], &text[i + 1..]));
            }
        }
    }
    None
}

fn parse_update_line(
    rest: &str,
    separator: &str,
    kind: UpdateKind,
    line_no: usize,
    ctx: &ParseCtx,
    env: &HashMap<String, Binding>,
) -> Result<Vec<Update>, String> {
    let (core_rest, loop_spec) = split_update_for_clause(rest, line_no, ctx)?;
    let Some((lhs_raw, rhs_raw)) = split_single_separator(&core_rest, separator) else {
        return Err(format!(
            "line {line_no}: expected '<field> {separator} <expression>'"
        ));
    };
    if rhs_raw.trim().is_empty() {
        return Err(format!(
            "line {line_no}: missing operand after '{separator}'"
        ));
    }
    build_updates_from_parts(&lhs_raw, &rhs_raw, kind, loop_spec, line_no, ctx, env)
}

fn build_updates_from_parts(
    lhs_raw: &str,
    rhs_raw: &str,
    kind: UpdateKind,
    loop_spec: Option<(String, usize, Option<String>)>,
    line_no: usize,
    ctx: &ParseCtx,
    env: &HashMap<String, Binding>,
) -> Result<Vec<Update>, String> {
    if rhs_raw.trim().is_empty() {
        return Err(format!("line {line_no}: missing right-hand side expression"));
    }
    if let Some((loop_var, group_idx, where_clause)) = loop_spec {
        if env.contains_key(&loop_var) {
            return Err(format!(
                "line {line_no}: loop variable '{loop_var}' shadows an outer binder"
            ));
        }
        let mut result = Vec::new();
        let group = &ctx.groups[group_idx];
        let where_tokens = match where_clause {
            Some(ref w) => Some(tokenize(w, line_no)?),
            None => None,
        };
        let rhs_tokens = tokenize(rhs_raw, line_no)?;
        for (member_idx, member) in group.members.iter().enumerate() {
            let mut inner_env = env.clone();
            inner_env.insert(
                loop_var.clone(),
                Binding {
                    group_idx,
                    member_idx,
                    member_id: member.id,
                    member_label: member.label.clone(),
                },
            );
            let cond = if let Some(ref wt) = where_tokens {
                let mut ep = ExprParser::new(wt, line_no, ctx, &inner_env, false, false);
                let c = ep.parse_bool_expr()?.simplify();
                ep.expect_end()?;
                c
            } else {
                BoolExpr::Literal(true)
            };
            if matches!(cond, BoolExpr::Literal(false)) {
                continue;
            }
            let (field_idx, field_ty) = resolve_target_field(lhs_raw, line_no, ctx, &inner_env)?;
            let mut ep = ExprParser::new(&rhs_tokens, line_no, ctx, &inner_env, false, false);
            let val = ep.parse_int_expr()?;
            ep.expect_end()?;
            let expr = coerce_update_value(field_idx, field_ty, kind, val, line_no, ctx)?;
            match cond {
                BoolExpr::Literal(true) => result.push(Update {
                    field: field_idx,
                    kind,
                    value: expr,
                }),
                dynamic_cond => {
                    let old_field = IntExpr::Field(field_idx);
                    let new_val = match kind {
                        UpdateKind::Set => expr,
                        UpdateKind::Increase => {
                            IntExpr::Add(Box::new(old_field.clone()), Box::new(expr))
                        }
                        UpdateKind::Decrease => {
                            IntExpr::Sub(Box::new(old_field.clone()), Box::new(expr))
                        }
                    };
                    result.push(Update {
                        field: field_idx,
                        kind: UpdateKind::Set,
                        value: IntExpr::If {
                            cond: Box::new(dynamic_cond),
                            then_expr: Box::new(new_val),
                            else_expr: Box::new(old_field),
                        }
                        .simplify(),
                    });
                }
            }
        }
        return Ok(result);
    }

    let (field_idx, field_ty) = resolve_target_field(lhs_raw, line_no, ctx, env)?;
    let rhs_tokens = tokenize(rhs_raw, line_no)?;
    let mut ep = ExprParser::new(&rhs_tokens, line_no, ctx, env, false, false);
    let val = ep.parse_int_expr()?;
    ep.expect_end()?;
    let expr = coerce_update_value(field_idx, field_ty, kind, val, line_no, ctx)?;
    Ok(vec![Update {
        field: field_idx,
        kind,
        value: expr,
    }])
}

fn parse_queue_push(
    rest: &str,
    line_no: usize,
    ctx: &ParseCtx,
    env: &HashMap<String, Binding>,
    guards: &mut Vec<BoolExpr>,
) -> Result<Vec<Update>, String> {
    let Some((elem_raw, q_raw)) = rest.split_once(" to ").or_else(|| rest.split_once(" onto ")) else {
        return Err(format!(
            "line {line_no}: expected 'push <value> to <queue_name>'"
        ));
    };
    let q_name = q_raw.split_whitespace().collect::<Vec<_>>().join(" ");
    let &q_idx = ctx.queue_names.get(&q_name).ok_or_else(|| {
        format!("line {line_no}: unknown queue '{q_name}' in 'push'")
    })?;
    let q = &ctx.queues[q_idx];
    let elem_toks = tokenize(elem_raw.trim(), line_no)?;
    let mut ep = ExprParser::new(&elem_toks, line_no, ctx, env, false, false);
    let val = ep.parse_int_expr()?;
    ep.expect_end()?;
    let elem_expr = match q.elem_ty {
        FieldType::Int => match val {
            TypedVal::Int(ex) => ex.simplify(),
            _ => {
                return Err(format!(
                    "line {line_no}: queue '{}' expects Int elements",
                    q.name
                ));
            }
        },
        FieldType::Enum(e_idx) => val.resolve_as_enum(e_idx, line_no, ctx)?.simplify(),
    };

    guards.push(BoolExpr::Compare {
        left: IntExpr::Field(q.len_field),
        op: Comparison::Lt,
        right: IntExpr::Literal(q.capacity as i32),
    });
    if let Some(max) = q.max_element {
        if let IntExpr::Literal(value) = elem_expr {
            if !(1..=max).contains(&value) {
                return Err(format!(
                    "line {line_no}: {value} is outside the range 1..{max} of queue '{q_name}'"
                ));
            }
        } else {
            for (op, bound) in [(Comparison::Ge, 1), (Comparison::Le, max)] {
                guards.push(BoolExpr::Compare {
                    left: elem_expr.clone(),
                    op,
                    right: IntExpr::Literal(bound),
                });
            }
        }
    }

    let mut updates = Vec::with_capacity(q.capacity + 1);
    updates.push(Update {
        field: q.len_field,
        kind: UpdateKind::Increase,
        value: IntExpr::Literal(1),
    });
    for (i, &sf) in q.slot_fields.iter().enumerate() {
        updates.push(Update {
            field: sf,
            kind: UpdateKind::Set,
            value: IntExpr::If {
                cond: Box::new(BoolExpr::Compare {
                    left: IntExpr::Field(q.len_field),
                    op: Comparison::Eq,
                    right: IntExpr::Literal(i as i32),
                }),
                then_expr: Box::new(elem_expr.clone()),
                else_expr: Box::new(IntExpr::Field(sf)),
            },
        });
    }
    Ok(updates)
}

fn parse_set_update(
    rest: &str,
    prep: &str,
    add: bool,
    line_no: usize,
    ctx: &ParseCtx,
    env: &HashMap<String, Binding>,
    guards: &mut Vec<BoolExpr>,
) -> Result<Vec<Update>, String> {
    let (core, loop_spec) = split_update_for_clause(rest, line_no, ctx)?;
    let Some((elem_raw, set_raw)) = core.split_once(prep) else {
        return Err(format!(
            "line {line_no}: expected '<element>{prep}<set_name>'"
        ));
    };
    let set_name = set_raw.split_whitespace().collect::<Vec<_>>().join(" ");
    let &s_idx = ctx.set_names.get(&set_name).ok_or_else(|| {
        format!("line {line_no}: unknown set '{set_name}'")
    })?;
    let set_def = &ctx.sets[s_idx];

    let mut build_for_env = |e: &HashMap<String, Binding>, cond: BoolExpr| -> Result<Vec<Update>, String> {
        let elem_toks = tokenize(elem_raw.trim(), line_no)?;
        let mut ep = ExprParser::new(&elem_toks, line_no, ctx, e, false, false);
        let val = ep.parse_int_expr()?;
        ep.expect_end()?;
        let (elem_expr, offset) = set_def.element(val, line_no, ctx)?;
        if let IntExpr::Literal(v) = elem_expr {
            let field_idx = set_def.fields[(v - offset) as usize];
            let upd_val = match cond {
                BoolExpr::Literal(true) => set_def.change(field_idx, add),
                dyn_c => IntExpr::If {
                    cond: Box::new(dyn_c),
                    then_expr: Box::new(set_def.change(field_idx, add)),
                    else_expr: Box::new(IntExpr::Field(field_idx)),
                }
                .simplify(),
            };
            return Ok(vec![Update {
                field: field_idx,
                kind: UpdateKind::Set,
                value: upd_val,
            }]);
        }
        // Dynamic element expression: update each slot conditionally if `elem_expr == slot_val`.
        if set_def.bag {
            if let SetDomain::Range(max) = set_def.domain {
                for (op, bound) in [(Comparison::Ge, 1), (Comparison::Le, max as i32)] {
                    let in_range = BoolExpr::Compare {
                        left: elem_expr.clone(), op, right: IntExpr::Literal(bound),
                    };
                    guards.push(BoolExpr::Implies(Box::new(cond.clone()), Box::new(in_range)).simplify());
                }
            }
        }
        let mut ups = Vec::with_capacity(set_def.fields.len());
        for (i, &field_idx) in set_def.fields.iter().enumerate() {
            let match_slot = BoolExpr::Compare {
                left: elem_expr.clone(),
                op: Comparison::Eq,
                right: IntExpr::Literal(i as i32 + offset),
            };
            let full_cond = BoolExpr::And(Box::new(cond.clone()), Box::new(match_slot)).simplify();
            ups.push(Update {
                field: field_idx,
                kind: UpdateKind::Set,
                value: IntExpr::If {
                    cond: Box::new(full_cond),
                    then_expr: Box::new(set_def.change(field_idx, add)),
                    else_expr: Box::new(IntExpr::Field(field_idx)),
                }
                .simplify(),
            });
        }
        Ok(ups)
    };

    if let Some((loop_var, group_idx, where_clause)) = loop_spec {
        let group = &ctx.groups[group_idx];
        let where_tokens = match where_clause {
            Some(ref w) => Some(tokenize(w, line_no)?),
            None => None,
        };
        let mut out = Vec::new();
        for (member_idx, member) in group.members.iter().enumerate() {
            let mut inner_env = env.clone();
            inner_env.insert(
                loop_var.clone(),
                Binding {
                    group_idx,
                    member_idx,
                    member_id: member.id,
                    member_label: member.label.clone(),
                },
            );
            let cond = if let Some(ref wt) = where_tokens {
                let mut ep = ExprParser::new(wt, line_no, ctx, &inner_env, false, false);
                let c = ep.parse_bool_expr()?.simplify();
                ep.expect_end()?;
                c
            } else {
                BoolExpr::Literal(true)
            };
            if matches!(cond, BoolExpr::Literal(false)) {
                continue;
            }
            out.extend(build_for_env(&inner_env, cond)?);
        }
        return Ok(out);
    }

    build_for_env(env, BoolExpr::Literal(true))
}

fn split_update_for_clause(
    rest: &str,
    line_no: usize,
    ctx: &ParseCtx,
) -> Result<(String, Option<(String, usize, Option<String>)>), String> {
    if ctx.groups.is_empty() {
        return Ok((rest.to_string(), None));
    }
    let words: Vec<&str> = rest.split_whitespace().collect();
    for i in (1..words.len()).rev() {
        if words[i] == "for" && i + 3 < words.len() && words[i + 2] == "in" {
            let group_candidate = words[i + 3];
            if let Some(&group_idx) = ctx.group_names.get(group_candidate) {
                let var = validate_name_tokens(&[words[i + 1]], line_no, "loop variable", true)?;
                let tail = &words[i + 4..];
                let where_clause = if tail.is_empty() {
                    None
                } else if tail[0] == "where" && tail.len() > 1 {
                    Some(tail[1..].join(" "))
                } else {
                    return Err(format!(
                        "line {line_no}: expected 'where <condition>' after 'for {var} in {group_candidate}'"
                    ));
                };
                return Ok((
                    words[..i].join(" "),
                    Some((var, group_idx, where_clause)),
                ));
            }
        }
    }
    Ok((rest.to_string(), None))
}

fn split_single_separator(text: &str, separator: &str) -> Option<(String, String)> {
    let tokens: Vec<&str> = text.split_whitespace().collect();
    let positions: Vec<usize> = tokens
        .iter()
        .enumerate()
        .filter_map(|(i, &t)| (t == separator).then_some(i))
        .collect();
    if positions.len() != 1 {
        return None;
    }
    let pos = positions[0];
    Some((tokens[..pos].join(" "), tokens[pos + 1..].join(" ")))
}

fn resolve_target_field(
    lhs_raw: &str,
    line_no: usize,
    ctx: &ParseCtx,
    env: &HashMap<String, Binding>,
) -> Result<(usize, FieldType), String> {
    // Support dot access: `node.role`, `voter.voted for`, `rm1.state`, `left.phase`
    let normalized = lhs_raw.replace('.', " ");
    let words: Vec<&str> = normalized.split_whitespace().collect();
    if words.is_empty() {
        return Err(format!("line {line_no}: missing field name"));
    }
    if let Some(binding) = env.get(words[0]) {
        if words.len() < 2 {
            return Err(format!(
                "line {line_no}: cannot update binder variable '{}'; specify a field name",
                words[0]
            ));
        }
        let local_name = validate_name_tokens(&words[1..], line_no, "field name", true)?;
        let group = &ctx.groups[binding.group_idx];
        let indices = group.field_map.get(&local_name).ok_or_else(|| {
            format!(
                "line {line_no}: group '{}' has no field '{local_name}'",
                group.name
            )
        })?;
        let idx = indices[binding.member_idx];
        return Ok((idx, ctx.fields[idx].ty));
    }

    let field_name = validate_name_tokens(&words, line_no, "field name", true)?;
    if ctx.process_writes.get(&field_name).is_some_and(|lines| !lines.contains(&line_no)) {
        return Err(format!("line {line_no}: use a jump to change process position '{field_name}'"));
    }
    match ctx.symbols.get(&field_name) {
        Some(&Symbol::Field(idx, ty)) => {
            if ctx.sets.iter().any(|set| set.fields.contains(&idx)) {
                return Err(format!(
                    "line {line_no}: cannot write set storage '{field_name}' directly, use add, remove or clear"
                ));
            }
            if ctx.queues.iter().any(|q| q.len_field == idx || q.slot_fields.contains(&idx)) {
                return Err(format!(
                    "line {line_no}: cannot write queue storage '{field_name}' directly, use push, pop or clear"
                ));
            }
            if let Some(&g_idx) = ctx.field_sym_group.get(&idx) {
                return Err(format!(
                    "line {line_no}: symmetric group '{}' cannot update a fixed member field '{field_name}'; quantify over it with '(for x in {})' instead",
                    ctx.groups[g_idx].name, ctx.groups[g_idx].name
                ));
            }
            Ok((idx, ty))
        }
        Some(&Symbol::Const(_)) => Err(format!(
            "line {line_no}: cannot update constant '{field_name}'"
        )),
        Some(&Symbol::Param(_)) => Err(format!(
            "line {line_no}: cannot update parameter '{field_name}'"
        )),
        None => Err(format!("line {line_no}: unknown field '{field_name}'")),
    }
}

fn coerce_update_value(
    field_idx: usize,
    field_ty: FieldType,
    kind: UpdateKind,
    val: TypedVal,
    line_no: usize,
    ctx: &ParseCtx,
) -> Result<IntExpr, String> {
    match field_ty {
        FieldType::Int => match val {
            TypedVal::Int(expr) => Ok(expr.simplify()),
            TypedVal::SymMember(g, _) => Err(format!(
                "line {line_no}: symmetric group '{}' cannot expose raw member IDs; only '==' and '!=' between members preserve symmetry",
                ctx.groups[g].name
            )),
            _ => Err(format!(
                "line {line_no}: cannot assign state value to integer field '{}'",
                ctx.fields[field_idx].name
            )),
        },
        FieldType::Enum(expected_enum) => {
            if kind != UpdateKind::Set {
                return Err(format!(
                    "line {line_no}: cannot use arithmetic update on state field '{}'; use 'set'",
                    ctx.fields[field_idx].name
                ));
            }
            val.resolve_as_enum(expected_enum, line_no, ctx)
                .map(IntExpr::simplify)
        }
    }
}

fn parse_never_claim(rest: &str, line_no: usize, ctx: &ParseCtx) -> Result<Claim, String> {
    if let Some((kw_label, after)) = strip_keyword_prefix(rest, "deadlocks")
        .map(|a| ("deadlocks", a))
        .or_else(|| strip_two_word_prefix(rest, "gets", "stuck").map(|a| ("gets stuck", a)))
    {
        if after.trim().is_empty() {
            return Ok(Claim {
                label: format!("never {kw_label}"),
                kind: ClaimKind::NoDeadlock { unless: None },
            });
        }
        let Some(cond_str) = strip_keyword_prefix(after, "unless") else {
            return Err(format!(
                "line {line_no}: expected 'unless <condition>' after 'never {kw_label}'"
            ));
        };
        let tokens = tokenize(cond_str, line_no)?;
        let env = HashMap::new();
        let mut ep = ExprParser::new(&tokens, line_no, ctx, &env, false, false);
        let unless = ep.parse_bool_expr()?.simplify();
        ep.expect_end()?;
        return Ok(Claim {
            label: format!("never {kw_label} unless {}", format_tokens(&tokens)),
            kind: ClaimKind::NoDeadlock {
                unless: Some(unless),
            },
        });
    }

    // Readable pairwise exclusion: `never two <group> (a, b) with <cond>`
    if let Some(after_two) = strip_keyword_prefix(rest, "two") {
        if let Some((hdr, body)) = after_two.split_once(" with ") {
            if let Some((group_raw, vars_raw)) = hdr.split_once('(') {
                if let Some(vars_inner) = vars_raw.trim().strip_suffix(')') {
                    let group_name = parse_name(group_raw, line_no, "group name", true)?;
                    let &group_idx = ctx.group_names.get(&group_name).ok_or_else(|| {
                        format!("line {line_no}: unknown group '{group_name}'")
                    })?;
                    let vars: Vec<&str> = vars_inner.split(',').map(|s| s.trim()).collect();
                    if vars.len() != 2 {
                        return Err(format!(
                            "line {line_no}: 'never two {group_name} (a, b) with ...' expects exactly two variable names"
                        ));
                    }
                    let v1 = validate_name_tokens(&[vars[0]], line_no, "variable", true)?;
                    let v2 = validate_name_tokens(&[vars[1]], line_no, "variable", true)?;
                    let body_tokens = tokenize(body, line_no)?;
                    let combos = binder_combinations(&[(v1.clone(), group_idx), (v2.clone(), group_idx)], ctx);
                    let mut acc = BoolExpr::Literal(true);
                    for combo in combos {
                        if combo[0].1.member_idx == combo[1].1.member_idx {
                            continue;
                        }
                        let mut env = HashMap::new();
                        for (v, b) in combo {
                            env.insert(v, b);
                        }
                        let mut ep = ExprParser::new(&body_tokens, line_no, ctx, &env, false, false);
                        let cond = ep.parse_bool_expr()?.simplify();
                        ep.expect_end()?;
                        acc = BoolExpr::And(Box::new(acc), Box::new(BoolExpr::Not(Box::new(cond))));
                    }
                    return Ok(Claim {
                        label: format!(
                            "never two {group_name} ({v1}, {v2}) with {}",
                            format_tokens(&body_tokens)
                        ),
                        kind: ClaimKind::Invariant(acc.simplify()),
                    });
                }
            }
        }
    }

    // General forbidden state claim: `never <bool_expr>` == `always not (<bool_expr>)`
    let tokens = tokenize(rest, line_no)?;
    if tokens.is_empty() {
        return Err(format!(
            "line {line_no}: expected 'never deadlocks' or 'never <condition>'"
        ));
    }
    let env = HashMap::new();
    let mut ep = ExprParser::new(&tokens, line_no, ctx, &env, false, false);
    let forbidden = ep.parse_bool_expr()?.simplify();
    ep.expect_end()?;
    Ok(Claim {
        label: format!("never {}", format_tokens(&tokens)),
        kind: ClaimKind::Invariant(BoolExpr::Not(Box::new(forbidden)).simplify()),
    })
}

fn strip_two_word_prefix<'a>(text: &'a str, w1: &str, w2: &str) -> Option<&'a str> {
    let rest = strip_keyword_prefix(text, w1)?;
    strip_keyword_prefix(rest, w2)
}

fn promote_trailing_empty_if_to_guard(items: &mut Vec<ActionBodyItem>) {
    if let Some(ActionBodyItem::IfBlock { body, .. }) = items.last() {
        if body.is_empty() {
            if let Some(ActionBodyItem::IfBlock { line_no, cond, .. }) = items.pop() {
                items.push(ActionBodyItem::Line(line_no, format!("when {cond}")));
            }
        }
    }
}

fn is_bare_monotone_claim(content: &str) -> bool {
    let trimmed = content.trim();
    trimmed.ends_with(" never decreases")
        || trimmed.ends_with(" never increases")
        || trimmed.ends_with(" never changes")
}

fn split_top_level_comma(text: &str) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    for (idx, ch) in text.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => return Some((text[..idx].trim(), text[idx + 1..].trim())),
            _ => {}
        }
    }
    None
}

fn parse_once_claim(
    rest: &str,
    line_no: usize,
    ctx: &ParseCtx,
    env: &HashMap<String, Binding>,
    prefix_label: Option<&str>,
) -> Result<Claim, String> {
    let Some((left, right)) = split_top_level_comma(rest) else {
        return Err(format!(
            "line {line_no}: expected 'once <field> is <value>, it stays <value>'"
        ));
    };
    let stay_rhs = strip_two_word_prefix(right, "it", "stays")
        .or_else(|| strip_keyword_prefix(right, "stays"));
    let pred = if let Some(stay_val) = stay_rhs {
        let Some((lhs_str, val1_str)) = left.split_once(" is ") else {
            return Err(format!(
                "line {line_no}: expected 'once <field> is <value>, it stays <value>'"
            ));
        };
        let cond_toks = tokenize(&format!("{lhs_str} is {val1_str}"), line_no)?;
        let mut ep1 = ExprParser::new(&cond_toks, line_no, ctx, env, false, false);
        let cond = ep1.parse_bool_expr()?.simplify();
        ep1.expect_end()?;

        let next_toks = tokenize(&format!("next {lhs_str} is {stay_val}"), line_no)?;
        let mut ep2 = ExprParser::new(&next_toks, line_no, ctx, env, true, false);
        let next_cond = ep2.parse_bool_expr()?.simplify();
        ep2.expect_end()?;
        BoolExpr::Implies(Box::new(cond), Box::new(next_cond)).simplify()
    } else {
        let cond_toks = tokenize(left, line_no)?;
        let mut ep1 = ExprParser::new(&cond_toks, line_no, ctx, env, false, false);
        let cond = ep1.parse_bool_expr()?.simplify();
        ep1.expect_end()?;

        let next_toks = tokenize(right, line_no)?;
        let mut ep2 = ExprParser::new(&next_toks, line_no, ctx, env, true, false);
        let next_cond = ep2.parse_bool_expr()?.simplify();
        ep2.expect_end()?;
        BoolExpr::Implies(Box::new(cond), Box::new(next_cond)).simplify()
    };
    let label = match prefix_label {
        Some(p) => format!("{p} once {left}, {right}"),
        None => format!("once {left}, {right}"),
    };
    Ok(Claim {
        label,
        kind: ClaimKind::Transition(pred),
    })
}

fn parse_whenever_claim(
    rest: &str,
    line_no: usize,
    ctx: &ParseCtx,
    env: &HashMap<String, Binding>,
    prefix_label: Option<&str>,
) -> Result<Claim, String> {
    let Some((cond_str, body_str)) = split_top_level_comma(rest) else {
        return Err(format!(
            "line {line_no}: expected 'whenever <condition>, <assertion>' or 'whenever <condition>, eventually <target>'"
        ));
    };
    let cond_toks = tokenize(cond_str, line_no)?;
    let mut ep1 = ExprParser::new(&cond_toks, line_no, ctx, env, false, false);
    let cond = ep1.parse_bool_expr()?.simplify();
    ep1.expect_end()?;

    if let Some(target_str) = strip_keyword_prefix(body_str, "eventually") {
        if let Some(persist_str) = strip_keyword_prefix(target_str, "always")
            .or_else(|| strip_keyword_prefix(target_str, "stays"))
        {
            let target_toks = tokenize(persist_str, line_no)?;
            let mut ep2 = ExprParser::new(&target_toks, line_no, ctx, env, false, false);
            let target = ep2.parse_bool_expr()?.simplify();
            ep2.expect_end()?;
            let label = match prefix_label {
                Some(p) => format!("{p} whenever {cond_str}, eventually always {persist_str}"),
                None => format!("whenever {cond_str}, eventually always {persist_str}"),
            };
            return Ok(Claim {
                label,
                kind: ClaimKind::LeadsToAlways {
                    trigger: cond,
                    target,
                },
            });
        }
        let target_toks = tokenize(target_str, line_no)?;
        let mut ep2 = ExprParser::new(&target_toks, line_no, ctx, env, false, false);
        let target = ep2.parse_bool_expr()?.simplify();
        ep2.expect_end()?;
        let label = match prefix_label {
            Some(p) => format!("{p} whenever {cond_str}, eventually {target_str}"),
            None => format!("whenever {cond_str}, eventually {target_str}"),
        };
        return Ok(Claim {
            label,
            kind: ClaimKind::LeadsTo {
                trigger: cond,
                target,
            },
        });
    }

    let assert_toks = tokenize(body_str, line_no)?;
    let mut ep2 = ExprParser::new(&assert_toks, line_no, ctx, env, false, false);
    let assertion = ep2.parse_bool_expr()?.simplify();
    ep2.expect_end()?;
    let label = match prefix_label {
        Some(p) => format!("{p} whenever {cond_str}, {body_str}"),
        None => format!("whenever {cond_str}, {body_str}"),
    };
    Ok(Claim {
        label,
        kind: ClaimKind::Invariant(BoolExpr::Implies(Box::new(cond), Box::new(assertion)).simplify()),
    })
}

fn parse_for_every_claim(
    rest: &str,
    line_no: usize,
    ctx: &ParseCtx,
) -> Result<Vec<Claim>, String> {
    let Some((header_str, body_str)) = rest
        .split_once(':')
        .or_else(|| rest.split_once(" has "))
    else {
        return Err(format!(
            "line {line_no}: expected 'for every VAR in GROUP: <claim>'"
        ));
    };
    let header_tokens = tokenize(header_str.trim(), line_no)?;
    let (binders, filter_toks) = parse_quantifier_header(&header_tokens, line_no, ctx)?;
    let body = body_str.trim();

    let combos = binder_combinations(&binders, ctx);
    let mut out = Vec::new();
    for combo in combos {
        let mut env = HashMap::new();
        let mut member_labels = Vec::new();
        for (var, binding) in combo {
            member_labels.push(format!("{var}={}", binding.member_label));
            env.insert(var, binding);
        }
        let filter = if let Some(ft) = filter_toks {
            let mut ep = ExprParser::new(ft, line_no, ctx, &env, false, false);
            let f = ep.parse_bool_expr()?.simplify();
            ep.expect_end()?;
            f
        } else {
            BoolExpr::Literal(true)
        };
        if matches!(filter, BoolExpr::Literal(false)) {
            continue;
        }
        let prefix = format!("[{}]", member_labels.join(", "));

        if let Some(once_rest) = strip_keyword_prefix(body, "once") {
            let mut c = parse_once_claim(once_rest, line_no, ctx, &env, Some(&prefix))?;
            if !matches!(filter, BoolExpr::Literal(true)) {
                if let ClaimKind::Transition(pred) = c.kind {
                    c.kind = ClaimKind::Transition(
                        BoolExpr::Implies(Box::new(filter), Box::new(pred)).simplify(),
                    );
                }
            }
            out.push(c);
        } else if let Some(whenever_rest) = strip_keyword_prefix(body, "whenever") {
            let mut c = parse_whenever_claim(whenever_rest, line_no, ctx, &env, Some(&prefix))?;
            if !matches!(filter, BoolExpr::Literal(true)) {
                c.kind = match c.kind {
                    ClaimKind::LeadsTo { trigger, target } => ClaimKind::LeadsTo {
                        trigger: BoolExpr::And(Box::new(filter), Box::new(trigger)).simplify(),
                        target,
                    },
                    ClaimKind::Invariant(pred) => ClaimKind::Invariant(
                        BoolExpr::Implies(Box::new(filter), Box::new(pred)).simplify(),
                    ),
                    other => other,
                };
            }
            out.push(c);
        } else {
            let body_toks = tokenize(body, line_no)?;
            if let Some((expr_toks, op, suffix_label)) = strip_monotone_suffix(&body_toks) {
                let mut ep = ExprParser::new(expr_toks, line_no, ctx, &env, false, false);
                let val = ep.parse_int_expr()?;
                ep.expect_end()?;
                let expr = match val {
                    TypedVal::Int(e) => e.simplify(),
                    _ => {
                        return Err(format!(
                            "line {line_no}: 'never {suffix_label}' requires an integer expression"
                        ));
                    }
                };
                let mut pred = BoolExpr::Compare {
                    left: expr.to_next(),
                    op,
                    right: expr,
                }
                .simplify();
                if !matches!(filter, BoolExpr::Literal(true)) {
                    pred = BoolExpr::Implies(Box::new(filter), Box::new(pred)).simplify();
                }
                out.push(Claim {
                    label: format!("{prefix} {} never {suffix_label}", format_tokens(expr_toks)),
                    kind: ClaimKind::Transition(pred),
                });
            } else {
                // General quantified invariant: fold into single invariant below, or check per-member
                let mut ep = ExprParser::new(&body_toks, line_no, ctx, &env, false, false);
                let mut pred = ep.parse_bool_expr()?.simplify();
                ep.expect_end()?;
                if !matches!(filter, BoolExpr::Literal(true)) {
                    pred = BoolExpr::Implies(Box::new(filter), Box::new(pred)).simplify();
                }
                out.push(Claim {
                    label: format!("{prefix} {body}"),
                    kind: ClaimKind::Invariant(pred),
                });
            }
        }
    }
    Ok(out)
}

// Finite models and proofs over infinite streams share precedence and scope.
pub(crate) fn stream_formula(text: &str) -> Result<Temporal<String>, String> {
    parse_temporal(&tokenize(text, 1)?, 1, 0, &|tokens, _| {
        Ok(Temporal::Atom(format_tokens(tokens)))
    })
}

pub(crate) fn signal_formula(
    text: &str,
    line: usize,
    signals: &[&str],
) -> Result<Temporal<crate::model::Signal>, String> {
    use crate::model::Signal;
    parse_temporal(&tokenize(text, line)?, line, 0, &|tokens, _| {
        let [Token::Word(word)] = tokens else {
            return Err(format!("line {line}: expected one signal, got '{}'", format_tokens(tokens)));
        };
        let signal = match word.as_str() {
            "true" => Signal::Constant(true),
            "false" => Signal::Constant(false),
            other => Signal::Input(signals.iter().position(|&s| s == other)
                .ok_or_else(|| format!("line {line}: unknown signal '{other}'"))?),
        };
        Ok(Temporal::Atom(signal))
    })
}

fn model_temporal(
    tokens: &[Token],
    line: usize,
    ctx: &ParseCtx,
    env: &HashMap<String, Binding>,
    depth: usize,
) -> Result<Temporal, String> {
    parse_temporal(tokens, line, depth, &|part, depth| {
        let every = part[0].is_word("every");
        if every || part[0].is_word("some") || part[0].is_word("any") {
            let at = find_top_level_has_or_colon(part)
                .ok_or_else(|| format!("line {line}: expected 'every NAME in GROUP: CONDITION'"))?;
            let (binders, filter) = parse_quantifier_header(&part[1..at], line, ctx)?;
            if binders.iter().any(|(name, _)| env.contains_key(name)) {
                return Err(format!("line {line}: temporal variable shadows an outer binder"));
            }
            let mut cases = Vec::new();
            for combo in binder_combinations(&binders, ctx) {
                let mut scope = env.clone();
                scope.extend(combo);
                let mut body = model_temporal(&part[at + 1..], line, ctx, &scope, depth + 1)?;
                if let Some(filter) = filter {
                    let mut parser = ExprParser::new(filter, line, ctx, &scope, false, false);
                    let test = parser.parse_bool_expr()?.simplify();
                    parser.expect_end()?;
                    body = if every {
                        Temporal::Implies(Box::new(Temporal::Atom(TemporalTest::State(test))), Box::new(body))
                    } else {
                        Temporal::And(Box::new(Temporal::Atom(TemporalTest::State(test))), Box::new(body))
                    };
                }
                cases.push(body);
            }
            // Keep the formula depth logarithmic in the number of members.
            while cases.len() > 1 {
                let mut pairs = Vec::new();
                let mut iter = cases.into_iter();
                while let Some(left) = iter.next() {
                    pairs.push(match iter.next() {
                        Some(right) if every => Temporal::And(Box::new(left), Box::new(right)),
                        Some(right) => Temporal::Or(Box::new(left), Box::new(right)),
                        None => left,
                    });
                }
                cases = pairs;
            }
            return Ok(cases.pop().unwrap_or(Temporal::Atom(TemporalTest::State(BoolExpr::Literal(every)))));
        }
        let step = part[0].is_word("step") && matches!(part.get(1), Some(Token::LParen));
        let mut parser = ExprParser::new(&part[usize::from(step)..], line, ctx, env, step, false);
        let expr = parser.parse_bool_expr()?.simplify();
        parser.expect_end()?;
        Ok(Temporal::Atom(if step { TemporalTest::Step(expr) } else { TemporalTest::State(expr) }))
    })
}

fn parse_temporal<P>(
    tokens: &[Token],
    line: usize,
    depth: usize,
    atom: &impl Fn(&[Token], usize) -> Result<Temporal<P>, String>,
) -> Result<Temporal<P>, String> {
    use Temporal::*;
    if tokens.is_empty() {
        return Err(format!("line {line}: expected a condition in 'on every run'"));
    }
    if depth > 128 {
        return Err(format!("line {line}: temporal expression nested too deeply"));
    }

    if ["every", "some", "any"].iter().any(|word| tokens[0].is_word(word)) {
        return atom(tokens, depth);
    }
    let sub = |part: &[Token]| parse_temporal(part, line, depth + 1, atom).map(Box::new);
    for op in ["implies", "or", "and", "until", "unless", "releases"] {
        if let Some(i) = find_top_level_word(tokens, op) {
            let left = sub(&tokens[..i])?;
            let right = sub(&tokens[i + 1..])?;
            return Ok(match op {
                "implies" => Implies(left, right),
                "or" => Or(left, right),
                "and" => And(left, right),
                "unless" => Unless(left, right),
                "releases" => Not(Box::new(Until(Box::new(Not(left)), Box::new(Not(right))))),
                _ => Until(left, right),
            });
        }
    }

    let first = &tokens[0];
    if first.is_word("not") {
        return Ok(Not(sub(&tokens[1..])?));
    }
    if first.is_word("next") {
        return Ok(Next(sub(&tokens[1..])?));
    }
    if first.is_word("eventually") || first.is_word("always") {
        let condition = sub(&tokens[1..])?;
        return Ok(if first.is_word("always") {
            Always(condition)
        } else {
            Eventually(condition)
        });
    }

    // Only strip a pair enclosing the entire expression. (x + 1) is (y + 2)
    // is a single state predicate.
    if matches!(first, Token::LParen) {
        let mut level = 0;
        for (i, token) in tokens.iter().enumerate() {
            match token {
                Token::LParen => level += 1,
                Token::RParen => level -= 1,
                _ => {}
            }
            if level == 0 {
                if i + 1 == tokens.len() {
                    return parse_temporal(&tokens[1..i], line, depth + 1, atom);
                }
                break;
            }
        }
    }
    atom(tokens, depth)
}

fn parse_eventually_claim(rest: &str, line_no: usize, ctx: &ParseCtx) -> Result<Claim, String> {
    if let Some(stay_rest) = strip_keyword_prefix(rest, "always")
        .or_else(|| strip_keyword_prefix(rest, "stays"))
    {
        let tokens = tokenize(stay_rest, line_no)?;
        if tokens.is_empty() {
            return Err(format!(
                "line {line_no}: missing predicate after 'eventually always'/'eventually stays'"
            ));
        }
        let env = HashMap::new();
        let mut ep = ExprParser::new(&tokens, line_no, ctx, &env, false, false);
        let target = ep.parse_bool_expr()?.simplify();
        ep.expect_end()?;
        return Ok(Claim {
            label: format!("eventually always {}", format_tokens(&tokens)),
            kind: ClaimKind::EventuallyAlways(target),
        });
    }
    let tokens = tokenize(rest, line_no)?;
    if tokens.is_empty() {
        return Err(format!("line {line_no}: missing predicate after 'eventually'"));
    }
    let env = HashMap::new();
    let mut ep = ExprParser::new(&tokens, line_no, ctx, &env, false, false);
    let target = ep.parse_bool_expr()?.simplify();
    ep.expect_end()?;
    Ok(Claim {
        label: format!("eventually {}", format_tokens(&tokens)),
        kind: ClaimKind::Eventually { target, before: None },
    })
}

fn parse_always_eventually_claim(
    rest: &str,
    line_no: usize,
    ctx: &ParseCtx,
    prefix: &str,
) -> Result<Claim, String> {
    let tokens = tokenize(rest, line_no)?;
    if tokens.is_empty() {
        return Err(format!("line {line_no}: missing predicate after '{prefix}'"));
    }
    let env = HashMap::new();
    let mut ep = ExprParser::new(&tokens, line_no, ctx, &env, false, false);
    let target = ep.parse_bool_expr()?.simplify();
    ep.expect_end()?;
    Ok(Claim {
        label: format!("{prefix} {}", format_tokens(&tokens)),
        kind: ClaimKind::AlwaysEventually(target),
    })
}

fn parse_always_claim(rest: &str, line_no: usize, ctx: &ParseCtx) -> Result<Vec<Claim>, String> {
    if let Some(ev_rest) = strip_keyword_prefix(rest, "eventually") {
        return Ok(vec![parse_always_eventually_claim(
            ev_rest,
            line_no,
            ctx,
            "always eventually",
        )?]);
    }
    if let Some(step_rest) = strip_keyword_prefix(rest, "step") {
        let tokens = tokenize(step_rest, line_no)?;
        if tokens.is_empty() {
            return Err(format!("line {line_no}: missing predicate after 'always step'"));
        }
        let env = HashMap::new();
        let mut ep = ExprParser::new(&tokens, line_no, ctx, &env, true, false);
        let expr = ep.parse_bool_expr()?.simplify();
        ep.expect_end()?;
        return Ok(vec![Claim {
            label: format!("step {}", format_tokens(&tokens)),
            kind: ClaimKind::Transition(expr),
        }]);
    }

    let tokens = tokenize(rest, line_no)?;
    if tokens.is_empty() {
        return Err(format!("line {line_no}: missing claim after 'always'"));
    }

    // Check quantified `every <binders> [where <filter>] (has | :) <body with leads to | never ...>`
    if tokens[0].is_word("every") {
        if let Some(has_pos) = find_top_level_has_or_colon(&tokens) {
            let body_tokens = &tokens[has_pos + 1..];
            let has_leads_to = find_top_level_phrase(body_tokens, &["leads", "to"]).is_some();
            let has_monotone = strip_monotone_suffix(body_tokens).is_some();
            if has_leads_to || has_monotone {
                return parse_quantified_special_claim(&tokens, has_pos, line_no, ctx);
            }
        }
    }

    // Check `always <trigger> leads to <target>`
    if let Some(pos) = find_top_level_phrase(&tokens, &["leads", "to"]) {
        let trigger_toks = &tokens[..pos];
        let target_toks = &tokens[pos + 2..];
        if trigger_toks.is_empty() || target_toks.is_empty() {
            return Err(format!(
                "line {line_no}: 'leads to' requires a condition before and a target after"
            ));
        }
        let env = HashMap::new();
        let mut ep1 = ExprParser::new(trigger_toks, line_no, ctx, &env, false, false);
        let trigger = ep1.parse_bool_expr()?.simplify();
        ep1.expect_end()?;
        let mut ep2 = ExprParser::new(target_toks, line_no, ctx, &env, false, false);
        let target = ep2.parse_bool_expr()?.simplify();
        ep2.expect_end()?;
        let label = format!(
            "{} leads to {}",
            format_tokens(trigger_toks),
            format_tokens(target_toks)
        );
        return Ok(vec![Claim {
            label,
            kind: ClaimKind::LeadsTo { trigger, target },
        }]);
    }

    // Check `always <expr> never decreases|increases|changes`
    if let Some((expr_toks, op, suffix_label)) = strip_monotone_suffix(&tokens) {
        if expr_toks.is_empty() {
            return Err(format!(
                "line {line_no}: missing expression before 'never {suffix_label}'"
            ));
        }
        let env = HashMap::new();
        let mut ep = ExprParser::new(expr_toks, line_no, ctx, &env, false, false);
        let val = ep.parse_int_expr()?;
        ep.expect_end()?;
        let expr = match val {
            TypedVal::Int(e) => e.simplify(),
            _ => {
                return Err(format!(
                    "line {line_no}: 'never {suffix_label}' requires an integer expression"
                ));
            }
        };
        let next_expr = expr.to_next();
        let pred = BoolExpr::Compare {
            left: next_expr,
            op,
            right: expr,
        }
        .simplify();
        return Ok(vec![Claim {
            label: format!("{} never {suffix_label}", format_tokens(expr_toks)),
            kind: ClaimKind::Transition(pred),
        }]);
    }

    // Check `always <assertion> when <condition>` (single top-level `when`)
    let when_positions = find_all_top_level_word(&tokens, "when");
    if when_positions.len() > 1 {
        return Err(format!(
            "line {line_no}: claim can contain at most one top-level 'when' condition"
        ));
    }
    if let Some(&pos) = when_positions.first() {
        let assert_toks = &tokens[..pos];
        let cond_toks = &tokens[pos + 1..];
        if assert_toks.is_empty() || cond_toks.is_empty() {
            return Err(format!(
                "line {line_no}: conditional claim requires a predicate before and after 'when'"
            ));
        }
        let env = HashMap::new();
        let mut ep1 = ExprParser::new(assert_toks, line_no, ctx, &env, false, false);
        let predicate = ep1.parse_bool_expr()?.simplify();
        ep1.expect_end()?;
        let mut ep2 = ExprParser::new(cond_toks, line_no, ctx, &env, false, false);
        let condition = ep2.parse_bool_expr()?.simplify();
        ep2.expect_end()?;
        let label = format!(
            "{} when {}",
            format_tokens(assert_toks),
            format_tokens(cond_toks)
        );
        return Ok(vec![Claim {
            label,
            kind: ClaimKind::Invariant(
                BoolExpr::Implies(Box::new(condition), Box::new(predicate)).simplify(),
            ),
        }]);
    }

    // Standard `always <bool_expr>`
    let env = HashMap::new();
    let mut ep = ExprParser::new(&tokens, line_no, ctx, &env, false, false);
    let expr = ep.parse_bool_expr()?.simplify();
    ep.expect_end()?;
    Ok(vec![Claim {
        label: format_tokens(&tokens),
        kind: ClaimKind::Invariant(expr),
    }])
}

fn parse_quantified_special_claim(
    tokens: &[Token],
    has_pos: usize,
    line_no: usize,
    ctx: &ParseCtx,
) -> Result<Vec<Claim>, String> {
    let header_tokens = &tokens[1..has_pos];
    let (binders, filter_toks) = parse_quantifier_header(header_tokens, line_no, ctx)?;
    let body_tokens = &tokens[has_pos + 1..];

    let combos = binder_combinations(&binders, ctx);
    let mut claims = Vec::new();
    for combo in combos {
        let mut env = HashMap::new();
        let mut member_labels = Vec::new();
        for (var, binding) in combo {
            member_labels.push(format!("{var}={}", binding.member_label));
            env.insert(var, binding);
        }
        let filter = if let Some(ft) = filter_toks {
            let mut ep = ExprParser::new(ft, line_no, ctx, &env, false, false);
            let f = ep.parse_bool_expr()?.simplify();
            ep.expect_end()?;
            f
        } else {
            BoolExpr::Literal(true)
        };
        if matches!(filter, BoolExpr::Literal(false)) {
            continue;
        }

        if let Some(pos) = find_top_level_phrase(body_tokens, &["leads", "to"]) {
            let trigger_toks = &body_tokens[..pos];
            let target_toks = &body_tokens[pos + 2..];
            let mut ep1 = ExprParser::new(trigger_toks, line_no, ctx, &env, false, false);
            let mut trigger = ep1.parse_bool_expr()?.simplify();
            ep1.expect_end()?;
            if !matches!(filter, BoolExpr::Literal(true)) {
                trigger = BoolExpr::And(Box::new(filter), Box::new(trigger)).simplify();
            }
            let mut ep2 = ExprParser::new(target_toks, line_no, ctx, &env, false, false);
            let target = ep2.parse_bool_expr()?.simplify();
            ep2.expect_end()?;
            claims.push(Claim {
                label: format!(
                    "[{}] {} leads to {}",
                    member_labels.join(", "),
                    format_tokens(trigger_toks),
                    format_tokens(target_toks)
                ),
                kind: ClaimKind::LeadsTo { trigger, target },
            });
        } else if let Some((expr_toks, op, suffix_label)) = strip_monotone_suffix(body_tokens) {
            let mut ep = ExprParser::new(expr_toks, line_no, ctx, &env, false, false);
            let val = ep.parse_int_expr()?;
            ep.expect_end()?;
            let expr = match val {
                TypedVal::Int(e) => e.simplify(),
                _ => {
                    return Err(format!(
                        "line {line_no}: 'never {suffix_label}' requires an integer expression"
                    ));
                }
            };
            let next_expr = expr.to_next();
            let mut pred = BoolExpr::Compare {
                left: next_expr,
                op,
                right: expr,
            }
            .simplify();
            if !matches!(filter, BoolExpr::Literal(true)) {
                pred = BoolExpr::Implies(Box::new(filter), Box::new(pred)).simplify();
            }
            claims.push(Claim {
                label: format!(
                    "[{}] {} never {suffix_label}",
                    member_labels.join(", "),
                    format_tokens(expr_toks)
                ),
                kind: ClaimKind::Transition(pred),
            });
        }
    }
    Ok(claims)
}

fn parse_quantifier_header<'a>(
    header_tokens: &'a [Token],
    line_no: usize,
    ctx: &ParseCtx,
) -> Result<(Vec<(String, usize)>, Option<&'a [Token]>), String> {
    let where_pos = find_top_level_word(header_tokens, "where");
    let (binder_toks, filter_toks) = match where_pos {
        Some(pos) => (&header_tokens[..pos], Some(&header_tokens[pos + 1..])),
        None => (header_tokens, None),
    };
    let binder_str = format_tokens(binder_toks);
    let binders = parse_binder_list(&binder_str, line_no, ctx)?;
    Ok((binders, filter_toks))
}

fn strip_monotone_suffix(tokens: &[Token]) -> Option<(&[Token], Comparison, &'static str)> {
    if tokens.len() < 2 {
        return None;
    }
    let last2 = &tokens[tokens.len() - 2..];
    if !last2[0].is_word("never") {
        return None;
    }
    let (op, label) = match &last2[1] {
        Token::Word(w) if w == "decreases" => (Comparison::Ge, "decreases"),
        Token::Word(w) if w == "increases" => (Comparison::Le, "increases"),
        Token::Word(w) if w == "changes" => (Comparison::Eq, "changes"),
        _ => return None,
    };
    Some((&tokens[..tokens.len() - 2], op, label))
}

fn find_top_level_has_or_colon(tokens: &[Token]) -> Option<usize> {
    let mut depth = 0usize;
    for (i, tok) in tokens.iter().enumerate() {
        match tok {
            Token::LParen => depth += 1,
            Token::RParen => depth = depth.saturating_sub(1),
            _ if depth == 0 && (tok.is_word("has") || matches!(tok, Token::Colon)) => {
                return Some(i);
            }
            _ => {}
        }
    }
    None
}

fn find_top_level_word(tokens: &[Token], word: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (i, tok) in tokens.iter().enumerate() {
        match tok {
            Token::LParen => depth += 1,
            Token::RParen => depth = depth.saturating_sub(1),
            _ if depth == 0 && tok.is_word(word) => return Some(i),
            _ => {}
        }
    }
    None
}

fn find_all_top_level_word(tokens: &[Token], word: &str) -> Vec<usize> {
    let mut depth = 0usize;
    let mut res = Vec::new();
    for (i, tok) in tokens.iter().enumerate() {
        match tok {
            Token::LParen => depth += 1,
            Token::RParen => depth = depth.saturating_sub(1),
            _ if depth == 0 && tok.is_word(word) => res.push(i),
            _ => {}
        }
    }
    res
}

fn find_top_level_phrase(tokens: &[Token], phrase: &[&str]) -> Option<usize> {
    let mut depth = 0usize;
    for i in 0..tokens.len() {
        match &tokens[i] {
            Token::LParen => depth += 1,
            Token::RParen => depth = depth.saturating_sub(1),
            _ if depth == 0 && i + phrase.len() <= tokens.len() => {
                if phrase.iter().enumerate().all(|(j, &w)| tokens[i + j].is_word(w)) {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

#[derive(Debug, Clone)]
enum TypedVal {
    Int(IntExpr),
    Enum(usize, IntExpr),
    AmbiguousEnum(String, Vec<(usize, usize)>),
    SymMember(usize, usize),
}

impl TypedVal {
    fn resolve_as_enum(
        self,
        expected_enum: usize,
        line_no: usize,
        ctx: &ParseCtx,
    ) -> Result<IntExpr, String> {
        match self {
            TypedVal::Enum(actual, expr) if actual == expected_enum => Ok(expr),
            TypedVal::Enum(actual, _) => Err(format!(
                "line {line_no}: state type mismatch: expected '{}', got '{}'",
                ctx.enums[expected_enum].name, ctx.enums[actual].name
            )),
            TypedVal::AmbiguousEnum(name, options) => {
                for (e_idx, v_idx) in options {
                    if e_idx == expected_enum {
                        return Ok(IntExpr::Literal(v_idx as i32));
                    }
                }
                Err(format!(
                    "line {line_no}: '{name}' is not a state of '{}'",
                    ctx.enums[expected_enum].name
                ))
            }
            TypedVal::Int(_) => Err(format!(
                "line {line_no}: expected a state of '{}', got an integer",
                ctx.enums[expected_enum].name
            )),
            TypedVal::SymMember(g, _) => Err(format!(
                "line {line_no}: symmetric group '{}' cannot expose raw member IDs; only '==' and '!=' between members preserve symmetry",
                ctx.groups[g].name
            )),
        }
    }
}

struct ExprParser<'a> {
    tokens: &'a [Token],
    pos: usize,
    line_no: usize,
    ctx: &'a ParseCtx,
    env: &'a HashMap<String, Binding>,
    allow_next: bool,
    params_only: bool,
}

impl<'a> ExprParser<'a> {
    fn new(
        tokens: &'a [Token],
        line_no: usize,
        ctx: &'a ParseCtx,
        env: &'a HashMap<String, Binding>,
        allow_next: bool,
        params_only: bool,
    ) -> Self {
        Self {
            tokens,
            pos: 0,
            line_no,
            ctx,
            env,
            allow_next,
            params_only,
        }
    }

    fn peek(&self) -> Option<&'a Token> {
        self.tokens.get(self.pos)
    }

    fn next_tok(&mut self) -> Option<&'a Token> {
        let tok = self.tokens.get(self.pos)?;
        self.pos += 1;
        Some(tok)
    }

    fn expect_end(&self) -> Result<(), String> {
        if self.pos < self.tokens.len() {
            return Err(format!(
                "line {}: unexpected token '{}' in expression",
                self.line_no,
                format_tokens(&self.tokens[self.pos..self.pos + 1])
            ));
        }
        Ok(())
    }

    fn parse_bool_expr(&mut self) -> Result<BoolExpr, String> {
        self.parse_implies()
    }

    fn parse_implies(&mut self) -> Result<BoolExpr, String> {
        // Plain-English implication: `if <cond> then <conseq>` (without `else`).
        if self.peek().is_some_and(|t| t.is_word("if")) {
            let saved = self.pos;
            self.next_tok();
            if let Ok(cond) = self.parse_or() {
                if self.peek().is_some_and(|t| t.is_word("then")) {
                    self.next_tok();
                    if let Ok(conseq) = self.parse_implies() {
                        if !self.peek().is_some_and(|t| t.is_word("else")) {
                            return Ok(BoolExpr::Implies(Box::new(cond), Box::new(conseq)));
                        }
                    }
                }
            }
            self.pos = saved;
        }
        let left = self.parse_or()?;
        if matches!(self.peek(), Some(Token::Arrow)) || self.peek().is_some_and(|t| t.is_word("implies")) {
            self.next_tok();
            let right = self.parse_implies()?;
            Ok(BoolExpr::Implies(Box::new(left), Box::new(right)))
        } else {
            Ok(left)
        }
    }

    fn parse_or(&mut self) -> Result<BoolExpr, String> {
        let mut left = self.parse_and()?;
        while self.peek().is_some_and(|t| t.is_word("or")) {
            self.next_tok();
            let right = self.parse_and()?;
            left = BoolExpr::Or(Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_and(&mut self) -> Result<BoolExpr, String> {
        let mut left = self.parse_not()?;
        while self.peek().is_some_and(|t| t.is_word("and")) {
            self.next_tok();
            let right = self.parse_not()?;
            left = BoolExpr::And(Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn parse_not(&mut self) -> Result<BoolExpr, String> {
        if self.peek().is_some_and(|t| t.is_word("not")) {
            self.next_tok();
            let inner = self.parse_not()?;
            Ok(BoolExpr::Not(Box::new(inner)))
        } else {
            self.parse_bool_primary()
        }
    }

    fn parse_bool_primary(&mut self) -> Result<BoolExpr, String> {
        if self.peek().is_some_and(|t| t.is_word("enabled"))
            && matches!(self.tokens.get(self.pos + 1), Some(Token::LParen))
        {
            return self.parse_enabled();
        }
        if self.peek().is_some_and(|t| t.is_word("true")) {
            self.next_tok();
            return Ok(BoolExpr::Literal(true));
        }
        if self.peek().is_some_and(|t| t.is_word("false")) {
            self.next_tok();
            return Ok(BoolExpr::Literal(false));
        }
        if self.peek().is_some_and(|t| t.is_word("every")) {
            return self.parse_quantifier(true);
        }
        if self.peek().is_some_and(|t| t.is_word("some") || t.is_word("any")) {
            return self.parse_quantifier(false);
        }
        // Check if this is a boolean `define` macro name (only when NOT followed by comparison/arith op)
        if let Some(Token::Word(_)) = self.peek() {
            let saved = self.pos;
            let mut words = Vec::new();
            while let Some(Token::Word(w)) = self.peek() {
                if EXPR_STOP_WORDS.contains(&w.as_str()) {
                    break;
                }
                words.push(w.as_str());
                self.next_tok();
            }
            let cand = words.join(" ");
            // Check `<set_name> is [not] empty`
            if let Some(&s_idx) = self.ctx.set_names.get(&cand) {
                if self.peek().is_some_and(|t| t.is_word("is")) {
                    self.next_tok();
                    let negated = if self.peek().is_some_and(|t| t.is_word("not")) {
                        self.next_tok();
                        true
                    } else {
                        false
                    };
                    self.require_state()?;
                    if ["a", "subbag", "of"].iter().enumerate().all(|(i, word)| {
                        self.tokens.get(self.pos + i).is_some_and(|t| t.is_word(word))
                    }) {
                        return self.subbag(s_idx, negated);
                    }
                    if self.peek().is_some_and(|t| t.is_word("empty")) {
                        self.next_tok();
                        let size_expr = set_size_expr(&self.ctx.sets[s_idx]);
                        return Ok(BoolExpr::Compare {
                            left: size_expr,
                            op: if negated { Comparison::Gt } else { Comparison::Eq },
                            right: IntExpr::Literal(0),
                        });
                    }
                }
            }
            // Check `<queue_name> is [not] empty` or `<queue_name> is [not] full`
            if let Some(&q_idx) = self.ctx.queue_names.get(&cand) {
                if self.peek().is_some_and(|t| t.is_word("is")) {
                    self.next_tok();
                    let negated = if self.peek().is_some_and(|t| t.is_word("not")) {
                        self.next_tok();
                        true
                    } else {
                        false
                    };
                    self.require_state()?;
                    if self.peek().is_some_and(|t| t.is_word("empty")) {
                        self.next_tok();
                        let q = &self.ctx.queues[q_idx];
                        return Ok(BoolExpr::Compare {
                            left: IntExpr::Field(q.len_field),
                            op: if negated { Comparison::Gt } else { Comparison::Eq },
                            right: IntExpr::Literal(0),
                        });
                    }
                    if self.peek().is_some_and(|t| t.is_word("full")) {
                        self.next_tok();
                        let q = &self.ctx.queues[q_idx];
                        return Ok(BoolExpr::Compare {
                            left: IntExpr::Field(q.len_field),
                            op: if negated { Comparison::Lt } else { Comparison::Eq },
                            right: IntExpr::Literal(q.capacity as i32),
                        });
                    }
                }
            }
            if let Some(def_toks) = self.ctx.defines.get(&cand) {
                if self.peek_comparison_op().is_none()
                    && !matches!(self.peek(), Some(Token::Plus | Token::Minus | Token::Star))
                {
                    let empty_env = HashMap::new();
                    let mut dep = ExprParser::new(
                        def_toks,
                        self.line_no,
                        self.ctx,
                        &empty_env,
                        self.allow_next,
                        self.params_only,
                    );
                    if let Ok(bexpr) = dep.parse_bool_expr() {
                        if dep.expect_end().is_ok() {
                            return Ok(bexpr);
                        }
                    }
                }
            }
            self.pos = saved;
        }
        // Parenthesized boolean expression vs parenthesized integer expression on LHS of comparison
        if matches!(self.peek(), Some(Token::LParen)) {
            let saved = self.pos;
            self.next_tok();
            if let Ok(inner) = self.parse_bool_expr() {
                if matches!(self.peek(), Some(Token::RParen)) {
                    self.next_tok();
                    // Make sure this isn't `(a + b) <= c`! Since `parse_bool_expr` only succeeds on
                    // comparisons/booleans, if it succeeded it was genuinely a boolean expression.
                    return Ok(inner);
                }
            }
            self.pos = saved;
        }

        // Otherwise must be a comparison or set membership (`<elem> is [not] in <set>`)
        let left = self.parse_int_expr()?;
        if self.peek().is_some_and(|t| t.is_word("is")) {
            let saved = self.pos;
            self.next_tok();
            let negated = if self.peek().is_some_and(|t| t.is_word("not")) {
                self.next_tok();
                true
            } else {
                false
            };
            if self.peek().is_some_and(|t| t.is_word("in")) {
                self.next_tok();
                let mut words = Vec::new();
                while let Some(Token::Word(w)) = self.peek() {
                    if EXPR_STOP_WORDS.contains(&w.as_str()) {
                        break;
                    }
                    words.push(w.as_str());
                    self.next_tok();
                }
                let set_name = words.join(" ");
                let &s_idx = self.ctx.set_names.get(&set_name).ok_or_else(|| {
                    format!("line {}: unknown set '{set_name}' after 'in'", self.line_no)
                })?;
                return self.build_set_membership(left, s_idx, negated);
            }
            self.pos = saved;
        }
        let op = self.parse_comparison_op()?;
        let right = self.parse_int_expr()?;

        // Reject chained comparisons like `0 <= x <= 1`
        if self.peek_comparison_op().is_some() {
            return Err(format!(
                "line {}: predicate must contain exactly one comparison operator",
                self.line_no
            ));
        }

        self.build_comparison(left, op, right)
    }

    fn parse_quantifier(&mut self, is_every: bool) -> Result<BoolExpr, String> {
        self.next_tok(); // consume `every` or `some`
        // Scan until matching top-level `has`
        let start = self.pos;
        let mut depth = 0usize;
        let mut has_pos = None;
        let mut i = start;
        while i < self.tokens.len() {
            match &self.tokens[i] {
                Token::LParen => depth += 1,
                Token::RParen => {
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                }
                _ if depth == 0
                    && (self.tokens[i].is_word("has") || matches!(self.tokens[i], Token::Colon)) =>
                {
                    has_pos = Some(i);
                    break;
                }
                _ => {}
            }
            i += 1;
        }
        let Some(has_idx) = has_pos else {
            return Err(format!(
                "line {}: expected ':' or 'has' in '{}' quantifier",
                self.line_no,
                if is_every { "every" } else { "some/any" }
            ));
        };
        let header_toks = &self.tokens[start..has_idx];
        let (binders, filter_toks) = parse_quantifier_header(header_toks, self.line_no, self.ctx)?;
        for (v, _) in &binders {
            if self.env.contains_key(v) {
                return Err(format!(
                    "line {}: quantifier variable '{v}' shadows an outer binder",
                    self.line_no
                ));
            }
        }
        let body_start = has_idx + 1;
        // Parse the body for each binding combination; all combinations consume the same number of tokens!
        let combos = binder_combinations(&binders, self.ctx);
        let mut end_pos = body_start;
        let mut acc = BoolExpr::Literal(is_every);
        for combo in combos {
            let mut inner_env = self.env.clone();
            for (var, binding) in combo {
                inner_env.insert(var, binding);
            }
            let filter = if let Some(ft) = filter_toks {
                let mut fep =
                    ExprParser::new(ft, self.line_no, self.ctx, &inner_env, self.allow_next, self.params_only);
                let f = fep.parse_bool_expr()?.simplify();
                fep.expect_end()?;
                f
            } else {
                BoolExpr::Literal(true)
            };
            let mut bep = ExprParser::new(
                &self.tokens[body_start..],
                self.line_no,
                self.ctx,
                &inner_env,
                self.allow_next,
                self.params_only,
            );
            let body = bep.parse_bool_expr()?.simplify();
            end_pos = body_start + bep.pos;

            if matches!(filter, BoolExpr::Literal(false)) {
                continue;
            }
            let item = match (is_every, filter) {
                (true, BoolExpr::Literal(true)) => body,
                (true, f) => BoolExpr::Implies(Box::new(f), Box::new(body)),
                (false, BoolExpr::Literal(true)) => body,
                (false, f) => BoolExpr::And(Box::new(f), Box::new(body)),
            };
            acc = if is_every {
                BoolExpr::And(Box::new(acc), Box::new(item))
            } else {
                BoolExpr::Or(Box::new(acc), Box::new(item))
            };
        }
        self.pos = end_pos;
        Ok(acc.simplify())
    }

    fn peek_comparison_op(&self) -> Option<(Comparison, usize)> {
        let op = match self.peek()? {
            Token::Eq => Comparison::Eq,
            Token::Ne => Comparison::Ne,
            Token::Lt => Comparison::Lt,
            Token::Le => Comparison::Le,
            Token::Gt => Comparison::Gt,
            Token::Ge => Comparison::Ge,
            Token::Word(w) if w == "is" => {
                return Some(Comparison::starting_with_is(&self.tokens[self.pos..], Token::is_word));
            }
            _ => return None,
        };
        Some((op, 1))
    }

    fn parse_comparison_op(&mut self) -> Result<Comparison, String> {
        let Some((op, width)) = self.peek_comparison_op() else {
            return Err(format!(
                "line {}: predicate missing comparison operator (==, !=, is, is not, <, <=, >, >=)",
                self.line_no
            ));
        };
        self.pos += width;
        Ok(op)
    }

    fn build_comparison(
        &self,
        left: TypedVal,
        op: Comparison,
        right: TypedVal,
    ) -> Result<BoolExpr, String> {
        match (left, right) {
            (TypedVal::Int(l), TypedVal::Int(r)) => Ok(BoolExpr::Compare {
                left: l,
                op,
                right: r,
            }),
            (TypedVal::Enum(e_idx, l), other) => {
                if !matches!(op, Comparison::Eq | Comparison::Ne) {
                    return Err(format!(
                        "line {}: state values only support '==' and '!=' comparisons",
                        self.line_no
                    ));
                }
                let r = other.resolve_as_enum(e_idx, self.line_no, self.ctx)?;
                Ok(BoolExpr::Compare {
                    left: l,
                    op,
                    right: r,
                })
            }
            (other, TypedVal::Enum(e_idx, r)) => {
                if !matches!(op, Comparison::Eq | Comparison::Ne) {
                    return Err(format!(
                        "line {}: state values only support '==' and '!=' comparisons",
                        self.line_no
                    ));
                }
                let l = other.resolve_as_enum(e_idx, self.line_no, self.ctx)?;
                Ok(BoolExpr::Compare {
                    left: l,
                    op,
                    right: r,
                })
            }
            (TypedVal::SymMember(g1, m1), TypedVal::SymMember(g2, m2)) if g1 == g2 => match op {
                Comparison::Eq => Ok(BoolExpr::Literal(m1 == m2)),
                Comparison::Ne => Ok(BoolExpr::Literal(m1 != m2)),
                _ => Err(format!(
                    "line {}: symmetric group '{}' only supports '==' and '!=' between members (ordering breaks symmetry)",
                    self.line_no, self.ctx.groups[g1].name
                )),
            },
            (TypedVal::SymMember(g, _), _) | (_, TypedVal::SymMember(g, _)) => Err(format!(
                "line {}: symmetric group '{}' cannot expose raw member IDs; only '==' and '!=' between members preserve symmetry",
                self.line_no, self.ctx.groups[g].name
            )),
            (TypedVal::AmbiguousEnum(name, _), _) | (_, TypedVal::AmbiguousEnum(name, _)) => Err(
                format!(
                    "line {}: ambiguous state comparison involving '{name}'; compare against a typed state field",
                    self.line_no
                ),
            ),
        }
    }

    fn parse_int_expr(&mut self) -> Result<TypedVal, String> {
        let mut left = self.parse_term()?;
        while matches!(self.peek(), Some(Token::Plus | Token::Minus)) {
            let is_add = matches!(self.next_tok(), Some(Token::Plus));
            let right = self.parse_term()?;
            let l = self.expect_int(left, if is_add { "+" } else { "-" })?;
            let r = self.expect_int(right, if is_add { "+" } else { "-" })?;
            left = TypedVal::Int(if is_add {
                IntExpr::Add(Box::new(l), Box::new(r))
            } else {
                IntExpr::Sub(Box::new(l), Box::new(r))
            });
        }
        Ok(left)
    }

    fn parse_term(&mut self) -> Result<TypedVal, String> {
        let mut left = self.parse_unary()?;
        while matches!(self.peek(), Some(Token::Star)) {
            self.next_tok();
            let right = self.parse_unary()?;
            let l = self.expect_int(left, "*")?;
            let r = self.expect_int(right, "*")?;
            left = TypedVal::Int(IntExpr::Mul(Box::new(l), Box::new(r)));
        }
        Ok(left)
    }

    fn parse_unary(&mut self) -> Result<TypedVal, String> {
        if matches!(self.peek(), Some(Token::Minus)) {
            self.next_tok();
            if let Some(&Token::Int(n)) = self.peek() {
                self.next_tok();
                let neg = -n;
                let v = i32::try_from(neg).map_err(|_| {
                    format!(
                        "line {}: invalid signed 32-bit integer '-{n}'",
                        self.line_no
                    )
                })?;
                return Ok(TypedVal::Int(IntExpr::Literal(v)));
            }
            let inner = self.parse_unary()?;
            let e = self.expect_int(inner, "-")?;
            return Ok(TypedVal::Int(IntExpr::Neg(Box::new(e))));
        }
        if matches!(self.peek(), Some(Token::Plus)) {
            self.next_tok();
            if let Some(&Token::Int(n)) = self.peek() {
                self.next_tok();
                let v = i32::try_from(n).map_err(|_| {
                    format!(
                        "line {}: invalid signed 32-bit integer '+{n}'",
                        self.line_no
                    )
                })?;
                return Ok(TypedVal::Int(IntExpr::Literal(v)));
            }
            return self.parse_unary();
        }
        if self.peek().is_some_and(|t| t.is_word("next")) {
            if !self.allow_next {
                return Err(format!(
                    "line {}: 'next' is only allowed inside 'always step' or 'step (...)' transition claims",
                    self.line_no
                ));
            }
            self.next_tok();
            self.allow_next = false;
            let inner = self.parse_primary();
            self.allow_next = true;
            return match inner? {
                TypedVal::Int(e) => Ok(TypedVal::Int(e.to_next())),
                TypedVal::Enum(idx, e) => Ok(TypedVal::Enum(idx, e.to_next())),
                other => Ok(other),
            };
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> Result<TypedVal, String> {
        match self.peek() {
            Some(&Token::Int(n)) => {
                self.next_tok();
                let v = i32::try_from(n).map_err(|_| {
                    format!("line {}: invalid signed 32-bit integer '{n}'", self.line_no)
                })?;
                Ok(TypedVal::Int(IntExpr::Literal(v)))
            }
            Some(Token::LParen) => {
                self.next_tok();
                let inner = self.parse_int_expr()?;
                if !matches!(self.next_tok(), Some(Token::RParen)) {
                    return Err(format!("line {}: expected closing ')'", self.line_no));
                }
                Ok(inner)
            }
            Some(tok) if tok.is_word("if") => self.parse_if_expr(),
            Some(tok) if tok.is_word("copies") && self.tokens.get(self.pos + 1).is_some_and(|t| t.is_word("of")) => self.copies(),
            Some(tok) if tok.is_word("count") => self.parse_count_expr(),
            Some(tok) if tok.is_word("sum") => self.parse_sum_expr(),
            Some(tok)
                if (tok.is_word("size") || tok.is_word("length"))
                    && self.tokens.get(self.pos + 1).is_some_and(|t| t.is_word("of")) =>
            {
                self.parse_size_expr()
            }
            Some(tok)
                if (tok.is_word("front") || tok.is_word("head"))
                    && self.tokens.get(self.pos + 1).is_some_and(|t| t.is_word("of")) =>
            {
                self.parse_front_expr()
            }
            Some(Token::Word(_)) => self.parse_symbol_ref(),
            Some(other) => Err(format!(
                "line {}: expected operand, found '{}'",
                self.line_no,
                format_tokens(std::slice::from_ref(other))
            )),
            None => Err(format!("line {}: missing operand", self.line_no)),
        }
    }

    fn parse_if_expr(&mut self) -> Result<TypedVal, String> {
        self.next_tok(); // consume `if`
        let cond = self.parse_bool_expr()?;
        if !self.next_tok().is_some_and(|t| t.is_word("then")) {
            return Err(format!("line {}: expected 'then' in 'if' expression", self.line_no));
        }
        let then_val = self.parse_int_expr()?;
        if !self.next_tok().is_some_and(|t| t.is_word("else")) {
            return Err(format!("line {}: expected 'else' in 'if' expression", self.line_no));
        }
        let else_val = self.parse_int_expr()?;
        match (then_val, else_val) {
            (TypedVal::Int(t), TypedVal::Int(e)) => Ok(TypedVal::Int(IntExpr::If {
                cond: Box::new(cond),
                then_expr: Box::new(t),
                else_expr: Box::new(e),
            })),
            (TypedVal::Enum(enum_idx, t), other) => {
                let e = other.resolve_as_enum(enum_idx, self.line_no, self.ctx)?;
                Ok(TypedVal::Enum(
                    enum_idx,
                    IntExpr::If {
                        cond: Box::new(cond),
                        then_expr: Box::new(t),
                        else_expr: Box::new(e),
                    },
                ))
            }
            (other, TypedVal::Enum(enum_idx, e)) => {
                let t = other.resolve_as_enum(enum_idx, self.line_no, self.ctx)?;
                Ok(TypedVal::Enum(
                    enum_idx,
                    IntExpr::If {
                        cond: Box::new(cond),
                        then_expr: Box::new(t),
                        else_expr: Box::new(e),
                    },
                ))
            }
            _ => Err(format!(
                "line {}: branches of 'if' expression must have matching types",
                self.line_no
            )),
        }
    }

    fn parse_count_expr(&mut self) -> Result<TypedVal, String> {
        self.next_tok(); // count
        if self.peek().is_some_and(|t| t.is_word("of")) {
            self.next_tok(); // optional `of`
        }
        let var = match self.next_tok() {
            Some(Token::Word(w)) => validate_name_tokens(&[w], self.line_no, "binder variable", true)?,
            _ => {
                return Err(format!(
                    "line {}: expected binder variable after 'count of'",
                    self.line_no
                ));
            }
        };
        if self.env.contains_key(&var) {
            return Err(format!(
                "line {}: binder variable '{var}' shadows an outer binder",
                self.line_no
            ));
        }
        if !self.next_tok().is_some_and(|t| t.is_word("in")) {
            return Err(format!(
                "line {}: expected 'in <group>' in 'count of'",
                self.line_no
            ));
        }
        let group_idx = self.parse_group_name()?;
        if !self.next_tok().is_some_and(|t| t.is_word("where")) {
            return Err(format!(
                "line {}: expected 'where <condition>' in 'count of'",
                self.line_no
            ));
        }
        let cond_start = self.pos;
        let group = &self.ctx.groups[group_idx];
        let mut sum: Option<IntExpr> = None;
        let mut end_pos = cond_start;
        for (member_idx, member) in group.members.iter().enumerate() {
            let mut inner_env = self.env.clone();
            inner_env.insert(
                var.clone(),
                Binding {
                    group_idx,
                    member_idx,
                    member_id: member.id,
                    member_label: member.label.clone(),
                },
            );
            let mut cep = ExprParser::new(
                &self.tokens[cond_start..],
                self.line_no,
                self.ctx,
                &inner_env,
                self.allow_next,
                self.params_only,
            );
            // Parse a single comparison/not/paren boolean predicate so `count of n in nodes where n role == leader <= 1`
            // doesn't swallow `<= 1`!
            let cond = cep.parse_count_condition()?.simplify();
            end_pos = cond_start + cep.pos;
            let term = IntExpr::If {
                cond: Box::new(cond),
                then_expr: Box::new(IntExpr::Literal(1)),
                else_expr: Box::new(IntExpr::Literal(0)),
            }
            .simplify();
            sum = Some(match sum {
                None => term,
                Some(acc) => IntExpr::Add(Box::new(acc), Box::new(term)),
            });
        }
        self.pos = end_pos;
        Ok(TypedVal::Int(sum.unwrap_or(IntExpr::Literal(0)).simplify()))
    }

    /// Parses the predicate inside `count of v in g where <cond>`.
    /// Supports parenthesized compound conditions `(a and b)` or a single comparison `a == b`.
    fn parse_count_condition(&mut self) -> Result<BoolExpr, String> {
        if matches!(self.peek(), Some(Token::LParen)) {
            self.next_tok();
            let inner = self.parse_bool_expr()?;
            if !matches!(self.next_tok(), Some(Token::RParen)) {
                return Err(format!("line {}: expected closing ')'", self.line_no));
            }
            return Ok(inner);
        }
        self.parse_not()
    }

    fn parse_sum_expr(&mut self) -> Result<TypedVal, String> {
        self.next_tok(); // sum
        if self.peek().is_some_and(|t| t.is_word("of")) {
            self.next_tok(); // optional `of`
        }
        let var = match self.next_tok() {
            Some(Token::Word(w)) => validate_name_tokens(&[w], self.line_no, "binder variable", true)?,
            _ => {
                return Err(format!(
                    "line {}: expected binder variable after 'sum of'",
                    self.line_no
                ));
            }
        };
        if self.env.contains_key(&var) {
            return Err(format!(
                "line {}: binder variable '{var}' shadows an outer binder",
                self.line_no
            ));
        }
        if !self.next_tok().is_some_and(|t| t.is_word("in")) {
            return Err(format!(
                "line {}: expected 'in <group>' in 'sum of'",
                self.line_no
            ));
        }
        let group_idx = self.parse_group_name()?;
        if !self.next_tok().is_some_and(|t| t.is_word("of")) {
            return Err(format!(
                "line {}: expected 'of <expr>' in 'sum of <var> in <group> of <expr>'",
                self.line_no
            ));
        }
        let expr_start = self.pos;
        let group = &self.ctx.groups[group_idx];
        let mut sum: Option<IntExpr> = None;
        let mut end_pos = expr_start;
        for (member_idx, member) in group.members.iter().enumerate() {
            let mut inner_env = self.env.clone();
            inner_env.insert(
                var.clone(),
                Binding {
                    group_idx,
                    member_idx,
                    member_id: member.id,
                    member_label: member.label.clone(),
                },
            );
            let mut eep = ExprParser::new(
                &self.tokens[expr_start..],
                self.line_no,
                self.ctx,
                &inner_env,
                self.allow_next,
                self.params_only,
            );
            let val = eep.parse_primary()?;
            let term = eep.expect_int(val, "sum")?;
            end_pos = expr_start + eep.pos;
            sum = Some(match sum {
                None => term,
                Some(acc) => IntExpr::Add(Box::new(acc), Box::new(term)),
            });
        }
        self.pos = end_pos;
        Ok(TypedVal::Int(sum.unwrap_or(IntExpr::Literal(0)).simplify()))
    }

    fn parse_group_name(&mut self) -> Result<usize, String> {
        let mut words = Vec::new();
        while let Some(Token::Word(w)) = self.peek() {
            if EXPR_STOP_WORDS.contains(&w.as_str()) {
                break;
            }
            words.push(w.as_str());
            self.next_tok();
        }
        let name = words.join(" ");
        self.ctx
            .group_names
            .get(&name)
            .copied()
            .ok_or_else(|| format!("line {}: unknown group '{name}'", self.line_no))
    }

    fn parse_symbol_ref(&mut self) -> Result<TypedVal, String> {
        // Support dot access: `node.role`, `voter.voted for`, `rm1.state`, `TM.committed`
        let mut words: Vec<&str> = Vec::new();
        let mut had_dot = false;
        if let Some(Token::Word(first)) = self.peek() {
            if !EXPR_STOP_WORDS.contains(&first.as_str()) {
                words.push(first.as_str());
                self.next_tok();
                if matches!(self.peek(), Some(Token::Dot)) {
                    had_dot = true;
                    self.next_tok();
                }
                while let Some(Token::Word(w)) = self.peek() {
                    if EXPR_STOP_WORDS.contains(&w.as_str()) {
                        break;
                    }
                    words.push(w.as_str());
                    self.next_tok();
                }
            }
        }
        if words.is_empty() {
            return Err(format!("line {}: missing operand", self.line_no));
        }

        // Scoped enum variant: `EnumName.variant`
        if had_dot && words.len() >= 2 {
            if let Some(&enum_idx) = self.ctx.enum_names.get(words[0]) {
                let var_name = words[1..].join(" ");
                let var_idx = self.ctx.enums[enum_idx]
                    .variants
                    .iter()
                    .position(|v| v == &var_name)
                    .ok_or_else(|| {
                        format!(
                            "line {}: '{var_name}' is not a state of '{}'",
                            self.line_no, words[0]
                        )
                    })?;
                return Ok(TypedVal::Enum(enum_idx, IntExpr::Literal(var_idx as i32)));
            }
        }

        // Check bound group variable first: `<var>`, `<var>.<field>`, or `<var> <field>`
        if let Some(binding) = self.env.get(words[0]) {
            if words.len() == 1 {
                if self.ctx.groups[binding.group_idx].symmetric {
                    return Ok(TypedVal::SymMember(binding.group_idx, binding.member_idx));
                }
                return Ok(TypedVal::Int(IntExpr::Literal(binding.member_id)));
            }
            let local_field = words[1..].join(" ");
            let group = &self.ctx.groups[binding.group_idx];
            if let Some(indices) = group.field_map.get(&local_field) {
                let idx = indices[binding.member_idx];
                if self.params_only {
                    return Err(format!(
                        "line {}: state field '{}' cannot be used in an initial value or parameter assumption",
                        self.line_no, self.ctx.fields[idx].name
                    ));
                }
                return Ok(match self.ctx.fields[idx].ty {
                    FieldType::Int => TypedVal::Int(IntExpr::Field(idx)),
                    FieldType::Enum(e_idx) => TypedVal::Enum(e_idx, IntExpr::Field(idx)),
                });
            }
            return Err(format!(
                "line {}: group '{}' has no field '{local_field}'",
                self.line_no, group.name
            ));
        }

        let name = words.join(" ");
        // Check reusable `define` macro
        if let Some(def_toks) = self.ctx.defines.get(&name) {
            let empty_env = HashMap::new();
            let mut dep = ExprParser::new(
                def_toks,
                self.line_no,
                self.ctx,
                &empty_env,
                self.allow_next,
                self.params_only,
            );
            let val = dep.parse_int_expr()?;
            dep.expect_end()?;
            return Ok(val);
        }

        if let Some(sym) = self.ctx.symbols.get(&name) {
            return match *sym {
                Symbol::Const(v) => Ok(TypedVal::Int(IntExpr::Literal(v))),
                Symbol::Param(p) => Ok(TypedVal::Int(IntExpr::Param(p))),
                Symbol::Field(idx, ty) => {
                    if self.params_only {
                        return Err(format!(
                            "line {}: state field '{name}' cannot be used in an initial value or parameter assumption",
                            self.line_no
                        ));
                    }
                    if let Some(&g_idx) = self.ctx.field_sym_group.get(&idx) {
                        return Err(format!(
                            "line {}: symmetric group '{}' cannot reference a fixed member field '{name}'; quantify over it with '(for x in {})' instead",
                            self.line_no, self.ctx.groups[g_idx].name, self.ctx.groups[g_idx].name
                        ));
                    }
                    Ok(match ty {
                        FieldType::Int => TypedVal::Int(IntExpr::Field(idx)),
                        FieldType::Enum(e_idx) => TypedVal::Enum(e_idx, IntExpr::Field(idx)),
                    })
                }
            };
        }

        if let Some(opts) = self.ctx.variants.get(&name) {
            if opts.len() == 1 {
                let (e_idx, v_idx) = opts[0];
                return Ok(TypedVal::Enum(e_idx, IntExpr::Literal(v_idx as i32)));
            }
            return Ok(TypedVal::AmbiguousEnum(name, opts.clone()));
        }

        // Check for reserved words for helpful diagnostics
        for &w in &words {
            if RESERVED_WORDS.contains(&w) {
                return Err(format!(
                    "line {}: reserved keyword '{w}' cannot be used in operand",
                    self.line_no
                ));
            }
        }
        Err(format!(
            "line {}: unknown field or constant '{name}'",
            self.line_no
        ))
    }

    fn expect_int(&self, val: TypedVal, op: &str) -> Result<IntExpr, String> {
        match val {
            TypedVal::Int(e) => Ok(e),
            TypedVal::SymMember(g, _) => Err(format!(
                "line {}: symmetric group '{}' cannot expose raw member IDs in '{op}'; only '==' and '!=' between members preserve symmetry",
                self.line_no, self.ctx.groups[g].name
            )),
            _ => Err(format!(
                "line {}: operator '{op}' requires integer operands",
                self.line_no
            )),
        }
    }

    fn parse_size_expr(&mut self) -> Result<TypedVal, String> {
        self.require_state()?;
        self.next_tok(); // consume `size` or `length`
        if !self.next_tok().is_some_and(|t| t.is_word("of")) {
            return Err(format!(
                "line {}: expected 'size of <set_or_queue>' or 'length of <queue>'",
                self.line_no
            ));
        }
        let mut words = Vec::new();
        while let Some(Token::Word(w)) = self.peek() {
            if EXPR_STOP_WORDS.contains(&w.as_str()) {
                break;
            }
            words.push(w.as_str());
            self.next_tok();
        }
        let name = words.join(" ");
        if let Some(&s_idx) = self.ctx.set_names.get(&name) {
            return Ok(TypedVal::Int(set_size_expr(&self.ctx.sets[s_idx])));
        }
        if let Some(&q_idx) = self.ctx.queue_names.get(&name) {
            return Ok(TypedVal::Int(IntExpr::Field(self.ctx.queues[q_idx].len_field)));
        }
        Err(format!(
            "line {}: unknown set or queue '{name}' in 'size/length of'",
            self.line_no
        ))
    }

    fn parse_front_expr(&mut self) -> Result<TypedVal, String> {
        self.require_state()?;
        self.next_tok(); // consume `front` or `head`
        if !self.next_tok().is_some_and(|t| t.is_word("of")) {
            return Err(format!(
                "line {}: expected 'front of <queue>'",
                self.line_no
            ));
        }
        let mut words = Vec::new();
        while let Some(Token::Word(w)) = self.peek() {
            if EXPR_STOP_WORDS.contains(&w.as_str()) {
                break;
            }
            words.push(w.as_str());
            self.next_tok();
        }
        let name = words.join(" ");
        let &q_idx = self.ctx.queue_names.get(&name).ok_or_else(|| {
            format!("line {}: unknown queue '{name}' in 'front of'", self.line_no)
        })?;
        let q = &self.ctx.queues[q_idx];
        let f_expr = IntExpr::Field(q.slot_fields[0]);
        match q.elem_ty {
            FieldType::Int => Ok(TypedVal::Int(f_expr)),
            FieldType::Enum(e_idx) => Ok(TypedVal::Enum(e_idx, f_expr)),
        }
    }

    fn build_set_membership(
        &self,
        elem: TypedVal,
        set_idx: usize,
        negated: bool,
    ) -> Result<BoolExpr, String> {
        let set_def = &self.ctx.sets[set_idx];
        self.require_state()?;
        let (elem_expr, offset) = set_def.element(elem, self.line_no, self.ctx)?;
        if let IntExpr::Literal(v) = elem_expr {
            let field_idx = set_def.fields[(v - offset) as usize];
            return Ok(BoolExpr::Compare {
                left: IntExpr::Field(field_idx),
                op: if negated { Comparison::Eq } else { Comparison::Gt },
                right: IntExpr::Literal(0),
            });
        }
        let mut in_expr: Option<BoolExpr> = None;
        for (i, &field_idx) in set_def.fields.iter().enumerate() {
            let slot_holds = BoolExpr::And(
                Box::new(BoolExpr::Compare {
                    left: elem_expr.clone(),
                    op: Comparison::Eq,
                    right: IntExpr::Literal(i as i32 + offset),
                }),
                Box::new(BoolExpr::Compare {
                    left: IntExpr::Field(field_idx),
                    op: Comparison::Gt,
                    right: IntExpr::Literal(0),
                }),
            );
            in_expr = Some(match in_expr {
                None => slot_holds,
                Some(acc) => BoolExpr::Or(Box::new(acc), Box::new(slot_holds)),
            });
        }
        let base = in_expr.unwrap_or(BoolExpr::Literal(false));
        Ok(if negated {
            BoolExpr::Not(Box::new(base)).simplify()
        } else {
            base.simplify()
        })
    }
}

fn set_size_expr(set_def: &SetDef) -> IntExpr {
    let mut acc: Option<IntExpr> = None;
    for &f in &set_def.fields {
        let term = IntExpr::Field(f);
        acc = Some(match acc {
            None => term,
            Some(prev) => IntExpr::Add(Box::new(prev), Box::new(term)),
        });
    }
    acc.unwrap_or(IntExpr::Literal(0))
}

fn strip_comment(line: &str) -> &str {
    match line.find('#') {
        Some(pos) => &line[..pos],
        None => line,
    }
}

fn count_indent(line: &str, line_no: usize) -> Result<usize, String> {
    let mut count = 0;
    for ch in line.chars() {
        match ch {
            ' ' => count += 1,
            '\t' => {
                return Err(format!(
                    "line {line_no}: tabs are not allowed for indentation; use spaces"
                ));
            }
            c if c.is_whitespace() => {
                return Err(format!(
                    "line {line_no}: unsupported whitespace character U+{:04X} in indentation; use ASCII spaces",
                    c as u32
                ));
            }
            _ => break,
        }
    }
    Ok(count)
}

fn strip_keyword_prefix<'a>(text: &'a str, keyword: &str) -> Option<&'a str> {
    let rest = text.strip_prefix(keyword)?;
    if rest.is_empty() {
        Some("")
    } else if rest.starts_with(char::is_whitespace) {
        Some(rest.trim_start())
    } else {
        None
    }
}

fn parse_i32(token: &str, line_no: usize) -> Result<i32, String> {
    token
        .parse::<i32>()
        .map_err(|_| format!("line {line_no}: invalid signed 32-bit integer '{token}'"))
}

fn parse_name(
    raw: &str,
    line_no: usize,
    kind: &str,
    check_reserved: bool,
) -> Result<String, String> {
    let tokens: Vec<&str> = raw.split_whitespace().collect();
    validate_name_tokens(&tokens, line_no, kind, check_reserved)
}

fn validate_name_tokens(
    tokens: &[&str],
    line_no: usize,
    kind: &str,
    check_reserved: bool,
) -> Result<String, String> {
    if tokens.is_empty() {
        return Err(format!("line {line_no}: missing {kind}"));
    }

    for &word in tokens {
        if !is_ident_word(word) {
            return Err(format!(
                "line {line_no}: invalid word '{word}' in {kind}; expected ASCII identifier [A-Za-z][A-Za-z0-9_]*"
            ));
        }
        if check_reserved && RESERVED_WORDS.contains(&word) {
            return Err(format!(
                "line {line_no}: reserved keyword '{word}' cannot be used in {kind}"
            ));
        }
    }

    if check_reserved && tokens.windows(2).any(|w| w[0] == "starts" && w[1] == "at") {
        return Err(format!(
            "line {line_no}: reserved phrase 'starts at' cannot be used in {kind}"
        ));
    }

    Ok(tokens.join(" "))
}

fn is_ident_word(word: &str) -> bool {
    let mut bytes = word.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    if !first.is_ascii_alphabetic() {
        return false;
    }
    bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_valid_model_with_multiword_names_and_comments() {
        let src = r#"
# Booking model
model theater booking

  capacity is 10 # max seats
  seats taken starts at 0

  action reserve
    when seats taken<capacity
    increase seats taken by 1

  action cancel
    when seats taken > 0
    decrease seats taken by 1

  action reset
    set seats taken to 0

  always seats  taken<=capacity
  always seats taken >= 0
"#;

        let model = parse(src).expect("should parse valid model");
        assert_eq!(model.name, "theater booking");
        assert_eq!(model.fields.len(), 1);
        assert_eq!(model.fields[0].name, "seats taken");
        assert_eq!(model.fields[0].initial, IntExpr::Literal(0));
        assert_eq!(model.actions.len(), 3);
        assert_eq!(model.actions[0].name, "reserve");
        assert_eq!(model.actions[0].guards.len(), 1);
        assert_eq!(model.actions[0].updates.len(), 1);
        assert_eq!(model.claims.len(), 2);
        assert_eq!(model.claims[0].label, "seats taken <= capacity");
        assert_eq!(model.claims[1].label, "seats taken >= 0");
    }

    #[test]
    fn rejects_declarations_after_actions() {
        let src = r#"
model m
  x starts at 0
  action inc
    increase x by 1
  y starts at 1
  always x >= 0
"#;
        let err = parse(src).unwrap_err();
        assert!(err.contains("line 6"), "err: {err}");
    }

    #[test]
    fn rejects_duplicate_writes_in_action() {
        let src = r#"
model m
  x starts at 0
  action bad
    increase x by 1
    set x to 2
  always x >= 0
"#;
        let err = parse(src).unwrap_err();
        assert!(err.contains("line 6"), "err: {err}");
    }

    #[test]
    fn rejects_action_without_updates() {
        let src = r#"
model m
  x starts at 0
  action noop
    when x == 0
  always x >= 0
"#;
        let err = parse(src).unwrap_err();
        assert!(err.contains("line 4"), "err: {err}");
    }

    #[test]
    fn rejects_updating_constant() {
        let src = r#"
model m
  c is 5
  x starts at 0
  action bad
    increase c by 1
  always x >= 0
"#;
        let err = parse(src).unwrap_err();
        assert!(err.contains("line 6"), "err: {err}");
    }

    #[test]
    fn rejects_missing_claims_and_fields() {
        let no_fields = "model m\n  c is 1\n  always c == 1\n";
        assert!(parse(no_fields).is_err());

        let no_claims = "model m\n  x starts at 0\n";
        assert!(parse(no_claims).is_err());
    }

    #[test]
    fn permits_multiword_model_and_action_names_with_keywords() {
        let src = r#"
model move to queue
  queued starts at 0
  action move to queue
    increase queued by 1
  action set to zero
    set queued to 0
  always queued >= 0
"#;
        let model = parse(src).expect("should allow keywords in model and action names");
        assert_eq!(model.name, "move to queue");
        assert_eq!(model.actions[0].name, "move to queue");
        assert_eq!(model.actions[1].name, "set to zero");
    }

    #[test]
    fn still_rejects_reserved_keywords_in_data_names() {
        let field_with_keyword = "model m\n  move to queue starts at 0\n  always 0 == 0\n";
        assert!(parse(field_with_keyword)
            .unwrap_err()
            .contains("reserved keyword 'to'"));

        let const_with_phrase =
            "model m\n  x starts at 0\n  a starts at b is 1\n  always x >= 0\n";
        assert!(parse(const_with_phrase).is_err());
    }

    #[test]
    fn reports_predicate_operator_diagnostics() {
        let single_eq = "model m\n  x starts at 0\n  always x = 0\n";
        assert!(parse(single_eq).unwrap_err().contains("unexpected '='"));

        let single_bang = "model m\n  x starts at 0\n  always x ! 0\n";
        assert!(parse(single_bang).unwrap_err().contains("unexpected '!'"));

        let two_ops = "model m\n  x starts at 0\n  always 0 <= x <= 1\n";
        assert!(parse(two_ops)
            .unwrap_err()
            .contains("exactly one comparison operator"));
    }

    #[test]
    fn both_parts_of_a_conditional_claim_must_be_valid_comparisons() {
        for claim in [
            "when flag == 1",
            "flag != 0 when",
            "flag != 0 when missing == 1",
            "flag != 0 when flag == 1 when flag == 2",
        ] {
            let source = format!("model M\n  flag starts at 0\n  always {claim}");
            assert!(parse(&source).unwrap_err().contains("line 3"), "{claim}");
        }
    }

    #[test]
    fn accepts_one_leading_utf8_bom_and_crlf() {
        let valid = "\u{feff}model m\r\n  x starts at 0\r\n  always x >= 0\r\n";
        let model = parse(valid).expect("leading BOM and CRLF should parse");
        assert_eq!(model.name, "m");
        assert_eq!(model.claims.len(), 1);

        let double_bom = "\u{feff}\u{feff}model m\n  x starts at 0\n  always x >= 0\n";
        assert!(parse(double_bom).is_err());
    }

    #[test]
    fn rejects_lone_cr_and_unicode_line_breaks_that_could_hide_claims() {
        for separator in [
            '\r', '\u{000b}', '\u{000c}', '\u{0085}', '\u{2028}', '\u{2029}',
        ] {
            let source = format!(
                "model m\n  x starts at 0\n  # note{separator}  always x == 1\n  always x >= 0"
            );
            let error = parse(&source).unwrap_err();
            assert!(
                error.contains("line 3") && error.contains(&format!("U+{:04X}", separator as u32)),
                "{error}"
            );
        }
    }

    #[test]
    fn requires_spaces_for_indentation_but_accepts_horizontal_token_separators() {
        let nbsp_indent = "model m\n  \u{00a0}x starts at 0\n  always x >= 0\n";
        let err = parse(nbsp_indent).unwrap_err();
        assert!(
            err.contains("line 2") && err.contains("U+00A0"),
            "err: {err}"
        );

        let tokens = "model m\n  x\u{00a0}starts at 0\n  always x\t>= 0\n";
        assert!(parse(tokens).is_ok());

        let tab_indent = "model m\n\tx starts at 0\n  always x >= 0\n";
        let err = parse(tab_indent).unwrap_err();
        assert!(err.contains("line 2") && err.contains("tabs"), "err: {err}");
    }

    #[test]
    fn rejects_normalized_symbol_aliasing_and_allows_keyword_prefixed_idents() {
        let aliased_field =
            "model m\n  seats taken starts at 0\n  seats  taken is 1\n  always seats taken >= 0\n";
        assert!(parse(aliased_field)
            .unwrap_err()
            .contains("duplicate data name 'seats taken'"));

        let aliased_action = "model m\n  x starts at 0\n  action move to\n    increase x by 1\n  action move  to\n    decrease x by 1\n  always x >= 0\n";
        assert!(parse(aliased_action)
            .unwrap_err()
            .contains("duplicate action name 'move to'"));

        let keyword_prefixes = r#"
model model_v2
  always_on starts at 0
  action_step is 1
  action action_inc
    when always_on<action_step
    increase always_on by action_step
  always always_on>=0
"#;
        let model = parse(keyword_prefixes).expect("keyword-prefixed identifiers should parse");
        assert_eq!(model.name, "model_v2");
        assert_eq!(model.fields[0].name, "always_on");
        assert_eq!(model.actions[0].name, "action_inc");
    }

    #[test]
    fn handles_i32_extremes_and_rejects_out_of_range_integers() {
        let valid_extremes = r#"
model extremes
  lo is -2147483648
  hi is 2147483647
  x starts at -2147483648
  action jump
    when x>=-2147483648
    set x to 2147483647
  always x<=2147483647
"#;
        let model = parse(valid_extremes).expect("i32::MIN and i32::MAX should parse");
        assert_eq!(model.fields[0].initial, IntExpr::Literal(i32::MIN));
        assert_eq!(model.actions[0].updates[0].value, IntExpr::Literal(i32::MAX));

        let overflow = "model m\n  x starts at 2147483648\n  always x >= 0\n";
        assert!(parse(overflow)
            .unwrap_err()
            .contains("invalid signed 32-bit integer"));

        let underflow = "model m\n  x starts at -2147483649\n  always x >= 0\n";
        assert!(parse(underflow)
            .unwrap_err()
            .contains("invalid signed 32-bit integer"));
    }

    #[test]
    fn parses_enums_groups_quantifiers_fairness_and_temporal_claims() {
        let src = r#"
model Mini Raft
  states Role are follower, candidate, leader
  group nodes of 3
    role starts as follower of Role
    term starts at 0

  fair action start election for n in nodes
    when n role == follower
    when n term < 2
    set n role to candidate
    increase n term by 1

  always (count of n in nodes where n role == leader) <= 1
  always every n in nodes has n term never decreases
  always every n in nodes has n role == candidate leads to n term >= 1
  never deadlocks unless every n in nodes has n term == 2
"#;
        let model = parse(src).expect("should parse complex model");
        assert_eq!(model.fields.len(), 6);
        assert_eq!(model.actions.len(), 3);
        assert_eq!(model.actions[0].fairness, Fairness::Weak);
        assert_eq!(model.claims.len(), 8); // 1 inv + 3 monotone + 3 leads to + 1 no deadlock
    }

    #[test]
    fn enforces_enum_type_safety() {
        let bad_cmp = r#"
model Bad
  states Color are red, blue
  c starts as red of Color
  x starts at 0
  always c == x
"#;
        assert!(parse(bad_cmp).is_err());

        let bad_arith = r#"
model Bad2
  states Color are red, blue
  c starts as red of Color
  action inc
    increase c by 1
  always c == red
"#;
        assert!(parse(bad_arith).is_err());
    }
}
