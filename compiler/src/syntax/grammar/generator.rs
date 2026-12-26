//! Derive the strong-LL(2) tables of the active specification's grammar and of
//! the redesigned specification's during Cargo construction. Both lie in one
//! arena, the active grammar's first, so a node identity names one grammar's
//! node and only a production's root and owner ask which grammar is meant.
//! Parser behavior is checked separately; there is no committed table copy.

#[path = "generator/ebnf.rs"]
mod ebnf;
#[path = "generator/model.rs"]
mod model;

use std::collections::BTreeMap;

use self::model::{First, Follow, Grammar, Kind, Pred, Tok, WordSet, concat, mark_outside, pad};

/// `Production` declaration order is the dense index of a production. The list
/// holds exactly the productions of the two grammars; one that neither defines
/// leaves it. Each grammar's own productions, in specification-definition
/// order, are its `GRAMMAR_TABLES` row.
const ENUM_ORDER: &[&str] = &[
    "program",
    "item",
    "struct_decl",
    "field",
    "enum_decl",
    "variant",
    "vfield_list",
    "vfield",
    "fn_decl",
    "result_binding",
    "contract_block",
    "interface_decl",
    "binding_decl",
    "fn_sig",
    "pack_use",
    "function_arg",
    "const_decl",
    "fn_bind",
    "doc",
    "generics",
    "gparam",
    "param_list",
    "param",
    "type",
    "rtype",
    "targs",
    "targ",
    "stmt",
    "let_stmt",
    "ordinary_let_rhs",
    "propagate_let_rhs",
    "set_stmt",
    "expr_stmt",
    "return_stmt",
    "loop_stmt",
    "break_stmt",
    "continue_stmt",
    "contract_define",
    "give_stmt",
    "match_stmt",
    "value_match",
    "arm",
    "fieldbind_list",
    "fieldbind",
    "expr",
    "atom",
    "call",
    "callee",
    "fieldinit_list",
    "fieldinit",
    "borrow_expr",
    "atom_list",
    "place",
    "pbase",
    "psuffix",
    "const",
    "cvalue",
    "effects",
    "effect",
    "if_stmt",
    "value_if",
    "infix_tail",
    "infix_op",
    "for_stmt",
    "for_binding",
    "header_invariant",
    "requires_clause",
    "ensures_clause",
    "result_route",
    "effect_path",
    "invariant_stmt",
    "affine_expr",
    "affine_term",
    "affine_factor",
    "affine_add_op",
    "proof_use",
    "compare_op",
    "clause_expr",
    "clause_op",
    "capability_bound",
    // v0.60 additions, appended so every surviving production keeps its dense
    // index: the no-heap declaration [GRAM-2, STOR-8], the factored range step
    // [GRAM-5], and the effect-path productions [EFF-1] broke out of prose.
    "heap_decl",
    "range_tail",
    "epbase",
    "epsuffix",
    "erange",
    "use_premise",
    // v0.70 [GRAM-2, GRAM-3, GRAM-5, MOD-1]: the module grammar.
    "alias_decl",
    "graph_file",
    "module_row",
    "module_path",
    "entry_decl",
    "type_path",
    "callee_path",
    // v0.82 [GRAM-4, SHARE-2]: the atomic statement.
    "atomic_stmt",
    // v0.82 [GRAM-2, GRAM-4, TYPE-11]: a struct's type invariants.
    "type_invariant",
    // v0.84 [GRAM-4, GRAM-5, RANGE-1, RANGE-5]: range facts and the
    // cross-iteration certificate of a counted loop.
    "apart_clause",
    "range_clause",
    "range_binder",
    "range_relation",
    // v0.90 [GRAM-2, MOD-11]: a graph's package bindings.
    "package_decl",
    // v0.142 [GRAM-5, RANGE-1]: the variant relation `e is V`, `e is not V`.
    "range_variant",
    // v0.144 [DIAG-1]: the diagnostic-only graph segment start.
    "graph_segment",
    // v0.145 [GRAM-2, HOLD-1]: a callable's held requirement.
    "held_clause",
    // The redesigned specification's one relation grammar [REL-1] and its
    // truth application [GRAM-5].
    "relation",
    "truth_call",
    "truth_row",
    "truth_apply",
];

/// Whether one formed token can satisfy both predicates: the same predicate,
/// or fixed `unit` against the `literal` union [GRAM-1].
fn predicates_overlap(left: Pred, right: Pred) -> bool {
    left == right
        || matches!(
            (left, right),
            (Pred::Fixed("Unit"), Pred::Literal) | (Pred::Literal, Pred::Fixed("Unit"))
        )
}

/// Productions whose entry frontier carries DIAG-1 construct-entry behaviour.
const CONSTRUCT_ENTRY: &[&str] = &[
    "item",
    "stmt",
    "contract_define",
    "requires_clause",
    "ensures_clause",
];

fn camel(name: &str) -> String {
    name.split('_')
        .map(|part| {
            let mut characters = part.chars();
            match characters.next() {
                Some(first) => first.to_uppercase().collect::<String>() + characters.as_str(),
                None => String::new(),
            }
        })
        .collect()
}

struct Row {
    arm: u8,
    first: Tok,
    second: Tok,
}

struct DecisionRecord {
    node: usize,
    production: usize,
    kind: &'static str,
    context: &'static str,
    arms: usize,
    rows: Vec<Row>,
}

/// One specification's grammar source and the size it is known to have.
pub struct Specification<'a> {
    pub path: &'a str,
    pub text: &'a str,
    pub fences: usize,
    pub productions: usize,
}

/// One grammar with everything its tables are read from.
struct Derived {
    raw: Vec<ebnf::RawProduction>,
    names: Vec<String>,
    grammar: Grammar,
    decisions: Vec<DecisionRecord>,
    first: First,
}

/// Derives the complete contents of `grammar_tables.rs` from the two
/// specifications, the active one first.
pub fn generate(specifications: &[Specification<'_>; 2]) -> String {
    let derived = specifications.each_ref().map(derive);
    for name in ENUM_ORDER {
        assert!(
            derived
                .iter()
                .any(|grammar| grammar.index_of(name).is_some()),
            "neither specification defines the listed production `{name}`"
        );
    }
    for (specification, grammar) in specifications.iter().zip(&derived) {
        for name in &grammar.names {
            assert!(
                ENUM_ORDER.contains(&name.as_str()),
                "the production `{name}` of {} is not listed",
                specification.path
            );
        }
    }
    emit(specifications, &derived)
}

impl Derived {
    fn index_of(&self, name: &str) -> Option<usize> {
        self.names.iter().position(|entry| entry == name)
    }
}

fn derive(specification: &Specification<'_>) -> Derived {
    let raw = ebnf::productions(
        specification.text,
        specification.fences,
        specification.productions,
    );
    let names: Vec<String> = raw.iter().map(|entry| entry.name.clone()).collect();
    let (trees, index) = ebnf::parse_all(&raw);
    let mut grammar = Grammar::build(&trees, &names, &index);
    grammar.assign_decisions();
    let grammar = grammar;

    let starts = [index["program"], index["graph_file"], index["graph_segment"]];
    let first = model::first_sets(&grammar);
    let follow = model::follow_sets(&grammar, &first, &starts);
    let decisions = build_decisions(&grammar, &first, &follow, &index);
    Derived {
        raw,
        names,
        grammar,
        decisions,
        first,
    }
}

/// Which production a node belongs to; roots run in definition order and node
/// ids are definition pre-order, so a production owns a contiguous range.
fn owning_productions(grammar: &Grammar) -> Vec<usize> {
    let mut owner = vec![usize::MAX; grammar.nodes.len()];
    for (production, root) in grammar.roots.iter().enumerate() {
        let end = grammar
            .roots
            .get(production + 1)
            .copied()
            .unwrap_or(grammar.nodes.len());
        for slot in owner.iter_mut().take(end).skip(*root) {
            *slot = production;
        }
    }
    owner
}

fn build_decisions(
    grammar: &Grammar,
    first: &First,
    follow: &Follow,
    index: &BTreeMap<String, usize>,
) -> Vec<DecisionRecord> {
    let owner = owning_productions(grammar);
    let program = index["program"];
    let entry_roots: Vec<usize> = CONSTRUCT_ENTRY
        .iter()
        .map(|name| grammar.roots[index[*name]])
        .collect();
    let entry_targets: Vec<usize> = CONSTRUCT_ENTRY.iter().map(|name| index[*name]).collect();

    let mut out = Vec::new();
    for id in grammar.decision_order.iter().copied() {
        let node = &grammar.nodes[id];
        let outer = mark_outside(&follow.node[id]);
        let (kind, arm_sets): (&'static str, Vec<WordSet>) = match &node.kind {
            Kind::Choice => (
                "DecisionKind::Choice",
                node.children
                    .iter()
                    .map(|child| concat(&first.node[*child], &outer))
                    .collect(),
            ),
            Kind::Optional => (
                "DecisionKind::Optional",
                vec![concat(&first.node[node.children[0]], &outer), outer.clone()],
            ),
            Kind::RepeatZero | Kind::RepeatOne => {
                // Entering consumes one iteration; what follows it is any
                // further iteration and then the continuation, both outside
                // the selected arm.
                let tail = mark_outside(&concat(&first.tail[id], &follow.node[id]));
                let enter = concat(&first.node[node.children[0]], &tail);
                let kind = if matches!(node.kind, Kind::RepeatZero) {
                    "DecisionKind::Repeat0"
                } else {
                    "DecisionKind::Repeat1"
                };
                (kind, vec![enter, outer.clone()])
            }
            _ => unreachable!("only branching nodes own decisions"),
        };

        let context = if owner[id] == program && matches!(node.kind, Kind::RepeatZero) {
            "DecisionContext::ProgramItems"
        } else if entry_roots.contains(&id) || repeats_construct(grammar, node, &entry_targets) {
            "DecisionContext::ConstructEntry"
        } else {
            "DecisionContext::Ordinary"
        };

        let mut rows: Vec<Row> = Vec::new();
        for (arm, set) in arm_sets.iter().enumerate() {
            let arm = u8::try_from(arm).expect("an arm index fits in a byte");
            let mut seen = std::collections::BTreeSet::new();
            for word in set {
                let (first, second) = pad(word);
                if seen.insert((first, second)) {
                    rows.push(Row { arm, first, second });
                }
            }
        }
        for (position, left) in rows.iter().enumerate() {
            for right in &rows[position + 1..] {
                assert!(
                    left.arm == right.arm
                        || !predicates_overlap(left.first.pred, right.first.pred)
                        || !predicates_overlap(left.second.pred, right.second.pred),
                    "[GRAM-1] arms {} and {} of a decision in `{}` share the two-token word {} {}",
                    left.arm,
                    right.arm,
                    index
                        .iter()
                        .find(|(_, production)| **production == owner[id])
                        .map_or("?", |(name, _)| name.as_str()),
                    left.first.pred.bare(),
                    left.second.pred.bare(),
                );
            }
        }
        rows.sort_by(|left, right| {
            (left.arm, left.first, left.second).cmp(&(right.arm, right.first, right.second))
        });
        out.push(DecisionRecord {
            node: id,
            production: owner[id],
            kind,
            context,
            arms: arm_sets.len(),
            rows,
        });
    }
    out
}

/// Whether a repetition repeats one of the construct-entry productions.
fn repeats_construct(grammar: &Grammar, node: &model::Node, targets: &[usize]) -> bool {
    if !matches!(node.kind, Kind::RepeatZero | Kind::RepeatOne) {
        return false;
    }
    matches!(
        grammar.nodes[node.children[0]].kind,
        Kind::Production(target) if targets.contains(&target)
    )
}

/// The prefix-word position that names no atom: `SELECT_ATOMS.get` finds
/// nothing at this index because the table never reaches it.
const ABSENT_ATOM: u16 = u16::MAX;

/// The position of `token` in the shared atom table, appended when new.
fn intern(atoms: &mut Vec<Tok>, atom_index: &mut BTreeMap<Tok, usize>, token: Tok) -> usize {
    *atom_index.entry(token).or_insert_with(|| {
        atoms.push(token);
        atoms.len() - 1
    })
}

fn atom_text(token: Tok, node_base: usize) -> String {
    let provenance = match token.prov {
        Some(node) => format!("Some(GrammarNodeId::new({}))", node_base + node),
        None => "None".to_string(),
    };
    let name = match token.tname {
        Some(name) => format!("Some(NamePredicate::{name})"),
        None => "None".to_string(),
    };
    format!(
        "SelectAtom::new({}, {provenance}, {}, {name}, {})",
        token.pred.rust(),
        token.inside,
        token.atom_only
    )
}

fn table<T>(
    out: &mut String,
    name: &str,
    element: &str,
    items: &[T],
    render: impl Fn(&T) -> String,
) {
    emit_table(out, "const", name, element, items, render);
}

/// A table too large for a `const`, whose every use is a borrow.
///
/// A `const` array is re-materialized at each use, so clippy's
/// `large_const_arrays` rejects one past its size threshold. The storage class
/// is written at the call site rather than guessed from a threshold the
/// generator cannot see.
fn static_table<T>(
    out: &mut String,
    name: &str,
    element: &str,
    items: &[T],
    render: impl Fn(&T) -> String,
) {
    emit_table(out, "static", name, element, items, render);
}

fn emit_table<T>(
    out: &mut String,
    storage: &str,
    name: &str,
    element: &str,
    items: &[T],
    render: impl Fn(&T) -> String,
) {
    out.push_str(&format!(
        "#[rustfmt::skip]\npub(crate) {storage} {name}: [{element}; {}] = [\n",
        items.len()
    ));
    for item in items {
        out.push_str(&format!("    {},\n", render(item)));
    }
    out.push_str("];\n\n");
}

/// The arena both grammars' tables are written into, each entry as its Rust
/// text. A grammar's own indexes are offset by what the arena held before it.
#[derive(Default)]
struct Arena {
    children: Vec<String>,
    terminals: Vec<String>,
    nodes: Vec<String>,
    node_prefixes: Vec<(usize, usize)>,
    tail_prefixes: Vec<(usize, usize)>,
    prefixes: Vec<[u16; 2]>,
    decisions: Vec<String>,
    atoms: Vec<String>,
    rows: Vec<String>,
    first_rows: Vec<usize>,
    /// Decision, first predicate, and the bucket's range in `first_rows`.
    first_ranges: Vec<(usize, Pred, usize, usize)>,
}

impl Arena {
    /// Appends one grammar's tables and returns its first node and decision.
    fn add(&mut self, derived: &Derived) -> (usize, usize) {
        let grammar = &derived.grammar;
        let node_base = self.nodes.len();
        let decision_base = self.decisions.len();
        let atom_base = self.atoms.len();
        for node in &grammar.nodes {
            let (kind, start, len) = match &node.kind {
                Kind::Terminal(preds) => {
                    let start = self.terminals.len();
                    self.terminals.extend(preds.iter().map(|pred| pred.rust()));
                    (
                        "GrammarNodeKind::TerminalSequence".to_string(),
                        start,
                        preds.len(),
                    )
                }
                Kind::Production(target) => (
                    format!(
                        "GrammarNodeKind::Production(Production::{})",
                        camel(&derived.names[*target])
                    ),
                    0,
                    0,
                ),
                kind => {
                    let start = self.children.len();
                    self.children.extend(
                        node.children
                            .iter()
                            .map(|child| format!("GrammarNodeId::new({})", node_base + child)),
                    );
                    let kind = match kind {
                        Kind::Sequence => "Sequence",
                        Kind::Choice => "Choice",
                        Kind::Group => "Group",
                        Kind::Optional => "Optional",
                        Kind::RepeatZero => "RepeatZero",
                        Kind::RepeatOne => "RepeatOne",
                        Kind::Terminal(_) | Kind::Production(_) => unreachable!("matched above"),
                    };
                    (
                        format!("GrammarNodeKind::{kind}"),
                        start,
                        node.children.len(),
                    )
                }
            };
            let decision = match node.decision {
                Some(value) => format!("Some({})", decision_base + value),
                None => "None".to_string(),
            };
            self.nodes.push(format!(
                "GrammarNode::new({kind}, {start}, {len}, {decision}, {})",
                node.atom_only
            ));
        }

        let mut atoms: Vec<Tok> = Vec::new();
        let mut atom_index: BTreeMap<Tok, usize> = BTreeMap::new();
        for (offset, decision) in derived.decisions.iter().enumerate() {
            let index = decision_base + offset;
            let start = self.rows.len();
            let mut buckets: BTreeMap<Pred, Vec<usize>> = BTreeMap::new();
            for row in &decision.rows {
                let first = atom_base + intern(&mut atoms, &mut atom_index, row.first);
                let second = atom_base + intern(&mut atoms, &mut atom_index, row.second);
                buckets
                    .entry(row.first.pred)
                    .or_default()
                    .push(self.rows.len());
                self.rows
                    .push(format!("SelectRow::new({}, {first}, {second})", row.arm));
            }
            for (predicate, bucket) in buckets {
                self.first_ranges
                    .push((index, predicate, self.first_rows.len(), bucket.len()));
                self.first_rows.extend(bucket);
            }
            self.decisions.push(format!(
                "Decision::new(GrammarNodeId::new({}), Production::{}, {}, {}, {}, [{start}, {}], {index})",
                node_base + decision.node,
                camel(&derived.names[decision.production]),
                decision.kind,
                decision.context,
                decision.arms,
                decision.rows.len()
            ));
        }

        // Diagnostic continuations use the actual parser task stack. These
        // unpadded words let it concatenate nullable suffixes without
        // importing another caller's FOLLOW set or enumerating runtime
        // derivations. A word names its positions in the shared atom table,
        // as a row does, and a position the word lacks is ABSENT_ATOM.
        for (ranges, sets) in [
            (&mut self.node_prefixes, &derived.first.node),
            (&mut self.tail_prefixes, &derived.first.tail),
        ] {
            for set in sets {
                ranges.push((self.prefixes.len(), set.len()));
                for word in set {
                    let mut position = |index: usize| -> u16 {
                        word.get(index).map_or(ABSENT_ATOM, |token| {
                            let atom = atom_base + intern(&mut atoms, &mut atom_index, *token);
                            u16::try_from(atom).expect("atom indexes fit a prefix word")
                        })
                    };
                    self.prefixes.push([position(0), position(1)]);
                }
            }
        }
        self.atoms
            .extend(atoms.iter().map(|token| atom_text(*token, node_base)));
        (node_base, decision_base)
    }
}

fn emit(specifications: &[Specification<'_>; 2], grammars: &[Derived; 2]) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "// Generated from the grammars in {} and {}.\n",
        specifications[0].path, specifications[1].path
    ));
    out.push_str(
        "use crate::syntax::grammar::{\n    Decision, DecisionContext, DecisionKind, GrammarNode, GrammarNodeId, GrammarNodeKind,\n    GrammarTables, LookaheadPredicate, NamePredicate, RuleOwner, SelectAtom, SelectRow,\n};\nuse crate::syntax::terminal::{ALL_TERMINAL_PREDICATES, FixedTerminal, TerminalPredicate};\n\n",
    );
    out.push_str("/// One normative production of the active grammar or of the redesigned one.\n///\n/// The declaration order is the dense compiler-local index; it is never\n/// serialized. `productions` gives the ones a grammar has, in\n/// specification-definition order.\n#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]\npub enum Production {\n");
    for name in ENUM_ORDER {
        out.push_str(&format!("    /// The `{name}` production.\n"));
        out.push_str(&format!("    {},\n", camel(name)));
    }
    out.push_str(
        "}\n\nimpl Production {\n    /// The number of productions of the two grammars together.\n",
    );
    out.push_str(&format!(
        "    pub(crate) const COUNT: usize = {};\n\n",
        ENUM_ORDER.len()
    ));
    out.push_str(
        "    pub(crate) const fn index(self) -> usize {\n        self as usize\n    }\n}\n\n",
    );

    let mut arena = Arena::default();
    let mut tables = Vec::new();
    for (grammar, prefix) in grammars.iter().zip(["ACTIVE", "DRAFT"]) {
        let (node_base, decision_base) = arena.add(grammar);
        table(
            &mut out,
            &format!("{prefix}_PRODUCTIONS"),
            "Production",
            &grammar.names,
            |name| format!("Production::{}", camel(name)),
        );
        table(
            &mut out,
            &format!("{prefix}_ROOTS"),
            "Option<GrammarNodeId>",
            ENUM_ORDER,
            |name| match grammar.index_of(name) {
                Some(position) => format!(
                    "Some(GrammarNodeId::new({}))",
                    node_base + grammar.grammar.roots[position]
                ),
                None => "None".to_string(),
            },
        );
        table(
            &mut out,
            &format!("{prefix}_OWNERS"),
            "Option<RuleOwner>",
            ENUM_ORDER,
            |name| match grammar.index_of(name) {
                Some(position) => format!("Some({})", grammar.raw[position].owner.rust()),
                None => "None".to_string(),
            },
        );
        let mut order: Vec<Pred> = Vec::new();
        for node in &grammar.grammar.nodes {
            if let Kind::Terminal(preds) = &node.kind {
                for pred in preds {
                    if !order.contains(pred) {
                        order.push(*pred);
                    }
                }
            }
        }
        table(
            &mut out,
            &format!("{prefix}_DIAGNOSTIC_ORDER"),
            "LookaheadPredicate",
            &order,
            |pred| pred.rust(),
        );
        tables.push(format!(
            "GrammarTables {{ productions: &{prefix}_PRODUCTIONS, roots: &{prefix}_ROOTS, owners: &{prefix}_OWNERS, diagnostic_order: &{prefix}_DIAGNOSTIC_ORDER, decisions: [{decision_base}, {}] }}",
            grammar.decisions.len()
        ));
    }
    assert!(
        arena.atoms.len() < usize::from(ABSENT_ATOM),
        "the atom table must leave the absent index free"
    );
    static_table(
        &mut out,
        "GRAMMAR_TABLES",
        "GrammarTables",
        &tables,
        String::clone,
    );
    for (name, element, items) in [
        ("GRAMMAR_CHILDREN", "GrammarNodeId", &arena.children),
        ("GRAMMAR_TERMINALS", "LookaheadPredicate", &arena.terminals),
        ("GRAMMAR_NODES", "GrammarNode", &arena.nodes),
        ("DECISIONS", "Decision", &arena.decisions),
        ("SELECT_ATOMS", "SelectAtom", &arena.atoms),
        ("SELECT_ROWS", "SelectRow", &arena.rows),
    ] {
        static_table(&mut out, name, element, items, String::clone);
    }
    for (name, ranges) in [
        ("NODE_PREFIX_RANGES", &arena.node_prefixes),
        ("TAIL_PREFIX_RANGES", &arena.tail_prefixes),
    ] {
        static_table(&mut out, name, "[usize; 2]", ranges, |(start, len)| {
            format!("[{start}, {len}]")
        });
    }
    static_table(
        &mut out,
        "GRAMMAR_PREFIXES",
        "[u16; 2]",
        &arena.prefixes,
        |word| format!("[{}, {}]", word[0], word[1]),
    );
    static_table(
        &mut out,
        "SELECT_FIRST_ROWS",
        "u16",
        &arena.first_rows,
        |row| row.to_string(),
    );
    out.push_str(&format!(
        "pub(super) static SELECT_FIRST_INDEX: [[[u16; 2]; ALL_TERMINAL_PREDICATES.len() + 1]; {}] = {{\n    let mut ranges = [[[0; 2]; ALL_TERMINAL_PREDICATES.len() + 1]; {}];\n",
        arena.decisions.len(), arena.decisions.len()
    ));
    for (decision, predicate, start, len) in arena.first_ranges {
        let index = match predicate {
            Pred::SourceEnd => "ALL_TERMINAL_PREDICATES.len()".to_string(),
            Pred::Fixed(name) => {
                format!("TerminalPredicate::Fixed(FixedTerminal::{name}).index() as usize")
            }
            _ => format!("TerminalPredicate::{}.index() as usize", predicate.bare()),
        };
        out.push_str(&format!(
            "    ranges[{decision}][{index}] = [{start}, {len}];\n"
        ));
    }
    out.push_str("    ranges\n};\n");
    out
}
