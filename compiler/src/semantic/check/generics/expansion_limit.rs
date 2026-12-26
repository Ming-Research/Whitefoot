//! [FN-12] The limit on generic expansion. From each judged declaration the
//! argument lists that arrive at another declaration number at most
//! [`LISTS_PER_APPLICATION`] times the open applications on the way.
//!
//! The search stops at the first list past an allowance, so the allowances
//! bound its work whether it accepts or refuses. Its lists hold rows of one
//! table of shared terms, so a term is compared by its row, however large
//! it is written out. Each written application becomes rows once for each
//! writing of a declaration, so a binding named twice is not expanded twice.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

use super::written_uses::{Argument, Names, WrittenUses};
use super::{CheckStop, GenericParameterKey};
use crate::semantic::check::repairs::expansion_limit_repair;
use crate::semantic::check::{CheckContext, TypeContext};
use crate::semantic::model::{ConstOperation, evaluate_const_operation};
use crate::semantic::{ExpansionApplication, ExpansionRoutes, VerdictScope};
use crate::syntax::NodeId;
use crate::syntax::terminal::TerminalPredicate;
use crate::{
    DeclarationClass, DeclarationId, LexicalUseRole, ModuleId, Production, ResolvedTarget,
    SemanticCompilerFailure, SemanticIssueKind, SemanticLocation, SemanticRule, SourceRole,
};

/// How many argument lists one open application may stand for at one
/// declaration [FN-12].
const LISTS_PER_APPLICATION: usize = 16;

/// What the limit did in this thread since a test last took it.
#[cfg(test)]
#[derive(Debug, Default)]
pub(crate) struct ExpansionWork {
    /// The checks that judged the limit.
    pub(crate) judged: usize,
    /// The nodes of written arguments that substitution visited.
    pub(crate) nodes: usize,
    /// The written arguments, and those they name through bindings, that
    /// were turned into rows.
    pub(crate) arguments: usize,
    /// The other modules' declarations that a judgment of the target's own
    /// declarations reached, by module and name.
    pub(crate) foreign: std::collections::BTreeSet<(usize, String)>,
    /// The applications read from another module's implementation record.
    pub(crate) foreign_bodies: usize,
    /// The instances of source nominals that the checks formed.
    pub(crate) instances: usize,
}

#[cfg(test)]
thread_local! {
    static WORK: std::cell::RefCell<ExpansionWork> = std::cell::RefCell::default();
}

#[cfg(test)]
pub(crate) fn take_expansion_work() -> ExpansionWork {
    WORK.take()
}

#[cfg(test)]
pub(in crate::semantic::check) fn count_instance() {
    count(|work| work.instances += 1);
}

#[cfg(test)]
fn count(add: impl FnOnce(&mut ExpansionWork)) {
    WORK.with_borrow_mut(add);
}

type Row = u32;

/// One term whose parts are rows.
#[derive(Clone, Eq, Hash, PartialEq)]
enum Term {
    /// The writer's parameter at a position.
    Parameter(usize),
    /// A primitive type, by its spelling.
    Primitive(String),
    /// A source, PRE-1 or container nominal at its arguments.
    Nominal(ResolvedTarget, Vec<Row>),
    Function(DeclarationId, Vec<Row>),
    Literal(u64),
    NamedConst(DeclarationId),
    Operation(ConstOperation, Row, Row),
    /// An argument another rule refuses, by its node.
    Refused(NodeId),
}

impl Names {
    /// The parameter `key` names, written at `node`.
    fn term(&self, key: GenericParameterKey, node: NodeId) -> Term {
        self.position(key)
            .map_or(Term::Refused(node), Term::Parameter)
    }
}

#[derive(Default)]
struct Table {
    rows: Vec<Term>,
    /// Whether a parameter occurs in each row's term at any depth.
    open: Vec<bool>,
    ids: HashMap<Term, Row>,
    /// The arguments of each written application already turned into rows,
    /// under the names they were read with. The written uses keep every
    /// [`Names`] alive while the table is used, so its address names it.
    applications: HashMap<(*const Names, NodeId), Rc<[Row]>>,
}

impl Table {
    fn intern(&mut self, term: Term) -> Result<Row, CheckStop> {
        if let Some(row) = self.ids.get(&term) {
            return Ok(*row);
        }
        let row =
            Row::try_from(self.rows.len()).map_err(|_| SemanticCompilerFailure::CounterOverflow)?;
        self.open.push(match &term {
            Term::Parameter(_) => true,
            Term::Nominal(_, parts) | Term::Function(_, parts) => {
                parts.iter().any(|part| self.open[*part as usize])
            }
            Term::Operation(_, left, right) => {
                self.open[*left as usize] || self.open[*right as usize]
            }
            Term::Primitive(_) | Term::Literal(_) | Term::NamedConst(_) | Term::Refused(_) => false,
        });
        self.ids.insert(term.clone(), row);
        self.rows.push(term);
        Ok(row)
    }

    /// An operation over two literals is its value where [CONST-1] admits
    /// that value.
    fn operation(
        &mut self,
        operation: ConstOperation,
        left: Row,
        right: Row,
    ) -> Result<Row, CheckStop> {
        if let (Term::Literal(a), Term::Literal(b)) =
            (&self.rows[left as usize], &self.rows[right as usize])
            && let Some(value) = evaluate_const_operation(operation, *a, *b)
        {
            return self.intern(Term::Literal(value));
        }
        self.intern(Term::Operation(operation, left, right))
    }

    /// The written term `row` with `arrived` for its writer's parameters. It
    /// visits the written term alone: an arrived argument is one row.
    fn substitute(&mut self, row: Row, arrived: &[Row]) -> Result<Row, CheckStop> {
        #[cfg(test)]
        count(|work| work.nodes += 1);
        if !self.open[row as usize] {
            return Ok(row);
        }
        match self.rows[row as usize].clone() {
            Term::Parameter(position) => arrived
                .get(position)
                .copied()
                .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into()),
            Term::Nominal(nominal, parts) => {
                let parts = self.substitute_all(&parts, arrived)?;
                self.intern(Term::Nominal(nominal, parts))
            }
            Term::Function(declaration, parts) => {
                let parts = self.substitute_all(&parts, arrived)?;
                self.intern(Term::Function(declaration, parts))
            }
            Term::Operation(operation, left, right) => {
                let left = self.substitute(left, arrived)?;
                let right = self.substitute(right, arrived)?;
                self.operation(operation, left, right)
            }
            Term::Primitive(_) | Term::Literal(_) | Term::NamedConst(_) | Term::Refused(_) => {
                Ok(row)
            }
        }
    }

    fn substitute_all(&mut self, rows: &[Row], arrived: &[Row]) -> Result<Vec<Row>, CheckStop> {
        rows.iter()
            .map(|row| self.substitute(*row, arrived))
            .collect()
    }
}

/// One open application, its first writing in source order.
struct Application {
    writer: usize,
    target: usize,
    arguments: Vec<Row>,
    node: NodeId,
}

/// The open applications of one selection of records.
struct Graph {
    applications: Vec<Application>,
    /// Each writer's applications.
    leaving: Vec<Vec<usize>>,
    /// Each target's applications.
    arriving: Vec<Vec<usize>>,
}

impl Graph {
    fn new(declarations: usize) -> Self {
        Self {
            applications: Vec::new(),
            leaving: vec![Vec::new(); declarations],
            arriving: vec![Vec::new(); declarations],
        }
    }

    fn add(&mut self, application: Application) {
        if self.leaving[application.writer].iter().any(|known| {
            let known = &self.applications[*known];
            known.target == application.target && known.arguments == application.arguments
        }) {
            return;
        }
        let index = self.applications.len();
        self.leaving[application.writer].push(index);
        self.arriving[application.target].push(index);
        self.applications.push(application);
    }

    /// The declarations `start` reaches, itself included, over `edges`
    /// followed to the end `end` gives.
    fn reach(
        &self,
        start: usize,
        edges: &[Vec<usize>],
        end: impl Fn(&Application) -> usize,
    ) -> Vec<bool> {
        let mut reached = vec![false; edges.len()];
        reached[start] = true;
        let mut pending = vec![start];
        while let Some(at) = pending.pop() {
            for edge in &edges[at] {
                let next = end(&self.applications[*edge]);
                if !reached[next] {
                    reached[next] = true;
                    pending.push(next);
                }
            }
        }
        reached
    }

    /// The applications on the paths from a declaration that reaches
    /// `reached` to `target`, in source order.
    fn on_the_way(&self, reached: &[bool], target: usize) -> Vec<usize> {
        let back = self.reach(target, &self.arriving, |application| application.writer);
        self.applications
            .iter()
            .enumerate()
            .filter(|(_, application)| reached[application.writer] && back[application.target])
            .map(|(index, _)| index)
            .collect()
    }
}

/// One argument list a search found and the application it arrived over from
/// the list at `from`, or from the judged declaration itself.
struct Found {
    declaration: usize,
    arguments: Rc<[Row]>,
    from: Option<usize>,
    over: usize,
}

/// The first declaration with a list past its allowance.
struct Excess {
    target: usize,
    on_the_way: Vec<usize>,
    /// Each list as the applications that lead to it, in order.
    routes: Vec<Vec<usize>>,
}

/// Breadth-first from `origin` at its own parameters. Each argument list is
/// expanded once, and the one the search starts from is no arrival.
fn search(
    graph: &Graph,
    table: &mut Table,
    origin: usize,
    parameters: usize,
) -> Result<Option<Excess>, CheckStop> {
    if graph.leaving[origin].is_empty() {
        return Ok(None);
    }
    let start = (0..parameters)
        .map(|position| table.intern(Term::Parameter(position)))
        .collect::<Result<Rc<[Row]>, _>>()?;
    let reached = graph.reach(origin, &graph.leaving, |application| application.target);
    let mut found = Vec::<Found>::new();
    let mut known = HashSet::<(usize, Rc<[Row]>)>::new();
    let mut at_target = HashMap::<usize, (usize, Vec<usize>)>::new();
    let mut next = None::<usize>;
    loop {
        let (declaration, arguments): (usize, Rc<[Row]>) = match next {
            None => (origin, Rc::clone(&start)),
            Some(index) => {
                let Some(list) = found.get(index) else {
                    return Ok(None);
                };
                (list.declaration, Rc::clone(&list.arguments))
            }
        };
        let repeats_start = next.is_some() && declaration == origin && arguments == start;
        for over in &graph.leaving[declaration] {
            if repeats_start {
                break;
            }
            let application = &graph.applications[*over];
            let arrived: Rc<[Row]> = table
                .substitute_all(&application.arguments, &arguments)?
                .into();
            let target = application.target;
            if !known.insert((target, Rc::clone(&arrived))) {
                continue;
            }
            found.push(Found {
                declaration: target,
                arguments: arrived,
                from: next,
                over: *over,
            });
            let (allowance, lists) = at_target.entry(target).or_insert_with(|| {
                let on_the_way = graph.on_the_way(&reached, target).len();
                (LISTS_PER_APPLICATION.saturating_mul(on_the_way), Vec::new())
            });
            lists.push(found.len() - 1);
            if lists.len() > *allowance {
                let routes = lists
                    .iter()
                    .map(|list| {
                        let mut route = Vec::new();
                        let mut at = Some(*list);
                        while let Some(index) = at {
                            route.push(found[index].over);
                            at = found[index].from;
                        }
                        route.reverse();
                        route
                    })
                    .collect();
                return Ok(Some(Excess {
                    target,
                    on_the_way: graph.on_the_way(&reached, target),
                    routes,
                }));
            }
        }
        next = Some(next.map_or(0, |index| index + 1));
    }
}

/// The module and the kind of record that write a declaration.
type Home = (ModuleId, SourceRole);

impl<'unit> TypeContext<'unit> {
    /// [FN-6, FN-12] what is judged of the written applications before any
    /// instance is formed. The limit is a judgment of one module's verdict
    /// under the draft's rules; a composition makes none.
    pub(in crate::semantic::check) fn reject_unbounded_expansion(
        &self,
        check_context: &CheckContext<'_>,
        items: &[NodeId],
    ) -> Result<(), CheckStop> {
        let judged = match self.verdict_scope {
            VerdictScope::Module(module)
                if self.declarations.rule_set() == crate::RuleSet::Draft =>
            {
                Some(module)
            }
            VerdictScope::Module(_) | VerdictScope::Composition => None,
        };
        let written = self.written_uses(check_context, items, judged.is_some())?;
        self.reject_instantiation_cycles(check_context, &written)?;
        match judged {
            Some(module) => self.reject_expansion_beyond_limit(check_context, &written, module),
            None => Ok(()),
        }
    }

    /// [FN-12] the declarations of the other modules' interface records, by
    /// module, and the target's own interface declarations, on the interface
    /// records alone, as every reader of those records judges them; then all
    /// the target's declarations, on its records and those. An application
    /// in another module's implementation record is never read, even where
    /// the unit holds it.
    fn reject_expansion_beyond_limit(
        &self,
        check_context: &CheckContext<'_>,
        written: &WrittenUses,
        target: ModuleId,
    ) -> Result<(), CheckStop> {
        #[cfg(test)]
        count(|work| work.judged += 1);
        let homes = written
            .templates
            .iter()
            .map(|template| self.home(template.node))
            .collect::<Result<Vec<_>, _>>()?;
        let mut table = Table::default();
        let mut interfaces = Graph::new(written.templates.len());
        let mut whole = Graph::new(written.templates.len());
        for usage in &written.uses {
            let template = &written.templates[usage.writer];
            let record = if usage.repeats {
                template.interface
            } else {
                Some(template.node)
            };
            let record = record.ok_or(SemanticCompilerFailure::InvalidResolution)?;
            let Some((module, role)) = self.home(record)? else {
                continue;
            };
            let in_interface = role == SourceRole::Interface;
            // A PRE-1 declaration writes no application, so it is no node.
            if homes[usage.target].is_none() || !(in_interface || module == target) {
                continue;
            }
            // A pattern names a nominal and applies nothing.
            if usage.arguments.len() != written.templates[usage.target].parameters.len() {
                continue;
            }
            let arguments = usage
                .arguments
                .iter()
                .map(|argument| {
                    self.argument_term(check_context, &mut table, &usage.names, argument)
                })
                .collect::<Result<Vec<_>, _>>()?;
            if !arguments.iter().any(|row| table.open[*row as usize]) {
                continue;
            }
            #[cfg(test)]
            if !in_interface && module != target {
                count(|work| work.foreign_bodies += 1);
            }
            for graph in [in_interface.then_some(&mut interfaces), Some(&mut whole)]
                .into_iter()
                .flatten()
            {
                graph.add(Application {
                    writer: usage.writer,
                    target: usage.target,
                    arguments: arguments.clone(),
                    node: usage.node,
                });
            }
        }

        // Each interface record's declarations by module, in source order.
        let mut declared = BTreeMap::<usize, Vec<(NodeId, usize)>>::new();
        let mut own = Vec::new();
        for (index, template) in written.templates.iter().enumerate() {
            let Some((module, role)) = homes[index] else {
                continue;
            };
            let interface = match (template.interface, role) {
                (Some(node), _) => Some(node),
                (None, SourceRole::Interface) => Some(template.node),
                (None, SourceRole::Implementation) => None,
            };
            if let Some(node) = interface {
                declared
                    .entry(module.index())
                    .or_default()
                    .push((node, index));
            }
            if module == target {
                own.push((interface.unwrap_or(template.node), index));
            }
        }
        for declarations in declared.values_mut() {
            declarations.sort_by_key(|(node, _)| node.index());
        }
        let of_target = declared.remove(&target.index()).unwrap_or_default();
        let on_interfaces = declared.into_values().flatten().chain(of_target);
        let judged = on_interfaces
            .map(|declaration| (&interfaces, declaration))
            .chain(own.into_iter().map(|declaration| (&whole, declaration)));
        for (graph, (node, index)) in judged {
            let parameters = written.templates[index].parameters.len();
            if let Some(excess) = search(graph, &mut table, index, parameters)? {
                return self.expansion_beyond_limit(written, graph, &excess, target, node);
            }
            #[cfg(test)]
            if std::ptr::eq(graph, &raw const whole) {
                let reached = graph.reach(index, &graph.leaving, |application| application.target);
                for (at, template) in written.templates.iter().enumerate() {
                    if let Some((module, _)) = homes[at]
                        && reached[at]
                        && module != target
                    {
                        count(|work| {
                            work.foreign.insert((module.index(), template.name.clone()));
                        });
                    }
                }
            }
        }
        Ok(())
    }

    /// The module and record that write `node`; none for a PRE-1 node.
    fn home(&self, node: NodeId) -> Result<Option<Home>, CheckStop> {
        let coordinate = self.declarations.tree.coordinate(node)?;
        let file = self
            .declarations
            .resolved
            .syntax()
            .classified_bundle()
            .source_bundle()
            .file(coordinate.source())
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        Ok(file
            .prelude()
            .is_none()
            .then(|| (file.module(), file.role())))
    }

    /// A declaration as the rejection names it: by its module too where that
    /// is not the module being judged.
    fn declaration_name(
        &self,
        written: &WrittenUses,
        index: usize,
        target: ModuleId,
    ) -> Result<String, CheckStop> {
        let template = &written.templates[index];
        let bundle = self
            .declarations
            .resolved
            .syntax()
            .classified_bundle()
            .source_bundle();
        Ok(match self.home(template.node)? {
            Some((module, _)) if module != target => match bundle.module(module) {
                Some(record) => format!("{}::{}", record.qualified_name(), template.name),
                None => template.name.clone(),
            },
            _ => template.name.clone(),
        })
    }

    fn expansion_beyond_limit(
        &self,
        written: &WrittenUses,
        graph: &Graph,
        excess: &Excess,
        target: ModuleId,
        node: NodeId,
    ) -> Result<(), CheckStop> {
        let overflow = || CheckStop::from(SemanticCompilerFailure::CounterOverflow);
        let mut applications = Vec::new();
        let mut numbers = HashMap::new();
        for index in &excess.on_the_way {
            let application = &graph.applications[*index];
            let number = u32::try_from(applications.len() + 1).map_err(|_| overflow())?;
            numbers.insert(*index, number);
            applications.push(ExpansionApplication {
                number,
                writer: self.declaration_name(written, application.writer, target)?,
                target: self.declaration_name(written, application.target, target)?,
                at: SemanticLocation::SourceNode(
                    self.declarations.tree.path(application.node)?.clone(),
                    self.declarations.tree.coordinate(application.node)?,
                ),
            });
        }
        let routes = excess
            .routes
            .iter()
            .map(|route| {
                route
                    .iter()
                    .map(|index| numbers.get(index).copied())
                    .collect::<Option<Vec<_>>>()
            })
            .collect::<Option<Vec<_>>>()
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        let allowance = LISTS_PER_APPLICATION.saturating_mul(excess.on_the_way.len());
        self.declarations.issue_node(
            SemanticRule::Fn12,
            node,
            SemanticIssueKind::ExpansionBeyondLimit {
                declaration: self.declaration_name(written, excess.target, target)?,
                allowance: u64::try_from(allowance).map_err(|_| overflow())?,
                applications,
                routes: ExpansionRoutes(routes),
                mechanical_fix: expansion_limit_repair(),
            },
        )
    }

    /// The row of one written argument, in which `names` names the writer's
    /// parameters.
    fn argument_term(
        &self,
        check_context: &CheckContext<'_>,
        table: &mut Table,
        names: &Names,
        argument: &Argument,
    ) -> Result<Row, CheckStop> {
        #[cfg(test)]
        count(|work| work.arguments += 1);
        match argument {
            Argument::Forward { key, node } => {
                let term = names.term(*key, *node);
                table.intern(term)
            }
            Argument::Function {
                declaration,
                application,
            } => {
                let parts = self.application_terms(check_context, table, names, *application)?;
                table.intern(Term::Function(*declaration, parts))
            }
            Argument::Constructed(node) => match self.declarations.tree.production(*node)? {
                Production::Type => self.type_term(check_context, table, names, *node),
                Production::Const => self.const_term(check_context, table, names, *node),
                _ => table.intern(Term::Refused(*node)),
            },
        }
    }

    /// The rows of the arguments `application` writes, each application's
    /// formed once under one set of names.
    fn application_terms(
        &self,
        check_context: &CheckContext<'_>,
        table: &mut Table,
        names: &Names,
        application: NodeId,
    ) -> Result<Vec<Row>, CheckStop> {
        let key = (std::ptr::from_ref(names), application);
        if let Some(rows) = table.applications.get(&key) {
            return Ok(rows.to_vec());
        }
        let rows = self
            .finite_arguments(check_context, application, &mut Vec::new())?
            .iter()
            .map(|argument| self.argument_term(check_context, table, names, argument))
            .collect::<Result<Vec<_>, _>>()?;
        table.applications.insert(key, rows.as_slice().into());
        Ok(rows)
    }

    fn type_term(
        &self,
        check_context: &CheckContext<'_>,
        table: &mut Table,
        names: &Names,
        node: NodeId,
    ) -> Result<Row, CheckStop> {
        if !self.declarations.tree.names_nominal(node)? {
            let spelling = self.declarations.tree.source_spelling(node)?;
            return table.intern(Term::Primitive(spelling));
        }
        let term = match self
            .declarations
            .use_at(check_context, node, LexicalUseRole::Type)?
            .target()
        {
            ResolvedTarget::Source {
                declaration,
                class: DeclarationClass::GenericType,
            } => names.term(GenericParameterKey::Source(declaration), node),
            nominal @ (ResolvedTarget::Source {
                class: DeclarationClass::NominalType,
                ..
            }
            | ResolvedTarget::Prelude(_)
            | ResolvedTarget::Container(_)) => {
                let parts = self.application_terms(check_context, table, names, node)?;
                Term::Nominal(nominal, parts)
            }
            _ => Term::Refused(node),
        };
        table.intern(term)
    }

    /// [CONST-1] at most one operation over two terms, each a decimal, a
    /// named const or a const parameter.
    fn const_term(
        &self,
        check_context: &CheckContext<'_>,
        table: &mut Table,
        names: &Names,
        node: NodeId,
    ) -> Result<Row, CheckStop> {
        let tree = &self.declarations.tree;
        let identifiers = tree.direct_identifiers(node)?;
        let mut operands = tree.direct_tokens_matching(node, &[TerminalPredicate::Digits])?;
        operands.extend(identifiers.iter().copied());
        operands.sort_unstable();
        let uses = self
            .declarations
            .uses_at_ordered(check_context, node, LexicalUseRole::Const)?;
        let mut rows = Vec::new();
        for terminal in operands {
            let term = match identifiers.iter().position(|known| *known == terminal) {
                None => std::str::from_utf8(tree.token_bytes(terminal)?)
                    .ok()
                    .and_then(|digits| digits.parse::<u64>().ok())
                    .map(Term::Literal),
                Some(ordinal) => match uses.get(ordinal).map(|usage| usage.target()) {
                    Some(ResolvedTarget::Source {
                        declaration,
                        class: DeclarationClass::ConstGeneric,
                    }) => Some(names.term(GenericParameterKey::Source(declaration), node)),
                    Some(ResolvedTarget::Source {
                        declaration,
                        class: DeclarationClass::NamedConst,
                    }) => Some(Term::NamedConst(declaration)),
                    _ => None,
                },
            };
            rows.push(table.intern(term.unwrap_or(Term::Refused(node)))?);
        }
        let operation = match tree.first_child_with(node, Production::InfixOp)? {
            None => None,
            Some(operator) => match tree.direct_token_indices(operator)? {
                [terminal] => ConstOperation::of(tree.token_bytes(*terminal)?),
                _ => None,
            },
        };
        match (operation, rows.as_slice()) {
            (None, [row]) => Ok(*row),
            (Some(operation), [left, right]) => table.operation(operation, *left, *right),
            _ => table.intern(Term::Refused(node)),
        }
    }
}
