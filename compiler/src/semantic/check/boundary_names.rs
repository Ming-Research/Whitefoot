//! Which places a callable boundary names: the paths of its row and the reads
//! of its contract, compared by path. A supplied function's contract reads
//! only places its formal names [FN-4], and a call's callee reads in its contract
//! only places below the enclosing function's reference parameters that this
//! function names [EFF-5].

use super::contract_reads::{ContractReadPath, ContractReadStep, position_goal};
use super::*;
use crate::semantic::constant_conversion::integer_value;
use crate::semantic::goal::{
    GoalDatum, GoalExpression, GoalOperation, GoalProjection, formal_offset_projections,
};
use crate::semantic::model::{
    CheckedEffectStep, CheckedExpression, CheckedIntegerOperation, CheckedNumericType,
    CheckedStatePath, IntegerType,
};
use crate::semantic::places::{
    CaptureId, CapturedRange, CapturedTerm, CapturedValue, PlaceRoot, PlaceStep, Places,
    ResolvedPlace, WindowPart,
};
use crate::semantic::{SemanticUnsupported, UnsupportedSemanticFeature};

/// The value an index, page or range position selects at, in the terms of one
/// boundary's parameters.
#[derive(Clone, Debug, PartialEq)]
enum Position {
    /// The value a value parameter has at the call.
    Parameter(u32),
    /// A literal or an in-scope const.
    Fixed(CapturedTerm),
    /// An integer below a parameter, or a value computed of it, read in the
    /// state at the call, with the goals of the positions inside it.
    Read(GoalExpression, Vec<GoalExpression>),
    /// A sum of several such values, with the goals of the positions inside
    /// it.
    Sum(Sum, Vec<GoalExpression>),
}

/// A sum of values, each with its coefficient: one value however it is
/// written.
#[derive(Clone, Debug, Default)]
struct Sum {
    terms: Vec<(i128, GoalExpression)>,
    constant: i128,
}

impl PartialEq for Sum {
    fn eq(&self, other: &Self) -> bool {
        self.constant == other.constant
            && self.terms.len() == other.terms.len()
            && self.terms.iter().all(|term| other.terms.contains(term))
    }
}

impl Sum {
    /// The sum the exact integer arithmetic of `goal` gives: the operation's
    /// domain is owed where it is computed [OP-17], so its value is the
    /// integer. `None` where a number leaves the range held here.
    fn of(goal: &GoalExpression) -> Option<Self> {
        if let GoalExpression::Datum(GoalDatum::Literal(CheckedValue::Integer { ty, bits })) = goal
        {
            return Some(Self {
                terms: Vec::new(),
                constant: integer_value(*ty, *bits),
            });
        }
        if let GoalExpression::Operation {
            row: GoalOperation::Integer { operation, .. },
            arguments,
            ..
        } = goal
            && let [left, right] = arguments.as_slice()
        {
            match operation {
                CheckedIntegerOperation::AddExact => {
                    return Self::of(left)?.plus(&Self::of(right)?, 1);
                }
                CheckedIntegerOperation::SubtractExact => {
                    return Self::of(left)?.plus(&Self::of(right)?, -1);
                }
                CheckedIntegerOperation::MultiplyExact => {
                    let (left, right) = (Self::of(left)?, Self::of(right)?);
                    if left.terms.is_empty() {
                        return Self::default().plus(&right, left.constant);
                    }
                    if right.terms.is_empty() {
                        return Self::default().plus(&left, right.constant);
                    }
                }
                _ => {}
            }
        }
        Some(Self {
            terms: vec![(1, goal.clone())],
            constant: 0,
        })
    }

    /// This sum with `factor` times `other` added.
    fn plus(mut self, other: &Self, factor: i128) -> Option<Self> {
        self.constant = self
            .constant
            .checked_add(other.constant.checked_mul(factor)?)?;
        for (coefficient, term) in &other.terms {
            let coefficient = coefficient.checked_mul(factor)?;
            match self.terms.iter_mut().find(|(_, held)| held == term) {
                Some((held, _)) => *held = held.checked_add(coefficient)?,
                None => self.terms.push((coefficient, term.clone())),
            }
        }
        self.terms.retain(|(coefficient, _)| *coefficient != 0);
        Some(self)
    }
}

#[derive(Clone, Debug, PartialEq)]
enum NamedStep {
    /// A field, content, payload, window part, or the descriptor word a
    /// measure reads [STATE-1] (`NamedStep::below`).
    Below(CheckedEffectStep),
    Index(Position),
    Page(Position),
    Range(Position, Position),
}

impl NamedStep {
    /// `step`, which selects at no position. A measure is named by its
    /// supporting word, as a row names it [EFF-1]: a page count reads the
    /// length.
    fn below(step: CheckedEffectStep) -> Self {
        Self::Below(match step {
            CheckedEffectStep::Measure(measure) => {
                CheckedEffectStep::Measure(measure.support_word())
            }
            step => step,
        })
    }
}

/// One path a boundary names.
struct NamedPath {
    parameter: usize,
    steps: Vec<NamedStep>,
    /// The clause reads further below `steps`, at a position they cannot
    /// state, so the path names no place at `steps` itself.
    stop: Option<SemanticUnsupported>,
}

/// The paths one boundary names at its parameters.
pub(super) struct BoundaryNames(Vec<NamedPath>);

/// Whether a boundary names a place.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Naming {
    Named,
    /// The checker cannot tell whether two positions hold one value.
    Unsettled(Option<SemanticUnsupported>),
    Unnamed,
}

impl Naming {
    /// Of two paths that may name a place, what they say together.
    fn or(self, other: Self) -> Self {
        match (self, other) {
            (Self::Named, _) | (_, Self::Named) => Self::Named,
            (Self::Unnamed, one) | (one, Self::Unnamed) => one,
            (one, _) => one,
        }
    }
}

/// The value a position of a place inside a body holds.
enum Held {
    Known(Position),
    /// A value read or computed in the body, which may be the one a kept read
    /// of the contract has at the call.
    Unsettled,
}

/// The positions inside one position: `positions` gives the goals of those a
/// call's contract reads select at, and `goals` the ones met so far, over the
/// enclosing function's parameters.
#[derive(Default)]
struct Inside<'p> {
    positions: &'p [(CapturedValue, GoalExpression)],
    goals: Vec<GoalExpression>,
}

/// How far a place read from its root down follows the paths of a boundary.
#[derive(Clone, Debug, PartialEq)]
struct Reading {
    parameter: usize,
    depth: usize,
    /// The paths followed so far, and whether every position was settled.
    open: Vec<(usize, bool)>,
    naming: Naming,
}

impl BoundaryNames {
    fn reading(&self, parameter: usize) -> Reading {
        let mut reading = Reading {
            parameter,
            depth: 0,
            open: (0..self.0.len())
                .filter(|at| self.0[*at].parameter == parameter)
                .map(|at| (at, true))
                .collect(),
            naming: Naming::Unnamed,
        };
        self.end(&mut reading);
        reading
    }

    /// Takes the paths that end where the reading stands.
    fn end(&self, reading: &mut Reading) {
        let depth = reading.depth;
        let mut naming = reading.naming.clone();
        reading.open.retain(|(at, settled)| {
            let path = &self.0[*at];
            if path.steps.len() != depth {
                return true;
            }
            naming = naming.clone().or(match (&path.stop, settled) {
                (None, true) => Naming::Named,
                (stop, _) => Naming::Unsettled(stop.clone()),
            });
            false
        });
        reading.naming = naming;
    }

    /// The reading one step further; `same` says whether a step of a path is
    /// that step, and `None` where the checker cannot tell.
    fn step(&self, reading: &mut Reading, same: impl Fn(&NamedStep, bool) -> Option<bool>) {
        if reading.naming == Naming::Named {
            return;
        }
        let depth = reading.depth;
        reading.open = std::mem::take(&mut reading.open)
            .into_iter()
            .filter_map(|(at, settled)| {
                let path = &self.0[at];
                let last = path.steps.len() == depth + 1 && path.stop.is_none();
                match same(&path.steps[depth], last) {
                    Some(true) => Some((at, settled)),
                    Some(false) => None,
                    None => Some((at, false)),
                }
            })
            .collect();
        reading.depth += 1;
        self.end(reading);
    }

    /// The places `depth` steps down at which some path goes on below.
    pub(super) fn cut_at(mut self, depth: usize) -> Self {
        self.0.retain_mut(|path| {
            let below = path.steps.len() > depth;
            path.steps.truncate(depth);
            path.stop = None;
            below
        });
        self
    }

    /// Whether the boundary names `path`.
    fn names(&self, path: &NamedPath) -> Naming {
        let mut reading = self.reading(path.parameter);
        for step in &path.steps {
            self.step(&mut reading, |named, last| {
                Some(
                    named == step
                        || last && filled_part_holds(named, matches!(step, NamedStep::Page(_))),
                )
            });
        }
        match (&path.stop, reading.naming) {
            (Some(stop), Naming::Unnamed) => Naming::Unsettled(Some(stop.clone())),
            (_, naming) => naming,
        }
    }
}

/// [EFF-2] a path that ends at the filled part names every page of it.
fn filled_part_holds(named: &NamedStep, page: bool) -> bool {
    page && *named == NamedStep::Below(CheckedEffectStep::Part(WindowPart::Filled))
}

/// `value` without the occurrence that evaluated it, where its term alone
/// decides it.
fn fixed(value: CapturedValue) -> Option<CapturedTerm> {
    matches!(
        value.term,
        CapturedTerm::Literal(_) | CapturedTerm::Const(_)
    )
    .then_some(value.term)
}

/// The position the goal `goal` over a boundary's parameters gives, with the
/// goals of the positions `inside` it.
fn goal_position(goal: GoalExpression, inside: Vec<GoalExpression>) -> Position {
    let goal = match Sum::of(&goal) {
        Some(sum) => match (sum.terms.as_slice(), u64::try_from(sum.constant)) {
            ([], Ok(value)) => return Position::Fixed(CapturedTerm::Literal(value)),
            ([(1, term)], Ok(0)) => term.clone(),
            _ => return Position::Sum(sum, inside),
        },
        None => goal,
    };
    match goal {
        GoalExpression::Datum(GoalDatum::Parameter {
            ordinal,
            projections,
            ..
        }) if projections.is_empty() => Position::Parameter(ordinal),
        GoalExpression::Datum(GoalDatum::Literal(CheckedValue::ConstGeneric {
            declaration,
            ..
        })) => Position::Fixed(CapturedTerm::Const(declaration)),
        goal => Position::Read(goal, inside),
    }
}

/// The const generics `goal` names.
fn goal_consts(goal: &GoalExpression, consts: &mut Vec<DeclarationId>) {
    match goal {
        GoalExpression::Datum(GoalDatum::Literal(CheckedValue::ConstGeneric {
            declaration,
            ..
        })) => {
            consts.push(*declaration);
        }
        GoalExpression::Datum(GoalDatum::Parameter { projections, .. }) => {
            consts.extend(
                projections
                    .iter()
                    .filter_map(|projection| match projection {
                        GoalProjection::Subscript(CapturedValue {
                            term: CapturedTerm::Const(declaration),
                            ..
                        }) => Some(*declaration),
                        _ => None,
                    }),
            );
        }
        GoalExpression::Datum(_) => {}
        GoalExpression::Operation { arguments, .. } => {
            for argument in arguments {
                goal_consts(argument, consts);
            }
        }
    }
}

impl Position {
    /// The const generics this position names.
    fn consts(&self) -> Vec<DeclarationId> {
        let mut consts = Vec::new();
        match self {
            Self::Fixed(CapturedTerm::Const(declaration)) => consts.push(*declaration),
            Self::Parameter(_) | Self::Fixed(_) => {}
            Self::Read(goal, inside) => {
                goal_consts(goal, &mut consts);
                for goal in inside {
                    goal_consts(goal, &mut consts);
                }
            }
            Self::Sum(sum, inside) => {
                let terms = sum.terms.iter().map(|(_, term)| term);
                for goal in terms.chain(inside) {
                    goal_consts(goal, &mut consts);
                }
            }
        }
        consts
    }
}

impl NamedStep {
    /// Whether a position of this step names a const generic whose argument
    /// in `signature` is computed from the consts of a generic caller. Its
    /// value is known only where that caller is instantiated, which is checked
    /// on its own [FN-2].
    fn awaits_instance(&self, signature: &FunctionSignature) -> bool {
        let awaits = |position: &Position| {
            position.consts().into_iter().any(|declaration| {
                matches!(
                    signature.substitution.const_argument(declaration),
                    Some(CheckedConst::Derived(_))
                )
            })
        };
        match self {
            Self::Below(_) => false,
            Self::Index(at) | Self::Page(at) => awaits(at),
            Self::Range(start, end) => awaits(start) || awaits(end),
        }
    }
}

impl Checker<'_, '_> {
    /// The paths `signature` names: `row`'s, and those its contract reads.
    pub(super) fn boundary_names(
        &mut self,
        node: NodeId,
        signature: &FunctionSignature,
        row: &[&[CheckedStatePath]],
        reads: &[ContractReadPath],
    ) -> Result<BoundaryNames, CheckStop> {
        let mut paths = Vec::new();
        for path in row.iter().copied().flatten() {
            paths.push(NamedPath {
                parameter: signature.ordinal(path.root)?,
                steps: path
                    .steps
                    .iter()
                    .map(|step| signature.named_row_step(*step))
                    .collect::<Result<_, _>>()?,
                stop: None,
            });
        }
        for read in reads {
            paths.push(self.named_read(node, signature, read)?);
        }
        Ok(BoundaryNames(paths))
    }

    fn named_read(
        &self,
        node: NodeId,
        signature: &FunctionSignature,
        read: &ContractReadPath,
    ) -> Result<NamedPath, CheckStop> {
        let mut steps = Vec::new();
        for step in &read.steps {
            match step {
                ContractReadStep::Row(step) => steps.push(signature.named_row_step(*step)?),
                ContractReadStep::Captured(step) => steps.push(match *step {
                    PlaceStep::Index(at) => NamedStep::Index(captured_constant(at)?),
                    PlaceStep::Page(at) => NamedStep::Page(captured_constant(at)?),
                    PlaceStep::Range(range) => NamedStep::Range(
                        captured_constant(range.start)?,
                        captured_constant(range.end)?,
                    ),
                    step => below(step)?,
                }),
                ContractReadStep::Projected(projection) => {
                    let (ordinal, place, ty, page) = match *projection {
                        GoalProjection::FormalPlaceSubscript { ordinal, place, ty } => {
                            (ordinal, place, ty, false)
                        }
                        GoalProjection::FormalPlacePage { ordinal, place, ty } => {
                            (ordinal, place, ty, true)
                        }
                        _ => return Err(SemanticCompilerFailure::InvalidResolution.into()),
                    };
                    let mut projections =
                        formal_offset_projections(place, &self.types.captured_places)
                            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    if signature.parameters[ordinal as usize].mode.is_reference() {
                        projections.insert(0, GoalProjection::Deref);
                    }
                    let datum = GoalExpression::Datum(GoalDatum::Parameter {
                        ordinal,
                        projections,
                        ty,
                    });
                    let at = goal_position(datum, Vec::new());
                    steps.push(if page {
                        NamedStep::Page(at)
                    } else {
                        NamedStep::Index(at)
                    });
                }
                ContractReadStep::Computed(at) => {
                    // The occurrences of nested positions are numbered from
                    // zero, so one position gives one goal at every boundary.
                    let mut inside = Vec::new();
                    let goal = position_goal(at, signature, node, &mut 0, &mut inside)
                        .ok_or(SemanticCompilerFailure::InvalidResolution)?;
                    let inside = inside.into_iter().map(|(_, goal)| goal).collect();
                    steps.push(NamedStep::Index(goal_position(goal, inside)));
                }
            }
        }
        let mut stop = read.stop.clone();
        if let Some(at) = steps
            .iter()
            .position(|step| step.awaits_instance(signature))
        {
            steps.truncate(at);
            stop = Some(
                self.types
                    .declarations
                    .unsupported_at(UnsupportedSemanticFeature::RangeCallFootprint, node)?,
            );
        }
        Ok(NamedPath {
            parameter: signature.ordinal(read.root)?,
            steps,
            stop,
        })
    }

    /// [FN-4] refuses a supplied function whose contract reads a place the
    /// formal does not name: no call through the formal compares that place,
    /// so the function's own proof would hold it apart unchecked [EFF-5].
    /// `row` is the formal's, at the supplied function's parameters.
    pub(super) fn check_supplied_contract_reads(
        &mut self,
        check_context: &CheckContext<'_>,
        node: NodeId,
        formal: &FunctionSignature,
        actual: &FunctionSignature,
        row: [&[CheckedStatePath]; 2],
    ) -> Result<(), CheckStop> {
        let reads = self.contract_read_footprint(check_context, actual)?;
        if reads.is_empty() {
            return Ok(());
        }
        let by_row = self.boundary_names(node, actual, &row, &[])?;
        let formal_reads = self.contract_read_footprint(check_context, formal)?;
        let by_contract = self.boundary_names(node, formal, &[], &formal_reads)?;
        let mut unsettled = None;
        for read in &reads {
            let path = self.named_read(node, actual, read)?;
            match by_row.names(&path).or(by_contract.names(&path)) {
                Naming::Named => {}
                Naming::Unsettled(stop) => {
                    unsettled.get_or_insert(stop);
                }
                Naming::Unnamed => {
                    let place = self.render_contract_read(actual, read)?;
                    return self.types.declarations.issue_node(
                        SemanticRule::Fn4,
                        node,
                        SemanticIssueKind::UnnamedSuppliedRead {
                            place,
                            mechanical_fix: repairs::UNNAMED_SUPPLIED_READ,
                        },
                    );
                }
            }
        }
        match unsettled {
            Some(stop) => self.unsettled_naming(node, stop),
            None => Ok(()),
        }
    }

    /// The stop of a naming the checker cannot settle, which is no verdict on
    /// the source.
    pub(super) fn unsettled_naming(
        &self,
        node: NodeId,
        stop: Option<SemanticUnsupported>,
    ) -> Result<(), CheckStop> {
        match stop {
            Some(stop) => Err(CheckStop::Unsupported(stop)),
            None => self
                .types
                .declarations
                .unsupported(UnsupportedSemanticFeature::RangeCallFootprint, node),
        }
    }

    /// The place `read` observes, as `signature`'s own clause spells it.
    fn render_contract_read(
        &self,
        signature: &FunctionSignature,
        read: &ContractReadPath,
    ) -> Result<String, CheckStop> {
        let mut bindings = HashMap::new();
        for (ordinal, parameter) in signature.parameters.iter().enumerate() {
            let binding = BindingId(
                u32::try_from(ordinal).map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
            );
            bindings.insert(
                parameter.declaration,
                self.types.parameter_local(parameter, binding)?,
            );
        }
        let spelled = |term| CapturedValue::new(CaptureId::ValueDetermined, term);
        let argument = |declaration| {
            let ordinal = signature.ordinal(declaration)?;
            Ok::<_, CheckStop>(spelled(CapturedTerm::Binding(BindingId(ordinal as u32))))
        };
        let mut path = Vec::new();
        for step in &read.steps {
            match step {
                ContractReadStep::Row(step) => path.push(match *step {
                    CheckedEffectStep::Field(field) => PlaceStep::Field(field),
                    CheckedEffectStep::Deref => PlaceStep::Deref,
                    CheckedEffectStep::Payload { variant, field } => {
                        PlaceStep::Payload { variant, field }
                    }
                    CheckedEffectStep::Part(part) => PlaceStep::Part(part),
                    CheckedEffectStep::Measure(measure) => PlaceStep::Measure(measure),
                    CheckedEffectStep::Index(at) => PlaceStep::Index(argument(at)?),
                    CheckedEffectStep::Page(at) => PlaceStep::Page(argument(at)?),
                    CheckedEffectStep::Range { start, end } => PlaceStep::Range(CapturedRange {
                        start: argument(start)?,
                        end: argument(end)?,
                        all: false,
                    }),
                }),
                ContractReadStep::Captured(step) => path.push(*step),
                ContractReadStep::Projected(
                    projection @ (GoalProjection::FormalPlaceSubscript { ordinal, place, .. }
                    | GoalProjection::FormalPlacePage { ordinal, place, .. }),
                ) => {
                    let mut source = ResolvedPlace::binding(BindingId(*ordinal));
                    source.path = self.types.captured_places.formal(*place);
                    let at = spelled(CapturedTerm::Place(
                        self.types.captured_places.intern(source),
                    ));
                    path.push(match projection {
                        GoalProjection::FormalPlacePage { .. } => PlaceStep::Page(at),
                        _ => PlaceStep::Index(at),
                    });
                }
                ContractReadStep::Computed(at) => {
                    path.push(PlaceStep::Index(
                        self.position_place(at)
                            .unwrap_or_else(CapturedValue::unknown),
                    ));
                }
                ContractReadStep::Projected(_) => {
                    path.push(PlaceStep::Index(CapturedValue::unknown()));
                }
            }
        }
        let mut place = ResolvedPlace::binding(BindingId(signature.ordinal(read.root)? as u32));
        place.path = path;
        self.types.render_resolved_place(&place, &bindings)
    }

    /// For each reference parameter of `function` that a path of `places` is
    /// rooted at, whether `names` names every such path. `positions` gives the
    /// goals of the positions a call's contract reads select at.
    pub(super) fn naming_of_places(
        &self,
        function: &FunctionSignature,
        names: &BoundaryNames,
        places: &Places,
        positions: &[(CapturedValue, GoalExpression)],
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Vec<(usize, Naming)> {
        let same_position = |named: &Position, at: CapturedValue| {
            match (named, self.held_position(function, at, positions, bindings)) {
                (named, Held::Known(held)) => {
                    // A const of the callee that is left here has an argument
                    // computed from this function's own (`awaits_instance`).
                    let foreign =
                        |declaration| function.substitution.const_argument(declaration).is_none();
                    if held.consts().into_iter().any(foreign) {
                        return None;
                    }
                    match (named, &held) {
                        // The positions inside a sum are numbered in the order
                        // its terms are written, so two that differ may still
                        // be one.
                        (Position::Sum(_, one), Position::Sum(_, other))
                            if *named != held && !(one.is_empty() && other.is_empty()) =>
                        {
                            None
                        }
                        _ => Some(*named == held),
                    }
                }
                (Position::Read(..) | Position::Sum(..), Held::Unsettled) => None,
                (_, Held::Unsettled) => Some(false),
            }
        };
        let readings = places
            .rebuilt(
                &mut |root| {
                    self.reference_parameter(function, root, bindings)
                        .map(|parameter| names.reading(parameter))
                        .into_iter()
                        .collect::<Vec<_>>()
                },
                &mut |mut above, step| {
                    for reading in &mut above {
                        names.step(reading, |named, last| match (named, step) {
                            (NamedStep::Index(named), PlaceStep::Index(at))
                            | (NamedStep::Page(named), PlaceStep::Page(at)) => {
                                same_position(named, at)
                            }
                            (NamedStep::Range(start, end), PlaceStep::Range(range)) => {
                                let start = same_position(start, range.start);
                                let end = same_position(end, range.end);
                                match (start, end) {
                                    (Some(false), _) | (_, Some(false)) => Some(false),
                                    (Some(true), Some(true)) => Some(true),
                                    _ => None,
                                }
                            }
                            (named, PlaceStep::Page(_)) => {
                                Some(last && filled_part_holds(named, true))
                            }
                            (named, step) => Some(below(step).is_ok_and(|step| *named == step)),
                        });
                    }
                    above
                },
                &mut |arms| {
                    let mut joined = Vec::<Reading>::new();
                    for reading in arms.into_iter().flatten() {
                        if !joined.contains(&reading) {
                            joined.push(reading);
                        }
                    }
                    joined
                },
            )
            .unwrap_or_default();
        let mut met = Vec::<(usize, Naming)>::new();
        for reading in readings {
            match met
                .iter_mut()
                .find(|(parameter, _)| *parameter == reading.parameter)
            {
                None => met.push((reading.parameter, reading.naming)),
                Some((_, naming)) => {
                    if reading.naming == Naming::Unnamed || *naming == Naming::Named {
                        *naming = reading.naming;
                    }
                }
            }
        }
        met
    }

    /// The reference parameter of `function` that `root` is.
    pub(super) fn reference_parameter(
        &self,
        function: &FunctionSignature,
        root: PlaceRoot,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Option<usize> {
        let declaration = self.effect_root(root, bindings)?;
        function
            .parameters
            .iter()
            .position(|parameter| parameter.declaration == declaration)
    }

    /// The value `at` holds, in the terms of `function`'s parameters at its
    /// call.
    fn held_position(
        &self,
        function: &FunctionSignature,
        at: CapturedValue,
        positions: &[(CapturedValue, GoalExpression)],
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Held {
        if let Some(term) = fixed(at) {
            return Held::Known(Position::Fixed(term));
        }
        if let Some(parameter) = self.captured_parameter(at, bindings)
            && let Ok(ordinal) = function.ordinal(parameter)
        {
            return Held::Known(Position::Parameter(ordinal as u32));
        }
        if let CapturedTerm::Binding(binding) | CapturedTerm::Superseded(binding) = at.term {
            let current = matches!(at.term, CapturedTerm::Binding(_))
                && bindings
                    .values()
                    .any(|local| local.binding == binding && local.call_value);
            if (current || self.body.call_value_captures.contains(&at.capture))
                && let Some(goal) = self.body.call_state_values.get(&binding)
            {
                return Held::Known(goal_position(goal.clone(), Vec::new()));
            }
            return Held::Unsettled;
        }
        if let CapturedTerm::Place(place) = at.term {
            let place = self.types.captured_places.get(place);
            return self
                .call_state_place(
                    function,
                    &place,
                    CheckedType::Integer(IntegerType::U64),
                    bindings,
                )
                .map_or(Held::Unsettled, |datum| {
                    Held::Known(goal_position(datum, Vec::new()))
                });
        }
        let mut inside = Inside {
            positions,
            goals: Vec::new(),
        };
        positions
            .iter()
            .find(|(captured, _)| *captured == at)
            .and_then(|(_, goal)| self.call_state_goal(function, goal, &mut inside, bindings))
            .map_or(Held::Unsettled, |goal| {
                Held::Known(goal_position(goal, inside.goals))
            })
    }

    /// The value of type `ty` at `place`, over `function`'s parameters, where
    /// it still is what it was at `function`'s call.
    fn call_state_place(
        &self,
        function: &FunctionSignature,
        place: &ResolvedPlace,
        ty: CheckedType,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Option<GoalExpression> {
        let PlaceRoot::Binding(root) = place.root else {
            return None;
        };
        let projections = place
            .path
            .iter()
            .map(|step| match *step {
                PlaceStep::Field(field) => Some(GoalProjection::Field(field)),
                PlaceStep::Deref => Some(GoalProjection::Deref),
                PlaceStep::Payload { variant, field } => {
                    Some(GoalProjection::Payload { variant, field })
                }
                PlaceStep::Measure(measure) => Some(GoalProjection::Measure(measure)),
                PlaceStep::Index(at) => Some(GoalProjection::Subscript(at)),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        self.call_state_datum(
            function,
            root,
            projections,
            ty,
            &mut Inside::default(),
            bindings,
        )
    }

    /// Records, for the `let` of `binding`, the value `expression` gives it
    /// where that is one over `function`'s parameters at its call. Whether the
    /// binding still holds it is its [`LocalBinding::call_value`], which the
    /// result sets.
    pub(super) fn note_call_state_value(
        &mut self,
        function: &FunctionSignature,
        binding: BindingId,
        expression: &CheckedExpression,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> bool {
        let value = self.call_state_value(function, expression, bindings);
        let known = value.is_some();
        match value {
            Some(goal) => self.body.call_state_values.insert(binding, goal),
            None => self.body.call_state_values.remove(&binding),
        };
        known
    }

    /// The integer `expression` gives, over `function`'s parameters at its
    /// call: a constant, a value read below a parameter, one a `let` gave
    /// before, and the exact arithmetic and the conversions without a domain
    /// of these.
    fn call_state_value(
        &self,
        function: &FunctionSignature,
        expression: &CheckedExpression,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Option<GoalExpression> {
        let CheckedType::Integer(_) = expression.ty() else {
            return None;
        };
        let value = |expression| self.call_state_value(function, expression, bindings);
        match expression {
            CheckedExpression::Constant(value) | CheckedExpression::NamedConstant { value, .. } => {
                Some(GoalExpression::Datum(GoalDatum::Literal(value.clone())))
            }
            CheckedExpression::Binding { binding, ty, .. } => self.call_state_datum(
                function,
                *binding,
                Vec::new(),
                *ty,
                &mut Inside::default(),
                bindings,
            ),
            CheckedExpression::ContainerMeasure { measure, root } => {
                let mut place = root.proof_place();
                if place.path.last() != Some(&PlaceStep::Measure(*measure)) {
                    place.path.push(PlaceStep::Measure(*measure));
                }
                self.call_state_place(function, &place, expression.ty(), bindings)
            }
            CheckedExpression::DerefAddressed {
                binding, ty, proof, ..
            } => {
                let place = match proof {
                    Some(proof) => proof.clone(),
                    None => ResolvedPlace::binding(*binding),
                };
                self.call_state_place(function, &place, *ty, bindings)
            }
            CheckedExpression::Project {
                binding,
                fields,
                ty,
                ..
            } => {
                let mut place = ResolvedPlace::binding(*binding);
                place.path = fields.iter().copied().map(PlaceStep::Field).collect();
                self.call_state_place(function, &place, *ty, bindings)
            }
            CheckedExpression::ReadStorage { root, .. } => {
                self.call_state_place(function, &root.proof_place(), expression.ty(), bindings)
            }
            CheckedExpression::NumericConversion {
                source: CheckedNumericType::Integer(source),
                destination: CheckedNumericType::Integer(destination),
                value: converted,
                ..
            } if source == destination || source.converts_totally_to(*destination) => {
                value(converted)
            }
            CheckedExpression::IntegerOperation {
                operation:
                    operation @ (CheckedIntegerOperation::AddExact
                    | CheckedIntegerOperation::SubtractExact
                    | CheckedIntegerOperation::MultiplyExact),
                operand_type,
                arguments,
                result,
                ..
            } => Some(GoalExpression::Operation {
                row: GoalOperation::Integer {
                    operation: *operation,
                    operand_type: *operand_type,
                },
                type_arguments: Vec::new(),
                const_arguments: Vec::new(),
                result: *result,
                arguments: arguments.iter().map(value).collect::<Option<_>>()?,
            }),
            _ => None,
        }
    }

    /// `goal`, formed in the body, over `function`'s parameters, where every
    /// place it reads still holds what it held at `function`'s call.
    fn call_state_goal(
        &self,
        function: &FunctionSignature,
        goal: &GoalExpression,
        inside: &mut Inside<'_>,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Option<GoalExpression> {
        // [MSR-1] a measure an actual reads is the read a contract states.
        if let GoalExpression::Operation {
            row:
                GoalOperation::ContainerMeasure {
                    measure,
                    constant: None,
                    ..
                },
            result,
            arguments,
            ..
        } = goal
            && let [
                GoalExpression::Datum(GoalDatum::Place {
                    root, projections, ..
                }),
            ] = arguments.as_slice()
        {
            let mut projections = projections.clone();
            projections.push(GoalProjection::Measure(*measure));
            return self.call_state_datum(function, *root, projections, *result, inside, bindings);
        }
        match goal {
            GoalExpression::Datum(GoalDatum::Place {
                root,
                projections,
                ty,
                ..
            }) => {
                self.call_state_datum(function, *root, projections.clone(), *ty, inside, bindings)
            }
            GoalExpression::Datum(GoalDatum::Literal(_) | GoalDatum::NamedConst { .. }) => {
                Some(goal.clone())
            }
            GoalExpression::Datum(_) => None,
            GoalExpression::Operation {
                row,
                type_arguments,
                const_arguments,
                result,
                arguments,
            } => Some(GoalExpression::Operation {
                row: *row,
                type_arguments: type_arguments.clone(),
                const_arguments: const_arguments.clone(),
                result: *result,
                arguments: arguments
                    .iter()
                    .map(|argument| self.call_state_goal(function, argument, inside, bindings))
                    .collect::<Option<_>>()?,
            }),
        }
    }

    /// The position `at` a read inside another position selects at, numbered
    /// as [`position_goal`] numbers the ones of a boundary's own clause, its
    /// goal joining those `inside`. A sum is left unsettled: two sums of the
    /// same values may be written in different orders.
    fn call_state_position(
        &self,
        function: &FunctionSignature,
        at: CapturedValue,
        inside: &mut Inside<'_>,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Option<CapturedValue> {
        let CaptureId::ContractRead { call, .. } = at.capture else {
            return None;
        };
        let positions = inside.positions;
        let (_, goal) = positions.iter().find(|(captured, _)| *captured == at)?;
        let GoalExpression::Datum(_) = goal else {
            return None;
        };
        let goal = self.call_state_goal(function, goal, inside, bindings)?;
        let position = u32::try_from(inside.goals.len()).ok()?;
        let captured = CapturedValue::new(
            CaptureId::ContractRead { call, position },
            CapturedTerm::Opaque,
        );
        inside.goals.push(goal);
        Some(captured)
    }

    fn call_state_datum(
        &self,
        function: &FunctionSignature,
        root: BindingId,
        mut projections: Vec<GoalProjection>,
        ty: CheckedType,
        inside: &mut Inside<'_>,
        bindings: &HashMap<DeclarationId, LocalBinding>,
    ) -> Option<GoalExpression> {
        if projections.is_empty()
            && let Some(value) = self.body.call_state_values.get(&root)
            && bindings
                .values()
                .any(|local| local.binding == root && local.call_value)
        {
            return Some(value.clone());
        }
        let (ordinal, parameter) =
            function
                .parameters
                .iter()
                .enumerate()
                .find(|(_, parameter)| {
                    bindings
                        .get(&parameter.declaration)
                        .is_some_and(|local| local.binding == root)
                })?;
        for projection in &mut projections {
            match projection {
                GoalProjection::Deref
                | GoalProjection::Field(_)
                | GoalProjection::Payload { .. }
                | GoalProjection::Measure(_) => {}
                GoalProjection::Subscript(at) => {
                    *projection = if let Some(term) = fixed(*at) {
                        GoalProjection::Subscript(CapturedValue::new(
                            CaptureId::ValueDetermined,
                            term,
                        ))
                    } else if let Some(parameter) = self.captured_parameter(*at, bindings) {
                        GoalProjection::FormalSubscript {
                            ordinal: function.ordinal(parameter).ok()? as u32,
                        }
                    } else {
                        GoalProjection::Subscript(
                            self.call_state_position(function, *at, inside, bindings)?,
                        )
                    };
                }
                _ => return None,
            }
        }
        let call_value = bindings[&parameter.declaration].call_value;
        if parameter.mode.is_reference() {
            // A write a path to here made at an overlapping place [OWN-7] may
            // have changed what this one held at the call, and the row names
            // every such write [EFF-2]. A `set` that rebinds the parameter
            // writes no storage, so no row names it [REF-1]: where the body
            // has one, only `call_value` says that none has run.
            if !call_value
                && (self
                    .body
                    .rebound_declarations
                    .contains(&parameter.declaration)
                    || function.declared_effects.writes.iter().any(|path| {
                        path.root == parameter.declaration
                            && write_overlaps(&path.steps, &projections)
                    }))
            {
                return None;
            }
            projections.insert(0, GoalProjection::Deref);
        } else if !call_value {
            return None;
        }
        Some(GoalExpression::Datum(GoalDatum::Parameter {
            ordinal: u32::try_from(ordinal).ok()?,
            projections,
            ty,
        }))
    }
}

/// Whether a write of `written` may change what the place `read` below the same
/// parameter holds: neither selects a part the other leaves out [OWN-7].
fn write_overlaps(written: &[CheckedEffectStep], read: &[GoalProjection]) -> bool {
    for (written, read) in written.iter().zip(read) {
        match (written, read) {
            (CheckedEffectStep::Deref, GoalProjection::Deref) => {}
            (CheckedEffectStep::Field(one), GoalProjection::Field(other)) => {
                if one != other {
                    return false;
                }
            }
            (
                CheckedEffectStep::Payload { variant, field },
                GoalProjection::Payload {
                    variant: other_variant,
                    field: other_field,
                },
            ) if variant == other_variant => {
                if field != other_field {
                    return false;
                }
            }
            (CheckedEffectStep::Measure(one), GoalProjection::Measure(other)) => {
                return one.support_word() == other.support_word();
            }
            _ => return true,
        }
    }
    true
}

fn captured_constant(at: CapturedValue) -> Result<Position, CheckStop> {
    fixed(at)
        .map(Position::Fixed)
        .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into())
}

/// A step that selects at no position.
fn below(step: PlaceStep) -> Result<NamedStep, CheckStop> {
    Ok(NamedStep::below(match step {
        PlaceStep::Field(field) => CheckedEffectStep::Field(field),
        PlaceStep::Deref => CheckedEffectStep::Deref,
        PlaceStep::Payload { variant, field } => CheckedEffectStep::Payload { variant, field },
        PlaceStep::Part(part) => CheckedEffectStep::Part(part),
        PlaceStep::Measure(measure) => CheckedEffectStep::Measure(measure),
        _ => return Err(SemanticCompilerFailure::InvalidResolution.into()),
    }))
}

impl FunctionSignature {
    fn ordinal(&self, declaration: DeclarationId) -> Result<usize, CheckStop> {
        self.parameters
            .iter()
            .position(|parameter| parameter.declaration == declaration)
            .ok_or_else(|| SemanticCompilerFailure::InvalidResolution.into())
    }

    fn named_row_step(&self, step: CheckedEffectStep) -> Result<NamedStep, CheckStop> {
        let at = |declaration| {
            Ok::<_, CheckStop>(Position::Parameter(
                u32::try_from(self.ordinal(declaration)?)
                    .map_err(|_| SemanticCompilerFailure::CounterOverflow)?,
            ))
        };
        Ok(match step {
            CheckedEffectStep::Index(index) => NamedStep::Index(at(index)?),
            CheckedEffectStep::Page(index) => NamedStep::Page(at(index)?),
            CheckedEffectStep::Range { start, end } => NamedStep::Range(at(start)?, at(end)?),
            step => NamedStep::below(step),
        })
    }
}
