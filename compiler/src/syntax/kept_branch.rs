//! [OP-5] What deleting the test of an `if` link leaves of the branch it
//! keeps, read off the source syntax: whether a `let` it binds has a form to
//! take [GIVE-1], and which names the kept branch declares would compete
//! where its statements would stand [TYPE-6]. The checker's rejection of a
//! decided condition and the request that deletes redundant source [DIAG-3]
//! both ask it here.

use super::NodeId;
use super::grammar::Production;
use super::views::{ConditionalAlternative, SyntaxView, SyntaxViewFailure};

type Answer<T> = Result<T, SyntaxViewFailure>;

/// What the deletion of one link's test leaves.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Left {
    /// Whether the link follows another in its chain.
    pub(crate) later: bool,
    /// Whether the kept branch leaves the `let` the link binds no form it can
    /// take.
    pub(crate) several: bool,
    /// Each name that would be declared twice, in source order.
    pub(crate) competing: Vec<String>,
}

/// The form the statements of a kept value branch leave its `let` to bind
/// [GIVE-1], the first of them the first that delivers.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Bound {
    /// The datum of a lone `give` statement.
    Give(NodeId),
    /// A lone `if` with a final `else`, or a lone `match`, as the value form.
    Form(NodeId),
}

/// A declaration domain of a body whose names compete [TYPE-6].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Domain {
    Value,
    Invariant,
}

/// A name a body declares, with its domain.
type Declared = (Domain, Vec<u8>);

/// What deleting the test of the link `link` and keeping its `keep` branch
/// leaves. A declaration in a statement `unreachable` holds goes with that
/// statement [FN-11] and competes with nothing. A later link, or a chain's
/// next link, stays a block of its chain: it moves no declaration and binds
/// nothing itself.
pub(crate) fn left(
    view: &SyntaxView<'_>,
    link: NodeId,
    keep: bool,
    unreachable: &dyn Fn(NodeId) -> bool,
) -> Answer<Left> {
    let mut left = Left {
        later: is_later(view, link)?,
        ..Left::default()
    };
    if left.later {
        return Ok(left);
    }
    let Some(kept) = kept(view, link, keep)? else {
        return Ok(left);
    };
    let statement = statement_of(view, link)?;
    let bound = view.production(link)? == Production::ValueIf;
    let first = first_delivering(view, &kept)?;
    if bound && let Some(first) = first {
        left.several = binds(view, &kept[first..])?.is_none();
    }
    let mut moved = Vec::new();
    for &statement in &kept {
        moved.extend(declared_by(view, form_of(view, statement)?)?);
    }
    if moved.is_empty() {
        return Ok(left);
    }
    let mut met = Vec::new();
    if bound && first.is_some() {
        met.extend(declared_by(view, form_of(view, statement)?)?);
    }
    let block = parent(view, statement)?;
    let (siblings, _) = view.statement_block(block, statement)?;
    for &later in siblings
        .iter()
        .skip_while(|sibling| **sibling != statement)
        .skip(1)
    {
        if !unreachable(later) {
            for node in nodes_under(view, later)? {
                met.extend(declares(view, node)?);
            }
        }
    }
    for name in moved.iter().filter(|name| met.contains(name)) {
        let name = String::from_utf8_lossy(&name.1).into_owned();
        if !left.competing.contains(&name) {
            left.competing.push(name);
        }
    }
    Ok(left)
}

/// The link of the conditional at `node`: `node`, or the value `if` that is
/// the initializer of the `let` there.
pub(crate) fn link_of(view: &SyntaxView<'_>, node: NodeId) -> Answer<NodeId> {
    if view.production(node)? != Production::LetStmt {
        return Ok(node);
    }
    view.first_child_with(node, Production::ValueIf)?
        .ok_or(SyntaxViewFailure::InvalidCanonicalTree)
}

/// Whether `link` follows another link in its chain.
pub(crate) fn is_later(view: &SyntaxView<'_>, link: NodeId) -> Answer<bool> {
    Ok(matches!(
        view.production(parent(view, link)?)?,
        Production::IfStmt | Production::ValueIf
    ))
}

/// The statements of the branch `keep` selects; `None` where it is the
/// chain's next link or is not written.
fn kept(view: &SyntaxView<'_>, link: NodeId, keep: bool) -> Answer<Option<Vec<NodeId>>> {
    let blocks = view.conditional_blocks(link)?;
    Ok(match (keep, blocks.alternative) {
        (true, _) => Some(blocks.then_statements),
        (false, ConditionalAlternative::Block(statements)) => Some(statements),
        (false, ConditionalAlternative::Chain(_) | ConditionalAlternative::Absent) => None,
    })
}

/// The nodes of the branch that deleting the test of `link` and keeping its
/// `keep` branch deletes: its statements, or the chain's next link.
pub(crate) fn dropped(view: &SyntaxView<'_>, link: NodeId, keep: bool) -> Answer<Vec<NodeId>> {
    let blocks = view.conditional_blocks(link)?;
    Ok(match (keep, blocks.alternative) {
        (false, _) => blocks.then_statements,
        (true, ConditionalAlternative::Block(statements)) => statements,
        (true, ConditionalAlternative::Chain(next)) => vec![next],
        (true, ConditionalAlternative::Absent) => Vec::new(),
    })
}

/// The position of the first of `statements` that delivers to the binding of
/// the value branch they are.
pub(crate) fn first_delivering(
    view: &SyntaxView<'_>,
    statements: &[NodeId],
) -> Answer<Option<usize>> {
    for (index, statement) in statements.iter().enumerate() {
        if delivers(view, *statement)? {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

/// What a `let` binds for the statements `rest` of a kept value branch, the
/// first of which delivers [GIVE-1]. `None` for any but one `give`, one `if`
/// with a final `else` or one `match`, which no deletion alone leaves a form
/// the binding can take [OP-5]: a delivery before more statements, through an
/// `if` with no final `else`, or through a `loop` or an `atomic` block.
pub(crate) fn binds(view: &SyntaxView<'_>, rest: &[NodeId]) -> Answer<Option<Bound>> {
    let &[only] = rest else {
        return Ok(None);
    };
    let form = form_of(view, only)?;
    Ok(match view.production(form)? {
        Production::GiveStmt => Some(Bound::Give(form)),
        Production::MatchStmt => Some(Bound::Form(form)),
        Production::IfStmt if has_final_else(view, form)? => Some(Bound::Form(form)),
        _ => None,
    })
}

/// Whether the `if` chain whose first link is `link` ends in a braced `else`.
pub(crate) fn has_final_else(view: &SyntaxView<'_>, mut link: NodeId) -> Answer<bool> {
    loop {
        match view.conditional_blocks(link)?.alternative {
            ConditionalAlternative::Absent => return Ok(false),
            ConditionalAlternative::Block(_) => return Ok(true),
            ConditionalAlternative::Chain(next) => link = next,
        }
    }
}

/// Whether a statement of a value branch holds a `give` that delivers to the
/// branch's binding: one no nested value initializer holds [GIVE-1].
fn delivers(view: &SyntaxView<'_>, statement: NodeId) -> Answer<bool> {
    for node in nodes_under(view, statement)? {
        if view.production(node)? != Production::GiveStmt {
            continue;
        }
        let mut current = node;
        let mut nested = false;
        while current != statement {
            current = parent(view, current)?;
            nested |= matches!(
                view.production(current)?,
                Production::ValueIf | Production::ValueMatch
            );
        }
        if !nested {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The names the statement form `node` declares in its own block: a `let`'s,
/// a destructuring one's field binders included, and a local invariant's.
fn declared_by(view: &SyntaxView<'_>, node: NodeId) -> Answer<Vec<Declared>> {
    if !matches!(
        view.production(node)?,
        Production::LetStmt | Production::InvariantStmt
    ) {
        return Ok(Vec::new());
    }
    let mut found = declares(view, node)?;
    for &child in view.children(node)? {
        if view.production(child)? == Production::FieldbindList {
            for binder in nodes_under(view, child)? {
                found.extend(declares(view, binder)?);
            }
        }
    }
    Ok(found)
}

/// The names of a body the one node `node` declares itself, of the two
/// domains whose names reach past their statement [TYPE-6].
fn declares(view: &SyntaxView<'_>, node: NodeId) -> Answer<Vec<Declared>> {
    let (domain, skip) = match view.production(node)? {
        Production::LetStmt
        | Production::ForBinding
        | Production::AtomicStmt
        | Production::RangeBinder
        | Production::ApartClause => (Domain::Value, 0),
        // The field's name, then its binder.
        Production::Fieldbind => (Domain::Value, 1),
        Production::InvariantStmt | Production::HeaderInvariant | Production::RangeClause => {
            (Domain::Invariant, 0)
        }
        _ => return Ok(Vec::new()),
    };
    view.direct_identifiers(node)?
        .into_iter()
        .skip(skip)
        .map(|token| Ok((domain, view.token_bytes(token)?.to_vec())))
        .collect()
}

/// The statement node that holds `node`.
pub(crate) fn statement_of(view: &SyntaxView<'_>, node: NodeId) -> Answer<NodeId> {
    let mut current = node;
    while view.production(current)? != Production::Stmt {
        current = parent(view, current)?;
    }
    Ok(current)
}

/// The node of a statement's own form, such as its `give_stmt`.
pub(crate) fn form_of(view: &SyntaxView<'_>, statement: NodeId) -> Answer<NodeId> {
    view.children(statement)?
        .first()
        .copied()
        .ok_or(SyntaxViewFailure::InvalidCanonicalTree)
}

fn parent(view: &SyntaxView<'_>, node: NodeId) -> Answer<NodeId> {
    view.parent(node)?
        .ok_or(SyntaxViewFailure::InvalidCanonicalTree)
}

/// `node` and every node below it, parents first and in source order.
pub(crate) fn nodes_under(view: &SyntaxView<'_>, node: NodeId) -> Answer<Vec<NodeId>> {
    let mut found = Vec::new();
    let mut stack = vec![node];
    while let Some(node) = stack.pop() {
        found.push(node);
        stack.extend(view.children(node)?.iter().rev().copied());
    }
    Ok(found)
}
