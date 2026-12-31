//! What holds at a point, as a chain: the chain it continues, and the facts
//! added since. Points that continue one chain share it, so a join finds what
//! its arms have in common by comparing pointers, and a copy of a state copies
//! no fact.

use std::collections::HashSet;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::rc::Rc;
use std::sync::Arc;

use super::facts::Fact;

/// Facts in order, each once.
#[derive(Clone, Default)]
pub(crate) struct FactChain(Option<Rc<Segment>>);

/// The facts a chain adds to the one it continues, at least one.
struct Segment {
    before: FactChain,
    facts: Vec<Arc<Fact>>,
    /// The hash of each of `facts` with its place there, sorted.
    places: Vec<(u64, usize)>,
    /// How many facts the chain that ends here has, and how many segments.
    length: usize,
    depth: usize,
}

impl Drop for Segment {
    /// Drops the segments only this one holds one by one: a chain may be
    /// longer than the stack is deep.
    fn drop(&mut self) {
        let mut next = self.before.0.take();
        while let Some(mut segment) = next.and_then(|segment| Rc::try_unwrap(segment).ok()) {
            next = segment.before.0.take();
        }
    }
}

fn hash_of(fact: &Fact) -> u64 {
    let mut hasher = DefaultHasher::new();
    fact.hash(&mut hasher);
    hasher.finish()
}

impl Segment {
    fn holds(&self, hash: u64, fact: &Fact) -> bool {
        let from = self.places.partition_point(|(known, _)| *known < hash);
        self.places[from..]
            .iter()
            .take_while(|(known, _)| *known == hash)
            .any(|(_, place)| *self.facts[*place] == *fact)
    }
}

impl FactChain {
    pub(crate) fn len(&self) -> usize {
        self.0.as_ref().map_or(0, |last| last.length)
    }

    fn depth(&self) -> usize {
        self.0.as_ref().map_or(0, |last| last.depth)
    }

    /// Whether the two are one chain, and not only of equal facts.
    pub(crate) fn is(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (Some(left), Some(right)) => Rc::ptr_eq(left, right),
            (None, None) => true,
            _ => false,
        }
    }

    /// The segments after `base`, or all where the chain does not continue it,
    /// the newest first.
    fn segments<'c>(&'c self, base: &Self) -> Vec<&'c Segment> {
        let mut segments = Vec::new();
        let mut at = self;
        while let Some(last) = &at.0 {
            if at.is(base) {
                break;
            }
            segments.push(last.as_ref());
            at = &last.before;
        }
        segments
    }

    /// The facts after `base`, a chain this one continues.
    pub(crate) fn since(&self, base: &Self) -> Vec<&Arc<Fact>> {
        self.segments(base)
            .into_iter()
            .rev()
            .flat_map(|segment| &segment.facts)
            .collect()
    }

    pub(crate) fn iter(&self) -> std::vec::IntoIter<&Fact> {
        self.since(&Self::default())
            .into_iter()
            .map(Arc::as_ref)
            .collect::<Vec<_>>()
            .into_iter()
    }

    pub(crate) fn contains(&self, fact: &Fact) -> bool {
        let hash = hash_of(fact);
        let mut at = self;
        while let Some(last) = &at.0 {
            if last.holds(hash, fact) {
                return true;
            }
            at = &last.before;
        }
        false
    }

    /// The longest chain both continue.
    pub(crate) fn common(&self, other: &Self) -> Self {
        let (mut left, mut right) = (self, other);
        while !left.is(right) {
            let (left_depth, right_depth) = (left.depth(), right.depth());
            if left_depth >= right_depth
                && let Some(last) = &left.0
            {
                left = &last.before;
            }
            if right_depth >= left_depth
                && let Some(last) = &right.0
            {
                right = &last.before;
            }
        }
        left.clone()
    }

    /// This chain with those of `facts` it does not hold, each once, in order.
    pub(crate) fn with(&self, facts: impl IntoIterator<Item = Arc<Fact>>) -> Self {
        let mut seen = HashSet::new();
        let facts = facts
            .into_iter()
            .filter(|fact| !self.contains(fact) && seen.insert(Arc::clone(fact)))
            .collect::<Vec<_>>();
        if facts.is_empty() {
            return self.clone();
        }
        let mut places = facts
            .iter()
            .enumerate()
            .map(|(place, fact)| (hash_of(fact), place))
            .collect::<Vec<_>>();
        places.sort_unstable();
        Self(Some(Rc::new(Segment {
            before: self.clone(),
            length: self.len() + facts.len(),
            depth: self.depth() + 1,
            facts,
            places,
        })))
    }
}

impl FromIterator<Fact> for FactChain {
    fn from_iter<I: IntoIterator<Item = Fact>>(facts: I) -> Self {
        Self::default().with(facts.into_iter().map(Arc::new))
    }
}

impl<'c> IntoIterator for &'c FactChain {
    type Item = &'c Fact;
    type IntoIter = std::vec::IntoIter<&'c Fact>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// The same facts in the same order: compared from the end back to where the
/// two are one chain.
impl PartialEq for FactChain {
    fn eq(&self, other: &Self) -> bool {
        if self.len() != other.len() {
            return false;
        }
        let common = self.common(other);
        self.since(&common) == other.since(&common)
    }
}

impl std::fmt::Debug for FactChain {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_list().entries(self.iter()).finish()
    }
}
