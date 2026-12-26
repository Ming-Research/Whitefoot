//! What a call of the active checker's proof entries shows: that the unit is
//! judged under the active rules, which alone read its answers.

use crate::RuleSet;

/// The unit is judged under the active rules. Only [`Self::of`] gives one,
/// so a path of the draft's judgment has none to call the active checker with.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ActiveRules(());

impl ActiveRules {
    /// Whether `rule_set` is the active one.
    pub(crate) const fn of(rule_set: RuleSet) -> Option<Self> {
        match rule_set {
            RuleSet::Active => Some(Self(())),
            RuleSet::Draft => None,
        }
    }
}
