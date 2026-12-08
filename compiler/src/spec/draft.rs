//! The redesigned specification's rules as the draft-rules path reads them:
//! the order the draft defines them in, whether each one's `Rejection:` line
//! names a rejection, and the draft rules the rule map gives each active
//! rule's content to. `build.rs` derives both from `spec/next/`.

include!(concat!(env!("OUT_DIR"), "/draft_rules.rs"));

/// Whether the draft defines `rule` before `later` and `rule` itself
/// rejects, so that where both are established at one node [DIAG-4] cites
/// `rule`.
#[must_use]
pub(crate) fn rejects_before(rule: &str, later: &str) -> bool {
    let place = |id: &str| RULES.iter().position(|(name, _)| *name == id);
    match (place(rule), place(later)) {
        (Some(at), Some(after)) => at < after && RULES[at].1,
        _ => false,
    }
}

/// The draft rules the rule map gives `active`'s content to; none for an id
/// it maps nowhere.
#[must_use]
pub(crate) fn destinations(active: &str) -> &'static [&'static str] {
    DESTINATIONS
        .binary_search_by(|(id, _)| (*id).cmp(active))
        .map_or(&[], |at| DESTINATIONS[at].1)
}

#[cfg(test)]
mod tests {
    use super::{DESTINATIONS, RULES, destinations, rejects_before};
    use crate::semantic::kernel::relation::Refusal;

    /// Every rule a reason a relation is not formed names as earlier is one
    /// the draft defines before [REL-5] and one that itself rejects, so the
    /// active rejection it lets stand at one node is the one [DIAG-4] gives.
    #[test]
    fn each_earlier_rule_of_a_refusal_rejects_before_rel_5() {
        for reason in Refusal::ALL {
            for rule in reason.earlier_rules() {
                assert!(
                    rejects_before(rule, "REL-5"),
                    "{reason:?} names {rule}, which is not a rejecting rule defined before REL-5"
                );
            }
        }
    }

    /// The table reads the draft's order and rejection lines, and the map's
    /// rows, as the files state them.
    #[test]
    fn the_draft_rule_table_reads_the_files() {
        assert!(rejects_before("TYPE-7", "REL-5"));
        assert!(!rejects_before("TYPE-5", "TYPE-7"), "TYPE-7 comes first");
        assert!(!rejects_before("OP-16", "REL-5"), "OP-16 rejects nothing");
        assert!(!rejects_before("REL-5", "TYPE-7"), "REL-5 comes after TYPE-7");
        assert!(!rejects_before("NONE-1", "REL-5"));
        assert_eq!(destinations("TYPE-7"), ["TYPE-7"]);
        assert!(destinations("RANGE-1").contains(&"REL-5"));
        assert_eq!(destinations("NONE-1"), [""; 0]);
        let ids = RULES.iter().map(|(id, _)| *id).collect::<std::collections::BTreeSet<_>>();
        assert_eq!(ids.len(), RULES.len(), "each rule is defined once");
        assert!(DESTINATIONS.windows(2).all(|pair| pair[0].0 < pair[1].0));
    }
}
