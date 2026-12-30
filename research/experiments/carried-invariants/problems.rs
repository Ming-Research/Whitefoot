//! Staged below sources/tests/one.rs. Reuse that suite's quotient
//! family, typed values and independent DER-2 boundary.
use super::*;
use crate::semantic::kernel::invariant::probe::{self, Arm};
use crate::semantic::kernel::sources::Goal;
use crate::semantic::kernel::sources::derivation::Derivation;

#[test]
fn carry_problems() {
    with_row_state(|state, [a, b, _, _, _, _], [unsigned, _]| {
        let point = Point::at(0, 0).unwrap();
        let r = quotient_of(state, a, b, unsigned);
        let open = Goal::relation(atom(&[(a, 1)], Written::LessEqual, &[], 0));
        let mut inconsistent = open.clone();
        inconsistent.assuming.extend([
            Fact::Relation(atom(&[(b, 1)], Written::LessEqual, &[], 0)),
            Fact::Relation(atom(&[(b, 1)], Written::GreaterEqual, &[], 1)),
        ]);
        let family = |count: i128| {
            let mut goal = Goal::relation(atom(&[(a, 1)], Written::GreaterEqual, &[], 0));
            goal.assuming.push(quotient_family(a, b, r));
            goal.assuming.extend((0..count).map(|c| Fact::Relation(atom(&[(r, 1)], Written::LessEqual, &[], c))));
            goal
        };
        let within = family(255);
        let over = family(256);
        let batch = [&open, &open, &inconsistent, &inconsistent, &within, &within, &over, &over];
        let mut plain = one();
        let expected = batch.map(|goal| plain.judge(state, point, goal).unwrap().unwrap());
        assert_ne!(expected[0].outcome, Outcome::Proved);
        assert_eq!(expected[2].outcome, Outcome::Proved);
        assert_eq!(expected[4].outcome, Outcome::Proved);
        assert_eq!(expected[6].outcome, Outcome::OverCeiling(derive::instances::Ceiling::Instances));
        for lose_assumptions in [true, false] {
            let mut shared = one();
            probe::start_arm(Arm::Grouped);
            probe::begin_batch();
            for (index, goal) in batch.iter().enumerate() {
                let mut key = (*goal).clone();
                if lose_assumptions {
                    key.assuming.clear();
                }
                let result = probe::grouped(point, &key, || shared.judge(state, point, goal)).unwrap().unwrap();
                let wrong = lose_assumptions && matches!(index, 2 | 3 | 6 | 7);
                assert_eq!(result != expected[index], wrong, "at {index} with reduced key {lose_assumptions}");
            }
            assert_eq!(probe::hits(), if lose_assumptions { 6 } else { 4 });
            eprintln!("contradiction and 256/257 instances reduced key={lose_assumptions} hits={} original={:?} grouped={:?}",
                probe::hits(), plain.work, shared.work);
            probe::begin_batch();
            let next = probe::grouped(point, &open, || shared.judge(state, point, &open)).unwrap().unwrap();
            assert_eq!(next, expected[0]);
            assert_eq!(probe::hits(), if lose_assumptions { 6 } else { 4 });
            probe::finish();
        }
    });
}
