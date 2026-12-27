//! The repair of a reference ended by a write through another whose loop header holds one cover for
//! the places it enters with [REF-1, REF-2], pinned with the program it produces.

use super::RepairPair;

pub(super) const LOOP_HEADERS: &[RepairPair] = &[RepairPair {
    name: "loop-header-cover-ends-a-reference.wf",
    rejected: include_bytes!(
        "../../../../tests/conformance/cases/ref2-neg-loop-entered-on-two-fields-covers-a-third.wf"
    ),
    rule: "REF-2",
    sentences: &[
        "\n  mechanical_fix: form the reference again after that event\n",
    ],
    repaired: &[include_bytes!(
        "../../../../tests/conformance/cases/ref2-pos-loop-entered-on-two-fields-reference-formed-again.wf"
    )],
}];
