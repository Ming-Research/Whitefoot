//! [REF-4, OP-4] which accesses read a segment's length: the formation of a
//! reference to it, and neither a direct access of an element through the
//! selector nor a reference to one.

use super::*;

#[test]
fn only_forming_a_segment_reference_reads_a_length() {
    let items = "fn uses(s: Box<Segments<u64>>, i: u64, j: u64) -> result: u64 pure contract {\n  requires i < s.inner.len;\n  requires j < s.inner[i].len;\n} {\n  set s.inner[i][j] = 5_u64;\n  let seen = s.inner[i][j];\n  let one = &s.inner[i];\n  let whole = &s.inner.all;\n  let cell = &s.inner[i][j];\n  return seen;\n}\n";
    with_state_of(items, "uses", |kept, state| {
        let mut found = Vec::new();
        for (point, instruction) in instructions(&kept.form) {
            let (IrAnalysisInstruction::Borrow { place, .. }
            | IrAnalysisInstruction::Read { place, .. }
            | IrAnalysisInstruction::Write { place, .. }) = instruction
            else {
                continue;
            };
            let steps = &kept.form.analysis.places[place.index()].steps;
            let segments = steps.iter().filter(|step| matches!(step, IrStep::Index { .. } | IrStep::All)).count();
            if segments > 0 {
                let kinds = state.accesses(point).expect("the accesses").iter().map(|access| access.kind).collect::<Vec<_>>();
                found.push((segments, kinds));
            }
        }
        assert_eq!(
            found,
            [
                (2, vec![AccessKind::Write]),
                (2, vec![AccessKind::Read]),
                (1, vec![AccessKind::Read]),
                (1, vec![AccessKind::Read]),
                (2, vec![]),
            ],
            "set s[i][j], s[i][j], &s[i], &s.all and &s[i][j]"
        );
    });
}
