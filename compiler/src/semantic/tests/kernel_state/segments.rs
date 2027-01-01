//! [REF-4, OP-4] which accesses read a segment's length, and which length:
//! the formation of a reference to it, and neither a direct access of an
//! element through the selector nor a reference to one or to a part of one.

use super::*;

#[test]
fn only_forming_a_segment_reference_reads_a_length() {
    let items = "fn uses(s: Box<Segments<u64>>, rows: Box<Segments<Array<u64, 4>>>, i: u64, j: u64) -> result: u64 pure contract {\n  requires i < s.inner.len;\n  requires j < s.inner[i].len;\n  requires i < rows.inner.len;\n  requires j < rows.inner[i].len;\n} {\n  set s.inner[i][j] = 5_u64;\n  let seen = s.inner[i][j];\n  let one = &s.inner[i];\n  let whole = &s.inner.all;\n  let cell = &s.inner[i][j];\n  let part = &rows.inner[i][j][0_u64..2_u64];\n  return seen;\n}\n";
    with_state_of(items, "uses", |kept, state| {
        let mut found = Vec::new();
        let mut lengths = Vec::new();
        for (point, instruction) in instructions(&kept.form) {
            let (IrAnalysisInstruction::Borrow { place, .. }
            | IrAnalysisInstruction::Read { place, .. }
            | IrAnalysisInstruction::Write { place, .. }) = instruction
            else {
                continue;
            };
            let steps = &kept.form.analysis.places[place.index()].steps;
            let segments = steps
                .iter()
                .filter(|step| matches!(step, IrStep::Index { .. } | IrStep::All))
                .count();
            if segments == 0 {
                continue;
            }
            let accesses = state.accesses(point).expect("the accesses");
            found.push((
                segments,
                accesses
                    .iter()
                    .map(|access| access.kind)
                    .collect::<Vec<_>>(),
            ));
            // `&s[i]` reads the length of the place it names, `&s.all` the
            // length of the run of segments above its last step.
            let measured = match steps.last() {
                Some(IrStep::All) => steps.len() - 1,
                _ if segments == 1 => steps.len(),
                _ => continue,
            };
            let (root, mut path) = state
                .place_path(point, *place, measured)
                .expect("the place")
                .expect("one place");
            path.push(Step::Measure(CheckedMeasure::Length));
            lengths.push((
                accesses.first().map(|access| access.place.clone()),
                Some(state.accessed(root, &path)),
            ));
        }
        assert_eq!(
            found,
            [
                (2, vec![AccessKind::Write]),
                (2, vec![AccessKind::Read]),
                (1, vec![AccessKind::Read]),
                (1, vec![AccessKind::Read]),
                (2, vec![]),
                (2, vec![]),
            ],
            "set s[i][j], s[i][j], &s[i], &s.all, &s[i][j] and &rows[i][j][0..2]"
        );
        let [(one, segment), (whole, count)] = lengths.as_slice() else {
            panic!("two formations read a length: {lengths:?}");
        };
        assert_eq!(
            (one, whole),
            (segment, count),
            "&s[i] reads s[i].len and &s.all reads s.len"
        );
        assert_ne!(one, whole, "the two lengths are two places");
    });
}
