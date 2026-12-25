//! [PAR-2, REF-4] a loop that forms `&s[i]` reads the length of segment i,
//! which is part of the element iteration i writes.

use super::super::segment_references::FUNCTIONS;
use super::permitted;

#[test]
fn a_loop_forming_and_filling_its_own_segment_keeps_its_permission() {
    let source = format!(
        "{FUNCTIONS}\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    );
    permitted(source.as_bytes(), "each_its_own");
}
