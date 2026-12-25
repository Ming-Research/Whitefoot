//! Temporary (#1974): what bounding the length a reference variable holds
//! gives and costs at joins.

use std::fmt::Write as _;
use std::sync::atomic::Ordering;

use crate::semantic::kernel::derive::Shortcuts;
use crate::semantic::kernel::derive::join::trial;

use super::checked;
use super::invariants::walk;

fn program(joins: usize, goal: &str) -> String {
    let mut parameters = String::new();
    let mut body = String::new();
    for i in 1..=joins {
        let _ = write!(parameters, ", c{i}: Bool");
        let _ = write!(body, "  let b{i} = ys;\n  if c{i} {{\n    set b{i} = ps;\n  }} else {{\n    set b{i} = qs;\n  }}\n");
    }
    for i in 1..=joins {
        let _ = writeln!(body, "  let l{i} = b{i}^.len;");
    }
    format!("fn probe(ys: &[u64], ps: &[u64], qs: &[u64]{parameters}) -> result: unit reads(ys), reads(ps), reads(qs) contract {{\n  requires ys^.len <= ps^.len;\n  requires ys^.len <= qs^.len;\n}} {{\n{body}  let v = ys^.len;\n  invariant kept: {goal};\n  return unit;\n}}\n")
}

/// The same chain with a plain integer in the place of each reference.
fn integers(joins: usize, goal: &str) -> String {
    let mut parameters = String::new();
    let mut body = String::new();
    for i in 1..=joins {
        let _ = write!(parameters, ", c{i}: Bool");
        let _ = write!(body, "  let l{i} = v;\n  if c{i} {{\n    set l{i} = p;\n  }} else {{\n    set l{i} = q;\n  }}\n");
    }
    format!("fn probe(v: u64, p: u64, q: u64{parameters}) -> result: unit pure contract {{\n  requires v <= p;\n  requires v <= q;\n}} {{\n{body}  invariant kept: {goal};\n  return unit;\n}}\n")
}

#[test]
fn lengths() {
    let show = |name: &str, items: &str| {
        for bounded in [false, true] {
            trial::BOUND_LENGTHS.store(bounded, Ordering::Relaxed);
            let (kept, _) = checked(items, "probe");
            let mut state = kept.state().expect("the state forms");
            let walked = walk(&kept, &mut state, Shortcuts::Off);
            println!("PROBE {name} bounded {bounded}: {:?}\n  all {:?}\n  joins {:?}", walked.invariants, walked.work, walked.joins);
        }
        trial::BOUND_LENGTHS.store(false, Ordering::Relaxed);
    };
    show("refs 1", &program(1, "v <= l1"));
    show("refs 2 sum", &program(2, "v + v <= l1 + l2"));
    show("refs 3 sum", &program(3, "v + v + v <= l1 + l2 + l3"));
    show("refs 4 sum", &program(4, "v + v + v + v <= l1 + l2 + l3 + l4"));
    for joins in [4, 8, 16, 32] {
        show(&format!("refs {joins} last"), &program(joins, &format!("v <= l{joins}")));
        show(&format!("ints {joins} last"), &integers(joins, &format!("v <= l{joins}")));
    }
}
