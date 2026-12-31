import Fixtures.StateJudgments

/-!
# Variants kept across writes below their payloads [REL-1, STATE-3, STATE-4, STATE-5]

A write below a payload leaves the tags above it, through whichever reference it
goes. A write of the enum itself does not. The shapes here differ from
`SubRunsTesting.payloadRun`: a saved reference to a payload or to a field
beside it, an enum in an array element, an enum in an enum's payload, and one
below a parameter.
-/

namespace PayloadWritesTesting

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe

/-- What differs from the refusals expected, and each transfer not formed. -/
private def judged (what text : String) (expected : Refusals) : List String :=
  match treeOf text with
  | none => [s!"{what}: no tree"]
  | some tree =>
    let got := refusalsOf (declaredParams tree none) (readSource tree) (symOf tree) srcDerives
    unfinished what text ++ if got == expected then [] else [s!"{what}: {reprStr got}"]

/-- A false neighbour of an accepted program. The text must change. -/
private def altered (what text old new : String) (expected : Refusals := { invariant := 1 }) : List String :=
  let changed := text.replace old new
  if changed == text then [s!"{what}: nothing replaced"] else judged what changed expected

private def report (bad : List String) : IO Unit := do
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

private def decls : String := "struct Pair {
  left: u64;
  right: u64;
}

enum Side {
  Bare();
  Held(cells: Array<Pair, 3>);
  Spare(rest: Array<Pair, 3>);
}

struct Crate {
  first: Array<Pair, 3>;
  side: Side;
}

fn fill(count: u64) -> made: Side pure {
  if count == 0_u64 {
    return Side::Bare();
  }
  let c = Pair(left: count, right: 3_u64);
  let v = array_filled::<Pair, 3>(value: c);
  return Side::Held(cells: v);
}

fn crate(count: u64) -> made: Crate pure {
  let c = Pair(left: 1_u64, right: 2_u64);
  let v = array_filled::<Pair, 3>(value: c);
  let w = fill(count: count);
  return Crate(first: v, side: w);
}

"

/-- A loop saves a run of `first` or of the payload. The write after it may go to either. -/
private def savedEither : String := decls ++ "fn work(a: u64) -> r: u64 pure {
  let b = crate(count: 5_u64);
  let q = &b;
  match q^.side {
    Bare() => {
    }
    Held(cells: p) => {
      let x = &b.first[0_u64..1_u64];
      for (i in 0_u64..2_u64) {
        if i == a {
          let tail = &p^[i..3_u64];
          set tail^[0_u64].left = 9_u64;
          set x = &tail^[0_u64..1_u64];
        }
        invariant round: b.side is Held;
      }
      if 0_u64 < x^.len {
        set x^[0_u64].right = 5_u64;
      }
      invariant held: b.side is Held;
      let last = &p^[1_u64..2_u64];
      set last^[0_u64].right = 4_u64;
    }
    Spare(rest: o) => {
    }
  }
  return 3_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let r0 = work(a: 1_u64);
  let r1 = work(a: 0_u64);
  return std::process::exit_status(code: 0_u8);
}
"

#eval report (judged "saved either" savedEither {} ++
  problems "saved either" savedEither)

/-- The enum is an element of an array. -/
private def elementPayload : String := decls ++ "fn work(a: u64) -> r: u64 pure {
  let w = fill(count: 5_u64);
  let v = array_filled::<Side, 3>(value: w);
  let q = &v;
  match q^[0_u64] {
    Bare() => {
    }
    Held(cells: p) => {
      let part = &p^[0_u64..3_u64];
      let x = &part^[0_u64..1_u64];
      for (i in 0_u64..2_u64) {
        let tail = &part^[i..3_u64];
        set tail^[0_u64].left = 9_u64;
        set x = &tail^[0_u64..1_u64];
      }
      if 0_u64 < x^.len {
        set x^[0_u64].right = 5_u64;
      }
      invariant held: v[0_u64] is Held;
      let last = &part^[1_u64..2_u64];
      set last^[0_u64].right = 4_u64;
    }
    Spare(rest: o) => {
    }
  }
  return 3_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let r0 = work(a: 1_u64);
  let r1 = work(a: 0_u64);
  return std::process::exit_status(code: 0_u8);
}
"

#eval report (judged "element payload" elementPayload {})

/-- Both tags above the written run are kept. -/
private def nestedEnums : String := decls ++ "enum Outer {
  Empty();
  Full(side: Side, mark: u64);
}

fn work(a: u64) -> r: u64 pure {
  let w = fill(count: 5_u64);
  let b = Outer::Full(side: w, mark: 7_u64);
  let q = &b;
  match q^ {
    Empty() => {
    }
    Full(side: s, mark: m) => {
      match s^ {
        Bare() => {
        }
        Held(cells: p) => {
          let part = &p^[0_u64..3_u64];
          let x = &part^[0_u64..1_u64];
          for (i in 0_u64..2_u64) {
            let tail = &part^[i..3_u64];
            set tail^[0_u64].left = 9_u64;
            set x = &tail^[0_u64..1_u64];
          }
          if 0_u64 < x^.len {
            set x^[0_u64].right = 5_u64;
          }
          invariant outer: b is Full;
          invariant inner: b.Full.side is Held;
          let last = &part^[1_u64..2_u64];
          set last^[0_u64].right = 4_u64;
        }
        Spare(rest: o) => {
        }
      }
    }
  }
  return 3_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let r0 = work(a: 1_u64);
  let r1 = work(a: 0_u64);
  return std::process::exit_status(code: 0_u8);
}
"

#eval report (judged "nested enums" nestedEnums {} ++
  altered "nested enums replaced" nestedEnums
    "          invariant outer: b is Full;\n"
    "          set s^ = Side::Bare();\n          invariant outer: b is Full;\n" { payload := 1, invariant := 1 })

/-- The enum is below a reference parameter, and one write is on one arm only. -/
private def parameter : String := decls ++ "fn work(b: &Crate, a: u64) -> r: u64 writes(b) {
  match b^.side {
    Bare() => {
    }
    Held(cells: p) => {
      let x = &p^[0_u64..1_u64];
      for (i in 0_u64..2_u64) {
        let tail = &p^[i..3_u64];
        set tail^[0_u64].left = i;
        set x = &tail^[0_u64..1_u64];
      }
      if a == 1_u64 {
        if 0_u64 < x^.len {
          set x^[0_u64].right = 5_u64;
        }
        invariant inner: b^.side is Held;
      }
      invariant outer: b^.side is Held;
      let last = &p^[1_u64..2_u64];
      set last^[0_u64].right = 4_u64;
    }
    Spare(rest: o) => {
    }
  }
  return 3_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let b = crate(count: 5_u64);
  let r0 = work(b: &b, a: 1_u64);
  let r1 = work(b: &b, a: 0_u64);
  return std::process::exit_status(code: 0_u8);
}
"

#eval report (judged "parameter" parameter {})

/-- A write of a whole element through a saved run may replace the first. -/
private def elementReplaced : String := decls ++ "fn work(a: u64) -> r: u64 pure {
  let w = fill(count: 5_u64);
  let v = array_filled::<Side, 3>(value: w);
  let q = &v;
  match q^[0_u64] {
    Bare() => {
    }
    Held(cells: p) => {
      let all = &v[0_u64..3_u64];
      let x = &all^[1_u64..2_u64];
      for (i in 1_u64..3_u64) {
        set x = &all^[i..3_u64];
      }
      if 0_u64 < x^.len {
        set x^[0_u64] = Side::Bare();
      }
      let e = v[1_u64];
    }
    Spare(rest: o) => {
    }
  }
  return 3_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let r0 = work(a: 1_u64);
  let r1 = work(a: 0_u64);
  return std::process::exit_status(code: 0_u8);
}
"

#eval report (judged "element replaced" elementReplaced {} ++
  altered "element replaced first" elementReplaced
    "      let e = v[1_u64];\n"
    "      invariant held: v[0_u64] is Held;\n")

/-- The write of the whole enum goes to one of two places. The arm that chose the other keeps the tag. -/
private def wholeEnum : String := decls ++ "fn work(a: u64) -> r: u64 pure {
  let b = crate(count: 5_u64);
  let d = crate(count: 0_u64);
  let q = &b;
  match q^.side {
    Bare() => {
    }
    Held(cells: p) => {
      let y = &b.side;
      if a == 1_u64 {
        set y = &d.side;
      }
      let z = p^[0_u64].left;
      invariant held: b.side is Held;
      set y^ = Side::Bare();
    }
    Spare(rest: o) => {
    }
  }
  return 3_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  let r0 = work(a: 1_u64);
  let r1 = work(a: 0_u64);
  return std::process::exit_status(code: 0_u8);
}
"

#eval report (judged "whole enum" wholeEnum {} ++
  altered "whole enum after" wholeEnum
    "      set y^ = Side::Bare();\n"
    "      set y^ = Side::Bare();\n      invariant gone: b.side is Held;\n" ++
  altered "whole enum known" wholeEnum
    "      set y^ = Side::Bare();\n"
    "      set y^ = Side::Bare();\n      if a == 1_u64 {\n        invariant known: b.side is Held;\n      }\n" {})

end PayloadWritesTesting
