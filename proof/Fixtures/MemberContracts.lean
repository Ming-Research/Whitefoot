import Fixtures.ProgramReaderDefs
import Whitefoot.ReadProgram.MemberContracts

namespace ProgramReader.MemberContracts
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

def member (params row clauses : String) := bundle ("interface Bound {
  fn bound(" ++ params ++ ") -> r: u64 " ++ row ++ clauses ++ ";
}

fn main() -> result: unit pure {
  return unit;
}
")

def row (effects : String) := member "w: &Slots<u64, 4>, k: u64" effects ""
def condition (term : String) := member "x: u64" "pure" (" contract {
    requires " ++ term ++ ";
  }")
def bounded (limit : String) := member "x: u64" "pure" (" contract {
    requires 5_u64 <= x;
    ensures r <= " ++ limit ++ "_u64;
    ensures x <= r;
  }")
def element (bound : Bool) := member "a: &Array<u64, 10>, i: u64" "reads(a)" (" contract {
" ++ (if bound then "    requires i < 10_u64;
" else "") ++ "    requires a^[i] <= 3_u64;
  }")

def header (name : String) := bundle ("fn main() -> result: unit pure {
  for (
    i in 0_u64..1_u64,
    invariant limit: i <= 1_u64,
    invariant " ++ name ++ ": i <= 1_u64
  ) {
    break;
  }
  return unit;
}
")

def former (row : String) := bundle ("fn invalid(cell: &Array<u64, 1>) -> result: u64 " ++ row ++ " contract {
  ensures forall preserved(k in 0_u64..cell^.len): cell^[k] == entry(cell)^[k];
} {
  return 0_u64;
}

fn main() -> result: unit pure {
  return unit;
}
")

def examples :=
  [row "reads(w.last)", row "reads(w)", member "x: u64" "writes(x)" "",
   condition "x", condition "x == 0_u64", bounded "3", bounded "7", element true, element false,
   header "limit", header "other", former "pure"]

def verdict (p : SourceProgram) :=
  ((R p).readable p, functionChecks (R p) p)

#guard examples.map verdict ==
  [(true,false), (true,true), (true,false), (true,false), (true,true), (true,false),
   (true,true), (true,true), (true,false), (true,false), (true,true), (true,false)]

-- Formation and discharge are separate. Only a written root admits entry.
#guard ["pure", "writes(cell)"].map (fun effects =>
  let p := former effects
  let r := project (inputs p none 64) p
  r.contractFailures.isEmpty) == [false,true]

def boundCall (pre : String) := bundle ("interface Checked {
  fn apply(x: u64) -> result: u64 pure" ++ pre ++ ";
}

fn actual(y: u64) -> answer: u64 pure contract {
  requires y < 4_u64;
} {
  return y;
}

binding UseChecked : Checked {
  apply = actual;
}

fn main() -> result: unit pure {
  return unit;
}
")

#guard ["", " contract {
    requires x < 4_u64;
  }"].map (verdict ∘ boundCall) ==
  [(true,false), (true,true)]

def tag (row : String) := bundle ("enum Phase {
  Before();
  After();
}

fn borrowed(phase: &Phase) -> result: Bool " ++ row ++ " {
  match &phase^ {
    Before() => {
      return False();
    }
    After() => {
      return True();
    }
  }
}

fn main() -> result: unit pure {
  return unit;
}
")

#guard ["pure", "reads(phase)"].map (verdict ∘ tag) == [(true,false), (true,true)]

end ProgramReader.MemberContracts
