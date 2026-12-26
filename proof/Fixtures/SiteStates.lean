import Whitefoot.SiteStates
import Whitefoot.Walk

/-! # What a member of a site may use to prove what it owes

Each line judges the obligations of one member of a program read from its
source, in the state [PAR-1] and [PAR-2] give it (`SoloMember.code`). The
controls lack one fact each, and two find it only where [PAR-1] and [PAR-2]
let no member read it: in an earlier member, or in the loop's own header. -/

namespace SiteStates

open Kernel

def programOf (lines : List String) : Source := readSource (.node "program" (judgedItems (linesBytes lines)))

def mainOf (body : List String) : Source :=
  programOf (["alias exit_status = std::process::exit_status;",
    "fn main() -> status: std::process::ExitStatus pure {"] ++
    body ++ ["  return exit_status(code: 0_u8);", "}"])

/-- What keeps the obligations of a member of `fn` from being proved, judged
inside the members `outer`. -/
def owed (src : Source) (fn : String) (m : SoloMember) (outer : List SoloMember := []) : List String :=
  match src.fn? fn with
  | some f => m.unproved secondCaseParams src f (soloCode secondCaseParams src f (outer ++ [m]))
  | none => ["no function"]

/-- A loop that writes the element after its binder's, of an array of `n`. -/
def computed (n : Nat) : Source :=
  mainOf [s!"  let a = array_filled::<u64, {n}>(value: 0_u64);", "  for (i in 0_u64..2_u64) {",
    "    let k = i + 1_u64;", "    set a[k] = i;", "  }"]

/-- `ask` returns only where its argument is below three. -/
def asked : Source :=
  programOf ["fn ask(k: u64) -> result: unit pure contract {", "  ensures k < 3_u64;", "} {", "  if k < 3_u64 {",
    "    return unit;", "  }", "  loop {", "  }", "}", "fn write(k: u64) -> result: unit pure {",
    "  let a = array_filled::<u64, 3>(value: 0_u64);", "  ask(k: k);", "  set a[k] = 1_u64;", "  return unit;", "}"]

/-- A loop over any count that writes its binder's element of an array of three.
Its iterations stop at the third, so that an iteration begins with `i <= 2`
only because the ones before it completed, which is what a header's invariant
says. -/
def stopping (header body : List String) : Source :=
  programOf (["fn fill(a: &Array<u64, 3>, count: u64) -> result: unit writes(a) {"] ++ header ++ body ++
    ["    if i == 2_u64 {", "      return unit;", "    }", "  }", "  return unit;", "}"])

def ownInvariant : Source :=
  stopping ["  for (", "    i in 0_u64..count,", "    invariant below: i <= 2_u64", "  ) {"] ["    set a^[i] = 1_u64;"]

/-- The same loop with the bound in its body. -/
def boundInBody : Source :=
  stopping ["  for (i in 0_u64..count) {"] ["    if i < 3_u64 {", "      set a^[i] = 1_u64;", "    }"]

/-- A loop that writes the element `k` of a parameter that is a run of three
elements at the least. -/
def ofRun (type k : String) : Source :=
  programOf [s!"fn pour(r: {type}) -> result: unit writes(r) contract \{", "  requires 3_u64 <= r^.len;", "} {",
    "  for (i in 0_u64..3_u64) {", s!"    set r^[{k}] = i;", "  }", "  return unit;", "}"]

/-- A loop that writes the element `k` through a reference to `a`, after the
lines `rebinding`. -/
def rebound (rebinding : List String) (k : String) : Source :=
  mainOf (["  let a = array_filled::<u64, 3>(value: 0_u64);", "  let b = array_filled::<u64, 3>(value: 0_u64);",
    "  let r = &a;"] ++ rebinding ++ ["  for (i in 0_u64..3_u64) {", s!"    set r^[{k}] = i;", "  }"])

def inBranch : List String := ["  let c = a[0_u64];", "  if c == 0_u64 {", "    set r = &b;", "  }"]

#eval show IO Unit from do
  let proved : List (String × List String) := [
    ("a computed offset", owed (computed 3) "main" (.iteration [1])),
    ("fill", owed secondCaseSource "fill" (.iteration [0])),
    ("total", owed secondCaseSource "total" (.iteration [1])),
    ("a run that starts at the statement", owed asked "write" (.statement [2] [2])),
    ("a bound in the body", owed boundInBody "fill" (.iteration [0])),
    ("a loop as a member of a run", owed (computed 3) "main" (.statement [1] [1])),
    ("an iteration inside a member", owed (computed 3) "main" (.iteration [1]) [.statement [1] [1]]),
    ("an element of a run", owed (ofRun "&[u64]" "i") "pour" (.iteration [0])),
    ("an element of a run that may cross pages", owed (ofRun "&Run<u64>" "i") "pour" (.iteration [0])),
    ("an element through a rebound reference", owed (rebound ["  set r = &b;"] "i") "main" (.iteration [4])),
    ("one through a reference a branch rebinds", owed (rebound inBranch "i") "main" (.iteration [5]))]
  let refused : List (String × List String) := [
    ("a computed offset past the end", owed (computed 2) "main" (.iteration [1])),
    ("fill without its requirement", owed secondCaseUnboundSource "fill" (.iteration [0])),
    ("a bound an earlier member establishes", owed asked "write" (.statement [1] [2])),
    ("an element past what the run holds", owed (ofRun "&[u64]" "3_u64") "pour" (.iteration [0])),
    ("an element past the end of either array", owed (rebound inBranch "3_u64") "main" (.iteration [5]))]
  -- What only the loop's own header gives is the subscript's bound: nothing else
  -- of the iteration is left unproved.
  let own := owed ownInvariant "fill" (.iteration [0])
  let named := !own.isEmpty && own.all fun x => x.startsWith "an obligation at [0, 0, 0],"
  let problems := (if named then [] else [s!"a bound only the loop's own invariant gives: {own}"]) ++
    (proved.filter fun x => !x.2.isEmpty).map (fun x => s!"{x.1}: {x.2}") ++
    (refused.filter fun x => x.2.isEmpty).map fun x => s!"{x.1}: proved"
  IO.println s!"refused: {refused}"
  unless problems.isEmpty do throw <| IO.userError (" | ".intercalate problems)

end SiteStates
