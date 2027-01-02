import Whitefoot.ReadProgram.Parallel.Defs
import Fixtures.ProgramSource

/-! # Payload steps of a member, by the shape of the place and of the path to it

The references are sentences of `spec/kernel-spec.md`, and none is what the model gave before.
[REF-1]: a payload step is available only while the state holds the variant, which a
selection arm establishes and any write to the enum ends. [PAR-1]: an obligation of a member
is derived with no fact a member before it establishes, and [PAR-2] says the same of another
iteration. A case names the member and the statements that then owe something they cannot
prove. Each program is read from its source, and everything else the member owes is proved,
so a statement is named for its payload step alone unless the case says otherwise. -/

namespace MemberPayloadShapes

open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures

/-- A case: the parameters, effects and contract of `probe`, its body, and for each member
the positions that have an obligation the member does not prove. -/
structure Case where
  what : String
  head : String
  body : List String
  owed : List (SoloMember × List SPos)

def helpers : String :=
  "enum Choice {\n  Missing();\n  Taken(amount: u64, spare: u64);\n}\n\n" ++
  "enum Wrap {\n  Empty();\n  Full(inner: Choice, tag: u64);\n}\n\n" ++
  "enum Hold {\n  Off();\n  On(cells: Array<u64, 4>);\n}\n\n" ++
  "fn look(p: &Choice) -> result: u64 reads(p) {\n  return 0_u64;\n}\n\n" ++
  "fn wipe(p: &Choice) -> result: u64 writes(p) {\n  set p^ = Missing();\n  return 0_u64;\n}\n\n" ++
  "fn word(p: &u64) -> result: u64 reads(p) {\n  return p^;\n}\n\n"

def Case.program (c : Case) : SourceProgram :=
  bundle (helpers ++ "fn probe" ++ c.head ++ " {\n" ++ String.join (c.body.map fun l => "  " ++ l ++ "\n") ++
    "  return 0_u64;\n}\n\nfn main() -> result: unit pure {\n  return unit;\n}\n")

/-- `place` holds `Taken` after this statement, since the other arm returns. -/
def only (place : String) (variant : String := "Taken") (other : String := "Missing") : List String :=
  [s!"match {place} \{", s!"  {other}() => \{", "    return 1_u64;", "  }", s!"  {variant}(..) => \{", "  }", "}"]

/-- `lines` in the arm of `Taken`. -/
def within (place : String) (lines : List String) : List String :=
  [s!"match {place} \{", "  Missing() => {", "  }", "  Taken(..) => {"] ++ lines.map ("    " ++ ·) ++ ["  }", "}"]

def loop (lines : List String) : List String :=
  ["for (n in 0_u64..4_u64) {"] ++ lines.map ("  " ++ ·) ++ ["}"]

def reads : String := "(c: &Choice) -> result: u64 reads(c)"
def writes : String := "(c: &Choice) -> result: u64 writes(c)"

def cases : List Case := [
  -- Through a reference.
  { what := "a payload of a reference parameter", head := reads
    body := only "c^" ++ ["let x = c^.Taken.spare;"]
    owed := [(.statement [0] [1], [[1]]), (.statement [1] [1], [])] },
  { what := "a payload through an alias of the matched reference", head := reads
    body := ["let r = &c^;"] ++ only "c^" ++ ["let x = r^.Taken.spare;"]
    owed := [(.statement [1] [2], [[2]]), (.statement [2] [2], [])] },
  { what := "the member's own arm, through a reference", head := reads
    body := ["let z = 0_u64;"] ++ within "c^" ["let k = c^.Taken.amount;"]
    owed := [(.statement [0] [1], [])] },
  { what := "a reference to a payload", head := reads
    body := only "c^" ++ ["let r = &c^.Taken.amount;"]
    owed := [(.statement [0] [1], [[1]]), (.statement [1] [1], [])] },
  { what := "a payload given to a call by reference", head := reads
    body := only "c^" ++ ["let x = word(p: &c^.Taken.amount);"]
    owed := [(.statement [0] [1], [[1]]), (.statement [1] [1], [])] },
  { what := "a write of a payload", head := writes
    body := only "c^" ++ ["set c^.Taken.spare = 1_u64;"]
    owed := [(.statement [0] [1], [[1]]), (.statement [1] [1], [])] },
  -- Payloads in payloads. The second `match` itself selects in `Full`.
  { what := "a payload in a payload", head := "(w: Wrap) -> result: u64 pure"
    body := only "w" "Full" "Empty" ++ only "w.Full.inner" ++ ["let x = w.Full.inner.Taken.amount;"]
    owed := [(.statement [0] [1], [[1]]), (.statement [1] [1], []), (.statement [0] [2], [[2]]),
      (.statement [1] [2], [[2]]), (.statement [2] [2], [])] },
  { what := "a field beside a payload no member proves", head := "(w: Wrap) -> result: u64 pure"
    body := only "w" "Full" "Empty" ++ only "w.Full.inner" ++ ["let x = w.Full.tag;"]
    owed := [(.statement [0] [2], [[2]]), (.statement [1] [2], [])] },
  -- A subscript and a payload in one place, in either order.
  { what := "a payload of an element", head := "(xs: &Array<Choice, 4>, i: u64) -> result: u64 reads(xs) contract {\n  requires i < 4_u64;\n}"
    body := only "xs^[i]" ++ ["let x = xs^[i].Taken.amount;"]
    owed := [(.statement [0] [1], [[1]]), (.statement [1] [1], [])] },
  { what := "a payload of another element", head := "(xs: &Array<Choice, 4>, i: u64, j: u64) -> result: u64 reads(xs) contract {\n  requires i < 4_u64;\n  requires j < 4_u64;\n}"
    body := ["let z = 0_u64;"] ++ within "xs^[i]" ["let x = xs^[j].Taken.amount;"]
    owed := [(.statement [0] [1], [[1, 1, 0]])] },
  { what := "an element's payload after a write that may be of it", head := "(xs: &Array<Choice, 4>, i: u64, j: u64) -> result: u64 writes(xs) contract {\n  requires i < 4_u64;\n  requires j < 4_u64;\n}"
    body := ["let z = 0_u64;"] ++ within "xs^[i]" ["set xs^[j] = Missing();", "let x = xs^[i].Taken.amount;"]
    owed := [(.statement [0] [1], [[1, 1, 1]])] },
  { what := "an element's payload after a write of another", head := "(xs: &Array<Choice, 4>, i: u64, j: u64) -> result: u64 writes(xs) contract {\n  requires i < j;\n  requires j < 4_u64;\n}"
    body := ["let z = 0_u64;"] ++ within "xs^[i]" ["set xs^[j] = Missing();", "let x = xs^[i].Taken.amount;"]
    owed := [(.statement [0] [1], [])] },
  { what := "an element of a payload", head := "(h: &Hold, i: u64) -> result: u64 reads(h)"
    body := ["if i >= 4_u64 {", "  return 1_u64;", "}"] ++ only "h^" "On" "Off" ++ ["let x = h^.On.cells[i];"]
    owed := [(.statement [0] [2], [[2]]), (.statement [1] [2], [[2]]), (.statement [2] [2], [])] },
  { what := "a run of a payload's elements", head := "(h: &Hold) -> result: u64 reads(h)"
    body := only "h^" "On" "Off" ++ ["let r = &h^.On.cells[0_u64..2_u64];"]
    owed := [(.statement [0] [1], [[1]]), (.statement [1] [1], [])] },
  -- What ends the variant inside the member.
  { what := "a payload after a write of its enum", head := writes
    body := ["let z = 0_u64;"] ++ within "c^" ["set c^ = Missing();", "let k = c^.Taken.amount;"]
    owed := [(.statement [0] [1], [[1, 1, 1]])] },
  { what := "a payload after a write of a payload beside it", head := writes
    body := ["let z = 0_u64;"] ++ within "c^" ["set c^.Taken.spare = 3_u64;", "let k = c^.Taken.amount;"]
    owed := [(.statement [0] [1], [])] },
  { what := "a payload of the variant the member writes", head := writes
    body := ["let z = 0_u64;"] ++ within "c^" ["set c^ = Taken(amount: 1_u64, spare: 2_u64);", "let k = c^.Taken.amount;"]
    owed := [(.statement [0] [1], [])] },
  { what := "a payload after a call that reads its enum", head := reads
    body := ["let z = 0_u64;"] ++ within "c^" ["let a = look(p: &c^);", "let k = c^.Taken.amount;"]
    owed := [(.statement [0] [1], [])] },
  { what := "a payload after a call that writes its enum", head := writes
    body := ["let z = 0_u64;"] ++ within "c^" ["let a = wipe(p: &c^);", "let k = c^.Taken.amount;"]
    owed := [(.statement [0] [1], [[1, 1, 1]])] },
  { what := "a payload after a match whose arms join", head := reads
    body := loop (within "c^" [] ++ ["let k = c^.Taken.amount;"])
    owed := [(.iteration [0], [[0, 0, 1]])] },
  { what := "a payload after a match with one arm left", head := reads
    body := loop (only "c^" ++ ["let k = c^.Taken.amount;"])
    owed := [(.iteration [0], [])] },
  -- Iterations and back edges.
  { what := "a variant known before the loop", head := reads
    body := only "c^" ++ loop ["let k = c^.Taken.amount;"]
    owed := [(.iteration [1], []), (.statement [0] [1], [[1, 0, 0]])] },
  { what := "a variant only an earlier iteration tested", head := reads
    body := loop (["if n > 0_u64 {", "  let k = c^.Taken.amount;", "}"] ++ only "c^")
    owed := [(.iteration [0], [[0, 0, 0, 0, 0]])] },
  { what := "a payload at the head of a loop whose body writes the enum", head := writes
    body := ["let z = 0_u64;"] ++ within "c^" (loop ["let k = c^.Taken.amount;", "set c^ = Missing();"])
    owed := [(.statement [0] [1], [[1, 1, 0, 0, 0]])] },
  { what := "a payload in a loop that writes only the payload beside it", head := writes
    body := ["let z = 0_u64;"] ++ within "c^" (loop ["let k = c^.Taken.amount;", "set c^.Taken.spare = k;"])
    owed := [(.statement [0] [1], [])] }]

/-- `probe` in a program, with the code of one member. -/
def memberOf (p : SourceProgram) (m : SoloMember) :
    Except String ((b : Built) × RowParams × SourceFn × SrcCode (siteStateSetting b.source)) := do
  let b := builtOf given p
  let prm := rowInputs b (outerOf b) (selectedOf b)
  -- An instance's name spells its function's letter by letter (`instanceName`).
  let some f := b.source.fns.find? fun f => (f.name.splitOn "p+r+o+b+e").length > 1
    | throw s!"no function among {b.source.fns.map (·.name)}"
  return ⟨b, prm, f, soloCode prm b.source f [m]⟩

/-- What a member owes, without the one line said of any construction it makes ([GRAM-13],
`SoloMember.unreadConstruction`). -/
def owedBy (p : SourceProgram) (m : SoloMember) : Except String (List String) := do
  let ⟨b, prm, f, c⟩ ← memberOf p m
  return (m.unproved prm b.source f c).eraseDups.filter (· != "an invariant or a certificate")

def Case.problems (c : Case) : List String :=
  c.owed.filterMap fun (m, expected) =>
    let expected := expected.map fun p => s!"an obligation at {p}, phase 0"
    match owedBy c.program m with
    | .ok got => if got == expected then none else some s!"{c.what}, {repr m}: {got} for {expected}"
    | .error why => some s!"{c.what}: {why}"

#eval show IO Unit from do
  let wrong := cases.flatMap Case.problems
  unless wrong.isEmpty do throw <| IO.userError ("\n".intercalate wrong)

end MemberPayloadShapes
