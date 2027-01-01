import Fixtures.ProgramStates

/-!
# Fields that clauses and rows select [MOD-5, MOD-14]

Module `a` declares a struct with a private field and an enum with a private
payload field. Each program adds one form that selects such a field, in `a`
itself or in the root module, its client. The expected rejections are worked
out by hand from the two rules, and a selection with one is not unread.
-/

namespace Kernel.ReadProgram.Fixtures

open Kernel.Modules.Fixtures.Forms (demand)

/-- A module program with declarations added to the interface and the record of
`a` and to the record of the root. -/
def accessing (face own client : String) : SourceProgram := modules
  ("alias P = pkg::a::P;\nalias E = pkg::a::E;\n\n" ++ client ++ "fn run() -> result: unit pure {\n  return unit;\n}\n")
  ("public struct P {\n  public shown: u64;\n  secret: u64;\n}\n\npublic enum E {\n  One(hidden: u64);\n}\n" ++ face)
  own "" ""

/-- The source text at a site. -/
def textAt (src : SourceProgram) (s : Modules.Site) : String :=
  match src.records.find? fun r => r.1 == s.file with
  | some (_, _, bytes) => String.ofList (((bytes.drop s.start).take (s.stop - s.start)).map Char.ofNat)
  | none => "no record"

/-- The text of each selection that is listed as unread. -/
def selectionsOf (src : SourceProgram) : List String :=
  (builtOf given src).clauseAccess.map fun u => textAt src u.site

/-- The rule and the text of each rejection by [MOD-5] and [MOD-14]. -/
def accessFaults (src : SourceProgram) : List (String × String) :=
  let b := (builtOf given src).parts
  match Modules.boundUnit b.raw with
  | .ok u => u.modules.flatMap fun m =>
      (Modules.mod5 b.typed m ++ Modules.mod14 b.given.modules b.typed m).map fun r => (r.rule, textAt src r.site)
  | _ => [("no bound unit", "")]

/-- The rejections of a program and the selections it leaves unread. -/
def selects (name : String) (src : SourceProgram) (expected : List (String × String))
    (left : List String := []) : IO Unit :=
  let got := (accessFaults src, selectionsOf src)
  demand (if got == (expected, left) then [] else [s!"{name}: {got}, not {(expected, left)}"])

def inContract (field : String) : String :=
  "fn need(p: P) -> result: unit pure contract {\n  requires p." ++ field ++ " < 9_u64;\n} {\n  return unit;\n}\n\n"
def inRow (field : String) : String :=
  "fn touch(p: &P) -> result: unit writes(p." ++ field ++ ") {\n  return unit;\n}\n\n"
def inHeader : String :=
  "fn wait_for(p: P) -> result: unit pure {\n  loop (\n    invariant same: p.secret <= p.secret\n  ) {\n    break;\n  }\n  return unit;\n}\n\n"
def inInvariant : String :=
  "fn hold(p: &P) -> result: unit reads(p) {\n  let q = &p^;\n  invariant same: q^.secret <= p^.secret;\n  return unit;\n}\n\n"
def inFormal : String :=
  "fn take<fn f(p: &P) -> r: unit writes(p.secret)>() -> result: unit pure {\n  return unit;\n}\n\n"
def inRoute : String :=
  "fn pick(e: E) -> result: E pure contract {\n  ensures when One(hidden: h): h <= h;\n} {\n  return e;\n}\n\n"
def inType : String :=
  "struct Holder {\n  p: P;\n  invariant same(h): h.p.secret <= h.p.secret;\n}\n\n"

/-! ## In the module that declares the field -/

#eval judged "a private function's contract and row, and a header" (accessing "" (inContract "secret" ++ inRow "secret" ++ inHeader) "") []
#eval selects "a private function's formal, route and type" (accessing "" (inFormal ++ inRoute ++ inType ++ inInvariant) "") []

/-! ## In a client -/

#eval selects "a client's contract" (accessing "" "" (inContract "secret")) [("MOD-5", "secret")]
#eval selects "a client's row" (accessing "" "" (inRow "secret")) [("MOD-5", "secret")]
#eval selects "a client's header" (accessing "" "" inHeader) [("MOD-5", "secret"), ("MOD-5", "secret")]
#eval selects "a client's invariant" (accessing "" "" inInvariant) [("MOD-5", "secret"), ("MOD-5", "secret")]
#eval selects "a client's formal" (accessing "" "" inFormal) [("MOD-5", "secret")]
#eval selects "a client's route" (accessing "" "" inRoute) [("MOD-5", "hidden")]
#eval selects "a client's type" (accessing "" "" inType) [("MOD-5", "secret"), ("MOD-5", "secret")]
#eval selects "a client and public fields" (accessing "" "" (inContract "shown" ++ inRow "shown")) []
#eval selects "a field the type does not have" (accessing "" "" (inContract "absent")) [] [".absent"]

/-! ## Names that stand for a place, and routes without a binder

A definition's name stands for its right-hand side [REL-1], and a route may
leave out the binder of the one result with its type, in any position [REL-5].
A function-kind formal and an interface member read the same contracts. -/

/-- The end of a signature: two results, and a contract over `p` whose
definition and route each select a private field. -/
def standing (results : String) : String :=
  "(p: P) -> " ++ results ++ " pure contract {\n  define q = p;\n  requires q.secret <= 9_u64;\n" ++
  "  ensures when One(hidden: h): h <= 9_u64;\n}"
def standingFormal (results : String) : String :=
  "fn take<fn f" ++ standing results ++ ">() -> result: unit pure"
def standingMember (results : String) : String :=
  "interface Source {\n  fn produce" ++ standing results ++ ";\n}\n\n"
def both (rule : String) : List (String × String) := [(rule, "secret"), (rule, "hidden")]

#eval selects "a client's formal with the enum last"
  (accessing "" "" (standingFormal "(n: u64, out: E)" ++ " {\n  return unit;\n}\n\n")) (both "MOD-5")
#eval selects "a client's formal with the enum first"
  (accessing "" "" (standingFormal "(out: E, n: u64)" ++ " {\n  return unit;\n}\n\n")) (both "MOD-5")
#eval selects "a client's interface member with the enum last" (accessing "" "" (standingMember "(n: u64, out: E)")) (both "MOD-5")
#eval selects "a client's interface member with the enum first" (accessing "" "" (standingMember "(out: E, n: u64)")) (both "MOD-5")
#eval selects "a public function's formal with the enum last"
  (accessing ("\npublic " ++ standingFormal "(n: u64, out: E)" ++ " doc \"Takes.\";\n")
    (standingFormal "(n: u64, out: E)" ++ " {\n  return unit;\n}\n\n") "") (both "MOD-14")

/-- A function of the client that returns what it takes, with a contract. -/
def passing (params results block value : String) : SourceProgram := accessing "" ""
  ("fn pass(" ++ params ++ ") -> " ++ results ++ " pure contract {\n" ++ block ++ "} {\n  return " ++ value ++ ";\n}\n\n")

#eval selects "a definition in parentheses"
  (passing "p: P" "result: unit" "  define q = (p);\n  requires q.secret <= 9_u64;\n" "unit") [("MOD-5", "secret")]
#eval selects "a definition that is no place"
  (passing "p: P" "result: unit" "  define q = p.secret + 1_u64;\n  requires q <= 9_u64;\n" "unit") [("MOD-5", "secret")]
-- a window's `last` is no declared field [WIN-2], so chapter 6 keeps no use of it, and only the type of its base here
-- shows that it is read
#eval selects "a window part below a definition"
  (passing "s: &Slots<u8, 4>" "result: unit" "  define q = s^;\n  requires q.last == 0_u8;\n" "unit") []
#eval selects "a window part of a payload, with the enum first"
  (passing "e: Option<Slots<u8, 4>>" "(out: Option<Slots<u8, 4>>, n: u64)" "  ensures when Some(value: s): s.last == 0_u8;\n"
    "move e, 0_u64") []
#eval selects "a window part of a payload, with the enum last"
  (passing "e: Option<Slots<u8, 4>>" "(n: u64, out: Option<Slots<u8, 4>>)" "  ensures when Some(value: s): s.last == 0_u8;\n"
    "0_u64, move e") []
-- [REL-5] admits no route without a binder here, so it selects no result
#eval selects "two results of the route's type"
  (passing "a: E, b: E" "(x: E, y: E)" "  ensures when One(hidden: h): h <= 9_u64;\n" "move a, move b") [] ["hidden: h"]

/-! ## A public function in the module that declares the field -/

def shownContract (field : String) : String :=
  "\npublic fn need(p: P) -> result: unit pure contract {\n  requires p." ++ field ++ " < 9_u64;\n} doc \"Needs.\";\n"
def shownRow (field : String) : String :=
  "\npublic fn touch(p: &P) -> result: unit writes(p." ++ field ++ ") doc \"Touches.\";\n"
def shownFormal : String :=
  "\npublic fn take<fn f(p: &P) -> r: unit writes(p.secret)>() -> result: unit pure doc \"Takes.\";\n"
def shownHeader : String := "\npublic fn wait_for(p: P) -> result: unit pure doc \"Waits.\";\n"

#eval selects "a public function's contract" (accessing (shownContract "secret") (inContract "secret") "") [("MOD-14", "secret")]
#eval selects "a public function's row" (accessing (shownRow "secret") (inRow "secret") "") [("MOD-14", "secret")]
#eval selects "a public function's formal" (accessing shownFormal inFormal "") [("MOD-14", "secret")]
#eval selects "a public function's own loop" (accessing shownHeader inHeader "") []
#eval selects "a public function and public fields"
  (accessing (shownContract "shown" ++ shownRow "shown") (inContract "shown" ++ inRow "shown") "") []

end Kernel.ReadProgram.Fixtures
