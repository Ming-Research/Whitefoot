import Fixtures.ProgramStates

/-!
# Fields that clauses and rows select [MOD-5, MOD-14]

Module `a` declares a struct with a private field and an enum with a private
payload field. Each program adds one form that selects such a field, in `a`
itself or in the root module, its client. The expected selections are worked
out by hand from the two rules.
-/

namespace Kernel.ReadProgram.Fixtures

open Kernel.Modules.Fixtures.Forms (demand)

/-- A module program with declarations added to the interface and the record of
`a` and to the record of the root. -/
def accessing (face own client : String) : SourceProgram := modules
  ("alias P = pkg::a::P;\nalias E = pkg::a::E;\n\n" ++ client ++ "fn run() -> result: unit pure {\n  return unit;\n}\n")
  ("public struct P {\n  public shown: u64;\n  secret: u64;\n}\n\npublic enum E {\n  One(hidden: u64);\n}\n" ++ face)
  own "" ""

/-- The text of each selection that is listed as unread. -/
def selectionsOf (src : SourceProgram) : List String :=
  (builtOf given src).clauseAccess.map fun u =>
    match src.records.find? fun r => r.1 == u.site.file with
    | some (_, _, bytes) => String.ofList (((bytes.drop u.site.start).take (u.site.stop - u.site.start)).map Char.ofNat)
    | none => "no record"

def selects (name : String) (src : SourceProgram) (expected : List String) : IO Unit :=
  let got := selectionsOf src
  demand (if got == expected then [] else [s!"{name}: {got}, not {expected}"])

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

#eval selects "a client's contract" (accessing "" "" (inContract "secret")) [".secret"]
#eval selects "a client's row" (accessing "" "" (inRow "secret")) [".secret"]
#eval selects "a client's header" (accessing "" "" inHeader) [".secret", ".secret"]
#eval selects "a client's invariant" (accessing "" "" inInvariant) [".secret", ".secret"]
#eval selects "a client's formal" (accessing "" "" inFormal) [".secret"]
#eval selects "a client's route" (accessing "" "" inRoute) ["hidden: h"]
#eval selects "a client's type" (accessing "" "" inType) [".secret", ".secret"]
#eval selects "a client and public fields" (accessing "" "" (inContract "shown" ++ inRow "shown")) []

/-! ## A public function in the module that declares the field -/

def shownContract (field : String) : String :=
  "\npublic fn need(p: P) -> result: unit pure contract {\n  requires p." ++ field ++ " < 9_u64;\n} doc \"Needs.\";\n"
def shownRow (field : String) : String :=
  "\npublic fn touch(p: &P) -> result: unit writes(p." ++ field ++ ") doc \"Touches.\";\n"
def shownFormal : String :=
  "\npublic fn take<fn f(p: &P) -> r: unit writes(p.secret)>() -> result: unit pure doc \"Takes.\";\n"
def shownHeader : String := "\npublic fn wait_for(p: P) -> result: unit pure doc \"Waits.\";\n"

#eval selects "a public function's contract" (accessing (shownContract "secret") (inContract "secret") "") [".secret"]
#eval selects "a public function's row" (accessing (shownRow "secret") (inRow "secret") "") [".secret"]
#eval selects "a public function's formal" (accessing shownFormal inFormal "") [".secret"]
#eval selects "a public function's own loop" (accessing shownHeader inHeader "") []
#eval selects "a public function and public fields"
  (accessing (shownContract "shown" ++ shownRow "shown") (inContract "shown" ++ inRow "shown") "") []

end Kernel.ReadProgram.Fixtures
