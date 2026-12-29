import Fixtures.StateJudgments
import Fixtures.CallForms

/-!
# The state chapter at a self-tail call (#2202)

FN-10 keeps every ordinary call and return judgment at a call marked
`musttail`: the callee's requirements at the call [REL-6] and the function's
own postconditions at the return [REL-3]. Each program is judged twice, as
written and with the mark taken away, where the call is an ordinary one in
the same place.
-/

namespace SelfTailStates

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe FirstCaseCorners

/-- What part L8's acceptance finds: calls the code lacks, points it does not
go on from, calls and steps that are not formed, requirements not derived, and
postconditions not derived. -/
structure Found where
  missing : Nat := 0
  stops : Nat := 0
  unformed : Nat := 0
  steps : Nat := 0
  requirements : Nat := 0
  exits : Nat := 0
  others : Nat := 0
  deriving DecidableEq, Repr

def found (text : String) : Option Found := do
  let tree ← DeclaredPlaces.treeOf text
  let src := readSource tree
  let d := typeDeclsOf tree
  let prm := paramsFor []
  let sp := sourceParams src (fnInfos tree src d) d
  let c := Kernel.srcCode prm sp src
  let states := statesOf c srcDerives
  let exits := (exitRejections sp src c srcDerives).length
  return { missing := (missingCalls prm sp src c).length
           stops := (incompleteFlow prm src c states).length
           unformed := (unformedCalls c states).length
           steps := (unformedSteps c srcDerives states).length
           requirements := (callRejections c srcDerives).length
           exits
           others := (stateRejections sp src c srcDerives).length - exits }

/-- A function that calls itself last, `marked` or not. -/
def walk (marked : Bool) (clause next : String) : String :=
  fnProgram "walk(n: u64) -> r: u64 pure" [clause]
    ["if n == 0_u64 {", "  return 0_u64;", "}", "let next = n - 1_u64;",
     s!"return {if marked then "musttail " else ""}walk(n: {next});"]

def differs (what text : String) (expected : Found) : List String :=
  let got := found text
  problem (got == some expected) s!"{what}: {reprStr got}"

/-- The clause, the argument passed and what the ordinary call is found to be. -/
def programs : List (String × String × String × Found) :=
  [("the requirement met", "requires n <= 10_u64", "next", {}),
   ("the requirement not met", "requires n <= 10_u64", "11_u64", { requirements := 1 }),
   ("the postcondition kept", "ensures r <= n", "next", {}),
   ("the postcondition not kept", "ensures r == n", "next", { exits := 1 })]

#eval expectNone "an ordinary call in the place of a self-tail call" <|
  programs.flatMap fun (what, clause, next, expected) => differs what (walk false clause next) expected

-- Today no edge makes the marked call, whatever the program: it is missing, and
-- the return it stands in does not go on.
#eval expectNone "a self-tail call" <|
  programs.flatMap fun (what, clause, next, _) => differs what (walk true clause next) { missing := 1, stops := 1 }

/-! ## Which reference the waiting caller passed [FN-10, MSR-3]

The return clause reads through `a`. The first activation's `a` selects
`x`, the last one's selects `y`. Neither the last binding of that name
nor the validity of the first binding identifies a live copy of the
caller's argument at the return.
-/

private def exchanged : String := textOf (
  ["fn turn(n: u64, a: &u8, b: &u8) -> r: u8 reads(a), reads(b) contract {",
   "  ensures a^ <= 255_u8;", "} {", "  if n == 0_u64 {", "    return a^;", "  }",
   "  let next = n - 1_u64;", "  return musttail turn(n: next, a: b, b: a);", "}", ""] ++
  CallForms.mainOf ["  let x = 3_u8;", "  let y = 7_u8;", "  let r = turn(n: 1_u64, a: &x, b: &y);",
    CallForms.exits "r"])

#eval expectNone "return through the exchanged reference" (CallForms.checkEnd exchanged [] 7)

private def exchangeTrace : Bool := Id.run do
  let some l := CallForms.link exchanged | return false
  let ms := picked l.code (CallForms.answering []) 100 (Machine.start l.code)
  let x := Place.binding ([], 0) (binderName "x" [0])
  let y := Place.binding ([], 0) (binderName "y" [1])
  let old := Root.binding ([], 1) (entryName "a")
  let new := Root.binding ([], 2) (entryName "a")
  let selects := fun (m : Machine (Kernel.Prelude.CallPoint SourcePt)) (r : Root) (p : Place) =>
    m.store.root? r == some (.ref p) && (lastBind m.trace r).any (fun b => b.2.1 == [p]) &&
      refValid m.trace r
  let pending := ms.any fun n => (n.strand? []).any fun t =>
    match t.pending with
    | [.drop a] => a == ([], 1) && selects n old x && selects n new y
    | _ => false
  return pending && ms.any fun m =>
    match m.strand? [] with
    | some st =>
      match st.frames with
      | [f, caller] =>
        f.act == ([], 2) && caller.act == ([], 0) && st.pending.isEmpty &&
          selects m new y && !refValid m.trace old && (m.store.root? old).isNone &&
          m.store.get? x == some (.owned (CallForms.codeV 3)) &&
          m.store.get? y == some (.owned (CallForms.codeV 7)) &&
          match execRow st.reach (Code.rowAt l.code f.point f.act) m.store [] with
          | .ok _ _ (.ret [v]) => v == CallForms.codeV 7
          | _ => false
      | _ => false
    | none => false

#guard exchangeTrace

end SelfTailStates
