import Fixtures.ArgumentRuns

/-!
# A sibling's removal beside an argument that only a contract reads [PAR-1, EFF-5]

`h(w)` runs two members: `f(&w[3])` and a removal of the last element of `w`.
PAR-1 lists the accesses of a call by the callee's row, and a contract adds
none to it, so where `f` reads its argument in its contract alone, or not at
all, the judgment permits the two members to overlap.
-/

namespace SiblingArguments

open Kernel ArgumentRuns
open Probe (Pt v)
open Probe.Calls (Clause ent)
open OwnFixture (T cells expectEq expectNone)
open ViewsFixture (refP bnd fnName own par rd wr callTo)

/-- `h(w)`, whose callee `f` reads its argument in the places of `row` and
`needs`; the second member contributes `written`. -/
def beside (row : EffRow) (needs : List Clause) (written : EffRow) (inner : Place → Row Pt) : Case where
  prog := [main [node [1], (callTo 1 [.ref [own "a"]], [2], [])],
    { name := fnName 1, boundary := bnd [refP "w" "Slots<u64>"] ((if row.isEmpty then [] else [ent .reads "w" []]) ++ written),
      body := bodyOf [node [1, 2, 3], (callTo 2 [.ref [par "w" [.index "i"]]], [3], []),
        node [3] (written.map fun e => wr (par "w" e.steps)), finished] },
    { name := fnName 2, boundary := bnd [refP "x" "u64"] row [] needs,
      body := bodyOf [finished (row.map fun e => rd (par "x" e.steps))] }]
  code := [[initial (window 4 8), fun a => call 1 [("w", .ref (v a "a"))] (0, 2), exit],
    [into "w" fun w => .finish (.overlap [((1, 1), bound [("w", .ref w)]), ((1, 2), bound [("w", .ref w)])] [] (1, 3)),
      into "w" fun w => call 2 [("x", .ref (slot w 3))] (1, 4), into "w" inner, leave, leave],
    [leave]]
  roots := [[(.binding "a", "Slots<u64>")], [(.refParam "w", "Slots<u64>")], [(.refParam "x", "u64")]]
  facts := [((1, 1), .ltLen (.at 100) ⟨.refParam "w", []⟩)]
  inRun := [(1, 1), (1, 2)]
  ends := [(1, 4)]

/-- `requires x^ …`: a contract clause that reads the argument. -/
def readsX : Clause := ⟨[{ param := "x", steps := [] }]⟩

def removal (row : EffRow) (needs : List Clause) : Case :=
  beside row needs takeRow fun w => takeFrom w (goTo (1, 4))

/-! ## What PAR-1 says of the two members -/

def judges (x : Case) : Judges CodePath where
  separate p q :=
    let o := x.states (fnName 1) 1
    match o.resolve p, o.resolve q with
    | some l, some r => if judgeLoc o.tc o.pr l r == .disjoint then .proved else .unproved
    | _, _ => .unproved
  obligations := fun _ => .proved
  separateWith := fun _ _ _ => .unproved
  steps := fun _ => { form := fun _ => .ok [], derive := fun _ => .ok [] }
  basis := fun _ _ => false
  identity := fun _ _ => false
  body := fun _ => []
  callees := []
  next := fun _ => []
  oneWord := fun _ => false
  nodes := []
  holdsHandle := fun _ => false

/-- The view of the two members, as PAR-1 lists accesses: what each node
contributes, a call by its callee's substituted row alone. -/
def view (x : Case) : SiteView CodePath :=
  .run ([1, 2].map fun i =>
    { accesses := (((x.prog[1]?).bind (·.body)).map fun b => (nodeContributes x.prog b i).map fun a =>
        { use := if a.write then .write else .read, place := some a.path }).getD [] })

def permitted (x : Case) : Bool := (view x).permits (judges x)

/-- Whether an execution breaks `SiblingsKeepArguments` and nothing else. -/
def brokenAlone (x : Case) : Bool := x.refusals.contains ["SiblingsKeepArguments"]

def readByRow : Case := removal [ent .reads "x" []] []
def readByContract : Case := removal [] [readsX]
def unread : Case := removal [] []
def append (row : EffRow) (needs : List Clause) : Case := beside row needs appendRow fun w => appendTo w (goTo (1, 4))

/-- Every way an execution of a case fails a premise, once. -/
def refusedWays (x : Case) : List (List String) := (x.runs.map x.refused).eraseDups.filter (!·.isEmpty)

/- An append is permitted beside each, and every premise holds. -/
#eval expectNone "an append beside an argument"
  ([append [ent .reads "x" []] [], append [] [readsX], append [] []].flatMap fun x =>
    x.failures ++ if permitted x then [] else ["not permitted"])
#eval expectEq "a removal beside an argument the row reads" (permitted readByRow, refusedWays readByRow)
  (false, [["SiblingsKeepArguments"], ["AnswersHoldAt", "PassedPathsStandAt"]])
#eval expectEq "a removal beside an argument only a contract reads" (permitted readByContract, refusedWays readByContract)
  (true, [["SiblingsKeepArguments"], ["AnswersHoldAt", "PassedPathsStandAt"]])
#eval expectEq "a removal beside an argument nothing reads" (permitted unread, refusedWays unread)
  (true, [["AnswersHoldAt", "PassedPathsStandAt"]])

end SiblingArguments
