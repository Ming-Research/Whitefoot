import Fixtures.FirstCaseCorners
import Fixtures.BoundContextSchedules
import Whitefoot.OverlapCase
import Whitefoot.OverlapCaseWalk

/-!
# Runs of the first case of automatic overlap

`Whitefoot/OverlapCase.lean` states, of
`tests/conformance/cases/par1-pos-two-calls-write-two-bindings.wf`, its
acceptance, the site the judgment of [PAR-1] derives for it and for two
controls, and what every execution of its code with that site does. Item
#1228 proved the statements about its executions from the kernel's walks
(`Whitefoot/OverlapCaseWalk.lean`, `Whitefoot/OverlapCaseResults.lean`);
items #1227 and #1230 prove the others, and until then each has a run here:
the judgment's result, evaluated natively.

The checks that the runs can fail: the views the judgment reads are the
reads and writes each statement makes, its arguments' included; and a site
forced onto either control, which the judgment refuses, gives results the
source executed in order does not, by the test of an end the walks of the
case read (`endsAlike`). The forced site of the control whose calls write
one binding ends alike its source in order where it overlaps nothing, and
not where it overlaps, so that test tells an overlap's result from another
program's. The variant whose first call never returns, which item #1229
compares, gets its site from the same judgment and runs on the same rows.
-/

namespace OverlapCaseProbe

open Kernel

/-! ## The literals and the judgments -/

-- The literal bytes are the lines', and the literal trees are the trees the
-- model's judgment derives from the lines' bytes.
#guard overlapCaseBytes == linesBytes overlapCaseLines
#guard match judgeRecord .source overlapCaseBytes with
  | .derived t _ => Tree.same t overlapCaseTree
  | _ => false
#guard match judgeRecord .source (linesBytes sameBindingLines) with
  | .derived t _ => Tree.same t (.node "program" (CTree.toTreeList sameBindingItems))
  | _ => false
#guard match judgeRecord .source (linesBytes operandReadLines) with
  | .derived t _ => Tree.same t (.node "program" (CTree.toTreeList operandReadItems))
  | _ => false

-- Each control differs from the case only at its calls' lines.
#guard ((overlapCaseLines.zip sameBindingLines).filter fun (a, b) => a != b).length == 1
#guard ((overlapCaseLines.zip operandReadLines).filter fun (a, b) => a != b).length == 2

-- `OverlapCaseAccepted`, as a judgment: no delivery GIVE-1 refuses and no
-- rejection of chapter 12's views.
#guard giveFailures overlapCaseTree == [] &&
  sourceRejections overlapCaseParams overlapCaseSource firstCaseTyping == []

-- `OverlapCaseSites`, `OverlapCaseSameBindingRefused` and
-- `OverlapCaseOperandReadRefused`: the judgment derives the one site of the
-- case's two calls, and none for either control.
#guard sitesOf overlapCaseParams overlapCaseSource == overlapCaseSites
#guard sitesOf overlapCaseParams sameBindingSource == []
#guard sitesOf overlapCaseParams operandReadSource == []

/-- The views of the run of a source's two calls of `main`, at index 2 and 3
of its body. -/
def callViews (src : Source) : Option (List (Member SitePlace × Bool)) :=
  Site.members overlapCaseParams src { fn := "main", first := [2], count := 2 }

/-- A binding of `main` by its source name and the index of its `let`. -/
def boundAt (x : String) (i : Nat) : Option SitePlace := some ⟨.binding (binderName x [i]), []⟩

/-- The views of the case's two calls, each with whether the stand-in
proves its obligations: a write of `left`, and a write of `right`. -/
def caseViews : List (List (FootAccess SitePlace) × Bool) :=
  [([{ use := .write, place := boundAt "left" 0 }], true),
   ([{ use := .write, place := boundAt "right" 1 }], true)]

/-- The views of the second control's two calls: a write of `right`; and a
write of `left` with a read of `right`, its value argument. -/
def operandReadViews : List (List (FootAccess SitePlace) × Bool) :=
  [([{ use := .write, place := boundAt "right" 1 }], true),
   ([{ use := .write, place := boundAt "left" 0 }, { use := .read, place := boundAt "right" 1 }], true)]

-- `OverlapCasePermitted`: the judgment permits the run of the two calls.
#guard match callViews overlapCaseSource with
  | some ms => (SiteView.run (ms.map (·.1))).permits (judgesOf ms)
  | none => false

-- The views are what each statement reads and writes, with the stand-in
-- proving their obligations: the case's calls write `left` and `right`
-- through their callee's row, each with no other access, and the second
-- control's later call writes `left` and reads `right` as its value
-- argument.
#guard (callViews overlapCaseSource).map (·.map fun (x, ok) => (x.accesses, ok)) == some caseViews
#guard (callViews operandReadSource).map (·.map fun (x, ok) => (x.accesses, ok)) == some operandReadViews

-- A node outside the atom's and the call's forms keeps the use its own row
-- gives and loses only its place: a `place` row's read stays a read, an
-- `ordinary_let_rhs` row's write a write.
#guard [Tree.node "place" [], .node "ordinary_let_rhs" []].map
    (treeAccesses overlapCaseParams overlapCaseSource [] 1) ==
  [[{ use := .read, place := none }], [{ use := .write, place := none }]]

-- No member may wait, leaves its statement or reaches a type other than a
-- scalar.
#guard (callViews overlapCaseSource).all fun ms =>
  ms.all fun (x, _) => !x.mayWait && !x.leaves && x.calls.isEmpty

-- `OverlapCasePermittedChoice` at each kind of key the code's views tell
-- apart: the root's site, a key past its sites, and another origin.
#guard [(([] : List Nat), 0), ([], 1), ([0], 0)].all fun (o, n) =>
  (overlapCaseCode.views o n).permits overlapCaseCode.judges

/-- Whether two places of a view stand for bindings of the root's first
activation that do not overlap (`siteDenotes`); false for any other place. -/
def viewPlacesApart : SitePlace → SitePlace → Bool
  | ⟨.binding r, []⟩, ⟨.binding r', []⟩ => !(Place.binding ([], 0) r).overlaps (Place.binding ([], 0) r')
  | _, _ => false

/-- The places of a site's members' views, each with its member's index. -/
def memberPlaces (ms : List (Member SitePlace × Bool)) : List (Nat × SitePlace) :=
  ((List.range ms.length).zip ms).flatMap fun (k, (x, _)) =>
    x.accesses.filterMap fun a => a.place.map fun p => (k, p)

-- `OverlapCaseSeparationSound` at the places of the site's views: where the
-- judgment proves two members' places separate, the bindings of the root's
-- first activation they stand for do not overlap.
#guard (callViews overlapCaseSource).any fun ms =>
  (memberPlaces ms).all fun (k, p) => (memberPlaces ms).all fun (k', q) =>
    k == k' || overlapCaseCode.judges.separate p q != .proved || viewPlacesApart p q

/-! ## A site forced onto a control gives another result -/

/-- A control's code with the run of its two calls forced into a site, which
the judgment refuses. -/
def forced (src : Source) : SiteCode :=
  ⟨{ source := src, params := overlapCaseParams }, overlapCaseSites⟩

/-- The machine a control's source executed in order ends at. -/
def controlEnd (src : Source) : Option (Machine SourcePt) :=
  let c : SourceCodeK := { source := src, params := overlapCaseParams }
  match runFrom c ({} : Env) 40 (Machine.start c) with
  | .ended _ m => some m
  | _ => none

/-- Whether every interleaving of a control's forced site under `env`, with
every order open, ends within 20 steps alike the control's source in order
(`endsAlike`): with its store, its end and its external history. -/
def forcedAlike (src : Source) (env : Env) : Bool :=
  walk (forced src) env.unordered (fun _ => true) (fun _ _ => ())
    (fun _ m => endsAlike (controlEnd src) m) 20 () (Machine.start (forced src))

-- Both controls run in order to an end. The control whose calls write one
-- binding ends, with its site forced, alike its source in order where the
-- site is not taken, and not where it is: taken, some interleaving leaves 3
-- in `left`, where the source leaves 5.
#guard (controlEnd sameBindingSource).isSome
#guard forcedAlike sameBindingSource {}
#guard !forcedAlike sameBindingSource overlapTaken
#guard anyWithin (forced sameBindingSource) overlapTaken.unordered
  (fun m => m.ended.isSome && m.store.get? overlapCaseLeft == some (.owned (.int 64 false 3))) 20
  (Machine.start (forced sameBindingSource))

-- The forced site of the control whose later call's value argument reads
-- what the earlier call writes evaluates that argument, `right`, before the
-- earlier call writes it, under either choice: it leaves 0 in `left`, where
-- the source leaves 1.
#guard (controlEnd operandReadSource).isSome
#guard !forcedAlike operandReadSource {}
#guard !forcedAlike operandReadSource overlapTaken
#guard match controlEnd operandReadSource with
  | some m₀ => m₀.store.get? overlapCaseLeft == some (.owned (.int 64 false 1))
  | none => false
#guard anyWithin (forced operandReadSource) overlapTaken.unordered
  (fun m => m.ended.isSome && m.store.get? overlapCaseLeft == some (.owned (.int 64 false 0))) 20
  (Machine.start (forced operandReadSource))

/-! ## The variant whose first call never returns -/

/-- The lines of the variant item #1229 compares: the case with its first
call's callee a function that loops writing its reference and never
returns. -/
def stallLines : List String := [
  "fn spin(slot: &u64, value: u64) -> result: unit writes(slot) {",
  "  loop {",
  "    set slot^ = value;",
  "  }",
  "}",
  ""] ++ (overlapCaseLines.map fun l =>
    if l == "  store(slot: &left, value: 3_u64);" then "  spin(slot: &left, value: 3_u64);" else l)

/-- The variant's code with the sites the judgment derives. -/
def stallCode? : Option SiteCode :=
  (FirstCaseCorners.codeFor (FirstCaseCorners.textOf stallLines) overlapCaseParams).map siteCodeOf

/-- Whether every machine within `n` steps of `m` passes `p`. -/
def allWithin {C P : Type} [Code C P] (c : C) (env : Env) (p : Machine P → Bool) : Nat → Machine P → Bool
  | 0, m => p m
  | n + 1, m => p m && (nextMachines c env m).all (allWithin c env p n)

-- The judgment derives the variant one site, the run of its two calls.
#guard (stallCode?.map (·.sites)) == some [{ fn := "main", first := [2], count := 2 }]

-- Under the choice that takes the site, no machine within 12 steps has a
-- stuck strand, and one has the second member, strand [1], completed.
#guard stallCode?.any fun c =>
  allWithin c overlapTaken.unordered (noneStuck c overlapTaken.unordered) 12 (Machine.start c)
#guard stallCode?.any fun c =>
  anyWithin c overlapTaken.unordered (fun m => (m.strand? [1]).any (·.completed)) 12 (Machine.start c)

end OverlapCaseProbe
