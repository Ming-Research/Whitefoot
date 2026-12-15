import Fixtures.FirstCaseCorners
import Fixtures.BoundContextSchedules
import Whitefoot.OverlapCase
import Whitefoot.WalkChoice

/-!
# Runs of the first case of automatic overlap

`Whitefoot/OverlapCase.lean` states, of
`tests/conformance/cases/par1-pos-two-calls-write-two-bindings.wf`, its
acceptance, the site the judgment of [PAR-1] derives for it and for two
controls, and what every execution of its code with that site does; items
#1227 to #1230 prove the statements. Until then each has a run here: the
judgment's result, or the machine's every interleaving under the choice that
takes the site and under the one that overlaps nothing, evaluated natively.

The checks that the runs can fail: the views the judgment reads are the
reads and writes each statement makes, its arguments' included; a site
forced onto either control, which the judgment refuses, gives results the
source executed in order does not; and the walk's tests at each machine of
the case's code hold, which `walk_safe_choice` needs to carry each walk to
every environment. The kernel walks the code under each choice with that
test, and `walk_safe_choice` carries the two walks to every environment;
item #1228's walks, which add the statements' tests, replace these three
theorems. The variant whose first call
never returns, which item #1229 compares, gets its site from the same
judgment and runs on the same rows.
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

/-! ## Every interleaving under both choices -/

/-- Whether two stores hold the same value at every root. -/
def sameStoreB (s t : Store) : Bool :=
  (s.roots.all fun x => decide (t.root? x.1 = some x.2)) &&
    (t.roots.all fun x => decide (s.root? x.1 = some x.2))

/-- The machine the source executed in order ends at. -/
def plainEnd : Option (Machine SourcePt) :=
  match runFrom overlapCasePlainCode ({} : Env) 40 (Machine.start overlapCasePlainCode) with
  | .ended _ m => some m
  | _ => none

/-- `FinalsAlike` of a machine and the machine the source executed in order
ends at. -/
def likePlain (m : Machine SourcePt) : Bool :=
  match plainEnd with
  | some m₀ =>
    sameStoreB m.store m₀.store && decide (m.ended = m₀.ended) &&
      decide ((history m.trace).map Event.proj = (history m₀.trace).map Event.proj)
  | none => false

/-- A machine's end and external history are those of a machine the source
executed in order reaches: nothing before the end, and the in-order end's
after it. -/
def historyLikePlain (m : Machine SourcePt) : Bool :=
  match plainEnd with
  | some m₀ =>
    if m.ended.isSome then
      decide (m.ended = m₀.ended) &&
        decide ((history m.trace).map Event.proj = (history m₀.trace).map Event.proj)
    else (history m.trace).isEmpty
  | none => false

/-- `MembersComplete` as a test. -/
def membersCompleteB (m : Machine SourcePt) : Bool :=
  m.members.all fun (y, k) => !k.taken || (m.strand? y).any (·.completed)

/-- `RightBeforeLeft` as a test. -/
def rightBeforeLeft (m : Machine SourcePt) : Bool :=
  decide (m.store.get? overlapCaseLeft = some (.owned (.int 64 false 0))) &&
    decide (m.store.get? overlapCaseRight = some (.owned (.int 64 false 5)))

/-- The test at each machine: no strand is stuck, no race is in the trace,
the history is one the in-order execution has, and no strand reads an input
or the choice other than at the case's one site. -/
def caseNode (e : Env) (m : Machine SourcePt) : Bool :=
  noneStuck overlapCaseCode e.unordered m && !races m.trace && historyLikePlain m &&
    checkedAt overlapCaseCode e ([], 0) m

/-- The test where no strand has a step: the execution ended with status 0,
alike the in-order end, both members having completed. -/
def caseLeaf (m : Machine SourcePt) : Bool :=
  decide (m.ended = some (.owned (exitStatusValue 0))) && likePlain m && membersCompleteB m

/-- Whether some machine within `n` steps of `m` passes `p`. -/
def anyWithin {C P : Type} [Code C P] (c : C) (env : Env) (p : Machine P → Bool) : Nat → Machine P → Bool
  | 0, m => p m
  | n + 1, m => p m || (nextMachines c env m).any (anyWithin c env p n)

/-- Whether every machine within `n` steps of `m` passes `p`. -/
def allWithin {C P : Type} [Code C P] (c : C) (env : Env) (p : Machine P → Bool) : Nat → Machine P → Bool
  | 0, m => p m
  | n + 1, m => p m && (nextMachines c env m).all (allWithin c env p n)

-- `OverlapCaseSafe`, `OverlapCaseEnds`, `OverlapCaseKeepsInOrder` (one
-- direction), `OverlapCaseHostHistory` and `OverlapCaseMembersReturn` under
-- each choice: every interleaving passes the tests, and every one ends within
-- 20 steps.
#guard walk overlapCaseCode overlapTaken.unordered (caseNode overlapTaken) (fun _ _ => ()) (fun _ m => caseLeaf m)
  20 () (Machine.start overlapCaseCode)
#guard walk overlapCaseCode ({} : Env).unordered (caseNode {}) (fun _ _ => ()) (fun _ m => caseLeaf m)
  20 () (Machine.start overlapCaseCode)

-- The other direction of `OverlapCaseKeepsInOrder`: every execution of the
-- source in order ends at the machine `likePlain` compares with, whose end
-- is status 0, and some execution of the code with its site reaches a final
-- machine under each choice (the walks above).
#guard walk overlapCasePlainCode ({} : Env).unordered
  (fun m => checked overlapCasePlainCode m && historyLikePlain m) (fun _ _ => ())
  (fun _ m => likePlain m && decide (m.ended = some (.owned (exitStatusValue 0)))) 20 ()
  (Machine.start overlapCasePlainCode)

-- `OverlapCaseOverlapShows`: some machine under the choice that takes the
-- site holds 5 in `right` while `left` holds 0, and no machine of the source
-- in order does.
#guard anyWithin overlapCaseCode overlapTaken.unordered rightBeforeLeft 20 (Machine.start overlapCaseCode)
#guard !anyWithin overlapCasePlainCode ({} : Env).unordered rightBeforeLeft 20
  (Machine.start overlapCasePlainCode)

-- The choice lemma's hypotheses hold at every machine of both walks: no
-- strand reads an input, and the only key read is the site's, `([], 0)`.
#guard walk overlapCaseCode overlapTaken.unordered
  (fun m => inputFree overlapCaseCode m && choiceAt overlapCaseCode ([], 0) m) (fun _ _ => ())
  (fun _ _ => true) 20 () (Machine.start overlapCaseCode)
#guard walk overlapCaseCode ({} : Env).unordered
  (fun m => inputFree overlapCaseCode m && choiceAt overlapCaseCode ([], 0) m) (fun _ _ => ())
  (fun _ _ => true) 20 () (Machine.start overlapCaseCode)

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

/-- Whether every interleaving of a control's forced site, under the choice
that takes it, ends with the store of the control's source in order. -/
def forcedAlike (src : Source) : Bool :=
  match controlEnd src with
  | some m₀ =>
    walk (forced src) overlapTaken.unordered (fun _ => true) (fun _ _ => ())
      (fun _ m => sameStoreB m.store m₀.store && decide (m.ended = m₀.ended)) 20 ()
      (Machine.start (forced src))
  | none => false

-- Both controls run in order to an end, and their forced sites do not all
-- end alike it: both calls writing `left` may leave 3 there, and the forced
-- site evaluates the later call's argument `right` before the earlier call
-- writes it, leaving 0 in `left` where the source leaves 1.
#guard (controlEnd sameBindingSource).isSome && !forcedAlike sameBindingSource
#guard (controlEnd operandReadSource).isSome && !forcedAlike operandReadSource
#guard match controlEnd operandReadSource with
  | some m₀ => m₀.store.get? overlapCaseLeft == some (.owned (.int 64 false 1))
  | none => false
#guard anyWithin (forced operandReadSource) overlapTaken.unordered
  (fun m => m.ended.isSome && m.store.get? overlapCaseLeft == some (.owned (.int 64 false 0))) 20
  (Machine.start (forced operandReadSource))

/-! ## The kernel's walks under each choice

The kernel walks every interleaving of the case's code under the choice that
overlaps nothing and under the one that takes the site, with the test
`walk_safe_choice` reads at each machine: no strand reads an input, is
stuck or takes more than one host effect, and every strand that reads the
choice reads it at `([], 0)`. Every environment chooses one of the two
there. -/

/-- Every interleaving of the case's code under the choice that overlaps
nothing, with every order open, passes `checkedAt` and ends within 20
steps. -/
theorem overlapCase_walk_inOrder :
    walk overlapCaseCode ({} : Env).unordered (checkedAt overlapCaseCode {} ([], 0))
      (fun _ _ => ()) (fun _ _ => true) 20 () (Machine.start overlapCaseCode) = true := by
  decide +kernel

/-- Every interleaving of the case's code under the choice that takes its
site, with every order open, passes `checkedAt` and ends within 20 steps. -/
theorem overlapCase_walk_taken :
    walk overlapCaseCode overlapTaken.unordered (checkedAt overlapCaseCode overlapTaken ([], 0))
      (fun _ _ => ()) (fun _ _ => true) 20 () (Machine.start overlapCaseCode) = true := by
  decide +kernel

/-- Under every environment with every order open, whether or not it takes
the site of the two calls, no machine an execution of the case's code
reaches has a stuck strand. -/
theorem overlapCase_never_stuck (env : Env) :
    ∀ m, Reaches overlapCaseCode env.unordered (Machine.start overlapCaseCode) m →
      ∀ s why, stepStrand overlapCaseCode env.unordered m s ≠ .stop (.stuck why) := by
  cases h : env.overlap [] 0 with
  | false =>
    exact (walk_safe_choice overlapCase_walk_inOrder checkedAt_parts rfl env
      (show env.overlap [] 0 = false from h)).1
  | true =>
    exact (walk_safe_choice overlapCase_walk_taken checkedAt_parts rfl env
      (show env.overlap [] 0 = true from h)).1

#standard_axioms_only OverlapCaseProbe.overlapCase_walk_inOrder OverlapCaseProbe.overlapCase_walk_taken
  OverlapCaseProbe.overlapCase_never_stuck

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

-- The judgment derives the variant one site, the run of its two calls.
#guard (stallCode?.map (·.sites)) == some [{ fn := "main", first := [2], count := 2 }]

-- Under the choice that takes the site, no machine within 12 steps has a
-- stuck strand, and one has the second member, strand [1], completed.
#guard stallCode?.any fun c =>
  allWithin c overlapTaken.unordered (noneStuck c overlapTaken.unordered) 12 (Machine.start c)
#guard stallCode?.any fun c =>
  anyWithin c overlapTaken.unordered (fun m => (m.strand? [1]).any (·.completed)) 12 (Machine.start c)

end OverlapCaseProbe
