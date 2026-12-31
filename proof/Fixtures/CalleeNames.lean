import Fixtures.SuppliedCallStates
import Whitefoot.DescribeProof.CalleeNames
import Whitefoot.DescribeProof.Executed
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OwnProofs.WaitingKept
import Whitefoot.ViewsProof.Arguments
import Whitefoot.ViewsProof.Program

/-!
# The name of the function at a point of a linked run (#2243)

`CalleesNamed.functions` asks of the name of a point's node that it is
`PointLayout.NamedAt` the point. Here that condition is decided on the runs of
programs linked with the library definitions they call. The name expected at a
point is the one the call that entered the activation has: a source function's,
or the instance's in the call's target (`CallTarget.name`). It is never read
off the layout's mark. At each point a frame is ready at, the expected name
meets the condition, and the name of every other source function and instance
fails it, as does the placeholder every library point has for its function.

These are trials of the condition, not a proof that a reading of a program
meets it. The last section proves which other conditions still keep
library frames out of the described runs.
-/

namespace CalleeNames

open Kernel Kernel.Prelude Fixture CallForms SuppliedCallStates

/-! ## The condition, decided -/

def namedAt (l : PointLayout SourcePt) (src : Source) (p : SourcePt) (name : String) : Bool :=
  (src.fns.all fun f => p.fn != f.name || f.name == name) &&
    match l.supplied p with
    | some fn => fn == name
    | none => true

theorem namedAt_iff {l : PointLayout SourcePt} {src : Source} {p : SourcePt} {name : String} :
    namedAt l src p name = true ↔ l.NamedAt src p name := by
  unfold namedAt
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨source, supplied⟩
    refine ⟨fun f mem inside => ?_, fun fn mark => ?_⟩
    · have here := List.all_eq_true.1 source f mem
      simpa [inside] using here
    · rw [mark] at supplied
      exact beq_iff_eq.1 supplied
  · rintro ⟨source, supplied⟩
    refine ⟨List.all_eq_true.2 fun f mem => ?_, ?_⟩
    · by_cases inside : p.fn = f.name
      · have same := source f mem inside
        simp [same]
      · simp [inside]
    · cases mark : l.supplied p with
      | none => rfl
      | some fn => exact beq_iff_eq.2 (supplied fn mark)

/-- What the condition was before it covered library points: the point is in a
source function of the name. -/
def inSourceOnly (src : Source) (p : SourcePt) (name : String) : Bool :=
  src.fns.any fun f => f.name == name && p.fn == f.name

/-! ## The layout of a linked program -/

/-- A layout of the source for `LinkedCode.realization`, which reads the marks
of the library's points off the linked definitions alone. -/
private def sourceLayout (src : Source) : Realization Ty SourcePt where
  site _ := none
  entry n := (src.fn? n).map entryOf
  states _ _ :=
    { tc := L3.actualCells (Inventory.of []) L3.segmentsLengths, pr := fun _ => false, resolve := fun _ => none, opened := [] }
  val _ _ _ := 0
  variantOf _ _ := none
  okTag := 0
  errTag := 1

def layoutOf (l : Linked) : PointLayout SourcePt :=
  let r := l.code.realization (sourceLayout l.src) fun _ _ _ => 0
  { site := fun p => r.site (linkedAt p), entry := fun n => (r.entry n).map pointOf
    supplied := fun p => r.supplied (linkedAt p) }

/-- Every name a point could be given by mistake: those of the source's
functions and of the instances, and the placeholder. -/
def allNames (l : Linked) : List String :=
  l.src.fns.map (·.name) ++ l.code.definitions.map (·.fn.name) ++ [suppliedFn]

/-- The names of the instances that calls in the function `caller` enter at
`q`, by the targets of those calls. -/
def instancesAt (l : Linked) (caller : String) (q : SourcePt) : List String :=
  match l.src.fn? caller with
  | none => []
  | some f => (Tree.tokensList f.body).filterMap fun t =>
      (l.prm.target caller t.start).bind fun c =>
        match c.kind with
        | .supplied e => if e == q then some c.name else none
        | .host .. => none

/-- The names that a call in the function `caller` has of what it enters at
`q`: a source function's or an instance's. -/
def calledAt (l : Linked) (caller : String) (q : SourcePt) : List String :=
  ((l.src.fns.filter fun g => entryOf g == q).map (·.name) ++ instancesAt l caller q).eraseDups

/-! ## The runs -/

/-- What a walk over the machines of a run has found: the name each activation
was entered under, the names calls have entered points under, and how many
frames stood at each kind of point. -/
structure Walk where
  names : List (ActId × String) := []
  called : List (SourcePt × String) := []
  hosts : List String := []
  sources : Nat := 0
  entries : Nat := 0
  later : Nat := 0
  problems : List String := []

/-- Whether the condition holds at `p` of `name` and of no other name, and the
earlier condition of `name` at a point of the source and of none at a library's. -/
def pointProblems (l : Linked) (p : SourcePt) (name : String) : List String :=
  let holds := namedAt (layoutOf l) l.src p
  let at_ := s!"{p.fn} at {p.pos}, phase {p.phase}"
  let before := (allNames l).filter (inSourceOnly l.src p)
  FirstCaseCorners.problem (holds name) s!"{at_}: {name} is refused" ++
    (((allNames l).filter (· != name)).filter holds).map (fun n => s!"{at_}: {n} is accepted") ++
    FirstCaseCorners.problem (before == (if p.fn == suppliedFn then [] else [name]))
      s!"{at_}: the earlier condition holds of {before}"

def Walk.frame (l : Linked) (m : Machine SourcePt) (w : Walk) (x : StrandId × Frame SourcePt) : Walk :=
  let (s, f) := x
  let known := (w.names.lookup f.act).orElse fun _ =>
    if w.names.isEmpty then some "main" else w.called.lookup f.point
  match known with
  | none => { w with problems := w.problems ++ [s!"no call entered {f.point.fn} at {f.point.pos}"] }
  | some name =>
    let library := f.point.fn == suppliedFn
    let w := { w with
      names := if (w.names.lookup f.act).isSome then w.names else (f.act, name) :: w.names
      sources := w.sources + if library then 0 else 1
      entries := w.entries + if library && f.point.phase == 0 then 1 else 0
      later := w.later + if library && f.point.phase != 0 then 1 else 0
      problems := w.problems ++ pointProblems l f.point name }
    let enter := fun (e : CallPoint SourcePt) => match calledAt l f.point.fn (pointOf e) with
      | [n] => { w with called := (pointOf e, n) :: w.called }
      | ns => { w with problems := w.problems ++ [s!"{f.point.fn} at {f.point.pos} calls one of {ns}"] }
    match rowOf l m s f with
    | some (.ok _ _ (.call e ..)) | some (.ok _ _ (.start e ..)) => enter e
    | some (.ok _ _ (.host fn ..)) => { w with hosts := fn :: w.hosts }
    | _ => w

def walk (p : Prog) : Walk :=
  match p.linked with
  | none => { problems := ["it does not link"] }
  | some l => (p.run l).foldl (init := {}) fun w m => (readyOf m).foldl (init := w) (Walk.frame l m)

/-- What a run did not reach, and each host function that has an activation: a
call of the host enters no point. `later` and `called` ask also for a point
past a library entry and for a call of a source function. -/
def missed (w : Walk) (later called : Bool) : List String :=
  FirstCaseCorners.problem (w.sources != 0) "no frame in the source" ++
    FirstCaseCorners.problem (w.entries != 0) "no frame at a library entry" ++
    FirstCaseCorners.problem (!later || w.later != 0) "no frame past a library entry" ++
    FirstCaseCorners.problem (!called || w.called.any (·.1.fn != suppliedFn)) "no call of a source function" ++
    FirstCaseCorners.problem (!w.hosts.isEmpty) "no call of the host" ++
    (w.names.filter fun n => w.hosts.contains n.2).map fun n => s!"the host's {n.2} has an activation"

-- A run that reaches nothing misses each kind.
#guard (missed {} true true).length == 5

private def runOf (what : String) (later called : Bool) : List String :=
  match forms.filter (·.what == what) with
  | [p] => let w := walk p; (w.problems ++ missed w later called).eraseDups
  | _ => ["there is no such program"]

#eval FirstCaseCorners.expectNone "one value placed in a window" (runOf (placing 1).what false false)
#eval FirstCaseCorners.expectNone "supplied calls in every position"
  (runOf "supplied calls in every position" true true)
#eval FirstCaseCorners.expectNone "a started close" (runOf "a started close" true false)
#eval FirstCaseCorners.expectNone "calls of the source, the library and the host"
  (runOf "results taken back out of hidden bindings" false true)

/-! ### The entry of `place_back` -/

-- The point the call of `place_back` enters is the instance's alone. The
-- earlier condition gave it no name at all.
#guard (placing 1).linked.any fun l =>
  let q := suppliedPt 1
  calledAt l "main" q == ["place_back#1"] && namedAt (layoutOf l) l.src q "place_back#1" &&
    !namedAt (layoutOf l) l.src q "slots_new#0" && !namedAt (layoutOf l) l.src q suppliedFn &&
    !namedAt (layoutOf l) l.src q "main" && !(allNames l).any (inSourceOnly l.src q)

/-! ## What still keeps library frames out

Neither theorem is about `CalleesNamed`. Each names another condition of the
described runs that a frame in a library definition cannot meet. -/

section Limits

variable {C P T K : Type} [Code C P]

/-- `RunsAgree` gives every point with a node a site in chapter 9's view, and
`SuppliedConfined` gives a library point none, so a library point has no node. -/
theorem supplied_has_no_node {c : C} {prog : Prog T K} {l : PointLayout P} {vm : ViewMap}
    {nodeOf : P → Option (Nat × Nat)} {r : Realization T P} {val : Machine P → Frame P → Valuation}
    (confined : SuppliedConfined c prog l) (sites : r.site = l.site) (runs : RunsAgree vm nodeOf r val) {p : P}
    {fn : String} (marked : l.supplied p = some fn) : nodeOf p = none := by
  cases node : nodeOf p with
  | none => rfl
  | some x =>
    have stands := runs.1 p x.1 x.2 node
    rw [sites, confined.1 p (by rw [marked]; exact Option.some_ne_none _)] at stands
    cases stands

/-- `RealizesRest` gives the point of every frame that runs a statement, up to the
first taken launch, a node of a body with a state. Where the views agree, the function chapter 9 names there has a body,
which a library function's boundary has not. -/
theorem running_has_body [PointReading P] [DecidableEq T] [TypeSys T] [ContractReads K] {c : C} {env : Env} {tc : TypeCells T}
    {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T} {prog : Prog T K} {states : String → Nat → OverlapAt T}
    {vm : ViewMap} {nodeOf : NodeMap P T} {val : Machine P → Frame P → Valuation}
    (views : ViewsAgree tc pr bodies prog states vm) (rest : RealizesRest c env tc pr bodies nodeOf val)
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} (running : OrderedFrame c env m s st f) {fn j : Nat}
    (node : nodeOf f.point = some (fn, j)) {g : Fn T K} (named : prog.fn? (vm.name fn) = some g) : g.body ≠ none := by
  intro noBody
  obtain ⟨_, _, _, _, steps, _⟩ := rest
  obtain ⟨run, untaken⟩ := running
  obtain ⟨rest, frames⟩ := run.2.2.2.2.2
  rcases (steps m untaken s st f rest run frames).2 with ⟨_, _, there, real, _⟩ | ⟨_, _, _, ends⟩
  rotate_left
  · unfold MemberControl.ends at ends
    split at ends
    · simp [MemberControl.resumes, node] at ends
    · cases ends
  have same := Prod.mk.inj (Option.some.inj (there.symm.trans node))
  rw [same.1, same.2] at real
  unfold frameRealizes frameRealizesAt at real
  cases at_ : nodeAt? tc bodies pr fn j with
  | none => simp [at_] at real
  | some x =>
    obtain ⟨_, _, _⟩ := x
    obtain ⟨b, body, _, listed, _⟩ := nodeAt?_some at_
    have number := ViewsProof.functionsAll_at (ViewsProof.clauses views.program).numbered body named
    simp only [noBody] at number
    rw [List.isEmpty_iff.1 number] at listed
    cases listed

end Limits

/-- So the described runs have no node at a library point today. -/
theorem described_supplied_has_no_node {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    {p : SourcePt} {fn : String} (marked : (R.layout src).supplied p = some fn) : w.nodeOf.node p = none :=
  supplied_has_no_node h.base.supplied rfl h.runs marked

/-- Even without agreement of the static views, the shared premises exclude a
running frame at any marked point of a race-free program. -/
theorem described_excludes_running_supplied {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    (running : RunningFrame (R.started src start received) env m s st f) {fn : String}
    (marked : (R.layout src).supplied f.point = some fn) : False := by
  obtain ⟨_, _, _, _, steps, _⟩ := h.ownership.realizes free h.unlaunched
  obtain ⟨rest, frames⟩ := running.2.2.2.2.2
  have untaken : NoneTaken m := h.memberFree.noneTaken running.1
  rcases (steps m untaken s st f rest running frames).2 with ⟨_, _, node, _⟩ | ⟨_, _, _, ends⟩
  · cases (described_supplied_has_no_node h marked).symm.trans node
  · have own : f.readAct = f.act := h.memberFree.stack running.1 running.2.2.1 f (by
      rw [frames]
      exact List.mem_cons_self)
    exact Realized.MemberFree.ends_apart ends own.symm

-- Check the mark on a frame the run reaches, independently of the call target.
#guard (placing 1).linked.any fun l =>
  ((placing 1).run l).any fun m => (readyOf m).any fun x =>
    (layoutOf l).supplied x.2.point == some "place_back#1"

/-! ## What a waiting caller can still read (#2261) -/

open WaitingKept in
/-- A waiting caller needs only the saved references of written parameters
from the activation above it. Its declaration may have no nodes. Changing
the contents of the caller's window is allowed. -/
theorem waits_of_saved {T : Type} [DecidableEq T] {s t : Store} {act upper : ActId}
    {prog : OwnProgram T} {pr : Nat → Nat → Query T → Bool} {tc : TypeCells T} {fn r fa : Nat}
    {dests : List Place} {b ba : Body T} {a : AState T} (body : prog[fn]? = some b)
    (above : prog[fa]? = some ba) (state : (analyzeBody tc (pr fn) b).pass.ins[r]? = some (some a))
    (same : SameMachine s t act)
    (holders : ∀ z ∈ a.holders, z.invalid = none → t.root? (.binding act z.name) = s.root? (.binding act z.name))
    (saved : ∀ e ∈ ba.row, e.cat = .writes →
      t.root? (.binding upper (entryName e.path.param)) = s.root? (.binding upper (entryName e.path.param)))
    (old : waitsHeld tc prog pr s fn r act fa upper dests = true) :
    waitsHeld tc prog pr t fn r act fa upper dests = true := by
  have narrow : ∀ part : Body T, (∀ e ∈ part.row, e ∈ ba.row) →
      WritesNarrow (writeEntryPlaces s part upper) (writeEntryPlaces t part upper) := by
    intro part sub q hq
    obtain ⟨e, he, hw, mem⟩ := written_entry hq
    rw [saved e (sub e he) hw] at mem
    refine ⟨q, List.mem_flatMap.mpr ⟨e, he, ?_⟩, ov_covers_refl q⟩
    simpa only [hw, beq_self_eq_true, ↓reduceIte] using mem
  exact waits_same body above state same holders (narrow ba fun _ h => h)
    (narrow (ba.structuralRow tc) fun _ h => (List.mem_filter.mp h).1) old

-- The final row writes the caller's storage before the return control
-- delivers its separate result. Both names of the parameter survive.
#guard (placing 1).linked.any fun l =>
  ((placing 1).run l).any fun m => m.strands.any fun st =>
    match st.frames with
    | [f, g] =>
      let q := Place.binding g.act (binderName "w" [0])
      let slot := q.below (Layout.slotPath 0)
      let len := q.below [Layout.len]
      f.point == suppliedPt 1 && f.dests.length == 1 && g.point.fn == "main" &&
        match rowOf l m st.id f with
        | some (.ok out es (.ret [.unit])) =>
          ((RowEvent.accesses es).filter (·.writes)).map (·.place) == [slot, len] &&
          m.store.get? len == some (.owned (.int 64 false 0)) &&
          out.get? len == some (.owned (.int 64 false 1)) && out.get? slot == some (.owned (codeV 7)) &&
          ["window", entryName "window"].all fun x =>
            let p := Place.binding f.act x
            (m.store.get? p).any fun h => h.targets == some [q] && out.get? p == some h
        | _ => false
    | _ => false

/-- The private continuation already has a frame while end-of-life work
is pending. Its name alone cannot tell that point from the call target. -/
private def closePhases (p : Prog) : Option Bool := do
  let l ← p.linked
  let ms := p.run l
  let name := "shared_close#1"
  let lay := layoutOf l
  let entry ← lay.entry name
  let (s, f, dest) ← ms.findSome? fun m => m.strands.findSome? fun st =>
    match st.frames, st.pending, st.resultTo with
    | [f], [.endOfLife o (some r)], some d =>
      if lay.supplied f.point == some name && r == resultPlace f.act &&
          m.store.get? r == some (.owned (.agg false 0 .nil)) &&
          m.store.get? ⟨.state o, []⟩ == some (.owned (codeV 5)) then some (st.id, f, d)
      else none
    | _, _, _ => none
  let result := (Held.owned (codeV 5)).received
  return !s.isEmpty && f.dests.isEmpty && entry != f.point && lay.supplied entry == some name &&
    (ms.any fun m => (readyOf m).any fun (i, g) => i == s && g.act == f.act && g.point == entry) &&
    (ms.any fun m => (readyOf m).any fun (i, g) =>
      i == s && g.act == f.act && g.point == f.point && m.store.get? (resultPlace f.act) == some result) &&
    (ms.any fun m => m.strands.any fun st => st.id == s && st.completed && st.result == some result) &&
    ms.any fun m => m.store.get? dest == some result

#guard (forms.find? (·.what == "a started close")).bind closePhases == some true

end CalleeNames
