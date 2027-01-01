import Whitefoot.OwnLiterals
import Whitefoot.PremiseWalk
import Whitefoot.SafetyProof.JointInduction
import Whitefoot.WalkRealizes
import Fixtures.SecondCaseStarts

/-!
# The machines of the second program

`quietB` is what one machine of the second program shows of its strands: they
read no environment, hold no object, are no member and are in no statement.
`rowB` is what the row of a running frame does at its node. None of it speaks of a state, of an answer or of a race. `Passed` carries it to
each machine an execution under any environment passes, the host's termination
included, and `Passed.race` gives what the absence of a race rests on.
-/

namespace SecondCaseRuns.LoweredWalk
open Kernel OwnFixture JointInduction

/-- The analysis's states on entry to the nodes of each function, as a
literal, so that the walk analyzes no body at a machine. -/
def insList : List (List (Option (AState String))) :=
  lit% secondCaseProg.zipIdx.map fun e => (analyzeBody secondCaseCells (secondCasePr e.2) e.1).pass.ins

def ins (fn : Nat) (_ : Body String) : List (Option (AState String)) := (insList[fn]?).getD []

theorem insList_eq : insList =
    secondCaseProg.zipIdx.map fun e => (analyzeBody secondCaseCells (secondCasePr e.2) e.1).pass.ins := by
  decide +kernel

theorem ins_eq (fn : Nat) (b : Body String) (h : secondCaseProg[fn]? = some b) :
    ins fn b = (analyzeBody secondCaseCells (secondCasePr fn) b).pass.ins := by
  unfold ins
  rw [insList_eq, List.getElem?_map, List.getElem?_zipIdx, h]
  simp

/-- Only the generated bound is used. Check the shape of the translation
before using its decision, since a general obligation can also be scoped. -/
def isBound : Obligation → Bool
  | .entails [] (.rel (.cmp .lt l r)) => Term.beq l (.name "i") && Term.beq r (.lit 64 false 4)
  | _ => false

/-- The second transcription neither begins nor waits at a statement. -/
def noStatement (m : M) (st : Strand Pt) : Bool :=
  (beginCapture secondCaseLowered m st).isNone && match st.mode with
    | .atomic .. => false
    | _ => true

/-- And no close of it waits to receive a state. -/
def noDelivery (st : Strand Pt) : Bool :=
  match st.pending with
  | .endOfLife _ (some _) :: _ => false
  | _ => true

/-- Test exactly the frame shape in RunningFrame, including its pending
list. The test also applies to nodes with no ownership question. -/
def runningAll (m : M) (test : Strand Pt → F → Bool) : Bool :=
  m.ended.isSome || m.strands.all fun s =>
    match s.pending, s.mode, s.frames with
    | [], .run, f :: _ => test s f
    | _, _, _ => true

theorem runningAll_at {env : Env} {m : M} {s : StrandId} {strand : Strand Pt} {f : F}
    {test : Strand Pt → F → Bool} (ok : runningAll m test = true)
    (run : RunningFrame secondCaseLowered env m s strand f) : test strand f = true := by
  obtain ⟨_, hend, hst, hpend, hmode, rest, hframes⟩ := run
  have hf : m.strands.find? (·.id == s) = some strand := hst
  unfold runningAll at ok
  rw [hend] at ok
  have h := List.all_eq_true.mp (Bool.or_eq_true_iff.mp ok |>.resolve_left (by decide))
    strand (List.mem_of_find?_eq_some hf)
  rw [hpend, hmode, hframes] at h
  exact h

/-- No strand of the machine reads the environment, is a member or in a
statement, or waits with a captured offset, there is no object, and no handle is held. -/
def quietB (m : M) : Bool :=
  envFree secondCaseLowered m && (m.record && (m.members.isEmpty && (m.objects.isEmpty &&
    (readsNoInput secondCaseLowered m && (rowsStayLocalAt secondCaseLowered inputs m &&
      (copyNamesAt secondCaseLowered m && (statementObjectsLiveB m && (handlesLiveB m &&
        m.strands.all fun s => noStatement m s &&
          (noDelivery s && s.frames.tail.all fun f => (captures m f).isEmpty)))))))))

/-- What the row of a running frame does at its node. -/
def rowB (m : M) (s : Strand Pt) (f : F) : Bool :=
  frameRealizedB secondCaseLowered secondCaseCells secondCaseProg secondCasePr { node := some } (valuation m f)
    ins m s f && (noCreation (rowResult m s f) &&
      (frameFactsB secondCaseLowered secondCaseCells secondCaseProg secondCasePr { node := some } ins m s f &&
        rowHandlesHeld secondCaseLowered m s f))

/-- The evidence at one machine that reads no history. -/
def nodeB (m : M) : Bool := quietB m && runningAll m (rowB m)

structure Quiet (m : M) : Prop where
  free : envFree secondCaseLowered m = true
  record : m.record = true
  members : m.members = []
  objects : m.objects = []
  input : readsNoInput secondCaseLowered m = true
  stays : rowsStayLocalAt secondCaseLowered inputs m = true
  copies : copyNamesAt secondCaseLowered m = true
  live : statementObjectsLiveB m = true
  handles : handlesLiveB m = true
  statement : ∀ st ∈ m.strands, noStatement m st = true
  delivery : ∀ st ∈ m.strands, noDelivery st = true
  waiting : ∀ st ∈ m.strands, ∀ f ∈ st.frames.tail, captures m f = []

theorem quiet_of {m : M} (h : quietB m = true) : Quiet m := by
  simp only [quietB, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun st mem => (h10 st mem).1, fun st mem => (h10 st mem).2.1,
    fun st mem => (h10 st mem).2.2⟩

theorem Quiet.mode {m : M} (q : Quiet m) {st : Strand Pt} (mem : st ∈ m.strands) {o : ObjId} {h : Atomic}
    {seen : List (Held × Nat)} {next : Pt} : st.mode ≠ .atomic o h seen next := by
  intro is
  have none := (Bool.and_eq_true_iff.1 (q.statement st mem)).2
  rw [is] at none
  cases none

/-- What an execution under `env` passes: a machine the walk reaches, or the
host's termination of one. -/
structure QuietRun (env : Env) : Prop where
  open_ : ∀ m : M, Reaches secondCaseLowered env start m → m.ended = none →
    Reaches secondCaseLowered inputs start m ∧ Quiet m
  every : ∀ m : M, Reaches secondCaseLowered env start m → ∃ x, Quiet x ∧ (m = x ∨ TerminatedFrom x m)

def RunningRows (env : Env) : Prop :=
  ∀ (m : M) s strand f, RunningFrame secondCaseLowered env m s strand f → rowB m strand f = true

structure Passed (env : Env) : Prop extends QuietRun env where
  rows : RunningRows env

theorem Passed.of_walk {α : Type} {node : M → Bool} {carry : α → M → α} {leaf : α → M → Bool} {n : Nat} {a : α}
    (walked : walk secondCaseLowered inputs node carry leaf n a start = true)
    (tests : ∀ x, node x = true → nodeB x = true) (env : Env) : Passed env := by
  have quiet : ∀ x, node x = true → quietB x = true := fun x hx => (Bool.and_eq_true_iff.1 (tests x hx)).1
  have free : ∀ x, node x = true → envFree secondCaseLowered x = true := fun x hx => (quiet_of (quiet x hx)).free
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro m reach live
    rcases reaches_empty walked free (reaches_unordered reach) with h | ⟨_, _, ht⟩
    · exact ⟨h, quiet_of (quiet m (walk_reaches walked h))⟩
    · exact absurd live (terminate_from ht).not_live
  · intro m reach
    rcases reaches_empty walked free (reaches_unordered reach) with h | ⟨x, hx, ht⟩
    · exact ⟨m, quiet_of (quiet m (walk_reaches walked h)), .inl rfl⟩
    · exact ⟨x, quiet_of (quiet x (walk_reaches walked hx)), .inr (terminate_from ht)⟩
  · intro m s strand f run
    rcases reaches_empty walked free (reaches_unordered run.1) with h | ⟨_, _, ht⟩
    · exact runningAll_at (Bool.and_eq_true_iff.1 (tests m (walk_reaches walked h))).2 run
    · exact absurd run.2.1 (terminate_from ht).not_live

namespace Passed
variable {env : Env} (passed : Passed env) {m : M}
include passed

theorem strands (reach : Reaches secondCaseLowered env start m) : ∃ x, Quiet x ∧ m.strands = x.strands := by
  obtain ⟨x, q, eq | ht⟩ := passed.every m reach
  · exact ⟨x, q, by rw [eq]⟩
  · exact ⟨x, q, ht.strands⟩

theorem members (reach : Reaches secondCaseLowered env start m) : m.members = [] := by
  obtain ⟨x, q, eq | ht⟩ := passed.every m reach
  · rw [eq, q.members]
  · rw [ht.members, q.members]

theorem objects (reach : Reaches secondCaseLowered env start m) : m.objects = [] := by
  obtain ⟨x, q, eq | ht⟩ := passed.every m reach
  · rw [eq, q.objects]
  · rw [ht.objects, q.objects]

theorem counted (reach : Reaches secondCaseLowered env start m) : HandlesCountedIn m := by
  intro o ob found
  simp [Machine.obj?, passed.objects reach] at found

/-- A step under `env` is one the walk takes. -/
theorem step {m' : M} {s : StrandId} (reach : Reaches secondCaseLowered env start m)
    (step : stepBy secondCaseLowered env m s = some m') : stepBy secondCaseLowered inputs m s = some m' :=
  stepBy_empty (readsEnv_free (passed.open_ m reach (ended_of_stepBy step)).2.free s) (stepBy_open step)

end Passed

/-! ## What the absence of a race rests on

The program has no site, so the views are empty and the one derivation proves
nothing. -/

private def judge : Judges Unit where
  separate := fun _ _ => .unproved
  obligations := fun _ => .unproved
  separateWith := fun _ _ _ => .unproved
  steps := fun _ => { form := fun _ => .ok [], derive := fun _ => .ok [] }
  basis := fun _ _ => false
  identity := fun _ _ => false
  body := fun _ _ => []
  callees := []
  next := fun _ => []
  oneWord := fun _ => false
  nodes := []
  holdsHandle := fun _ => false

private def view : Views Unit := fun _ _ => .run []

private def denotes : Denotes Unit := fun _ _ =>
  { place := fun _ _ _ => False, words := fun _ _ _ => False, found := fun _ _ _ _ => False }

theorem Passed.race {env : Env} (passed : Passed env) (m : M) (reach : Reaches secondCaseLowered env start m) :
    ∃ (Q : Type) (J : Judges Q) (V : Views Q) (den : Denotes Q), RaceInputs secondCaseLowered env J V den m := by
  refine ⟨Unit, judge, view, denotes, ?_⟩
  refine ⟨fun _ _ _ _ _ _ _ _ _ no => False.elim no, fun _ _ _ => rfl, start_values, ?_,
    ⟨fun _ _ _ _ _ _ _ _ _ no => False.elim no, fun _ _ _ _ _ _ no => False.elim no⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ mem
    rw [passed.members reach] at mem
    cases mem
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ row
    exact absurd (row_starts_nothing row) Bool.false_ne_true
  · intro _ _ _ _ _ _ _ _ _ pass _ _ _ _ _ _ mem
    rw [passed.members pass.1] at mem
    cases mem
  · intro n pass
    unfold wordCallsIn
    refine List.all_eq_true.2 fun e _ => ?_
    simp only [passed.members pass.1, List.all_nil, Bool.or_true]
    split <;> rfl
  · intro m₀ st f callers s' evs ctl taken mem mode pending frames row
    obtain ⟨reach₀, _, step, _⟩ := taken
    have q := (passed.open_ m₀ reach₀ (ended_of_stepBy step)).2
    exact rowSources_of_rowSourcesB
      (rowsStayLocalAt_row q.stays mem mode pending frames row (by simp [passed.step reach₀ step]))
      (PremisesWalked.readsInputs_ctl q.input mem frames row)
  · intro m₀ m₁ st k dest writes next reach₀ step _ found mode
    have q := (passed.open_ m₀ reach₀ (ended_of_produce step)).2
    have h := List.all_eq_true.1 q.input st (mem_of_strand? found)
    simp [mode] at h
  · intro m₀ st _ _ _ _ _ _ _ taken mem mode
    obtain ⟨x, q, same⟩ := passed.strands taken.1
    rw [same] at mem
    exact absurd mode (q.mode mem)
  · intro m₀ st _ _ _ _ _ _ _ _ pass mem mode
    obtain ⟨x, q, same⟩ := passed.strands pass.1
    rw [same] at mem
    exact absurd mode (q.mode mem)
  · intro m₀ st f callers s' evs ctl taken mem mode pending frames row
    obtain ⟨reach₀, _, step, _⟩ := taken
    have q := (passed.open_ m₀ reach₀ (ended_of_stepBy step)).2
    exact rowHandles_of_rowSourcesB _
      (rowsStayLocalAt_row q.stays mem mode pending frames row (by simp [passed.step reach₀ step]))
  · intro m₀ st _ _ _ _ _ _ _ _ taken mem mode
    obtain ⟨x, q, same⟩ := passed.strands taken.1
    rw [same] at mem
    exact absurd mode (q.mode mem)
  · intro _ _ _ _ _ _ _ _ _ pass _ _ _ _ _ _ mem
    rw [passed.members pass.1] at mem
    cases mem
  · intro n y taken
    obtain ⟨reach₀, _, step, _⟩ := taken
    exact copyNamesApart_of_copyNamesAt (passed.open_ n reach₀ (ended_of_stepBy step)).2.copies y

end SecondCaseRuns.LoweredWalk
