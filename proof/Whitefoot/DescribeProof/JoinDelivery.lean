import Whitefoot.DescribeProof.BindingRows
import Whitefoot.DescribeProof.JoinArguments
import Whitefoot.DescribeProof.JoinDeclaration

/-!
# Delivering the value of a started call (part L8, #2187)

The step that resumes the caller writes the value of the child's last
return. That same return supplies the frame for its guarantees. The only
act on the continuation is the declaration of the result, even when
another join at the same site follows immediately.
-/

namespace Kernel.DescribeProof

open FormsProof StrandLocal Arrivals _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The placement conclusion of `OthersKeep.placed` (#2021) at a ready
frame. A root in this activation, or one that holds a reference, is
placed at its own binding. -/
def PlacedAtRow (R : Reader) (src : SourceProgram) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → ∀ state, R.stateAt src (SPt.of f.point) = some state → ∀ r ∈ state.roots, ∀ p,
    (R.reading src m prior s f).place r.1 = some p →
      (∃ x, p.root = .binding f.readAct x) ∨ (∃ v, m.store.get? p = some v ∧ v.targets.isNone = false) →
      p = Place.binding f.readAct r.1

/-- At a ready row, even a reference known valid only from the trace
can select states only of objects the strand holds. -/
theorem ready_held (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    {s : StrandId} {g : Frame SourcePt} {strand : Strand SourcePt}
    (ready : Ready m s g) (running : m.strand? s = some strand) (x : String) (v : Held)
    (there : m.store.get? (Place.binding g.readAct x) = some v)
    (valid : refValid m.trace (.binding g.readAct x) = true) :
    ∀ q ∈ v.places, ExitFacts.stateHeld strand.holding q.root := by
  rw [Others.read_ready h free reach ready] at there valid
  have own := ready_own h free reach ready
  obtain ⟨live, st, found, _, pending, mode, stack⟩ := ready
  obtain rfl := Option.some.inj (found.symm.trans running)
  exact BoundStates.running (R := w.realized src env start received) (f := g) (name := x)
    (Others.owned_reached h free reach).1 ⟨reach, live, found, pending, mode, stack⟩ own there valid

/-- The roots placed at this row are readable by the caller by
`OthersKeep.apart`. For the places a reference selects, stack order
gives accessibility and the binding history gives the held objects. -/
theorem join_places (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (keep : OthersKeep R src env m prior) {s : StrandId} {g : Frame SourcePt} {strand : Strand SourcePt}
    (ready : Ready m s g) (running : m.strand? s = some strand)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of g.point) = some st)
    {root : String}
    (locate : PlacedAtRow R src m prior) :
    JoinPlaces R src m prior s g (Readable s strand.holding) st root := by
  have locates := locate s g ready st state
  have reach := newest_reached so.execution
  have mine : g.readAct.1 = s := by
    rw [Others.read_ready h free reach ready]
    exact ready_own h free reach ready
  have held := ready_held h free reach ready running
  obtain ⟨_, st', found, _, _, _, callers, frames⟩ := ready
  rw [show st' = strand from Option.some.inj (found.symm.trans running)] at frames
  have within := stores_within h free so.execution
  have placed := placed_readable (R := R) (src := src) (s := s) (f := g) (state := st)
    (holding := strand.holding) within mine fun o no => keep.apart s g strand callers o running frames no st state
  have logged := ExitHistory.recordedAt (Others.owned_reached h free reach).1
  refine ⟨?_, placed, placed_refs logged (SameOn.refl m.store) placed ?_, ?_⟩
  · intro new r mem p loc
    refine FormalsApart.apart_of_root fun eq => ?_
    rw [locates r mem p loc (.inl ⟨root, eq⟩)] at eq
    exact new r mem (Root.binding.inj eq).2
  · intro r mem p loc v get ref
    exact locates r mem p loc (.inr ⟨v, get, ref⟩)
  · intro x v there valid q mem
    exact readable_of_accessible mine q.root (within m List.mem_cons_self g.readAct x v there q mem)
      (held x v there valid q mem)

/-- To continue after a join it suffices to take the one declaration at
the store and history left by the wait. -/
theorem join_goes_on (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (calls : ∀ n later, (n :: later) <:+ prior → CallsTake R src env start n later)
    (starts : ∀ caller e callee args, startedCall? (R.params src) (R.source src) caller e = some (callee, args) →
      (R.setting src).rowOp callee = none)
    (joins : JoinReachesStart R src env start m prior) (gives : JoinGives R src m prior)
    (keeps : ∀ n later, (n :: later) <:+ prior → OthersKeep R src env n later)
    (places : ∀ n later, (n :: later) <:+ prior → PlacedAtRow R src n later) :
    JoinGoesOn R src m prior := by
  intro s f ready arrives made earlier g strand store events dest next row _
  obtain ⟨closed, storedAtRow, noEvents, phases, fn, hf, e, live, source, dst, acts, _, c, x, ver, st, inputs,
    called, target, after, at_, follows, caller, rd, fuel, expr, launch, name, site, args, read⟩ :=
    JoinEdges.join_arguments (f := f) h covered free so row
  subst store events dest
  obtain ⟨moment, nextEq, t, under, n, later, k, rs, atEnd, child, ends, alone, to_, z, waiting, y, step,
    pend, mode, frames, holds, found, place, value, same, waited⟩ := joined_at h free so.execution ready arrives row
  subst nextEq
  obtain ⟨_, refs, actuals, started⟩ := JoinStore.declared read
  have body := starts caller expr c.info.callee actuals started
  obtain ⟨params, kept⟩ := JoinStore.kept h covered free so calls joins ready arrives row at_ body read child ends alone to_
  let a := R.reading src made earlier s g
  let result : RootEntry (R.setting src).toRelSetting :=
    ⟨c.info.contract.result, .binding g.readAct c.info.contract.result, .owned (packResults rs), c.info.resultTy⟩
  have given := gives s f ready arrives made earlier g strand made.store [] _ f.point row
    e.callPoint [] c.info c.after st inputs a inputs at_ a params result atEnd t under n later k rs kept
  refine ⟨closed, e.callPoint, [], c.info, c.after, st, inputs, a, inputs, at_, a, params, result,
    atEnd, t, under, n, later, k, rs, kept, ?_⟩
  have quiet : (made.afterRow s made.store []).trace = made.trace := by
    rw [afterRow_events]
    unfold Machine.emit
    split <;> simp
  rw [quiet] at waited
  obtain ⟨stored, write⟩ := join_writes step pend mode frames holds found place value same waited
  have decl := at_
  rw [after] at decl
  have reach := newest_reached so.execution
  have logged := ExitHistory.recordedAt (Others.owned_reached h free reach).1
  have mine : g.readAct.1 = s := by
    rw [row.own, Others.read_ready h free reach ready]
    exact ready_own h free reach ready
  obtain ⟨b, out, taken, alike, landed⟩ := join_declaration (prior := prior) h.accepts h.reads known h.validity
    logged row.own mine decl follows refs body given.typed kept.returned stored write
    (Others.ready_plain h free reach ready) phases
    (join_places h free (soFar_before so row.before) (keeps _ _ row.before) row.ready row.running at_.state
      (places _ _ row.before))
  have walk : walkLeaves e c.after = ([], c.after) := by rw [after]; rfl
  have way := call_way h free known parts so.execution ready arrives row closed moment hf live source dst called
    (st := st) (inputs := inputs) (args := inputs) (a1 := a) (a2 := a) (b := b) (out := out) (result := result)
  rw [acts, walk] at way
  rw [after] at way ⊢
  exact way decl kept.same taken alike landed

end Kernel.DescribeProof
