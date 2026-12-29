import Whitefoot.DescribeProof.InPlaceSteps
import Whitefoot.DescribeProof.Forms.Routes
import Whitefoot.DescribeProof.StartedCalls
import Whitefoot.StateProof.MeasuresBack

/-!
# The exit of a row that calls an operation (#2192)

A call on an exit edge has two transfers. The first stops at the
operation result. The second takes the remaining acts to the exit,
including the construction of a propagated failure when present.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof
open _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st : State (R.setting src)} {inputs : SValuation → Prop}

theorem operation_exit (h : Here R src m prior s f strand fn s0 st inputs)
    (accepts : R.Accepts src) (reads : R.Reads src)
    {e : SymEdge (R.setting src)} {x : SymExit} {c : SymCall (R.setting src)}
    (mem : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (leaves : e.exit = some x) (called : e.call = some c) :
    SymCode.into (R.symbolic src) e.callPoint = .continuation (SPt.of f.point) e.acts c.info [] ∧
    ∃ y ∈ (R.symbolic src).exits, { y.point with tag := "" } = SPt.of f.point ∧ y.value = x.value ∧
      SymCode.into (R.symbolic src) y.point = .step e.callPoint c.after := by
  obtain ⟨hf, source, listed, live⟩ := edge_reached accepts reads h.caller h.state h.fn_ mem
  have ending : e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) fn := by
    refine List.mem_filter.2 ⟨?_, live⟩
    rw [fnEdges_eq]
    exact List.mem_filter.2 ⟨listed, by rw [leaves]; rfl⟩
  let y : ExitPoint (R.setting src) :=
    { point := { SPt.of e.src with tag := s!"exit {e.k}" }, value := x.value, info := x.info,
      arrive := e.arrive none }
  let steps : List (SPt × Into (R.setting src) SPt) :=
    [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info []), (y.point, .step e.callPoint c.after)]
  have made : e.exitPoints = some (steps, y) := by
    unfold SymEdge.exitPoints
    rw [leaves, called]
    rfl
  have into : ∀ p i, (p, i) ∈ steps → SymCode.into (R.symbolic src) p = i := by
    intro p i step
    refine into_entry (table_nodup R src reads) ?_
    rw [symbolic_table]
    refine List.mem_flatMap.2 ⟨fn, hf, ?_⟩
    show _ ∈ (partOf R src fn).table
    obtain ⟨settled, sig, entry, table, _⟩ := part_built R src reads fn hf
    rw [table, buildFn_table _ _ _ fn settled entry]
    exact List.mem_append_right _
      (List.mem_flatMap.2 ⟨_, List.mem_filterMap.2 ⟨e, ending, made⟩, step⟩)
  rw [← source]
  refine ⟨into _ _ List.mem_cons_self, y, ?_, ?_, rfl, into _ _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · rw [symbolic_exits]
    refine List.mem_flatMap.2 ⟨fn, hf, ?_⟩
    show _ ∈ (partOf R src fn).exits
    obtain ⟨settled, exits⟩ := part_exits R src fn
    obtain ⟨sig, entry, _⟩ := reads.entry fn hf
    rw [exits]
    unfold buildFn
    rw [entry]
    exact List.mem_map.2 ⟨_, List.mem_filterMap.2 ⟨e, ending, made⟩, rfl⟩
  · have plain : e.src.caller = none := by rw [source]; exact h.caller
    dsimp only [y]
    rw [SPt.of_plain plain]

/-- The operation and the remaining acts share a row. The continuation
receives the prefix history, while the exit reads the whole row. -/
theorem direct_ends (h : Here R src m prior s f strand fn s0 st inputs)
    (laws : StateLaws (R.setting src)) (accepts : R.Accepts src) (reads : R.Reads src)
    {store : Store} {events own : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs))
    {e : SymEdge (R.setting src)} {x : SymExit} {c : SymCall (R.setting src)}
    (mem : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (leaves : e.exit = some x) (called : e.call = some c)
    {a1 last : ArrivalAt (R.setting src)} {args out : SValuation → Prop} {targs : List String} {r : Owned}
    (taken : ActsTaken (R.setting src) st e.acts (R.reading src m prior s f) a1 inputs args)
    (op : CalledInPlace R src m s f c.info.callee targs a1.store own r)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (held : result.held = .owned r)
    {state : State (R.setting src)} (atCall : R.stateAt src e.callPoint = some state)
    (wf : state.WellFormed = true) (formed : state.actsFormed c.after = true) :
    let a2 := { a1 with history := R.history src (m.afterRow s a1.store own).trace }
    ResultGiven R src c.info a1 a2 params result →
    (∀ v, args v → CoversUnder (R.setting src) (st.applyAll e.acts) a1 v →
      CallReturned (R.setting src) (st.applyAll e.acts) c.info v a1 a2 params result ∧
      ReturnArgs (R.setting src) (st.applyAll e.acts) c.info v params) →
    ActsTaken (R.setting src) state c.after a2 last (FromCall (st.applyAll e.acts) c.info a1 a2 (.owned r) args) out →
    R.EndReads src f.act f.point.fn last (R.reading src m prior s f) (m.afterRow s store events) →
    (∀ v, out v → CoversUnder (R.setting src) (state.applyAll c.after) last v →
      contentIn (evalAll (R.setting src) v (state.applyAll c.after)) ((state.applyAll c.after).canon x.value) =
        some (.owned (packResults rs))) →
    R.EndsAt src m prior s f rs (m.afterRow s store events) := by
  intro a2 given returned suffix kept value
  obtain ⟨into, y, there, point, same, step⟩ := operation_exit h accepts reads mem leaves called
  refine ⟨y, there, point, last, out, .inr ?_, kept, ?_⟩
  · refine ⟨strand, store, events, h.ready, h.at_, row, rfl, inputs, e.callPoint, e.acts, c.info,
      st, a1, args, targs, own, r, h.traced, into, h.state, taken, op, op.first h.at_ row, ?_,
      c.after, state, step, atCall, suffix⟩
    refine .mk _ _ _ [] _ _ _ _ _ _ _ _ _ params result into h.state taken returned
      given.typed given.posts given.invariants ?_
    rw [held]
    exact .nil _ _ _
  · intro final atExit v holds covers
    have made := state_made (Formed.ordered R src accepts reads) atExit
    rw [step] at made
    have made : ((R.stateAt src e.callPoint).map (·.applyAll c.after)).map State.readMeasures = some final := made
    rw [atCall] at made
    obtain rfl : (state.applyAll c.after).readMeasures = final := Option.some.inj made
    rw [same]
    have good := (StateProof.Identities.acts_ok laws c.after state wf formed).2
    exact (Grows.measures laws good).holds (fun _ _ => rfl)
      (value v holds (StateProof.Extend.measured_covers laws good covers))

end Kernel.DescribeProof.InPlaceCalls
