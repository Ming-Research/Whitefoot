module

public import Whitefoot.DescribeProof.EntryCalls
public import Whitefoot.DescribeProof.TransferRows

/-!
# A row that waits for a call has a continuation (part L8, #1992)

A row of an accepted source goes on only after a call returns, where it ends in
the call of a function, in a call of the host or in the join of a started call.
The symbolic code has a continuation from such a row's point (`row_passes`), so
an activation that left the point goes on by it.

A call's edge is the one that evaluates its arguments
(`EntryCalls.row_begins`). A row joins a started call only at a join's phase,
where each edge has the started call (`symEdges_joined`), and an edge with a
call has a continuation (`Formed.edge_into`).
-/

@[expose] public section


namespace Kernel.DescribeProof.EntryCalls

open CallEdges _root_.Kernel.DescribeProof.Formed

section Joined

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {pt : SourcePt}

set_option maxHeartbeats 4000000 in
/-- Each join edge has the call it joins. Its arguments were evaluated at launch. -/
theorem stmtEdges_joined {s : Tree} {rd : ActReads σ} {fuel : Nat} (five : pt.phase = 5) :
    ∀ ed ∈ stmtEdges prm sp src f pt s rd fuel, ed.call ≠ none ∧ ed.acts = [] := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hNil : ∀ ed ∈ ([] : List (SymEdge σ)), ed.call ≠ none ∧ ed.acts = [] := fun _ h => by cases h
  have hJoins : ∀ (k : Nat) q c owns, ∀ ed ∈ edge k q [] (some c) owns, ed.call ≠ none ∧ ed.acts = [] := by
    intro k q c owns ed mem
    simp only [edge, mkEdge] at mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    exact ⟨Option.some_ne_none _, rfl⟩
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  rw [ite_eq_right (show ¬ leavePhase 0 ≤ pt.phase by rw [five]; decide)]
  split
  all_goals first
    | with_reducible exact hNil
    | (exfalso
       omega)
    | (repeat' first
         | with_reducible exact hNil
         | with_reducible exact hJoins _ _ _ _
         | split
         | dsimp only)

theorem symEdges_joined {s0 : Tree} (stands : stmtAt f.body pt.pos = some s0) (five : pt.phase = 5) :
    ∀ ed ∈ symEdgesOf prm sp src f pt, ed.call ≠ none ∧ ed.acts = [] := by
  intro ed h
  have stage : listStage? prm src f.name s0.stmt pt.phase = none := by
    unfold listStage?
    dsimp only
    repeat' first
      | with_reducible rfl
      | (exfalso
         omega)
      | split
  unfold symEdgesOf at h
  simp only [stands, stage] at h
  cases moved : partMove? (scopeAt f pt.pos) s0.stmt with
  | none =>
    simp only [moved] at h
    exact stmtEdges_joined five ed h
  | some m =>
    simp only [moved] at h
    split at h
    · rename_i zero
      have zero := eq_of_beq zero
      omega
    · split at h
      · rename_i eleven
        have eleven := eq_of_beq eleven
        rw [five] at eleven
        exact absurd eleven (by decide)
      · exact stmtEdges_joined five ed h

set_option maxHeartbeats 4000000 in
/-- Each edge past the join of the function's calls has the call its row
transfers to. -/
theorem stmtEdges_ended {s : Tree} {rd : ActReads σ} {fuel : Nat} (joined : pt.phase = 16) :
    ∀ ed ∈ stmtEdges prm sp src f pt s rd fuel, ed.call ≠ none := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hNil : ∀ ed ∈ ([] : List (SymEdge σ)), ed.call ≠ none := fun _ h => by cases h
  have hCall : ∀ (k : Nat) (dc : DeclaredCall σ) after, dc.endsRow = true →
      ∀ ed ∈ returningCall k dc after, ed.call ≠ none := by
    intro k dc after ends ed mem
    simp only [returningCall, ends, Bool.true_or, ↓reduceIte] at mem
    split at mem
    · simp only [ending] at mem
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
      exact Option.some_ne_none _
    · cases mem
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  rw [ite_eq_right (show ¬ leavePhase 0 ≤ pt.phase by rw [joined]; decide)]
  split
  all_goals first
    | with_reducible exact hNil
    | (exfalso
       omega)
    | (repeat' first
         | with_reducible exact hNil
         | with_reducible exact hCall _ _ _ (declared_tail_ends (by assumption))
         | split
         | dsimp only)

theorem symEdges_ended {s0 : Tree} (stands : stmtAt f.body pt.pos = some s0) (joined : pt.phase = 16) :
    ∀ ed ∈ symEdgesOf prm sp src f pt, ed.call ≠ none := by
  intro ed h
  unfold symEdgesOf at h
  simp only [stands, stage_joined joined] at h
  cases moved : partMove? (scopeAt f pt.pos) s0.stmt with
  | none =>
    simp only [moved] at h
    exact stmtEdges_ended joined ed h
  | some m =>
    simp only [moved] at h
    split at h
    · rename_i zero
      have zero := eq_of_beq zero
      omega
    · split at h
      · rename_i eleven
        have eleven := eq_of_beq eleven
        rw [joined] at eleven
        exact absurd eleven (by decide)
      · exact stmtEdges_ended joined ed h

end Joined

section Source

variable {R : Reader} {src : SourceProgram}

/-- The code has a continuation from the point of each reached edge with a
call. -/
theorem edge_continues (accepts : R.Accepts src) (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {e : SymEdge (R.setting src)}
    (h : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f ∨
      e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f) (has : e.call ≠ none) :
    PassesCall (R.symbolic src) (SPt.of e.src) := by
  obtain ⟨c, called⟩ := Option.isSome_iff_exists.1 (Option.isSome_iff_ne_none.2 has)
  obtain ⟨q, after, into, _⟩ := edge_into accepts reads hf h called
  exact ⟨q, e.acts, c.info, after, into⟩

theorem Gives.passes {p : SourcePt} {name : String} (h : Gives R src p false name) :
    PassesCall (R.symbolic src) (SPt.of p) := by
  obtain ⟨before, info, _, _, _, ⟨_, q, after, into⟩ | ⟨no, _⟩⟩ := h
  · exact ⟨q, before, info, after, into⟩
  · cases no

/-- A point past the join of its function's calls that has a state has a
continuation: the exit of its transfer. -/
theorem transfer_passes (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st) (joined : p.phase = 16) :
    PassesCall (R.symbolic src) (SPt.of p) := by
  obtain ⟨g, hg, _, s1, stands, e0, he0, at0⟩ := point_edge accepts reads caller state
  rw [← at0] at stands joined
  have passes := edge_continues accepts reads hg he0 (symEdges_ended stands joined _ (edge_from he0).1)
  rw [at0] at passes
  exact passes

/-- Where a row of an accepted source, at a point the program reaches, ends in a
call, in a call of the host or in the join of a started call, the symbolic code
has a continuation from the point. -/
theorem row_passes (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st) {act : ActId} {reach : StrandReach}
    {store store' : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (sourceRowOf (R.params src) (R.source src) posInfo p act) store [] = .ok store' events ctl) :
    match ctl with
    | .call .. | .host .. | .joinOne .. => PassesCall (R.symbolic src) (SPt.of p)
    | _ => True := by
  obtain ⟨f, hf, named, s0, stands, fired⟩ := row_fired accepts reads caller state ran
  cases ctl with
  | call entry args dests resume =>
    obtain ⟨e, enters, placed⟩ := fired
    obtain ⟨name, names, _⟩ := enters.names
    exact (placed_given accepts reads caller state hf named stands names (placed.imp id (⟨rfl, ·⟩))
      fun _ _ _ => enters.plain).passes
  | host fn args waits dest writes next =>
    obtain ⟨e, calls, placed⟩ := fired
    obtain ⟨name, names⟩ := calls.names
    exact (placed_given accepts reads caller state hf named stands names (placed.imp id (⟨rfl, ·⟩))
      fun _ _ _ => calls.plain).passes
  | joinOne dest next =>
    obtain ⟨g, hg, _, s1, stands', e0, he0, at0⟩ := point_edge accepts reads caller state
    rw [← at0] at stands' fired
    have passes := edge_continues accepts reads hg he0 (symEdges_joined stands' fired _ (edge_from he0).1).1
    rw [at0] at passes
    exact passes
  | _ => exact True.intro

end Source

end Kernel.DescribeProof.EntryCalls
