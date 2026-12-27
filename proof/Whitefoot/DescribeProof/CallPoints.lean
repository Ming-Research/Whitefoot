import Whitefoot.DescribeProof.EntryCalls

/-!
# A row that waits for a call has a continuation (part L8, #1992)

A row of an accepted source goes on only after a call returns, where it ends in
the call of a function, in a call of the host or in the join of a started call.
The symbolic code has a continuation from such a row's point (`row_passes`), so
an activation that left the point goes on by it.

A call's edge is the one that evaluates its arguments
(`EntryCalls.row_begins`). A row joins a started call only at a join's phase,
where each edge has the started call (`symEdges_joined`), and an edge with a
call has a continuation (`edge_continues`).
-/

namespace Kernel.DescribeProof.EntryCalls

open CallEdges _root_.Kernel.DescribeProof.Formed

section Joined

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {pt : SourcePt}

set_option maxHeartbeats 4000000 in
/-- Each edge at a join's phase has the call it joins. -/
theorem stmtEdges_joined {s : Tree} {rd : ActReads σ} {fuel : Nat} (five : pt.phase = 5) :
    ∀ ed ∈ stmtEdges prm sp src f pt s rd fuel, ed.call ≠ none := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding
    form i moved fields apart values
  have hNil : ∀ ed ∈ ([] : List (SymEdge σ)), ed.call ≠ none := fun _ h => by cases h
  have hJoins : ∀ (k : Nat) q acts c owns, ∀ ed ∈ edge k q acts (some c) owns, ed.call ≠ none := by
    intro k q acts c owns ed mem
    simp only [edge, mkEdge] at mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    exact Option.some_ne_none _
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding
  rw [ite_eq_right (show ¬ leavePhase 0 ≤ pt.phase by rw [five]; decide)]
  split
  all_goals first
    | with_reducible exact hNil
    | (exfalso
       omega)
    | (repeat' first
         | with_reducible exact hNil
         | with_reducible exact hJoins _ _ _ _ _
         | split
         | dsimp only)

theorem symEdges_joined {s0 : Tree} (stands : stmtAt f.body pt.pos = some s0) (five : pt.phase = 5) :
    ∀ ed ∈ symEdgesOf prm sp src f pt, ed.call ≠ none := by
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

end Joined

section Chain

variable {σ : StateSetting}

theorem passChain_keeps (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String)
    (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt))
    {x : SPt × Into σ SPt} (h : x ∈ pts) : x ∈ (passChain f inv base label start passed j pts).1 := by
  obtain ⟨new, list, _⟩ := passChain_facts f inv base label passed start j pts
  rw [list]
  exact List.mem_append_left _ h

/-- An edge with a call begins its chain at the call's continuation. -/
theorem chainOf_continues (f : SourceFn) (inv : SPos → Option LocalInvariant) {e : SymEdge σ} {c : SymCall σ}
    (called : e.call = some c) :
    ∃ after, (e.callPoint, Into.continuation (SPt.of e.src) e.acts c.info after) ∈ (chainOf f inv e).2.1 := by
  unfold chainOf
  rw [called]
  exact ⟨_, passChain_keeps _ _ _ _ _ _ _ _ List.mem_cons_self⟩

/-- So does one that ends its activation. -/
theorem exitPoints_continues {e : SymEdge σ} {c : SymCall σ} (called : e.call = some c) (ends : e.exit.isSome = true) :
    ∃ y, e.exitPoints = some y ∧
      (e.callPoint, Into.continuation (SPt.of e.src) e.acts c.info []) ∈ y.1 := by
  obtain ⟨x, exit⟩ := Option.isSome_iff_exists.1 ends
  unfold SymEdge.exitPoints
  rw [exit]
  refine ⟨_, rfl, ?_⟩
  simp only [called]
  exact List.mem_cons_self

end Chain

section Source

variable {R : Reader} {src : SourceProgram}

/-- The code has a continuation from the point of each reached edge with a
call. -/
theorem edge_continues (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {e : SymEdge (R.setting src)}
    (h : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f ∨
      e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f) (has : e.call ≠ none) :
    PassesCall (R.symbolic src) (SPt.of e.src) := by
  obtain ⟨c, called⟩ := Option.isSome_iff_exists.1 (Option.isSome_iff_ne_none.2 has)
  obtain ⟨settled, sig, entry, table, _⟩ := part_built R src reads f hf
  suffices listed : ∃ after, (e.callPoint, Into.continuation (SPt.of e.src) e.acts c.info after) ∈
      (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).table by
    obtain ⟨after, listed⟩ := listed
    refine ⟨e.callPoint, e.acts, c.info, after, into_entry (table_nodup R src reads) ?_⟩
    rw [symbolic_table]
    exact List.mem_flatMap.2 ⟨f, hf, table ▸ listed⟩
  rw [buildFn_table _ _ _ f settled entry]
  rcases h with h | h
  · obtain ⟨after, mem⟩ := chainOf_continues f ((R.stateParams src).localInvariant f) called
    exact ⟨after, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨e, h, rfl⟩, mem⟩))))⟩
  · have ends : e.exit.isSome = true := by
      have mem := (List.mem_filter.1 h).1
      rw [fnEdges_eq] at mem
      exact (List.mem_filter.1 mem).2
    obtain ⟨y, points, mem⟩ := exitPoints_continues called ends
    exact ⟨[], List.mem_append_right _ (List.mem_flatMap.2 ⟨y, List.mem_filterMap.2 ⟨e, h, points⟩, mem⟩)⟩

theorem Gives.passes {p entry : SourcePt} (h : Gives R src p false entry) : PassesCall (R.symbolic src) (SPt.of p) := by
  obtain ⟨_, _, _, before, info, _, _, _, ⟨_, q, after, into⟩ | ⟨no, _⟩⟩ := h
  · exact ⟨q, before, info, after, into⟩
  · cases no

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
    exact (placed_given accepts reads caller hf named stands enters placed).passes
  | host fn args waits dest writes next =>
    obtain ⟨e, enters, placed⟩ := fired
    exact (placed_given accepts reads caller hf named stands (enters p) placed).passes
  | joinOne dest next =>
    obtain ⟨g, hg, _, s1, stands', e0, he0, at0⟩ := Formed.point_edge accepts reads caller state
    rw [← at0] at stands' fired
    have passes := edge_continues reads hg he0 (symEdges_joined stands' fired _ (edge_from he0).1)
    rw [at0] at passes
    exact passes
  | _ => exact True.intro

end Source

end Kernel.DescribeProof.EntryCalls
