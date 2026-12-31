module

public import Whitefoot.DescribeProof.CalleeEnds.TraceSteps
public import Whitefoot.DescribeProof.CalleeEnds.Statements

/-!
# Inputs of the phases that finish a return (part L8, #2189)

Reachability supplies a predecessor for the list packing phase. For the
later phases we need more: every input in the code comes from the same
statement, including the input selected when several edges join.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open RootTypes

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ}
  {src : Source} {f : SourceFn} {pt : SourcePt} {s : Tree}

theorem packed_length (live : pt ∈ reachable (entryOf f) (fnEdges prm sp src f).2)
    (stands : stmtAt f.body pt.pos = some s) (pack : pt.phase = 17) :
    2 ≤ (s.stmt.kids.filter (·.prod == "expr")).length := by
  rcases Formed.reachable_from _ _ _ pt live with h | ⟨y, hy, mem⟩
  · cases List.mem_singleton.1 h
    rw [Formed.entry_phase] at pack
    cases pack
  · obtain ⟨e, he, eq⟩ := List.mem_map.1 mem
    cases eq
    have incoming : e ∈ Formed.liveEdges prm sp src f := List.mem_filter.2 ⟨he, List.contains_iff_mem.2 hy⟩
    obtain ⟨mem, none_⟩ := Formed.live_edge incoming
    exact (symEdges_land prm sp src e (Formed.edge_at prm sp src f mem).1 none_).packing pack s stands

theorem reached_state {R : Reader} {program : SourceProgram} (accepts : R.Accepts program)
    (reads : R.Reads program) (hf : f ∈ (R.source program).fns)
    (live : pt ∈ reachable (entryOf f) (fnEdges (R.params program) (R.stateParams program) (R.source program) f).2) :
    ∃ st, stateAt (R.symbolic program) (R.derives program) (SPt.of pt) = some st := by
  apply Formed.entered_stated R program accepts (m := pt)
  rcases Formed.reachable_from _ _ _ pt live with h | ⟨y, hy, mem⟩
  · exact .inl (List.mem_map.2 ⟨f, hf, (List.mem_singleton.1 h).symm⟩)
  · obtain ⟨e, he, eq⟩ := List.mem_map.1 mem
    cases eq
    obtain ⟨settled, sig, entry, _, arrivals⟩ := Formed.part_built R program reads f hf
    obtain ⟨a, ha, eq⟩ := Formed.buildFn_arrivals (R.params program) (R.stateParams program)
      (R.source program) f settled entry e (List.mem_filter.2 ⟨he, List.contains_iff_mem.2 hy⟩)
    refine .inr (List.mem_map.2 ⟨a, ?_, by rw [eq]⟩)
    rw [Formed.symbolic_arrivals]
    exact List.mem_flatMap.2 ⟨f, hf, arrivals ▸ ha⟩

def FinishingAt (s : Tree) (phase : Nat) : Prop :=
  Finishing phase ∨ (s.stmt.prod = "return_stmt" ∧ phase = 1)

theorem no_header (stands : stmtAt f.body pt.pos = some s) (finish : FinishingAt s pt.phase) :
    Formed.entryLoop f.body pt.pos pt.phase = none := by
  have two : pt.phase ≠ 2 := by unfold FinishingAt Finishing at finish; omega
  have zero : pt.phase ≠ 0 := by unfold FinishingAt Finishing at finish; omega
  have five : pt.phase ≠ 5 := by unfold FinishingAt Finishing at finish; omega
  have loop : pt.phase = emptyBodyPhase → Formed.prodAt f.body pt.pos ≠ some "loop_stmt" := by
    intro one
    change pt.phase = 1 at one
    rcases finish with done_ | ⟨ret, _⟩
    · unfold Finishing at done_
      omega
    · simp [Formed.prodAt, stands, ret]
  unfold Formed.entryLoop
  rw [ite_eq_right (fun h => two h.1), ite_eq_right (fun h => loop h.1 h.2.1)]
  split <;> simp [zero, five]

def InputOf (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (pt : SourcePt) (p : SPt) (acts : List (Act σ)) : Prop :=
  ∃ e ∈ Formed.liveEdges prm sp src f, e.dst = pt ∧
    (p, acts) = (chainOf f (sp.localInvariant f) e).2.2.1

theorem input_position {e : SymEdge σ} (he : e ∈ Formed.liveEdges prm sp src f)
    (stands : stmtAt f.body e.dst.pos = some s) (finish : FinishingAt s e.dst.phase) :
    e.dst.pos = e.src.pos ∧ Needed (RootTypes.rowStmt f e.src.pos s) e := by
  obtain ⟨mem, none_⟩ := Formed.live_edge he
  have land := symEdges_land prm sp src e (Formed.edge_at prm sp src f mem).1 none_
  refine ⟨?_, .inr (by rw [RootTypes.rowStmt_prod]; exact finish)⟩
  rcases finish with done_ | ⟨ret, one⟩
  · exact land.finishing done_
  · rcases land.result one with loop | expr | same
    · simp [Formed.prodAt, stands, ret] at loop
    · simp [Formed.prodAt, stands, ret] at expr
    · exact same.1

theorem inputs_of_finish {settled : List (SPt × HeaderInfo)} {c : SrcCode σ}
    {derives : State σ → Obligation → Bool} {sig : EntrySig σ} {st : State σ}
    (P : RootTypes.Placed prm sp src f settled c derives) (entry : sp.entry f = some sig)
    (fn : pt.fn = f.name) (caller : pt.caller = none) (stands : stmtAt f.body pt.pos = some s)
    (finish : FinishingAt s pt.phase) (state : stateAt c derives (SPt.of pt) = some st) :
    Receives (InputOf prm sp src f pt) (SymCode.into c (SPt.of pt)) := by
  obtain ⟨i, mem⟩ := P.only _ (Formed.states_fed c derives _ _ state).1 (by rw [SPt.of_plain caller]; exact fn)
  have into : SymCode.into c (SPt.of pt) = i := P.into _ mem
  rw [into]
  rcases Formed.machine_entry prm sp src f settled entry caller mem with
    first | ⟨q, part, _, _, e, he, dst, header, _⟩ | ⟨r, joined, eq, _⟩
  · rw [first, Formed.entry_phase] at finish
    simp [FinishingAt, Finishing] at finish
  · have hd : Formed.headerOf e.passed = Formed.entryLoop f.body e.dst.pos e.dst.phase :=
      (Formed.live_arrives prm sp src f e he).1.1
    rw [dst, no_header stands finish, header] at hd
    cases hd
  · rcases joined_shape prm sp src f joined with ⟨e, he, dst, _, one⟩ | ⟨j, fk, ins, one, each, _⟩
    · rw [one] at eq
      cases eq
      obtain ⟨u, hu, to_, last⟩ := Formed.end_origin entry he
      exact ⟨u, hu, to_.trans dst, last⟩
    · rw [one] at eq
      cases eq
      intro x hx
      obtain ⟨e, he, dst, _, same⟩ := each x hx
      obtain ⟨u, hu, to_, last⟩ := Formed.end_origin entry he
      exact ⟨u, hu, to_.trans dst, same.trans last⟩

/-- Without an intervening invariant the entire suffix belongs to
the continuation. The final step has no acts left in this case. -/
theorem incoming_call {settled : List (SPt × HeaderInfo)} {c : SrcCode σ}
    {derives : State σ → Obligation → Bool} {sig : EntrySig σ}
    (P : RootTypes.Placed prm sp src f settled c derives) (entry : sp.entry f = some sig)
    {e : SymEdge σ} (he : e ∈ Formed.liveEdges prm sp src f) (passed : e.passed = [])
    {call : SymCall σ} (called : e.call = some call) :
    (chainOf f (sp.localInvariant f) e).2.2.1 = (e.callPoint, []) ∧
    SymCode.into c e.callPoint = .continuation (SPt.of e.src) e.acts call.info call.after := by
  obtain ⟨keep, plain, shape⟩ := chainOf_some f (sp.localInvariant f) e called
  have splitAfter : call.after.partition keep = ([], call.after) := by
    rw [List.partition_eq_filter_filter]
    refine Prod.ext (List.filter_eq_nil_iff.2 fun a _ => ?_) (List.filter_eq_self.2 fun a _ => ?_)
    · simp [plain a (.inr passed)]
    · simp [plain a (.inr passed)]
  rw [splitAfter, passed] at shape
  refine ⟨by rw [shape]; rfl, ?_⟩
  apply P.into (e.callPoint, .continuation (SPt.of e.src) e.acts call.info call.after)
  rw [Formed.buildFn_table prm sp src f settled entry]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
  unfold Formed.fnPointsOnEdges EdgeLayout.chainPoints
  refine List.mem_filterMap.2 ⟨(e.callPoint, .continuation (SPt.of e.src) e.acts call.info call.after), ?_, rfl⟩
  refine List.mem_flatMap.2 ⟨chainOf f (sp.localInvariant f) e, List.mem_map.2 ⟨e, he, rfl⟩, ?_⟩
  rw [shape]
  exact List.mem_cons_self

/-- Both the final edge and each earlier edge on the return path
start at a reached row. Its state supplies the row typing evidence. -/
theorem edge_delivery {R : Reader} {program : SourceProgram}
    (accepts : R.Accepts program) (reads : R.Reads program) (laws : StateLaws (R.setting program))
    (hf : f ∈ (R.source program).fns) {e : SymEdge (R.setting program)}
    (edge : e ∈ Formed.liveEdges (R.params program) (R.stateParams program) (R.source program) f ∨
      e ∈ Formed.exitEdges (R.params program) (R.stateParams program) (R.source program) f)
    {st : State (R.setting program)} (state : stateAt (R.symbolic program) (R.derives program) (SPt.of e.src) = some st)
    {ex : SymExit} {ty : (R.setting program).Ty} {prior : SValuation → Prop}
    (stands : stmtAt f.body e.src.pos = some s)
    (record : FormsProof.statementExit (R.params program) (R.stateParams program) (R.source program) f e.src.pos
      (RootTypes.rowStmt f e.src.pos s) = some ex)
    (result : ((R.stateParams program).declared f.name).map (·.resultTy) = some ty)
    (same : e.exit = none → e.dst.pos = e.src.pos) (need : Needed (RootTypes.rowStmt f e.src.pos s) e) :
    e.passed = [] ∧ ((FinishingAt s e.src.phase → ExitValue st prior ex ty) →
      Delivers st prior ex ty e.acts e.call) := by
  have live : e.src ∈ reachable (entryOf f) (fnEdges (R.params program) (R.stateParams program)
      (R.source program) f).2 := by
    rcases edge with h | h <;> exact List.contains_iff_mem.1 (List.mem_filter.1 h).2
  have mem := edge.elim (fun h => (Formed.live_edge h).1) (fun h => (Formed.exit_edge h).1)
  have good := edge_state accepts reads laws hf mem state
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hf
  exact row_delivery reads laws reads.counts hf map (RootTypes.at_position mem) stands
    good.wf good.typed good.res record result (packed_length live stands)
    (Formed.edge_at _ _ _ _ mem).1 same need

end Kernel.DescribeProof.CalleeEnds
