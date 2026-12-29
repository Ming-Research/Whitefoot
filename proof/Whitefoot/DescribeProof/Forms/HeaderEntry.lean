import Whitefoot.DescribeProof.ClauseReads.RootsToward

/-! # The entering edge reaches the header before any local proof -/

namespace Kernel.DescribeProof.Formed

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}

private theorem enters_loop_first {body : List Tree} {q : SPos}
    (kind : prodAt body q = some "loop_stmt") {a : Arrival} (h : enterWith body q 0 = some a) :
    ∃ rest, a.2 = .header q :: rest := by
  unfold prodAt at kind
  obtain ⟨s, atQ, prod⟩ := Option.map_eq_some_iff.mp kind
  have loop : isLoopBody body (q ++ [0]) = true := by
    simp [isLoopBody, List.dropLast_concat, atQ, prod]
  unfold enterWith resumeAtWith at h
  rw [resumeCore] at h
  cases block : blockAt body (q ++ [0]) with
  | none => rw [block] at h; cases h
  | some ss =>
    simp only [block, beq_self_eq_true, loop, Bool.and_self, ↓reduceIte, List.dropLast_concat,
      List.drop_zero, no_first_join, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      atQ, Option.map_some, prod] at h
    cases key : firstRunnable ss 0 <;> simp [key] at h <;> subst a <;> exact ⟨_, rfl⟩

private theorem entering_edge {pt : SourcePt} {q : Option Arrival} {acts : List (Act σ)}
    (first : ∀ a, q = some a → ∃ rest, a.2 = .header pt.pos :: rest) :
    ∀ e ∈ mkEdge f pt [] 0 q acts none [], headerOf e.passed = some pt.pos →
      e.call = none ∧ ∃ rest, e.passed = .header pt.pos :: rest := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp ha)
  obtain ⟨rest, passed⟩ := first v hv
  unfold throughCompletion
  split
  · intro h
    cases h
  · exact fun _ => ⟨rfl, rest, passed⟩

set_option maxHeartbeats 1000000 in
private theorem entering_stmt {pt : SourcePt} {s : Tree} {rd : ActReads σ} {fuel : Nat}
    (zero : pt.phase = 0) (prod : prodAt f.body pt.pos = some s.prod)
    (kind : s.prod = "for_stmt" ∨ s.prod = "loop_stmt") :
    ∀ e ∈ stmtEdges prm sp src f pt s rd fuel, headerOf e.passed = some pt.pos →
      e.call = none ∧ ∃ rest, e.passed = .header pt.pos :: rest := by
  have dispatch : (testKind? s).getD s.prod = s.prod := by
    rcases kind with h | h <;> simp [testKind?, valueForm?, h]
  have early : ¬leavePhase 0 ≤ pt.phase := by rw [zero]; decide
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  rw [ite_eq_right early, dispatch, zero]
  rcases kind with counted | loop
  · rw [counted]
    split
    · split
      · split
        · exact entering_edge (f := f) (pt := pt) (q := some ((pt.pos, 2), [.header pt.pos]))
            (by intro a h; cases h; exact ⟨[], rfl⟩)
        · exact fun _ h => absurd h List.not_mem_nil
      · exact fun _ h => absurd h List.not_mem_nil
    · exact fun _ h => absurd h List.not_mem_nil
  · rw [loop]
    exact entering_edge (f := f) (pt := pt) (q := enterWith f.body pt.pos 0)
      (fun _ h => enters_loop_first (prod.trans (congrArg some loop)) h)

theorem own_end {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) {q : SPos}
    (own : entersOwn e q = true) (passes : headerOf e.passed = some q) :
    (chainOf f (sp.localInvariant f) e).2.2.1 = (SPt.of e.src, e.acts) := by
  simp only [entersOwn, Bool.and_eq_true, beq_iff_eq] at own
  obtain ⟨pos, zero⟩ := own
  subst q
  have kind : prodAt f.body e.src.pos = some "for_stmt" ∨ prodAt f.body e.src.pos = some "loop_stmt" := by
    rcases entryLoop_cases ((live_arrives prm sp src f e he).1.1.symm.trans passes) with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h, _⟩
    · exact .inl h
    · exact .inr h
    · exact .inr h
  have mem := (live_at prm sp src f he).1
  unfold symEdgesOf at mem
  cases at' : stmtAt f.body e.src.pos with
  | none => rw [at'] at mem; cases mem
  | some s =>
    have prod : prodAt f.body e.src.pos = some s.stmt.prod := by unfold prodAt; rw [at']; rfl
    simp only [prod, Option.some.injEq] at kind
    have stage : listStage? prm src f.name s.stmt e.src.phase = none := by
      rcases kind with h | h <;> simp [listStage?, h]
    rw [at'] at mem
    dsimp only at mem
    rw [stage] at mem
    dsimp only at mem
    cases moved : partMove? (scopeAt f e.src.pos) s.stmt with
    | none =>
      rw [moved] at mem
      obtain ⟨called, rest, first⟩ := entering_stmt (prm := prm) (sp := sp) (src := src) (f := f)
        (pt := e.src) (s := s.stmt) zero prod kind e mem passes
      rw [chainOf, called, first]
      rfl
    | some m =>
      rw [moved] at mem
      dsimp only at mem
      rw [ite_eq_left zero] at mem
      split at mem
      · have empty := congrArg SymEdge.passed (List.mem_singleton.mp mem)
        rw [empty] at passes
        cases passes
      · cases mem

end Kernel.DescribeProof.Formed
