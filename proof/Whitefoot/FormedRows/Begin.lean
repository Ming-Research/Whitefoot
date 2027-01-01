module

public import Whitefoot.FormedRows.Atomic
public import Whitefoot.FormedRows.Store

/-! # Atomic entry at the chosen object and the test of the resulting header -/

@[expose] public section


namespace Kernel.FormedRows

variable {prm : RowParams} {src : Source} {act : ActId} {f : SourceFn} {pos : SPos} {ph : Nat}
  {pi : PosInfo} {tail : Prop} {info : PosLookup}

set_option maxHeartbeats 4000000 in
theorem begin_ends (formed : SourceFormed prm src) (kind : pi.stmt.prod = "atomic_stmt")
    (checked : Within pi.fuel pi.stmt) (arrival : Arrivals prm src f pi.next)
    (placed : statementPlaced f pos pi.stmt = true)
    (entered : (enterWith f.body pos 0).isSome = true)
    {orig : PosInfo} (atPos : posInfo f pos = some orig) (same : orig.stmt = pi.stmt)
    (phase : Phase prm src f pos ph) : StatementFlows prm src f tail info pos ph act pi := by
  obtain ⟨ks, eq⟩ := DescribeProof.RootTypes.node_of kind (by decide)
  obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp entered
  have step := enter_ok (prm := prm) (src := src) (f := f) entry found
  have atomic : orig.stmt.prod = "atomic_stmt" := by rw [same]; exact kind
  have guarded : ∀ {g ph'}, guardCall? prm src f.name pi.stmt = some g → (ph' = 2 ∨ ph' = 3) →
      Phase prm src f pos ph' := fun call at_ =>
    Phase.guarded atPos atomic (by rw [same, call]; rfl) at_
  by_cases held : ph = 2 ∨ ph = 3
  · have some_ := phase.guard held orig atPos atomic
    rw [same] at some_
    obtain ⟨g, call⟩ := Option.isSome_iff_exists.mp some_
    have expr : Expression pi.fuel g := by
      rw [eq] at checked call
      exact guard_call checked call
    have calls := (Option.filter_eq_some_iff.mp call).2
    have tests : ∀ q, some ({ fn := f.name, pos := pos, phase := guardTestPhase } : SourcePt) = some q →
        Next prm src f q := by
      intro q same
      cases same
      exact ⟨rfl, rfl, guarded call (.inr rfl)⟩
    rcases held with rfl | rfl
    · simp only [StatementFlows, stmtRow, kind, call]
      refine flow_if (edge_ends arrival.test) ?_
      cases source : callOf prm src g with
      | some data =>
        obtain ⟨h, as⟩ := data
        exact SourceCall.ends (expr.call_of source) tests
      | none =>
        cases external : instanceOf? prm src f.name none g with
        | some data =>
          obtain ⟨t, as⟩ := data
          have ready := expr.instance_of formed (marker := none) external
          exact Supplied.ends ready.2 ready.1 tests
        | none => simp [callsFunction, source, external] at calls
    · simp only [StatementFlows, stmtRow, kind, call, found]
      refine flow_if (edge_ends arrival.test) ?_
      refine .read _ _ fun h => ?_
      repeat' first
        | (with_reducible refine .outside _ ?_; decide +kernel)
        | (with_reducible refine .finish _ ?_; exact ⟨rfl, rfl, step⟩)
        | split
  have nonempty : 0 < (atomicTargets pi.stmt).length := by
    simp [statementPlaced, kind] at placed
    exact List.length_pos_iff.mpr placed.1
  have places : ∀ p ∈ (atomicTargets pi.stmt).map (·.2), Path pi.fuel p := by
    rw [eq] at checked ⊢
    exact fun _ mem => targets_formed checked mem
  simp only [StatementFlows, stmtRow, kind, found]
  refine flow_if (edge_ends arrival.test) ?_
  splitStatement
  all_goals repeat' first
    | exact (held (by omega)).elim
    | commonPhase arrival
    | (with_reducible refine .outside _ ?_; exact choice_error nonempty (by assumption))
    | contradiction
    | dsimp only
    | split
  rename_i k ro actual choice same
  cases same
  have lt := chosen choice
  refine handles_ends places ?_
  intro os len
  rw [List.length_map] at len
  split
  · refine writes_ends ?_
    split
    · refine .finish _ ⟨?_, rfl, rfl, guarded (by assumption) (.inl rfl)⟩
      intro seen
      exact header_ends (pt := {fn := f.name, pos := pos, phase := _}) (act := act)
        (ro := ro) (seen := seen) formed eq checked
    · refine .finish _ ⟨?_, rfl, rfl, step⟩
      intro seen
      exact header_ends (pt := {fn := f.name, pos := pos, phase := _}) (act := act)
        (ro := ro) (seen := seen) formed eq checked
  · rename_i missing
    have le := List.getElem?_eq_none_iff.mp missing
    omega

end Kernel.FormedRows
