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
    (here : DescribeProof.Formed.prodAt f.body pos = some "atomic_stmt") :
    StatementFlows prm src f tail info pos ph act pi := by
  obtain ⟨ks, eq⟩ := DescribeProof.RootTypes.node_of kind (by decide)
  obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp entered
  have step := enter_ok (prm := prm) (src := src) (f := f) entry found
  have nonempty : 0 < (atomicTargets pi.stmt).length := by
    simp [statementPlaced, kind] at placed
    exact List.length_pos_iff.mpr placed.1
  have places : ∀ p ∈ (atomicTargets pi.stmt).map (·.2), Path pi.fuel p := by
    rw [eq] at checked ⊢
    exact fun _ mem => targets_formed checked mem
  have guard_of : ∀ {g}, guardCall? prm src f.name pi.stmt = some g → Expression pi.fuel g := by
    intro g call
    rw [eq] at checked call
    exact guard_call checked call
  have tests : ∀ q, some ({ fn := f.name, pos := pos, phase := guardTestPhase } : SourcePt) = some q →
      Next prm src f q := by
    intro q same
    cases same
    exact ⟨rfl, rfl, .guardTest here⟩
  simp only [StatementFlows, stmtRow, kind, found]
  refine flow_if (edge_ends arrival.test) ?_
  splitStatement
  all_goals repeat' first
    | commonPhase arrival
    | (with_reducible refine .outside _ ?_; exact choice_error nonempty (by assumption))
    | contradiction
    | (with_reducible refine SourceCall.ends ?_ tests
       exact (guard_of (by assumption)).call_of (by assumption))
    | (with_reducible refine Supplied.ends ?_ ?_ tests
       all_goals first
         | exact ((guard_of (by assumption)).instance_of formed (marker := none) (by assumption)).2
         | exact ((guard_of (by assumption)).instance_of formed (marker := none) (by assumption)).1)
    | (with_reducible refine .finish _ ?_; exact ⟨rfl, rfl, step⟩)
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
    · refine .finish _ ⟨?_, rfl, rfl, .low⟩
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
