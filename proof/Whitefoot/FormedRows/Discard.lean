module

public import Whitefoot.FormedRows.Let

/-! # A call used as a statement still resolves when its results are released -/

@[expose] public section


namespace Kernel.FormedRows

variable {prm : RowParams} {src : Source} {act : ActId} {f : SourceFn} {pos : SPos} {ph : Nat}
  {pi orig : PosInfo} {tail : Prop} {info : PosLookup} {target : Option Arrival}

private theorem const_resume (phase : Phase prm src f pos ph) :
    ∀ q, target.map (fun _ => ({fn := f.name, pos := pos, phase := ph} : SourcePt)) = some q →
      Next prm src f q := by
  intro q found
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨rfl, rfl, phase⟩

set_option maxHeartbeats 5000000 in
theorem discard_ends {ck rest : List Tree} (formed : SourceFormed prm src)
    (kind : pi.stmt.prod = "expr_stmt") (kids : pi.stmt.kids = .node "call" ck :: rest)
    (call : CallShape pi.fuel ck) (arrival : Arrivals prm src f pi.next)
    (atPos : posInfo f pos = some orig) (same : effective orig = pi.stmt)
    (phase : Phase prm src f pos ph) :
    StatementFlows prm src f tail info pos ph act pi := by
  let e := Tree.node "expr" [.node "call" ck]
  have expr : Expression pi.fuel e := .call call
  have head : firstExpr (effective orig) = some e := by rw [same, firstExpr, kids]; rfl
  have original : orig.stmt.prod = "expr_stmt" := effective_prod.symm.trans ((congrArg Tree.prod same).trans kind)
  have source : ∀ g as, callOf prm src e = some (g, as) → Phase prm src f pos discardPhase := by
    intro g as hit
    refine ⟨fun _ _ _ ge => by unfold discardPhase at ge; omega, ?_, fun eq => by contradiction, ?_⟩
    · intro _ u hu _
      rw [atPos] at hu
      cases hu
      rw [head, Option.bind_some, hit]
      rfl
    · intro _ u hu atomic
      rw [atPos] at hu
      cases hu
      rw [original] at atomic
      exact absurd atomic (by decide)
  have external : (objectOf prm src e).isSome = true ∨
      (instanceOf? prm src f.name none e).isSome = true → Phase prm src f pos 15 := by
    intro hit
    refine ⟨fun _ _ _ ge => by omega, fun eq => by contradiction, ?_, fun eq => absurd eq (by decide)⟩
    intro _ u hu _
    rw [atPos] at hu
    cases hu
    rw [head, Option.bind_some, Option.bind_some]
    exact hit
  have discard := fun eq => phase.discard eq orig atPos original
  have release := fun eq => phase.release eq orig atPos original
  simp only [head, Option.bind_some] at discard release
  simp only [StatementFlows, stmtRow, kind, kids, List.head?_cons, Option.bind_some]
  refine flow_if (edge_ends arrival.test) ?_
  splitStatement
  all_goals repeat' first
    | commonPhase arrival
    | with_reducible exact edge_ends arrival.continuation
    | (with_reducible refine SourceCall.ends ?_ arrival.resume
       exact expr.call_of (by assumption))
    | (with_reducible refine SourceCall.ends ?_ (const_resume ?_)
       · exact expr.call_of (by assumption)
       exact source _ _ (by assumption))
    | spawnArgs expr then arrival.resume
    | (with_reducible refine Supplied.start ?_ ?_ arrival.resume
       all_goals first
         | exact (expr.instance_of formed (marker := some "spawn") (by assumption)).2
         | exact (expr.instance_of formed (marker := some "spawn") (by assumption)).1)
    | (with_reducible refine Supplied.ends ?_ ?_ ?_
       · exact (expr.instance_of formed (marker := none) (by assumption)).2
       · exact (expr.instance_of formed (marker := none) (by assumption)).1
       intro q heq
       cases heq
       exact ⟨rfl, rfl, external (.inr (Option.isSome_iff_exists.mpr ⟨_, by assumption⟩))⟩)
    | (with_reducible refine make_ends expr ?_ ?_
       · assumption
       rename_i resume hit
       cases resume
       exact ⟨rfl, rfl, external (.inl (Option.isSome_iff_exists.mpr ⟨_, hit⟩))⟩)
    | (with_reducible refine Expression.ends formed expr ?_; intro)
    | dsimp only
    | split
  all_goals simp_all [e]

end Kernel.FormedRows
