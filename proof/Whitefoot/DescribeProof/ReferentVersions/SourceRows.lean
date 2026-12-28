import Whitefoot.DescribeProof.ReferentVersions.CallSeparation
import Whitefoot.StateProof.TypedPath
import Whitefoot.ViewsProof.Covered

/-! # The ownership cut of a symbolic write row (#2199)

The stepwise resolution in sameRow gives the static prefix of the
compared write. A nested call can reach more slots of a window, with
the same static prefix. A projected length has no physical write.
-/

namespace Kernel.ReferentVersions

open RegionReads StateProof ViewsProof

variable {σ : StateSetting} {T K : Type} {tc : TypeCells T} {ty : σ.Ty}
  {idx : String → Option Int} {val : Valuation} {obs : ObservationPath}
  {steps : List RowStep} {path : RowPath} {h : Held}

private theorem seen_static (seen : Seen σ tc (Shaped tc) idx val ty obs
    (steps.map (RowStep.toStepR (Ty := T)))) : CutAt σ ty obs steps := by
  induction steps generalizing ty obs with
  | nil => exact .stop
  | cons step tail ih =>
    cases step with
    | field i =>
      change Seen _ _ _ _ _ _ _ (.field i :: _) at seen
      cases seen with
      | field part rest => exact .field part (ih rest)
    | payload tag i =>
      change Seen _ _ _ _ _ _ _ (.payload tag i :: _) at seen
      cases seen with
      | payload _ _ part rest => exact .payload part (ih rest)
    | measure m =>
      cases tail with
      | nil =>
        change Seen _ _ _ _ _ _ _ [.measure m] at seen
        cases seen with
        | measure word _ => exact .measure word
      | cons s ss =>
        change Seen _ _ _ _ _ _ _ (.measure m :: _ :: _) at seen
        cases seen

private theorem run_static (seen : RunSeen σ tc (Shaped tc) idx val ty obs
    (steps.map (RowStep.toStepR (Ty := T)))) :
    steps = [] ∨ ∃ m rest, obs = .measure m :: rest := by
  cases steps with
  | nil => exact .inl rfl
  | cons step tail =>
    right
    cases step <;> simp only [List.map_cons, RowStep.toStepR] at seen <;>
      cases seen <;> exact ⟨_, _, rfl⟩

private theorem group_cut (pre post : ObservationPath) (x y : SRowSelection)
    (cut : CutAt σ ty (pre ++ .group x :: post) steps) :
    CutAt σ ty (pre ++ .group y :: post) steps := by
  induction pre generalizing ty steps with
  | nil =>
    rw [List.nil_append] at cut
    cases cut
    exact .stop
  | cons s pre ih =>
    rw [List.cons_append] at cut ⊢
    cases cut with
    | stop => exact .stop
    | field part rest => exact .field part (ih rest)
    | payload part rest => exact .payload part (ih rest)
    | measure word => exact .measure word

private theorem group_measure (pre post : ObservationPath) (x y : SRowSelection)
    (head : ∃ m rest, pre ++ .group x :: post = .measure m :: rest) :
    ∃ m rest, pre ++ .group y :: post = .measure m :: rest := by
  obtain ⟨m, rest, eq⟩ := head
  cases pre with
  | nil => cases eq
  | cons s ss =>
    have first := (List.cons.inj eq).1
    subst s
    exact ⟨m, _, rfl⟩

theorem CutSelects.reached {row : RowRegion} {eval : Term → Option Int}
    (cut : CutSelects σ ty h (row.region eval) path) :
    CutSelects σ ty h (row.reached.region eval) path := by
  unfold RowRegion.reached
  cases sel : row.selection <;> try exact cut
  case window p =>
    simp only [RowRegion.region, sel, List.append_assoc, List.singleton_append] at cut ⊢
    cases h with
    | owned => exact False.elim cut
    | ref => exact group_cut _ _ _ _ cut
    | range =>
      refine Or.imp_right ?_ cut
      exact group_measure _ _ _ _

variable [DecidableEq T] [TypeSys T] [ContractReads K] {own : Boundary T K}
  {o : OverlapAt T} {d : FormalReads} {t : T} {body : Body T}

theorem listed_cut {eval : Term → Option Int} {row : RowRegion} {store : Store} {p : Place}
    (same : o.sameRow own.row body.row = true)
    (listed : ParameterListed σ tc own o d ty t)
    (read : CoversRead own o (positionTerms σ d) eval val)
    (held : captureTyped σ ty d.mode store p h = true) (member : row ∈ d.writes) :
    ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧
      CutSelects σ ty h (row.region eval) e.path ∧ CutSelects σ ty h (row.reached.region eval) e.path := by
  obtain ⟨c, ts, compared, resolved, goes⟩ := listed.written eval val read row member
  unfold comparedCovers at compared
  rcases List.mem_append.mp compared with inRow | clause
  case inr =>
    obtain ⟨_, _, eq⟩ := List.mem_map.mp clause
    cases eq
  unfold Boundary.rowCovers at inRow
  obtain ⟨e, he, eq⟩ := List.mem_map.mp inRow
  obtain ⟨write, rfl⟩ := Prod.mk.inj eq
  unfold OverlapAt.sameRow at same
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp same).1 e he
  obtain ⟨found, stepped⟩ := Bool.and_eq_true_iff.mp one
  obtain ⟨x, hx, entry⟩ := List.any_eq_true.mp found
  unfold OverlapAt.sameEntry at entry
  simp only [Bool.and_eq_true, beq_iff_eq] at entry
  obtain ⟨⟨cats, param⟩, res⟩ := entry
  obtain ⟨root, _, prefixes⟩ := stepwise_at stepped resolved
  have cut := prefixes _ (static_anchor e.steps)
  rw [static_take] at cut
  have place : x.path.place (Ty := T) =
      (⟨.refParam d.parameter, ts⟩ : RPlace T).take (staticSteps e.steps).length :=
    Loc.path.inj (Option.some.inj (res.symm.trans cut))
  have stepsEq : x.path.steps.map (RowStep.toStepR (Ty := T)) =
      ts.take (staticSteps e.steps).length := congrArg RPlace.steps place
  have rootEq : d.parameter = e.root := by
    change SRoot.refParam d.parameter = .refParam e.root at root
    exact SRoot.refParam.inj root
  refine ⟨x, hx, eq_of_beq (cats.trans write), param.trans rootEq.symm, ?_⟩
  suffices selected : CutSelects σ ty h (row.region eval) x.path from ⟨selected, selected.reached⟩
  unfold Goes at goes
  cases h with
  | owned => cases held
  | ref =>
    cases mode : d.mode with
    | some => simp [captureTyped, mode] at held
    | none =>
      rw [mode] at goes
      apply seen_static (tc := tc) (idx := fun x => eval (.name x)) (val := val)
      rw [stepsEq]
      exact TypedPath.seen_take goes.1 _
  | range =>
    cases mode : d.mode with
    | none => simp [captureTyped, mode] at held
    | some =>
      rw [mode] at goes
      apply run_static (tc := tc) (idx := fun x => eval (.name x)) (val := val) (ty := ty)
      rw [stepsEq]
      exact TypedPath.run_take goes.1 _

end Kernel.ReferentVersions
