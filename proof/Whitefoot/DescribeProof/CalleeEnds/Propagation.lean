module

public import Whitefoot.DescribeProof.CalleeEnds.ReturnRow

/-!
# The error branch of a propagating let (part L8, #2189)

Only the failure arm produces the function's result. A successful let
resumes the walk between statements, and a call that ends its row only
delivers the outcome to be tested at phase 1.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open RootTypes StateProof.Extend FormsProof LedAlike

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {pt : SourcePt} {s0 s : Tree} {m : PartMove}
  {rd : ActReads σ} {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty}
  {st : State σ} {ty : σ.Ty} {prior : SValuation → Prop} {ex : SymExit}

private theorem propagation_parent : ∀ p ∈ grammar,
    "propagate_let_rhs" ∈ DeliveryProof.refsE p.rhs → p.name = "let_stmt" := by decide +kernel

private theorem propagation_kind {t rhs : Tree} (derived : RootTypes.Derived t)
    (found : t.kids.find? (·.prod == "propagate_let_rhs") = some rhs) : t.prod = "let_stmt" := by
  cases t with
  | leaf _ => cases found
  | node p ks =>
    obtain ⟨pr, hp, shape⟩ := derived
    obtain ⟨mem, name⟩ := DeliveryProof.production_mem hp
    obtain ⟨_, rfl⟩ := node_of (found_prod found) (by decide)
    exact name.symm.trans (propagation_parent pr mem (DeliveryProof.kid_ref shape (List.mem_of_find?_eq_some found)))

/-- Recover the kind of the statement before a partial move. The grammar
allows just one right hand side, so neither a tuple call nor a value test
can take precedence over this propagation. -/
theorem exit_kinds (derived : RootTypes.Derived s0.stmt) (back : Back s0 m s)
    (record : statementExit prm sp src f pt.pos s = some ex) :
    s.prod = "return_stmt" ∨
      (s.prod = "let_stmt" ∧ (testKind? s).getD s.prod = "let_stmt" ∧
        (∃ e, propagated? s = some e) ∧ ∀ c, s.kids.find? (·.prod == "call") ≠ some c) := by
  by_cases ret : s.prod = "return_stmt"
  · exact .inl ret
  cases prop : propagated? s with
  | none => simp [statementExit, ret, prop] at record
  | some e =>
    obtain ⟨rhs, found, _⟩ := Option.bind_eq_some_iff.1 prop
    have orig := back.find found
    have kind := propagation_kind derived orig
    have here := back.prod.trans kind
    have alone : ∀ q, letParts.contains q = true → q ≠ "propagate_let_rhs" →
        s.kids.find? (·.prod == q) = none := by
      intro q part ne
      have missing := let_alone derived kind (List.mem_of_find?_eq_some orig)
        (by rw [found_prod orig]; decide) part (by rw [found_prod orig]; exact ne)
      cases h : s.kids.find? (·.prod == q) with
      | none => rfl
      | some k => rw [back.find h] at missing; cases missing
    have plain : valueForm? s = none := by
      simp only [valueForm?, here, beq_self_eq_true, ↓reduceIte]
      apply List.find?_eq_none.2
      intro k hk
      have left := List.find?_eq_none.1 (alone "value_if" (by decide) (by decide)) k hk
      have right := List.find?_eq_none.1 (alone "value_match" (by decide) (by decide)) k hk
      intro hit
      exact (Bool.or_eq_true_iff.1 hit).elim left right
    refine .inr ⟨here, ?_, ⟨e, rfl⟩, ?_⟩
    · simp [testKind?, plain, here]
    · intro c
      rw [alone "call" (by decide) (by decide)]
      simp

/-- The binding of a started call has an ordinary right hand side.
It cannot be a return or a propagation. -/
theorem exit_unspawned (kind : s.prod = "return_stmt" ∨ s.prod = "let_stmt" ∧ (propagated? s).isSome = true) :
    spawnBinding? s = none := by
  have bare : s.prod ≠ "stmt" := by
    rcases kind with h | ⟨h, _⟩ <;> rw [h] <;> decide
  unfold spawnBinding?
  rw [stmt_same bare]
  rcases kind with ret | ⟨bind, prop⟩
  · simp [ret]
  · simp only [bind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i kids
      unfold propagated? at prop
      rw [kids] at prop
      cases prop
    · rfl

theorem let_next (stands : stmtAt f.body pt.pos = some s0) (other : s.prod ≠ "return_stmt")
    {acts : List (Act σ)} {call : Option (SymCall σ)} :
    Deliveries st prior s ex ty (mkEdge f pt [] 0 (followingWith f.body pt.pos) acts call []) := by
  intro edge mem need
  unfold mkEdge at mem
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 mem
  obtain ⟨b, found, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 ha)
  rw [Formed.stays (phase := pt.phase) stands (.inl found)] at need
  have between := (resume_between f.body (pt.pos.length * 2 + 8) true pt.pos.dropLast
    (pt.pos.getLast?.getD 0 + 1) b found).1
  have away : ¬ Finishing b.1.2 := by unfold Finishing; omega
  cases call <;> rcases need with h | h | ⟨h, _⟩
  all_goals first | exact absurd h other | exact absurd h away | cases h

theorem let_again (stands : stmtAt f.body pt.pos = some s0) (other : s.prod ≠ "return_stmt")
    {acts : List (Act σ)} {call : Option (SymCall σ)} :
    Deliveries st prior s ex ty (mkEdge f pt [] 0 (some ((pt.pos, 1), [])) acts call []) := by
  intro edge mem need
  unfold mkEdge at mem
  rw [Option.map_some, Formed.stays_here stands] at mem
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 mem
  cases List.mem_singleton.1 ha
  have away : ¬ Finishing 1 := by simp [Finishing]
  cases call <;> rcases need with h | h | ⟨h, _⟩
  all_goals first | exact absurd h other | exact absurd h away | cases h

theorem deliveries_append {xs ys : List (SymEdge σ)}
    (left : Deliveries st prior s ex ty xs) (right : Deliveries st prior s ex ty ys) :
    Deliveries st prior s ex ty (xs ++ ys) := by
  intro edge mem
  exact (List.mem_append.1 mem).elim (left edge) (right edge)

set_option maxHeartbeats 1800000 in
theorem propagation_row (laws : StateLaws σ) (wf : WF st) (stands : stmtAt f.body pt.pos = some s0)
    (dispatch : (testKind? s).getD s.prod = "let_stmt") (other : s.prod ≠ "return_stmt")
    {e : Tree} (prop : propagated? s = some e)
    (alone_ : ∀ c, s.kids.find? (·.prod == "call") ≠ some c)
    (record : statementExit prm sp src f pt.pos s = some ex)
    (result : (sp.declared f.name).map (·.resultTy) = some ty)
    (phase : pt.phase = 0 ∨ pt.phase = 1) (rd : ActReads σ) (fuel : Nat) :
    Deliveries st prior s ex ty (stmtEdges prm sp src f pt s rd fuel) := by
  obtain ⟨k, index, eq⟩ := propagated_exit other (by rw [prop]; rfl) record result
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values tag targets binders guard
  have err : failure = some (ty, k) := by
    obtain ⟨vs, variants, number⟩ := Option.bind_eq_some_iff.1 index
    simp only [failure, resultTy, result, Option.bind_eq_bind, Option.bind_some, variants, number] <;> rfl
  have makes : ∀ v, Failure ex ty (failed v) := by
    intro v
    rw [eq]
    refine ⟨k, [(.payload "Err" "error", nm "error")], ?_, rfl⟩
    simp only [failed, err]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  have ret : ∀ acts, Failure ex ty acts → Deliveries st prior s ex ty (returning 1 acts) :=
    fun _ h => delivers_returning stands 1 exitValue _ _ (h.supplies laws wf)
  have via : ∀ dc v, Deliveries st prior s ex ty (returningCall 1 dc (failed v)) := by
    intro dc v
    simp only [returningCall]
    split
    · split
      · apply deliveries_end
        exact Or.inr (makes v)
      · exact deliveries_nil
    · apply deliveries_flat
      intro x hx
      simp only [returned, List.mem_map] at hx
      obtain ⟨p, _, rfl⟩ := hx
      simp only [callEdge, callEdgeWith]
      split
      · apply deliveries_mk stands
        obtain ⟨j, fs, mem, info⟩ := makes v
        exact Or.inr ⟨j, fs, List.mem_append_left _ mem, info⟩
      · exact deliveries_nil
  have small : ¬ leavePhase 0 ≤ pt.phase := by unfold leavePhase; omega
  rw [ite_eq_right small, dispatch]
  rcases phase with zero | one
  · rw [zero]
    dsimp only
    split
    all_goals first
      | exact deliveries_nil
      | (rename_i h; exact absurd h (by decide))
      | (rename_i h _; exact absurd h (by decide))
      | skip
    cases found : apart with
    | some es =>
      dsimp only
      simp only [apart] at found
      split at found
      · cases found
        split
        · split
          · exact let_next stands other
          · exact deliveries_nil
        · exact deliveries_nil
      · cases found
    | none =>
      dsimp only
      split
      · have none_ : s.kids.find? (·.prod == "call") = none := by
          cases h : s.kids.find? (·.prod == "call") with
          | some c => exact absurd h (alone_ c)
          | none => rfl
        simp only [none_, Option.bind_none]
        exact deliveries_nil
      · rw [prop]
        dsimp only
        split
        · split
          · simp only [callEdge, callEdgeWith]
            split
            · exact let_again stands other
            · exact deliveries_nil
          · refine deliveries_append ?_ (via _ _)
            simp only [callEdge, callEdgeWith]
            split
            · exact let_next stands other
            · exact deliveries_nil
        · split
          · next acts v _ =>
            apply deliveries_append (let_next stands other)
            apply ret
            obtain ⟨j, fs, mem, info⟩ := makes v
            exact ⟨j, fs, List.mem_append_right acts mem, info⟩
          · exact deliveries_nil
  · rw [one]
    dsimp only
    split
    all_goals first
      | exact deliveries_nil
      | (rename_i h; exact absurd h (by decide))
      | (rename_i h _; exact absurd h (by decide))
      | skip
    rw [ite_eq_left (show (propagated? s).isSome = true by rw [prop]; rfl)]
    exact deliveries_append (let_next stands other) (ret _ (makes _))

end Kernel.DescribeProof.CalleeEnds
