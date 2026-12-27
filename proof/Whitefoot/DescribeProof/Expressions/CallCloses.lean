import Whitefoot.DescribeProof.RootTypes.Edges
import Whitefoot.DescribeProof.EntryCalls
import Whitefoot.DescribeProof.Expressions.CallShape
import Whitefoot.DescribeProof.SiteEdges

/-!
# A call's row opens no atomic state (part L8, #2154)

Only the first edge of an atomic statement opens an object's state
(`Act.atomic`). A statement whose first row evaluates or starts a call of a
declared function is none, so no edge from the point of that row opens one
(`symEdges_shut`).
-/

namespace Kernel.DescribeProof.CallCloses

open _root_.Kernel.DescribeProof.Formed (Rootless Gives gives_mapM atom_rootless target_rootless expr_rootless)
open CallEdges EntryCalls SiteEdges
open RootTypes (update_rootless among letParts)

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {pt : SourcePt}
  {s : Tree} {rd : ActReads σ} {fuel : Nat}

/-- No edge of a list opens a state. -/
def Shut (es : List (SymEdge σ)) : Prop := ∀ e ∈ es, SiteEdges.Closed e.acts

theorem shut_nil : Shut ([] : List (SymEdge σ)) := fun _ h => by cases h

theorem shut_append {es es' : List (SymEdge σ)} (h : Shut es) (h' : Shut es') : Shut (es ++ es') :=
  fun e mem => (List.mem_append.1 mem).elim (h e) (h' e)

theorem shut_flat {α : Type} {l : List α} {F : α → List (SymEdge σ)} (each : ∀ x ∈ l, Shut (F x)) :
    Shut (l.flatMap F) := by
  intro e mem
  obtain ⟨x, hx, mem⟩ := List.mem_flatMap.1 mem
  exact each x hx e mem

theorem closed_cons {a : Act σ} {as : List (Act σ)} (h : opening a = false) (h' : SiteEdges.Closed as) :
    SiteEdges.Closed (a :: as) :=
  fun b mem => (List.mem_cons.1 mem).elim (fun is => is ▸ h) (h' b)

theorem closed_map {α : Type} {l : List α} {F : α → Act σ} (h : ∀ x, opening (F x) = false) :
    SiteEdges.Closed (l.map F) := by
  intro a mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 mem
  exact h x

theorem closed_parts {α : Type} {g : α → Option (List (Act σ) × String)} {l : List α}
    {parts : List (List (Act σ) × String)} (h : l.mapM g = some parts)
    (each : ∀ x acts v, g x = some (acts, v) → Rootless acts) : SiteEdges.Closed (parts.flatMap (·.1)) := by
  have all := gives_mapM (P := fun y : List (Act σ) × String => Rootless y.1) l
    (fun x _ ⟨acts, v⟩ here => each x acts v here) parts h
  intro a mem
  obtain ⟨y, hy, mem⟩ := List.mem_flatMap.1 mem
  exact closed_rootless (all y hy) a mem

theorem none_some {α : Type _} {x : α} {P : Prop} (h : some x = none) : P := by cases h

theorem some_none {α : Type _} {o : Option α} {x : α} {P : Prop} (h : o = none) (h' : o = some x) : P := by
  rw [h] at h'
  cases h'

set_option maxHeartbeats 4000000 in
/-- Where the statement is no atomic one, takes no value apart and matches on no
expression but a declared call, no edge from its first row opens a state. -/
theorem stmtEdges_shut (zero : pt.phase = 0) (kind : (testKind? s).getD s.prod ≠ "atomic_stmt")
    (place : (testKind? s).getD s.prod = "let_stmt" → s.kids.find? (·.prod == "place") = none)
    (tests : ∀ c, (testKind? s).getD s.prod = "match_stmt" →
      ((valueForm? s).getD s).kids.find? (·.prod == "expr") = some c → declaredCall? prm sp src c ≠ none) :
    Shut (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding
    form i moved fields apart values
  have hEdge : ∀ (k : Nat) q acts call owns, SiteEdges.Closed acts → Shut (edge k q acts call owns) :=
    fun _ _ _ _ _ h => mkEdge_closed h
  have hBranches : ∀ acts c, SiteEdges.Closed acts → Shut (branches acts c) := fun _ _ h =>
    shut_append (hEdge _ _ _ _ _ (closed_append h (closed_cons rfl closed_nil)))
      (hEdge _ _ _ _ _ (closed_append h (closed_cons rfl closed_nil)))
  have hWith : ∀ est (k : Nat) q dc after holder, Shut (callEdgeWith est k q dc after holder) := by
    intro est k q dc after holder
    simp only [callEdgeWith]
    split
    · exact mkEdge_closed (closed_rootless (call_rootless (by assumption)))
    · exact shut_nil
  have hCall : ∀ (k : Nat) q dc after holder, Shut (callEdge k q dc after holder) := hWith []
  have hEnding : ∀ (k : Nat) acts call, SiteEdges.Closed acts → Shut (ending k acts call) := by
    intro k acts call h e mem
    simp only [ending] at mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    exact h
  have hReturned : ∀ x ∈ returned, SiteEdges.Closed x.2 := by
    intro x mem
    simp only [returned] at mem
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 mem
    dsimp only
    split
    · exact closed_map fun _ => rfl
    · exact closed_nil
  have hReturning : ∀ (k : Nat) acts, SiteEdges.Closed acts → Shut (returning k acts) := by
    intro k acts h
    simp only [returning]
    split
    · exact hEnding _ _ _ h
    · exact shut_flat fun x hx => hEdge _ _ _ _ _ (closed_append h (hReturned x hx))
  have hReturningCall : ∀ (k : Nat) dc after holder, Shut (returningCall k dc after holder) := by
    intro k dc after holder
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _ (closed_rootless (call_rootless (by assumption)))
      · exact shut_nil
    · exact shut_flat fun x _ => hCall _ _ _ _ _
  have hObject : ∀ q e name holder after, SiteEdges.Closed after → Shut (objectEdge q e name holder after) := by
    intro q e name holder after h
    simp only [objectEdge]
    split
    · split
      · intro e' mem
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
        exact hEdge _ _ _ _ _ (closed_append (closed_append (closed_rootless (atom_rootless (by assumption)))
          (closed_cons rfl closed_nil)) h) x hx
      · exact shut_nil
    · exact shut_nil
  have hStart : ∀ q e, Shut (startEdge q e) := by
    intro q e
    simp only [startEdge]
    split
    · intro e' mem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
      exact hEdge _ _ _ _ _ (closed_rootless (start_rootless (by assumption))) x hx
    · exact shut_nil
  have hSucceeded : ∀ v, SiteEdges.Closed (succeeded v) := by
    intro v a mem
    simp only [succeeded] at mem
    obtain ⟨x, _, mem⟩ := List.mem_flatMap.1 mem
    exact closed_cons rfl (closed_cons rfl (closed_cons rfl (closed_cons rfl (closed_cons rfl closed_nil)))) a mem
  clear_value failure
  have hFailed : ∀ v, SiteEdges.Closed (failed v) := by
    intro v
    simp only [failed]
    refine closed_cons rfl ?_
    split
    · exact closed_cons rfl (closed_cons rfl (closed_cons rfl (closed_cons rfl closed_nil)))
    · exact closed_nil
  have hApart : (testKind? s).getD s.prod = "let_stmt" → apart = none := by
    intro is
    simp only [apart]
    rw [place is]
    split
    · rename_i h
      cases h
    · rfl
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding succeeded failed returned
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact hEdge _ _ _ _ _ closed_nil
  rw [ite_eq_right leaving]
  clear leaving
  split
  all_goals try (exfalso; omega)
  all_goals
    with_reducible repeat' first
      | exact shut_nil
      | exact absurd (by assumption) kind
      | exact hCall _ _ _ _ _
      | exact hReturningCall _ _ _ _
      | exact hStart _ _
      | exact none_some (hApart (by assumption))
      | exact some_none (hApart (by assumption)) (by assumption)
      | exact absurd (by assumption) (tests _ (by assumption) (by first | assumption | with_unfolding_all assumption))
      | refine hObject _ _ _ _ _ ?_
      | refine hBranches _ _ ?_
      | refine hReturning _ _ ?_
      | refine hEdge _ _ _ _ _ ?_
      | refine shut_append ?_ ?_
      | (refine shut_flat ?_
         rintro ⟨⟨_, _⟩, _⟩ _
         exact hWith _ _ _ _ _ _)
      | exact closed_nil
      | exact hSucceeded _
      | exact hFailed _
      | exact closed_rootless (expr_rootless (by assumption))
      | exact closed_rootless (atom_rootless (by assumption))
      | exact closed_rootless (target_rootless (by assumption))
      | exact closed_rootless (update_rootless (by assumption)).1
      | exact closed_parts (by assumption) fun _ _ _ here => expr_rootless here
      | exact closed_map fun _ => (by with_unfolding_all rfl)
      | refine closed_append ?_ ?_
      | refine closed_cons (by with_unfolding_all rfl) ?_
      | split
      | dsimp only

/-! ## The statement of a call -/

/-- The expression a test dispatches on is one the statement's row evaluates. -/
theorem tested_call {k : String} {e : Tree} (kind : (testKind? s).getD s.prod = k)
    (test : k = "if_stmt" ∨ k = "match_stmt")
    (expr : ((valueForm? s).getD s).kids.find? (·.prod == "expr") = some e) : RowCall s e := by
  cases form : valueForm? s with
  | some v =>
    rw [form] at expr
    have kind : s.prod = "let_stmt" := by
      unfold valueForm? at form
      split at form
      · rename_i is
        simpa using is
      · cases form
    exact .value kind form expr
  | none =>
    rw [form] at expr
    refine .tested ?_ expr
    unfold testKind? at kind
    rw [form] at kind
    simp only [Option.getD_none] at kind
    split at kind
    · exact .inl (by assumption)
    · exact .inr (.inr (.inl (by assumption)))
    · exact .inr (.inl (by assumption))
    · exact .inr (.inr (.inr (by assumption)))
    · have kind : s.prod = k := kind
      exact test.elim (fun is => .inl (kind.trans is)) fun is => .inr (.inl (kind.trans is))

/-- No edge from the row of a declared call opens a state. -/
theorem call_shut {e : Tree} (one : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1) (at_ : RowCall s e)
    (some_ : declaredCall? prm sp src e ≠ none) (zero : pt.phase = 0) : Shut (stmtEdges prm sp src f pt s rd fuel) := by
  refine stmtEdges_shut zero (fun is => ?_) (fun is => ?_) fun c is expr => ?_
  · have is := (kind_of is (by decide) (by decide)).1
    cases at_ with
    | tested other => rcases other with other | other | other | other <;> simp [is] at other
    | tuple other | value other | bound other | passed other | assigned other | given other | alone other
      | returned other => simp [is] at other
  · have is := (kind_of is (by decide) (by decide)).1
    cases h : s.kids.find? (·.prod == "place") with
    | none => rfl
    | some p => exact (CallShape.no_place is one h at_).elim
  · obtain rfl := rowCall_same one (tested_call is (.inr rfl) expr) at_
    exact some_

/-- No edge from the row of a start opens a state. -/
theorem start_shut {e : Tree} (one : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1) (at_ : RowStart s e)
    (zero : pt.phase = 0) : Shut (stmtEdges prm sp src f pt s rd fuel) := by
  have untested : testKind? s = none := by
    cases at_ with
    | bound is form => simp [testKind?, form, is]
    | alone is => simp [testKind?, valueForm?, is]
  have own : (testKind? s).getD s.prod = s.prod := by rw [untested]; rfl
  refine stmtEdges_shut zero (fun is => ?_) (fun is => ?_) fun c is expr => ?_
  · rw [own] at is
    cases at_ with
    | bound other | alone other => simp [is] at other
  · rw [own] at is
    cases h : s.kids.find? (·.prod == "place") with
    | none => rfl
    | some p => exact (CallShape.no_place is one h at_.call).elim
  · rw [own] at is
    cases at_ with
    | bound other | alone other => simp [is] at other

/-! ## The edges of the point -/

/-- Where no edge from the first row of the statement a point's row carries out
opens a state, no edge of the point does. -/
theorem symEdges_shut {s0 : Tree} (stands : stmtAt f.body pt.pos = some s0)
    (stage : listStage? prm src f.name s0.stmt pt.phase = none) (rowed : Rowed f pt s0 s)
    (shut : ∀ (pt' : SourcePt) (rd' : ActReads σ) (fuel' : Nat), pt'.phase = 0 →
      Shut (stmtEdges prm sp src f pt' s rd' fuel')) : Shut (symEdgesOf prm sp src f pt) := by
  intro e he
  unfold symEdgesOf at he
  simp only [stands, stage] at he
  rcases rowed with ⟨zero, whole, rfl⟩ | ⟨eleven, m, moved, rfl⟩
  · simp only [whole] at he
    exact shut _ _ _ zero e he
  · simp only [moved] at he
    split at he
    · rename_i zero
      rw [eleven] at zero
      exact absurd zero (by decide)
    · split at he
      · obtain ⟨x, hx, eq⟩ := List.mem_map.1 he
        have closed := shut _ _ _ rfl x hx
        subst eq
        cases x.call with
        | none => exact closed_append closed (closed_map fun _ => rfl)
        | some c => exact closed
      · rename_i other
        exact absurd (by rw [eleven]; decide) other

end Kernel.DescribeProof.CallCloses
