module

public import Whitefoot.CallProof.Graph
public import Whitefoot.Realize

/-!
# How the row at a node of an accepted body ends

`NodeRealized` describes a row by the evaluation and the continuations it is
built of. `node_ends` reads off it the controls the row may end in and the
reasons it may be not defined for, whatever values its reads give (`RowEnds`).
-/

@[expose] public section


namespace Kernel
namespace CallProof

variable {T K C P : Type}

theorem ends_mono {A B : Control P → Prop} {O Q : String → Prop} {row : Row P} (hc : ∀ k, A k → B k)
    (ho : ∀ w, O w → Q w) (h : RowEnds A O row) : RowEnds B Q row := by
  induction h with
  | read p k _ ih => exact .read p k ih
  | consume p k _ ih => exact .consume p k ih
  | write p v n _ ih => exact .write p v n ih
  | claim p u k _ ih => exact .claim p u k ih
  | outside w h => exact .outside w (ho w h)
  | finish k h => exact .finish k (hc k h)

/-- An evaluation's row ends as its continuation's rows end. -/
theorem reaches_ends {α : Type} {ok : α → Prop} {k : α → Row P} {O Q : String → Prop} {A : Control P → Prop}
    {row : Row P} (h : ReachesWith ok k O row) (ho : ∀ w, O w → Q w) (hk : ∀ a, ok a → RowEnds A Q (k a)) :
    RowEnds A Q row := by
  induction h with
  | here a h => exact hk a h
  | read p j _ ih => exact .read p j ih
  | consume p j _ ih => exact .consume p j ih
  | write p v n _ ih => exact .write p v n ih
  | claim p u j _ ih => exact .claim p u j ih
  | outside w h => exact .outside w (ho w h)

/-- A return of `n` values. -/
def Returns (n : Nat) (ctl : Control P) : Prop := ∃ vs : List Owned, ctl = .ret vs ∧ vs.length = n

/-- A row that is not defined only for reasons other parts exclude. -/
abbrev Calm (A : Control P → Prop) (row : Row P) : Prop := RowEnds A (fun why => ¬ L6Stuck why) row

theorem owned_length : ∀ (hs : List Held) (vs : List Owned), ownedValues hs = some vs → vs.length = hs.length
  | [], vs, h => by
    simp only [ownedValues, Option.some.injEq] at h
    subst h
    rfl
  | .owned v :: hs, vs, h => by
    simp only [ownedValues, Option.map_eq_some_iff] at h
    obtain ⟨ws, e, rfl⟩ := h
    simp [owned_length hs ws e]
  | .ref _ _ :: _, vs, h => by simp [ownedValues] at h
  | .range _ _ _ :: _, vs, h => by simp [ownedValues] at h

theorem returnsHeld_ends {rs : List Held} {row : Row P} (h : ReturnsHeld rs row) : Calm (Returns rs.length) row := by
  unfold ReturnsHeld at h
  split at h
  · rename_i vs e
    rw [h]
    exact .finish _ ⟨vs, rfl, owned_length rs vs e⟩
  · obtain ⟨why, rfl, other⟩ := h
    exact .outside why other

theorem takes_ends (copy : T → Bool) : ∀ (qs : List (Place × T)) (got : List Held) (row : Row P),
    TakesToReturn copy qs got row → Calm (Returns (got.length + qs.length)) row
  | [], _, _, h => returnsHeld_ends h
  | (q, t) :: qs, got, row, h => by
    obtain ⟨j, shape, rest⟩ := h
    have each : ∀ x, Calm (Returns (got.length + ((q, t) :: qs).length)) (j x) := by
      intro x
      refine ends_mono ?_ (fun _ h => h) (takes_ends copy qs _ _ (rest x))
      rintro k ⟨vs, e, len⟩
      refine ⟨vs, e, len.trans ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    rcases shape with rfl | ⟨_, rfl⟩
    · exact .consume q j each
    · exact .read q j each

theorem writes_ends : ∀ (qs : List Place) (hs : List Held) (row : Row P) (ctl : Control P),
    WritesThen qs hs row ctl → Calm (· = ctl) row
  | [], [], _, _, h => by
    have h : _ = _ := h
    rw [h]
    exact .finish _ rfl
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim
  | q :: qs, x :: hs, row, ctl, h => by
    obtain ⟨n, rfl, rest⟩ := h
    exact .write q x n (writes_ends qs hs n ctl rest)

variable [Code C P] {c : C} {prog : Prog T K} {r : Realization T P} {f : Fn T K} {b : BodyView T} {pt : P}
  {act : ActId} {i : Nat}

/-- What a function's return continuation ends in. -/
theorem returnsWith_ends {ret : List Held → Row P} (h : ReturnsWith c r f b act ret) {rs : List Held}
    (len : rs.length = f.boundary.results.length) :
    Calm (fun k => Returns f.boundary.results.length k ∨ ownedByNoKind k) (ret rs) := by
  rcases h rs len with now | ⟨qs, ends, rel, sink, writes, _⟩
  · exact ends_mono (fun k h => .inl (len ▸ h)) (fun _ h => h) (returnsHeld_ends now)
  · refine ends_mono ?_ (fun _ h => h) (writes_ends _ _ _ _ writes)
    rintro k rfl
    exact .inr trivial

/-- The forwarding dispatch ends as its two continuations do, or is not
defined for a reason `Q` admits. -/
theorem propagate_ends {A : Control P → Prop} {Q : String → Prop} {outcome : Owned → Except String (Bool × Owned)}
    {onOk : Owned → Row P} {onErr : Held → Row P} (ok : ∀ x, RowEnds A Q (onOk x))
    (err : ∀ h, RowEnds A Q (onErr h)) (why : ∀ v w, outcome v = .error w → Q w) (ref : Q whyForwarded) (h : Held) :
    RowEnds A Q (propagateCont outcome onOk onErr h) := by
  unfold propagateCont
  split
  · split
    · exact ok _
    · exact err _
    · rename_i w e
      exact .outside w (why _ w e)
  · exact .outside _ ref

theorem outcome_error {okTag errTag : Nat} {v : Owned} {w : String}
    (h : forwardOutcome okTag errTag v = .error w) : w = whyForwarded := by
  unfold forwardOutcome at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; rfl)

/-- What the row at a node ends in. -/
def NodeCtl (prog : Prog T K) (r : Realization T P) (f : Fn T K) (node : NodeView T) (ctl : Control P) : Prop :=
  (∃ site x callee, node = .call site x ∧ prog.fn? site.callee = some callee ∧
      ((callee.host = true ∧ hostCallEnds callee ctl) ∨ (callee.host = false ∧ sourceCallEnds r callee site ctl))) ∨
    (∃ site x e args rel, node = .tail site x ∧ ctl = .tail e args rel ∧ r.entry f.name = some e) ∨
    Returns f.boundary.results.length ctl ∨ (ownedByNoKind ctl ∧ node.callSite? = none)

/-- What the row at a node may be not defined for: a match and a forwarding
construct for the reason of their own rule, no other node for a reason of
chapter 9. -/
def NodeOut (node : NodeView T) (why : String) : Prop :=
  ¬ L6Stuck why ∨ (why = whyNoArm ∧ ∃ t arms hasElse, node = .matchOn t arms hasElse) ∨
    (why = whyForwarded ∧ ∃ mode t, node = .propagate mode t)

theorem node_ends (h : NodeRealized c prog r f b pt act i) (ni : i ≠ b.normalExit)
    (one : ∀ mode t, b.node i = .propagate mode t → f.boundary.results.length = 1) :
    RowEnds (NodeCtl prog r f (b.node i)) (NodeOut (b.node i)) (Code.rowAt c pt act) := by
  have calm : ∀ {A : Control P → Prop} {row : Row P}, (∀ k, A k → NodeCtl prog r f (b.node i) k) → Calm A row →
      RowEnds (NodeCtl prog r f (b.node i)) (NodeOut (b.node i)) row :=
    fun hc h => ends_mono hc (fun _ h => .inl h) h
  have back : (b.node i).callSite? = none → ∀ k : Control P,
      (Returns f.boundary.results.length k ∨ ownedByNoKind k) → NodeCtl prog r f (b.node i) k :=
    fun none_ _ h => .inr (.inr (h.imp id fun h => ⟨h, none_⟩))
  unfold NodeRealized at h
  simp only [ite_eq_right ni] at h
  by_cases sink : i = b.returnSink
  · rw [ite_eq_left sink] at h
    obtain ⟨qs, len, takes⟩ := h
    refine calm (fun k h => .inr (.inr (.inl ?_))) (takes_ends _ _ _ _ takes)
    obtain ⟨vs, e, n⟩ := h
    refine ⟨vs, e, n.trans ?_⟩
    simp [List.length_zip, len]
  · rw [ite_eq_right sink] at h
    cases node : b.node i with
    | call site x =>
      rw [node] at h calm
      dsimp only at h
      split at h
      · rename_i callee found
        split at h
        · rename_i host
          exact calm (fun k h => .inl ⟨site, x, callee, rfl, found, .inl ⟨host, h⟩⟩) h
        · rename_i host
          exact calm (fun k h => .inl ⟨site, x, callee, rfl, found, .inr ⟨by simpa using host, h⟩⟩) h
      · exact h.elim
    | ret written =>
      rw [node] at h calm back
      obtain ⟨ev, ret, row, evaluates, returns⟩ := h
      rw [row]
      exact calm (back rfl) (reaches_ends (evaluates ret) (fun _ h => h) fun rs len => returnsWith_ends returns len)
    | tail site x =>
      rw [node] at h calm
      exact calm (fun k ⟨e, args, rel, eq, entry⟩ => .inr (.inl ⟨site, x, e, args, rel, rfl, eq, entry⟩)) h
    | propagate mode t =>
      have len := one mode t node
      rw [node] at h back
      obtain ⟨onOk, onErr, row, evaluates, ⟨dest, rest, writes, ends⟩, ret, same, returns⟩ := h
      rw [row]
      refine reaches_ends (evaluates (propagateCont (forwardOutcome r.okTag r.errTag) onOk onErr)) (fun _ h => .inl h)
        fun x _ => propagate_ends ?_ ?_ ?_ ?_ x
      · intro y
        rw [writes]
        exact .write _ _ _ (ends_mono (fun k h => back rfl k (.inr h)) (fun _ h => .inl h) ends)
      · intro y
        rw [same]
        exact ends_mono (back rfl) (fun _ h => .inl h) (returnsWith_ends returns (by rw [len]; rfl))
      · intro v w e
        exact .inr (.inr ⟨outcome_error e, mode, t, rfl⟩)
      · exact .inr (.inr ⟨rfl, mode, t, rfl⟩)
    | matchOn t arms hasElse =>
      rw [node] at h back
      obtain ⟨sel, row, evaluates, ends⟩ := h
      rw [row]
      refine reaches_ends (evaluates sel) (fun _ h => .inl h) fun x _ => ?_
      refine ends_mono (fun k h => back rfl k (.inr h)) (fun why h => ?_) (ends x)
      rcases h with ⟨e, _⟩ | other
      · exact .inr (.inl ⟨e, t, arms, hasElse, rfl⟩)
      · exact .inl other
    | other =>
      rw [node] at h calm back
      exact calm (fun k h => back rfl k (.inr h)) h

/-- The row at a match: the return sink's, or the realization's evaluation and
a selection. -/
theorem node_match {t : T} {arms : List (List Label)} {hasElse : Bool} (h : NodeRealized c prog r f b pt act i)
    (ni : i ≠ b.normalExit) (node : b.node i = .matchOn t arms hasElse) :
    Calm (fun _ => True) (Code.rowAt c pt act) ∨
      i ≠ b.returnSink ∧ ∃ sel, MatchRow c r pt act t arms hasElse (r.operand pt act) sel := by
  unfold NodeRealized at h
  simp only [ite_eq_right ni] at h
  by_cases sink : i = b.returnSink
  · rw [ite_eq_left sink] at h
    obtain ⟨qs, _, takes⟩ := h
    exact .inl (ends_mono (fun _ _ => trivial) (fun _ h => h) (takes_ends _ _ _ _ takes))
  · rw [ite_eq_right sink, node] at h
    exact .inr ⟨sink, h⟩

/-- The row at a forwarding construct: the return sink's, or a forwarding row
of the realization's evaluation. -/
theorem node_forward {mode : PassMode} {t : T} (h : NodeRealized c prog r f b pt act i) (ni : i ≠ b.normalExit)
    (node : b.node i = .propagate mode t) :
    Calm (fun _ => True) (Code.rowAt c pt act) ∨
      i ≠ b.returnSink ∧
        ∃ onOk onErr, ForwardingRow c r f b pt act (fun k => r.operand pt act fun x => k x.2) onOk onErr := by
  unfold NodeRealized at h
  simp only [ite_eq_right ni] at h
  by_cases sink : i = b.returnSink
  · rw [ite_eq_left sink] at h
    obtain ⟨qs, _, takes⟩ := h
    exact .inl (ends_mono (fun _ _ => trivial) (fun _ h => h) (takes_ends _ _ _ _ takes))
  · rw [ite_eq_right sink, node] at h
    exact .inr ⟨sink, h⟩

section Accepted
variable [DecidableEq T] [TypeSys T] [ContractReads K]

/-- An accepted function that has a forwarding construct returns one value
[ERR-3]. -/
theorem forwards_one {self : Boundary T K} {st : OverlapAt T} {mode : PassMode} {t : T}
    (h : nodeCheck prog self st i (.propagate mode t) = none) : self.results.length = 1 := by
  simp only [nodeCheck, Option.map_eq_none_iff] at h
  unfold err3Check at h
  dsimp only at h
  split at h
  · rename_i e
    rw [e]
    rfl
  · simp at h

/-- The operand of an accepted forwarding construct is of the
success-or-failure enum [ERR-3]. -/
theorem forwards_parts {self : Boundary T K} {st : OverlapAt T} {mode : PassMode} {t : T}
    (h : nodeCheck prog self st i (.propagate mode t) = none) : ∃ s e, TypeSys.resultParts t = some (s, e) := by
  simp only [nodeCheck, Option.map_eq_none_iff] at h
  unfold err3Check at h
  dsimp only at h
  split at h
  · rename_i parts _
    exact ⟨_, _, parts⟩
  · simp at h

/-- A call an accepted body makes of a waiting function is in a waiting
function's body [WAIT-1]. -/
theorem call_waits {self : Boundary T K} {st : OverlapAt T} {site : CallSite} {x : Nat} {callee : Fn T K}
    (h : nodeCheck prog self st i (.call site x) = none) (found : prog.fn? site.callee = some callee)
    (waits : callee.boundary.waits = true) : self.waits = true := by
  simp only [nodeCheck] at h
  unfold callCheck boundaryOf at h
  rw [found] at h
  dsimp only [Option.map] at h
  unfold wait1Check at h
  rw [waits] at h
  cases own : self.waits with
  | true => rfl
  | false =>
    rw [own] at h
    simp at h

end Accepted

end CallProof
end Kernel
