module

public import Whitefoot.CallProof.Arms
public import Whitefoot.CallProof.Reasons

/-!
# What a dispatch at a typed value excludes (ERR-2, ERR-3)

`matchDefined` and `forwardingDefined` say what `ValuesWellTyped` and
`TypeValuesExact` are for: at a match and at the forwarding construct, the
row is not stuck for the two reasons those premises are about, `whyNoArm` and
`whyForwarded`. Neither takes a statement left open. `callStepsProgress`
(`CallProof/Progress.lean`) reads them at each row a run reaches.
-/

@[expose] public section


namespace Kernel

open CallProof

variable {T P : Type} [TypeSys T] [DecidableEq T] {tc : TypeCells T} {r : Realization T P}

/-! ## The dispatches at typed values -/

variable {K C : Type} [Code C P] {c : C} {store : Store} {reach : StrandReach}

/-- ERR-2: at a match whose evaluation hands its selection a value of the
scrutinee's type, or is not defined for another part's reason, the row is
stuck for no reason chapter 9 excludes, `whyNoArm` among them. -/
theorem matchDefined {pt : P} {act : ActId} {t : T} {arms : List (List Label)} {hasElse : Bool}
    {ev : (Option Place × Held → Row P) → Row P} {sel : Option Place × Held → Row P}
    (exact_ : TypeValuesExact tc r) (ok : err2Check t arms hasElse = none) (row : MatchRow c r pt act t arms hasElse ev sel)
    (typed : HandsTyped tc t ev reach store) {why : String}
    (stuck : execRow reach (Code.rowAt c pt act) store [] = .stuck why) : ¬ L6Stuck why := by
  obtain ⟨is, _, ends⟩ := row
  rw [is] at stuck
  rcases typed with ⟨q, v, ⟨middle, events, passes⟩, fit⟩ | ⟨why', excluded, at_⟩
  · rw [passes sel] at stuck
    rcases row_reason (ends (q, .owned v)) stuck with (⟨_, w, same, no⟩ | h) | h
    · cases (show Held.owned v = .owned w from same)
      rw [arms_cover exact_ ok fit] at no
      cases no
    · exact h
    · exact h
  · rw [at_ sel] at stuck
    cases stuck
    exact excluded

/-- What `propagateCont` does with a value of the success-or-failure enum: it
goes on by one of its continuations. -/
private theorem forward_goes {t : T} {s e : T} (exact_ : TypeValuesExact tc r)
    (parts : TypeSys.resultParts t = some (s, e)) {v : Owned} (fit : fitsTy tc t v = true) (onOk : Owned → Row P)
    (onErr : Held → Row P) :
    ∃ x, propagateCont (forwardOutcome r.okTag r.errTag) onOk onErr (.owned v) = onOk x ∨
      propagateCont (forwardOutcome r.okTag r.errTag) onOk onErr (.owned v) = onErr (.owned v) := by
  obtain ⟨h, tag, x, rfl, tags⟩ := (exact_ t v fit).2.2 s e parts
  refine ⟨x, ?_⟩
  by_cases success : tag = r.okTag
  · exact Or.inl (by simp [propagateCont, forwardOutcome, success])
  · have failure : tag = r.errTag := tags.resolve_left success
    subst failure
    exact Or.inr (by simp [propagateCont, forwardOutcome, success])

omit [TypeSys T] [DecidableEq T] in
/-- Where a return continuation is not defined, the reason is none of chapter
9's. -/
private theorem returns_stuck {f : Fn T K} {b : BodyView T} {act : ActId} {ret : List Held → Row P} {rs : List Held}
    (h : ReturnsWith c r f b act ret) (len : rs.length = f.boundary.results.length) {s : Store}
    {acc : List RowEvent} {why : String} (stuck : execRow reach (ret rs) s acc = .stuck why) : ¬ L6Stuck why :=
  (row_reason (returnsWith_ends h len) stuck).elim id id

/-- ERR-3: at the forwarding construct, whose operand is a value of the
success-or-failure enum, or whose evaluation is not defined for another
part's reason, the row is stuck for no reason chapter 9 excludes,
`whyForwarded` among them. -/
theorem forwardingDefined {f : Fn T K} {b : BodyView T} {pt : P} {act : ActId} {t s e : T}
    {ev : (Option Place × Held → Row P) → Row P} {onOk : Owned → Row P} {onErr : Held → Row P}
    (exact_ : TypeValuesExact tc r) (parts : TypeSys.resultParts t = some (s, e)) (one : f.boundary.results.length = 1)
    (row : ForwardingRow c r f b pt act (fun k => ev fun x => k x.2) onOk onErr)
    (typed : HandsTyped tc t ev reach store) {why : String}
    (stuck : execRow reach (Code.rowAt c pt act) store [] = .stuck why) : ¬ L6Stuck why := by
  obtain ⟨is, _, ⟨dest, rest, writes, ends⟩, ret, fails, returns⟩ := row
  try simp only at is
  rw [is] at stuck
  rcases typed with ⟨q, v, ⟨middle, events, passes⟩, fit⟩ | ⟨why', excluded, at_⟩
  · rw [passes fun x => propagateCont (forwardOutcome r.okTag r.errTag) onOk onErr x.2] at stuck
    obtain ⟨x, goes | goes⟩ := forward_goes exact_ parts fit onOk onErr
    · rw [goes, writes x] at stuck
      rcases row_reason (RowEnds.write _ _ _ ends) stuck with h | h <;> exact h
    · rw [goes, fails] at stuck
      exact returns_stuck (rs := [_]) returns one.symm stuck
  · rw [at_ fun x => propagateCont (forwardOutcome r.okTag r.errTag) onOk onErr x.2] at stuck
    cases stuck
    exact excluded

end Kernel
