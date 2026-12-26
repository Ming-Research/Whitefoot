import Whitefoot.CallProof.MatchArms
import Whitefoot.RowStops

/-!
# What a dispatch at a typed value excludes (ERR-2, ERR-3)

`armSelects_of_covered`: a match that passes `err2Check` has an arm for every
value of its scrutinee's type, whatever the kinds of its labels.
`matchSelectsExactlyOne` (`CallProof/MatchArms.lean`) counts the arms, for
which the labels must be of the type.

`matchDefined` and `forwardingDefined` say what `ValuesWellTyped` and
`TypeValuesExact` are for: at a match and at the forwarding construct, the
row is not stuck for the two reasons those premises are about, `whyNoArm` and
`whyForwarded`. Neither takes a statement left open.
-/

namespace Kernel

/-! ## What the judgment accepts -/

private theorem mem_named {lo hi k : Int} {labels : List Label} :
    k ∈ labelsIn lo hi labels ↔ .int k ∈ labels ∧ lo ≤ k ∧ k ≤ hi := by
  unfold labelsIn
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨l, mem, eq⟩
    cases l with
    | variant n => cases eq
    | int j =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at eq
      split at eq
      · rename_i bounds
        cases eq
        exact ⟨mem, bounds⟩
      · cases eq
  · rintro ⟨mem, low, high⟩
    exact ⟨.int k, mem, by simp [low, high]⟩

private theorem named_nodup {lo hi : Int} : ∀ {labels : List Label}, labels.Nodup → (labelsIn lo hi labels).Nodup
  | [], _ => List.nodup_nil
  | l :: rest, h => by
    have h' := List.nodup_cons.mp h
    have ih := named_nodup (lo := lo) (hi := hi) h'.2
    cases l with
    | variant n => exact ih
    | int k =>
      by_cases bounds : (decide (lo ≤ k) && decide (k ≤ hi)) = true
      · have eq : labelsIn lo hi (.int k :: rest) = k :: labelsIn lo hi rest := by
          unfold labelsIn
          rw [List.filterMap_cons]
          simp only [bounds, ↓reduceIte]
        rw [eq]
        exact List.nodup_cons.mpr ⟨fun mem => h'.1 (mem_named.mp mem).1, ih⟩
      · have eq : labelsIn lo hi (.int k :: rest) = labelsIn lo hi rest := by
          unfold labelsIn
          rw [List.filterMap_cons]
          simp only [bounds, Bool.false_eq_true, ↓reduceIte]
        rw [eq]
        exact ih

variable {T P : Type} [TypeSys T]

/-- What a match that passes the judgment names: with no else arm, every
variant of an enum, or as many distinct integers of an integer type's range
as it has; and a type with neither is no type a match without an else arm is
over. -/
private theorem covered {t : T} {arms : List (List Label)} {hasElse : Bool}
    (ok : err2Check t arms hasElse = none) :
    arms.flatten.Nodup ∧ (hasElse = false →
      (∃ vs, TypeSys.variants t = some vs ∧ ∀ v ∈ vs, .variant v ∈ arms.flatten) ∨
      ∃ lo hi, TypeSys.variants t = none ∧ TypeSys.intRange t = some (lo, hi) ∧
        ((labelsIn lo hi arms.flatten).length : Int) = hi - lo + 1) := by
  unfold err2Check at ok
  simp only at ok
  cases rep : firstRepeat arms.flatten with
  | some l => rw [rep] at ok; simp at ok
  | none =>
    refine ⟨MatchArms.distinct rep, fun no => ?_⟩
    subst no
    rw [rep] at ok
    simp only at ok
    cases vars : TypeSys.variants t with
    | some vs =>
      rw [vars] at ok
      simp only [Bool.false_eq_true, ↓reduceIte] at ok
      refine Or.inl ⟨vs, rfl, fun v mem => ?_⟩
      split at ok
      · rename_i empty
        have nil := List.isEmpty_iff.mp empty
        by_cases has : Label.variant v ∈ arms.flatten
        · exact has
        · have : v ∈ vs.filter fun v => !arms.flatten.contains (.variant v) :=
            List.mem_filter.mpr ⟨mem, by simpa using has⟩
          rw [nil] at this
          cases this
      · cases ok
    | none =>
      cases range : TypeSys.intRange t with
      | none =>
        rw [vars, range] at ok
        simp only [Bool.false_eq_true, ↓reduceIte] at ok
        cases ok
      | some b =>
        obtain ⟨lo, hi⟩ := b
        rw [vars, range] at ok
        simp only [Bool.false_eq_true, ↓reduceIte] at ok
        refine Or.inr ⟨lo, hi, rfl, rfl, ?_⟩
        split at ok
        · rename_i eq
          exact beq_iff_eq.mp eq
        · cases ok

variable [DecidableEq T] {tc : TypeCells T} {r : Realization T P}

-- spec ERR-2 587a2adbc729761c
/-- ERR-2: a match that passes the coverage judgment has an arm for every
value of its scrutinee's type. -/
theorem armSelects_of_covered (exact_ : TypeValuesExact tc r) {t : T} {arms : List (List Label)} {hasElse : Bool}
    {v : Owned} (ok : err2Check t arms hasElse = none) (fit : fitsTy tc t v = true) :
    armSelects (r.variantOf t v) v.intValue arms hasElse = true := by
  unfold armSelects
  cases hasElse with
  | true => exact Bool.or_true _
  | false =>
    rw [Bool.or_false]
    have facts := exact_ t v fit
    have select : ∀ l ∈ arms.flatten, l.selects (r.variantOf t v) v.intValue = true →
        (arms.any fun ls => ls.any fun l => l.selects (r.variantOf t v) v.intValue) = true := by
      intro l mem sel
      obtain ⟨ls, hls, hl⟩ := List.mem_flatten.mp mem
      exact List.any_eq_true.mpr ⟨ls, hls, List.any_eq_true.mpr ⟨l, hl, sel⟩⟩
    rcases (covered ok).2 rfl with ⟨vs, vars, all⟩ | ⟨lo, hi, _, range, count⟩
    · obtain ⟨n, is, mem⟩ := facts.2.1 vs vars
      refine select _ (all n mem) ?_
      rw [is]
      simp [Label.selects]
    · obtain ⟨i, is, low, high⟩ := facts.1 lo hi range
      have mem := MatchArms.full (named_nodup (covered ok).1) (fun x hx => (mem_named.mp hx).2) count low high
      refine select _ (mem_named.mp mem).1 ?_
      rw [is]
      simp [Label.selects]

/-! ## The dispatches at typed values -/

/-- A row each of whose ends that is not defined has a reason `out` admits
is stuck for such a reason, or for one of the machine's own accesses. -/
private theorem ends_stuck {ctl : Control P → Prop} {out : String → Prop} {row : Row P} (h : RowEnds ctl out row)
    {reach : StrandReach} {s : Store} {acc : List RowEvent} {why : String}
    (stuck : execRow reach row s acc = .stuck why) : out why ∨ ¬ L6Stuck why :=
  (h.stuck stuck).imp_right ownership_not_l6

variable {K C : Type} [Code C P] {c : C} {store : Store} {reach : StrandReach}

/-- ERR-2: at a match whose evaluation hands its selection a value of the
scrutinee's type, or is not defined for another part's reason, the row is
stuck for no reason chapter 9 excludes, `whyNoArm` among them. -/
theorem matchDefined {pt : P} {act : ActId} {t : T} {arms : List (List Label)} {hasElse : Bool}
    {ev : (Option Place × Held → Row P) → Row P} {sel : Option Place × Held → Row P} (exact_ : TypeValuesExact tc r)
    (ok : err2Check t arms hasElse = none) (row : MatchRow c r pt act t arms hasElse ev sel)
    (typed : HandsTyped tc t ev reach store) {why : String}
    (stuck : execRow reach (Code.rowAt c pt act) store [] = .stuck why) : ¬ L6Stuck why := by
  obtain ⟨is, _, ends⟩ := row
  rw [is] at stuck
  rcases typed with ⟨q, v, ⟨middle, events, passes⟩, fit⟩ | ⟨why', excluded, at_⟩
  · rw [passes sel] at stuck
    rcases ends_stuck (ends (q, .owned v)) stuck with (⟨_, w, same, no⟩ | h) | h
    · cases (show Held.owned v = .owned w from same)
      rw [armSelects_of_covered exact_ ok fit] at no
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
    {acc : List RowEvent} {why : String} (stuck : execRow reach (ret rs) s acc = .stuck why) : ¬ L6Stuck why := by
  rcases h rs len with now | ⟨qs, ends, rel, sink, writes, _⟩
  · unfold ReturnsHeld at now
    split at now
    · rw [now] at stuck
      unfold execRow at stuck
      cases stuck
    · obtain ⟨why', is, excluded⟩ := now
      rw [is] at stuck
      unfold execRow at stuck
      cases stuck
      exact excluded
  · have all : ∀ (qs : List Place) (hs : List Held) (row : Row P), WritesThen qs hs row (.scopeExit ends rel sink) →
        RowEnds (fun _ => True) (fun _ => False) row := by
      intro qs
      induction qs with
      | nil =>
        intro hs row w
        cases hs with
        | nil =>
          have is : row = .finish (.scopeExit ends rel sink) := w
          rw [is]
          exact RowEnds.finish _ True.intro
        | cons _ _ => exact (w : False).elim
      | cons q qs ih =>
        intro hs row w
        cases hs with
        | nil => exact (w : False).elim
        | cons h hs =>
          obtain ⟨n, is, w⟩ := w
          rw [is]
          exact RowEnds.write _ _ _ (ih hs n w)
    exact (ends_stuck (all qs rs _ writes) stuck).resolve_left id

/-- ERR-3: at the forwarding construct, whose operand is a value of the
success-or-failure enum, or whose evaluation is not defined for another
part's reason, the row is stuck for no reason chapter 9 excludes,
`whyForwarded` among them. -/
theorem forwardingDefined {f : Fn T K} {b : BodyView T} {pt : P} {act : ActId} {t s e : T}
    {ev : (Option Place × Held → Row P) → Row P} {onOk : Owned → Row P} {onErr : Held → Row P} (exact_ : TypeValuesExact tc r)
    (parts : TypeSys.resultParts t = some (s, e)) (one : f.boundary.results.length = 1)
    (row : ForwardingRow c r f b pt act (fun k => ev fun x => k x.2) onOk onErr) (typed : HandsTyped tc t ev reach store) {why : String}
    (stuck : execRow reach (Code.rowAt c pt act) store [] = .stuck why) : ¬ L6Stuck why := by
  obtain ⟨is, _, ⟨dest, rest, writes, ends⟩, ret, fails, returns⟩ := row
  try simp only at is
  rw [is] at stuck
  rcases typed with ⟨q, v, ⟨middle, events, passes⟩, fit⟩ | ⟨why', excluded, at_⟩
  · rw [passes fun x => propagateCont (forwardOutcome r.okTag r.errTag) onOk onErr x.2] at stuck
    obtain ⟨x, goes | goes⟩ := forward_goes exact_ parts fit onOk onErr
    · rw [goes, writes x] at stuck
      rcases ends_stuck (RowEnds.write _ _ _ ends) stuck with h | h <;> exact h
    · rw [goes, fails] at stuck
      exact returns_stuck (rs := [_]) returns one.symm stuck
  · rw [at_ fun x => propagateCont (forwardOutcome r.okTag r.errTag) onOk onErr x.2] at stuck
    cases stuck
    exact excluded

end Kernel
