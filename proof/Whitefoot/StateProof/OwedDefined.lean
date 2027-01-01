module

public import Whitefoot.Contract
public import Whitefoot.RelSubstitution

/-!
# The reads a clause owes are defined where the clause holds

A term has a value only where each read it forms is defined
(`RelSubst.readsDef_val`), and a relation has a truth value only where each of
its terms has one. So a clause that holds in a frame gives there every
definedness obligation it owes [REL-4], in a range clause under the binders
before the read (`clause_defined`).
-/

@[expose] public section


namespace Kernel
namespace ClauseRoots

open RelSubst

/-! ## Which reads an exit owes -/

/-- A read a range clause owes is of a range's end, under the binders before it. -/
theorem selection_at : ∀ (bs prev : List Binder) (r : ScopedRead), r ∈ Stated.owedSelections.go prev bs →
    ∃ pre b post, bs = pre ++ b :: post ∧ r.binders = prev ++ pre ∧ r.term ∈ b.lo.reads ++ b.hi.reads
  | [], _, _, h => by simp [Stated.owedSelections.go] at h
  | b :: bs, prev, r, h => by
    simp only [Stated.owedSelections.go] at h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨t, mem, rfl⟩ := List.mem_map.1 h
      exact ⟨[], b, bs, rfl, (List.append_nil _).symm, (List.mem_filter.1 mem).1⟩
    · obtain ⟨pre, b', post, eq, binders, mem⟩ := selection_at bs _ r h
      exact ⟨b :: pre, b', post, by rw [eq]; rfl, by rw [binders, List.append_assoc]; rfl, mem⟩

/-- What an exit owes comes from a postcondition: it is the definedness of one of
its reads, or the clause itself. -/
theorem owed_from {ex : ExitInfo} {variantOf : Route → Option Nat} {o : Obligation} :
    ∀ (es : List Ensures) (i : Nat), o ∈ owedAtExit.go (ex := ex) (variantOf := variantOf) i es →
      ∃ j e, es[j]? = some e ∧
        ((∃ r ∈ e.body.owedSelections, o = r.obligation .postcondition (i + j)) ∨
          (o = .holds .postcondition (i + j) e.body none ∧ e.route = none) ∨ ∃ n, o = .routed (i + j) n e.body)
  | [], _, h => by simp [owedAtExit.go] at h
  | e :: es, i, h => by
    have later : o ∈ owedAtExit.go (ex := ex) (variantOf := variantOf) (i + 1) es → _ := owed_from es (i + 1)
    simp only [owedAtExit.go, List.mem_append] at h
    rcases h with h | h
    · refine ⟨0, e, rfl, ?_⟩
      rw [Nat.add_zero]
      split at h
      · next route =>
        rcases List.mem_append.1 h with h | h
        · obtain ⟨r, hr, eq⟩ := List.mem_map.1 h
          exact .inl ⟨r, hr, eq.symm⟩
        · exact .inr (.inl ⟨List.mem_singleton.1 h, route⟩)
      · split at h
        · split at h
          · rcases List.mem_append.1 h with h | h
            · obtain ⟨r, hr, eq⟩ := List.mem_map.1 h
              exact .inl ⟨r, hr, eq.symm⟩
            · exact .inr (.inr ⟨_, List.mem_singleton.1 h⟩)
          · cases h
        · cases h
    · obtain ⟨j, e', at_, form⟩ := later h
      refine ⟨j + 1, e', by simpa using at_, ?_⟩
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact form

/-! ## A relation with a truth value -/

section Defined

variable {τ : RelSetting}

private theorem query_values {f : RelFrame τ} {q : String} {tys : List τ.Ty} {args : Terms} {b : Bool}
    (h : evalQuery τ f q tys args = some b) : ∃ vs, evalVals τ f args = some vs := by
  cases values : evalVals τ f args with
  | some vs => exact ⟨vs, rfl⟩
  | none => cases types : typesOf τ f.tyOf args <;> simp [evalQuery, values, types] at h

/-- Each read of a relation with a truth value is defined. -/
theorem rel_defined (f : RelFrame τ) :
    ∀ (R : Rel) (b : Bool), evalRel τ f R = some b → ∀ s ∈ R.reads, s.definedIn τ f = true
  | .truth1 k a, b, h => by
    cases ha : evalRel τ f a with
    | some x => exact rel_defined f a x ha
    | none => cases k <;> simp [evalRel, ha] at h
  | .truth2 k a b, _, h => by
    cases ha : evalRel τ f a with
    | none => cases hb : evalRel τ f b <;> cases k <;> simp [evalRel, ha, hb] at h
    | some x =>
      cases hb : evalRel τ f b with
      | none => cases k <;> simp [evalRel, ha, hb] at h
      | some y => exact fun s hs => (List.mem_append.1 hs).elim (rel_defined f a x ha s) (rel_defined f b y hb s)
  | .cmp _ a b, _, h | .paired a b, _, h => by
    cases ha : evalVal τ f a with
    | none => cases hb : evalVal τ f b <;> simp [evalRel, ha, hb] at h
    | some x =>
      cases hb : evalVal τ f b with
      | none => simp [evalRel, ha, hb] at h
      | some y => exact fun s hs => (List.mem_append.1 hs).elim (readsDef_val f a x ha s) (readsDef_val f b y hb s)
  | .defined q a b, _, h => by
    cases type : typeOf τ f.tyOf a with
    | none => simp [evalRel, type] at h
    | some ty =>
      simp only [evalRel, type] at h
      obtain ⟨vs, values⟩ := query_values h
      have all := readsDef_vals f _ vs values
      simp only [Terms.normAt, Terms.formedReads, List.append_nil] at all
      exact all
  | .isV t _ _, _, h => by
    cases operand : variantOperand τ f t with
    | none => simp [evalRel, operand] at h
    | some p =>
      unfold variantOperand at operand
      split at operand
      · cases value : evalVal τ f t with
        | none => cases type : typeOf τ f.tyOf t <;> simp [value, type] at operand
        | some x => exact readsDef_val f t x value
      · cases read : readAt τ f false t with
        | none => simp [read] at operand
        | some r => exact readsDef_read f t false r read
  | .unchanged t, _, h => by
    simp only [evalRel] at h
    split at h
    · cases now : evalVal τ f t with
      | none => cases early : evalVal τ f (.entry t) <;> simp [evalInt, now, early] at h
      | some x =>
        cases early : evalVal τ f (.entry t) with
        | none => simp [evalInt, now, early] at h
        | some y =>
          exact fun s hs => (List.mem_append.1 hs).elim (readsDef_val f t x now s) (readsDef_entry f t y early s)
    · cases now : readAt τ f false t with
      | none => cases early : readAt τ f true t <;> simp [now, early] at h
      | some x =>
        cases early : readAt τ f true t with
        | none => simp [now, early] at h
        | some y =>
          exact fun s hs =>
            (List.mem_append.1 hs).elim (readsDef_read f t false x now s) (readsDef_read f t true y early s)
  | .bare t, _, h => by
    simp only [evalRel] at h
    split at h
    · split at h
      · split at h
        · obtain ⟨vs, values⟩ := query_values h
          exact readsDef_vals f _ vs values
        · cases h
      · cases h
    · cases h

/-- Where a range clause holds, a read of a range's ends is defined at each tuple
of the binders before it. -/
private theorem ends_defined {c : RangeClause} {t : Term} {b : Binder} {post : List Binder}
    (mem : t ∈ b.lo.reads ++ b.hi.reads) : ∀ (pre : List Binder) (f : RelFrame τ),
      holdsFrom τ c f (pre ++ b :: post) → definedFrom τ t f pre
  | [], f, h => by
    obtain ⟨lo, hi, hlo, hhi, _⟩ := h
    show t.definedIn τ f = true
    obtain ⟨x, value, _⟩ := Option.bind_eq_some_iff.1 hlo
    obtain ⟨y, value', _⟩ := Option.bind_eq_some_iff.1 hhi
    exact (List.mem_append.1 mem).elim (readsDef_val f _ x value t) (readsDef_val f _ y value' t)
  | _ :: pre, _, ⟨lo, hi, hlo, hhi, h⟩ =>
    ⟨lo, hi, hlo, hhi, fun z above below => ends_defined mem pre _ (h z above below)⟩

/-- **A clause that holds gives each definedness it owes** [REL-4]. -/
theorem clause_defined {f : RelFrame τ} {k : PlaceKind} {i : Nat} : ∀ s : Stated, Holds τ f s →
    ∀ r ∈ s.owedSelections, ObligationHolds τ f (r.obligation k i)
  | .rel R, h, r, hr => by
    obtain ⟨t, mem, rfl⟩ := List.mem_map.1 hr
    exact rel_defined f R true h t (List.mem_filter.1 mem).1
  | .range c, h, ⟨bs, t⟩, hr => by
    obtain ⟨pre, b, post, eq, binders, mem⟩ := selection_at c.binders [] ⟨bs, t⟩ hr
    have binders : bs = pre := binders
    subst binders
    have held : holdsFrom τ c f c.binders := h
    rw [eq] at held
    have here := ends_defined mem bs f held
    cases bs with
    | nil => exact here
    | cons _ _ => exact here

end Defined

end ClauseRoots
end Kernel
