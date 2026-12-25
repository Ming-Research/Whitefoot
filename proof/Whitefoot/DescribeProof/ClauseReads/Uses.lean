import Whitefoot.RelSubstitution
import Whitefoot.StateSources

/-!
# The roots a formed clause reads (part L8)

Formation admits a clause only where each read in it begins at a root of its
place, and a referent only of a root whose type is a reference's [REL-5]. So
each use the clause makes (`Stated.readUses`) names such a root
(`stated_uses`), which is what the frames of an entry, a return and a header
have entries for.
-/

namespace Kernel
namespace StateProof

variable {σ : RelSetting}

/-- A use names a root the place admits, a reference where it reads what the
root names. -/
def RootUse (ctx : PlaceCtx σ) (k : PlaceKind) (u : ReadUse) : Prop :=
  ∃ ty, ctx.rootTy k [] u.root = some ty ∧ (u.selection.isSome = true → (σ.referent ty).isSome = true)

mutual
/-- Formation's form of a term keeps its type. -/
theorem typeOf_normAt (tyOf : String → Option σ.Ty) :
    ∀ (e : Bool) (t : Term), typeOf σ tyOf (t.normAt e) = typeOf σ tyOf t
  | _, .lit .. => rfl
  | e, .name x => by cases e <;> rfl
  | _, .entry t => typeOf_normAt tyOf true t
  | e, .field t _ => by simp only [Term.normAt, typeOf, typeOf_normAt tyOf e t]
  | e, .payload t _ _ => by simp only [Term.normAt, typeOf, typeOf_normAt tyOf e t]
  | e, .deref t => by simp only [Term.normAt, typeOf, typeOf_normAt tyOf e t]
  | e, .index t _ => by simp only [Term.normAt, typeOf, typeOf_normAt tyOf e t]
  | e, .measure t _ => by simp only [Term.normAt, typeOf, typeOf_normAt tyOf e t]
  | _, .row _ _ args => by simp only [Term.normAt, typeOf, typesOf_normAt tyOf args]
  | e, .add a _ => typeOf_normAt tyOf e a
  | e, .sub a _ => typeOf_normAt tyOf e a
  | e, .mul a _ => typeOf_normAt tyOf e a

theorem typesOf_normAt (tyOf : String → Option σ.Ty) :
    ∀ ts : Terms, typesOf σ tyOf (Terms.normAt ts) = typesOf σ tyOf ts
  | .nil => rfl
  | .cons t r => by simp only [Terms.normAt, typesOf, typeOf_normAt tyOf false t, typesOf_normAt tyOf r]
end

/-- The names in scope at a term are its binders'. -/
def Scoped (B : List String) (bs : List Binder) : Prop := ∀ x, B.contains x = bs.any (·.var == x)

private theorem rootTy_free (ctx : PlaceCtx σ) (k : PlaceKind) {B : List String} {x : String}
    (h : B.contains x = false) : ctx.rootTy k B x = ctx.rootTy k [] x := by
  unfold PlaceCtx.rootTy
  rw [h]
  rfl

private theorem deref_uses {bs : List Binder} {whole s : Term} {u : ReadUse}
    (h : u ∈ Term.usesIn bs whole (.deref s)) :
    (∃ x, (s = .name x ∨ s = .entry (.name x)) ∧ u.root = x) ∨ u ∈ Term.usesIn bs whole s := by
  cases s with
  | name x =>
    refine .inl ⟨x, .inl rfl, ?_⟩
    simp only [Term.usesIn, List.mem_singleton] at h
    rw [h]
  | entry t =>
    cases t with
    | name x =>
      refine .inl ⟨x, .inr rfl, ?_⟩
      simp only [Term.usesIn, List.mem_singleton] at h
      rw [h]
    | _ => exact .inr (by simpa only [Term.usesIn] using h)
  | _ => exact .inr (by simpa only [Term.usesIn] using h)

private theorem operand_formed {ctx : PlaceCtx σ} {k : PlaceKind} {B : List String} {a b : Term}
    (h : affineFailure σ ctx k B a b (termFailure σ ctx k B a) (termFailure σ ctx k B b) = none) :
    termFailure σ ctx k B a = none ∧ termFailure σ ctx k B b = none := by
  cases ha : termFailure σ ctx k B a with
  | some e => simp [affineFailure, ha] at h
  | none =>
    cases hb : termFailure σ ctx k B b with
    | some e => simp [affineFailure, ha, hb] at h
    | none => exact ⟨rfl, rfl⟩

mutual
/-- Each use of a formed term, in formation's form, names a root of the place. -/
theorem term_uses (noInt : ∀ b s, σ.referent (σ.int b s) = none) {ctx : PlaceCtx σ} {k : PlaceKind}
    {B : List String} {bs : List Binder} (scope : Scoped B bs) :
    ∀ (e : Bool) (t whole : Term), termFailure σ ctx k B t = none →
      ∀ u ∈ Term.usesIn bs whole (t.normAt e), RootUse ctx k u
  | _, .lit .., _, _, u, hu => by simp [Term.normAt, Term.usesIn] at hu
  | e, .name x, whole, h, u, hu => by
    have hu : u ∈ Term.usesIn bs whole (.name x) := by
      cases e <;> simpa only [Term.normAt, Term.usesIn, if_true, Bool.false_eq_true, if_false] using hu
    simp only [Term.usesIn] at hu
    split at hu
    · cases hu
    · next free =>
      cases List.mem_singleton.mp hu
      have out : B.contains x = false := by rw [scope x]; simpa using free
      cases hr : ctx.rootTy k B x with
      | none => simp [termFailure, hr] at h
      | some ty => exact ⟨ty, (rootTy_free ctx k out).symm.trans hr, fun s => by cases s⟩
  | _, .entry t, whole, h, u, hu => by
    have ht : termFailure σ ctx k B t = none := by
      simp only [termFailure] at h
      split at h
      · cases h
      · split at h
        · split at h
          · exact h
          · cases h
        · cases h
    exact term_uses noInt scope true t whole ht u hu
  | e, .field t _, whole, h, u, hu => by
    cases h0 : termFailure σ ctx k B t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none => exact term_uses noInt scope e t whole h0 u (by simpa only [Term.normAt, Term.usesIn] using hu)
  | e, .payload t _ _, whole, h, u, hu => by
    cases h0 : termFailure σ ctx k B t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none => exact term_uses noInt scope e t whole h0 u (by simpa only [Term.normAt, Term.usesIn] using hu)
  | e, .measure t _, whole, h, u, hu => by
    cases h0 : termFailure σ ctx k B t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none => exact term_uses noInt scope e t whole h0 u (by simpa only [Term.normAt, Term.usesIn] using hu)
  | e, .deref t, whole, h, u, hu => by
    cases h0 : termFailure σ ctx k B t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none =>
      rcases deref_uses (by simpa only [Term.normAt] using hu) with ⟨x, hs, hx⟩ | hu
      · have ht : typeOf σ (ctx.rootTy k B) t = ctx.rootTy k B x := by
          rw [← typeOf_normAt _ e t]
          rcases hs with hs | hs <;> rw [hs] <;> rfl
        cases h1 : (ctx.rootTy k B x).bind σ.referent with
        | none =>
          cases h2 : readRootFailure ctx k B t <;> simp [termFailure, h0, h2, ht, h1, Option.orElse] at h
        | some rty =>
          obtain ⟨ty, hty, href⟩ := Option.bind_eq_some_iff.mp h1
          have out : B.contains x = false := by
            cases hB : B.contains x with
            | false => rfl
            | true =>
              rw [PlaceCtx.rootTy, hB, if_pos rfl] at hty
              cases hty
              rw [noInt] at href
              cases href
          refine ⟨ty, ?_, fun _ => by rw [href]; rfl⟩
          rw [hx, ← rootTy_free ctx k out, hty]
      · exact term_uses noInt scope e t whole h0 u hu
  | e, .index t i, whole, h, u, hu => by
    cases h0 : termFailure σ ctx k B t with
    | some e => simp [termFailure, h0, Option.orElse] at h
    | none =>
      cases h1 : termFailure σ ctx k B i with
      | some e =>
        cases h2 : readRootFailure ctx k B t <;> simp [termFailure, h0, h1, h2, Option.orElse] at h
      | none =>
        simp only [Term.normAt, Term.usesIn] at hu
        rcases List.mem_append.mp hu with hu | hu
        · exact term_uses noInt scope e t whole h0 u hu
        · exact term_uses noInt scope false i _ h1 u hu
  | _, .row _ _ args, _, h, u, hu => by
    cases h0 : termsFailure σ ctx k B args with
    | some e => simp [termFailure, h0] at h
    | none => exact terms_uses noInt scope args h0 u (by simpa only [Term.normAt, Term.usesIn] using hu)
  | e, .add a b, _, h, u, hu => by
    obtain ⟨ha, hb⟩ := operand_formed (by simpa only [termFailure] using h)
    simp only [Term.normAt, Term.usesIn] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact term_uses noInt scope e a _ ha u hu
    · exact term_uses noInt scope e b _ hb u hu
  | e, .sub a b, _, h, u, hu => by
    obtain ⟨ha, hb⟩ := operand_formed (by simpa only [termFailure] using h)
    simp only [Term.normAt, Term.usesIn] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact term_uses noInt scope e a _ ha u hu
    · exact term_uses noInt scope e b _ hb u hu
  | e, .mul a b, _, h, u, hu => by
    obtain ⟨ha, hb⟩ : termFailure σ ctx k B a = none ∧ termFailure σ ctx k B b = none := by
      refine operand_formed ?_
      simp only [termFailure] at h
      split at h
      · cases h
      · assumption
    simp only [Term.normAt, Term.usesIn] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact term_uses noInt scope e a _ ha u hu
    · exact term_uses noInt scope e b _ hb u hu

theorem terms_uses (noInt : ∀ b s, σ.referent (σ.int b s) = none) {ctx : PlaceCtx σ} {k : PlaceKind}
    {B : List String} {bs : List Binder} (scope : Scoped B bs) :
    ∀ ts : Terms, termsFailure σ ctx k B ts = none →
      ∀ u ∈ Terms.usesIn bs (Terms.normAt ts), RootUse ctx k u
  | .nil, _, u, hu => by simp [Terms.normAt, Terms.usesIn] at hu
  | .cons t r, h, u, hu => by
    cases h0 : termFailure σ ctx k B t with
    | some e => simp [termsFailure, h0] at h
    | none =>
      have h1 : termsFailure σ ctx k B r = none := by simpa [termsFailure, h0] using h
      simp only [Terms.normAt, Terms.usesIn] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact term_uses noInt scope false t _ h0 u hu
      · exact terms_uses noInt scope r h1 u hu
end

private theorem pair_uses (noInt : ∀ b s, σ.referent (σ.int b s) = none) {ctx : PlaceCtx σ} {k : PlaceKind}
    {B : List String} {bs : List Binder} (scope : Scoped B bs) {a b : Term}
    (ha : termFailure σ ctx k B a = none) (hb : termFailure σ ctx k B b = none) :
    ∀ u ∈ a.readUses bs ++ b.readUses bs, RootUse ctx k u := fun u hu =>
  (List.mem_append.mp hu).elim (term_uses noInt scope false a _ ha u) (term_uses noInt scope false b _ hb u)

theorem rel_uses (noInt : ∀ b s, σ.referent (σ.int b s) = none) {ctx : PlaceCtx σ} {k : PlaceKind}
    {B : List String} {bs : List Binder} (scope : Scoped B bs) :
    ∀ r : Rel, relFailure σ ctx k B r = none → ∀ u ∈ r.readUses bs, RootUse ctx k u
  | .truth1 q a, h, u, hu => by
    refine rel_uses noInt scope a ?_ u hu
    simp only [relFailure] at h
    split at h
    · cases h
    · exact h
  | .truth2 q a b, h, u, hu => by
    obtain ⟨ha, hb⟩ : relFailure σ ctx k B a = none ∧ relFailure σ ctx k B b = none := by
      simp only [relFailure] at h
      split at h
      · cases h
      · split at h
        · cases h
        · next ha => exact ⟨ha, h⟩
    exact (List.mem_append.mp hu).elim (rel_uses noInt scope a ha u) (rel_uses noInt scope b hb u)
  | .cmp _ a b, h, u, hu => by
    cases ha : termFailure σ ctx k B a with
    | some e => simp [relFailure, ha] at h
    | none =>
      cases hb : termFailure σ ctx k B b with
      | some e => simp [relFailure, ha, hb] at h
      | none => exact pair_uses noInt scope ha hb u hu
  | .defined q a b, h, u, hu => by
    simp only [relFailure] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h
      · next ha hb => exact pair_uses noInt scope ha hb u hu
  | .isV t _ _, h, u, hu => by
    simp only [relFailure] at h
    split at h
    · cases h
    · split at h
      · cases h
      · next ht => exact term_uses noInt scope false t _ ht u hu
  | .paired _ _, h, _, _ => by simp [relFailure] at h
  | .unchanged t, h, u, hu => by
    have ht : termFailure σ ctx k B t = none := by
      simp only [relFailure] at h
      split at h
      · cases h
      · split at h
        · split at h
          · exact h
          · cases h
        · cases h
    exact (List.mem_append.mp hu).elim (term_uses noInt scope false t _ ht u)
      (term_uses noInt scope true t _ ht u)
  | .bare t, h, u, hu => by
    cases t with
    | row q tys args =>
      simp only [relFailure] at h
      split at h
      · exact term_uses noInt scope false _ _ h u hu
      · cases h
    | _ => simp [relFailure] at h

private theorem binder_uses (noInt : ∀ b s, σ.referent (σ.int b s) = none) {ctx : PlaceCtx σ} {k : PlaceKind} :
    ∀ (rest : List Binder) {B : List String} {bs : List Binder}, Scoped B bs →
      rangesFailure σ ctx k B rest = none → ∀ u ∈ binderUses bs rest, RootUse ctx k u
  | [], _, _, _, _, u, hu => by simp [binderUses] at hu
  | b :: rest, B, bs, scope, h, u, hu => by
    simp only [rangesFailure] at h
    split at h
    · cases h
    · cases h
    · next lo hi =>
      simp only [binderUses, List.append_assoc] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact term_uses noInt scope false _ _ lo u hu
      · rcases List.mem_append.mp hu with hu | hu
        · exact term_uses noInt scope false _ _ hi u hu
        · refine binder_uses noInt rest (fun x => ?_) h u hu
          rw [List.contains_cons, List.any_append, scope x, List.any_cons, List.any_nil, Bool.or_false,
            Bool.or_comm, BEq.comm]

/-- Each use a formed clause makes names a root of its place, a reference
where it reads what the root names. -/
theorem stated_uses (noInt : ∀ b s, σ.referent (σ.int b s) = none) {ctx : PlaceCtx σ} {k : PlaceKind}
    {s : Stated} (h : statedFailure σ ctx k s = none) : ∀ u ∈ s.readUses, RootUse ctx k u := by
  intro u hu
  have empty : Scoped [] [] := fun _ => rfl
  cases s with
  | rel r =>
    simp only [statedFailure] at h
    split at h
    · cases h
    · exact rel_uses noInt empty r h u hu
  | range c =>
    simp only [statedFailure] at h
    split at h
    · cases h
    · simp only [rangeFailure] at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · next ranges =>
            split at h
            · cases h
            · next clauses =>
              rcases List.mem_append.mp hu with hu | hu
              · exact binder_uses noInt _ empty ranges u hu
              · obtain ⟨r, hr, hu⟩ := List.mem_flatMap.mp hu
                refine rel_uses noInt (B := c.binders.map (·.var) ++ []) (fun x => ?_) r
                  (List.findSome?_eq_none_iff.mp clauses r hr) u hu
                rw [List.append_nil, List.contains_eq_any_beq, List.any_map]
                congr 1
                funext b
                exact BEq.comm

end StateProof
end Kernel
