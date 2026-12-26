import Whitefoot.StateProof.CallWrites.Mixed
import Whitefoot.StateProof.Header.Observed

/-!
# Contents that differ only at listed places (STATE-5, #2128)

An iteration of a loop writes the places its header lists and nothing else, so
the content of a root at the end of one differs from the content on entering
the loop only there. `DiffersAt` says so of two contents, of the parts at the
paths `N` admits and below them. A sequence may be longer in the second
content, with vacant parts behind, at the paths `R` admits, as a growth leaves
it. A path is read with the tag of each value it steps into (`tagsTo`), since a
payload step names a part only of its own variant.

- `DiffersAt.trans`, `DiffersAt.mono`: one change after another, and more places.
- `DiffersAt.tags`: below no place of `N` the two contents have the same tags
  along a path.
- `DiffersAt.within`: a content with one part replaced by one that differs from it.
-/

namespace Kernel
namespace StateProof

/-- The steps of a path, each with the tag of the value it steps into. -/
def tagsTo : Option Owned → Path → List (Option Nat × Nat)
  | _, [] => []
  | w, i :: p => (w.bind Owned.tag?, i) :: tagsTo (w.bind fun a => a.at? [i]) p

/-- A set of places, each by the steps that lead to it (`tagsTo`). -/
abbrev PlaceSet := List (Option Nat × Nat) → Prop

/-- The places a set names from the value some steps lead to. -/
def placesBelow (N : PlaceSet) (s : List (Option Nat × Nat)) : PlaceSet :=
  fun r => N (s ++ r)

/-- The second content is the first but at the places of `N` and below them,
and at a place of `R` its sequence may be longer, by vacant parts. -/
inductive DiffersAt : PlaceSet → PlaceSet → Owned → Owned → Prop where
  | named {N R : PlaceSet} {a b : Owned} (here : N []) : DiffersAt N R a b
  | same {N R : PlaceSet} (a : Owned) : DiffersAt N R a a
  | parts {N R : PlaceSet} {hp : Bool} {t : Nat} {ps qs : Parts}
      (room : ps.length = qs.length ∨ (R [] ∧ ps.length ≤ qs.length))
      (one : ∀ i, ¬ N [(some t, i)] → ((ps.get? i).join = none ↔ (qs.get? i).join = none))
      (kids : ∀ i u v, (ps.get? i).join = some u → (qs.get? i).join = some v →
        DiffersAt (placesBelow N [(some t, i)]) (placesBelow R [(some t, i)]) u v) :
      DiffersAt N R (.agg hp t ps) (.agg hp t qs)

/-- `DiffersAt` of contents that may be absent. -/
def SlotDiffers (N R : PlaceSet) (x y : Option Owned) : Prop :=
  N [] ∨ (x = none ∧ y = none) ∨ ∃ u v, x = some u ∧ y = some v ∧ DiffersAt N R u v

variable {N R N' R' : PlaceSet}

theorem DiffersAt.trans {a b : Owned} (first : DiffersAt N R a b) :
    ∀ {c : Owned}, DiffersAt N R b c → DiffersAt N R a c := by
  induction first with
  | named here => exact fun _ => .named here
  | same a => exact fun next => next
  | parts room one kids ih =>
    intro c next
    cases next with
    | named here => exact .named here
    | same => exact .parts room one kids
    | parts room' one' kids' =>
      refine .parts ?_ (fun i n => (one i n).trans (one' i n)) fun i u w hu hw => ?_
      · rcases room with h | ⟨r, h⟩ <;> rcases room' with h' | ⟨r', h'⟩
        · exact .inl (h.trans h')
        · exact .inr ⟨r', by omega⟩
        · exact .inr ⟨r, by omega⟩
        · exact .inr ⟨r, by omega⟩
      · refine Classical.byCases (fun n => .named n) fun n => ?_
        cases hv : (Parts.get? _ i).join with
        | none =>
          rw [(one i n).2 hv] at hu
          cases hu
        | some v => exact ih i u v hu hv (kids' i v w hv hw)

theorem DiffersAt.mono {a b : Owned} (h : DiffersAt N R a b) : ∀ {N' R' : PlaceSet},
    (∀ r, N r → N' r) → (∀ r, R r → R' r ∨ N' r) → DiffersAt N' R' a b := by
  induction h with
  | named here => exact fun more _ => .named (more _ here)
  | same a => exact fun _ _ => .same a
  | @parts N R hp t ps qs room one kids ih =>
    intro N' R' more rooms
    have rest : (ps.length = qs.length ∨ (R' [] ∧ ps.length ≤ qs.length)) →
        DiffersAt N' R' (.agg hp t ps) (.agg hp t qs) := fun room => .parts room (fun i n => one i fun m => n (more _ m))
      fun i u v hu hv => ih i u v hu hv (fun r => more _) fun r => rooms _
    rcases room with h | ⟨r, h⟩
    · exact rest (.inl h)
    · rcases rooms _ r with r | n
      · exact rest (.inr ⟨r, h⟩)
      · exact .named n

theorem tagsTo_cons (w : Option Owned) (i : Nat) (p : Path) :
    tagsTo w (i :: p) = (w.bind Owned.tag?, i) :: tagsTo (w.bind fun a => a.at? [i]) p := rfl

theorem tagsTo_agg (hp : Bool) (t : Nat) (ps : Parts) (i : Nat) (p : Path) :
    tagsTo (some (.agg hp t ps)) (i :: p) = (some t, i) :: tagsTo (ps.get? i).join p := by
  rw [tagsTo_cons, Option.bind_some, Option.bind_some, at_part]
  rfl

theorem tagsTo_append : ∀ (p : Path) (w : Option Owned) (q : Path),
    tagsTo w (p ++ q) = tagsTo w p ++ tagsTo (w.bind fun a => a.at? p) q
  | [], w, q => by
    cases w <;> simp [tagsTo, Owned.at?]
  | i :: p, w, q => by
    rw [List.cons_append, tagsTo_cons, tagsTo_cons, tagsTo_append p, List.cons_append]
    congr 2
    cases w with
    | none => rfl
    | some a => exact congrArg (fun z => tagsTo z q) (at_cons a i p).symm

/-- Along a path that leads into no place of `N` the two contents have the
same tags. -/
theorem DiffersAt.tags {a b : Owned} (h : DiffersAt N R a b) : (∀ r s, N r → N (r ++ s)) → ∀ p : Path,
    N (tagsTo (some a) p) ∨ tagsTo (some a) p = tagsTo (some b) p := by
  induction h with
  | named here => exact fun closed p => .inl (closed [] _ here)
  | same a => exact fun _ _ => .inr rfl
  | @parts N R hp t ps qs room one kids ih =>
    intro closed p
    cases p with
    | nil => exact .inr rfl
    | cons i p =>
      rw [tagsTo_agg, tagsTo_agg]
      refine Classical.byCases (fun n => .inl (closed [(some t, i)] _ n)) fun n => ?_
      cases hu : (ps.get? i).join with
      | none =>
        rw [(one i n).1 hu]
        exact .inr rfl
      | some u =>
        cases hv : (qs.get? i).join with
        | none =>
          rw [(one i n).2 hv] at hu
          cases hu
        | some v =>
          rcases ih i u v hu hv (fun r s => closed ((some t, i) :: r) s) p with h | h
          · exact .inl h
          · exact .inr (congrArg _ h)

/-- A content with a part replaced differs from it where the new part differs
from the old one. No value above the part is a map. -/
theorem DiffersAt.within : ∀ (rest : Path) (i : Nat) {N R : PlaceSet} {a b : Owned} {v : Option Owned},
    a.setAt (i :: rest) v = some b →
    (∀ (q : Path) (m : Sparse), q <+: i :: rest → q ≠ i :: rest → a.at? q ≠ some (.keyed m)) →
    SlotDiffers (placesBelow N (tagsTo (some a) (i :: rest))) (placesBelow R (tagsTo (some a) (i :: rest)))
      (a.at? (i :: rest)) v → DiffersAt N R a b := by
  have step : ∀ {N R : PlaceSet} {hp : Bool} {t i : Nat} {ps : Parts} {b : Owned}
      {v : Option Owned}, (Owned.agg hp t ps).setAt [i] v = some b →
      SlotDiffers (placesBelow N [(some t, i)]) (placesBelow R [(some t, i)]) (ps.get? i).join v →
      DiffersAt N R (.agg hp t ps) b := by
    intro N R hp t i ps b v h inner
    obtain ⟨qs, hs, rfl⟩ := WinFacts.setAt_one_agg h
    have mine : (qs.get? i).join = v := by rw [WinFacts.get?_set?_self ps i v qs hs]; rfl
    refine .parts (.inl (parts_set_length i ps qs v hs)) (fun j n => ?_) fun j u w hu hw => ?_
    · by_cases e : j = i
      · subst e
        rw [mine]
        rcases inner with n' | ⟨h1, h2⟩ | ⟨_, _, h1, h2, _⟩
        · exact absurd n' n
        · rw [h1, h2]
        · rw [h1, h2]
          exact ⟨(nomatch ·), (nomatch ·)⟩
      · rw [WinFacts.get?_set?_ne ps i v qs j hs e]
    · by_cases e : j = i
      · subst e
        rw [mine] at hw
        rcases inner with n' | ⟨h1, _⟩ | ⟨_, _, h1, h2, d⟩
        · exact .named n'
        · rw [h1] at hu
          cases hu
        · rw [h1] at hu
          rw [h2] at hw
          cases hu
          cases hw
          exact d
      · rw [WinFacts.get?_set?_ne ps i v qs j hs e, hu] at hw
        cases hw
        exact .same _
  intro rest
  induction rest with
  | nil =>
    intro i N R a b v h plain inner
    cases a with
    | agg hp t ps =>
      rw [tagsTo_agg, at_part] at inner
      exact step h inner
    | keyed m => exact absurd (by simp [Owned.at?]) (plain [] m List.nil_prefix (fun e => nomatch e))
    | _ => simp [Owned.setAt] at h
  | cons k ks ih =>
    intro i N R a b v h plain inner
    obtain ⟨c, c', hc, hset, hz⟩ := setAt_cons h
    cases a with
    | agg hp t ps =>
      have hc' := hc
      rw [at_part] at hc'
      refine step hz ?_
      rw [hc']
      refine .inr (.inr ⟨c, c', rfl, rfl, ih k hset (fun q m pre ne at_ => ?_) ?_⟩)
      · refine plain (i :: q) m (List.cons_prefix_cons.2 ⟨rfl, pre⟩) (fun e => ne (List.cons.inj e).2) ?_
        rw [at_cons, hc]
        exact at_
      · rw [tagsTo_agg, at_cons, hc, hc', Option.bind_some] at inner
        exact inner
    | keyed m => exact absurd (by simp [Owned.at?]) (plain [] m List.nil_prefix (fun e => nomatch e))
    | _ => simp [Owned.setAt] at h

/-! ## What an overlay of the first content is -/

/-- The value `z` can take `x`'s part at the path: each has a sequence the part
is directly in, and `z`'s has the part. -/
def Fits (z x : Owned) (p : Path) : Prop :=
  p = [] ∨ ∃ (q : Path) (i : Nat) (hp hp' : Bool) (t t' : Nat) (ps qs : Parts), p = q ++ [i] ∧
    z.at? q = some (.agg hp t ps) ∧ i < ps.length ∧ x.at? q = some (.agg hp' t' qs)

/-- The value `z` holds what `x` does at the places of `N`. -/
def TakesAt (N : PlaceSet) (z x : Owned) : Prop :=
  ∀ p, N (tagsTo (some z) p) → Fits z x p → z.at? p = x.at? p

/-- The sequences of `z` at the places of `R` are as long as those of `x`. -/
def Roomy (R : PlaceSet) (z x : Owned) : Prop :=
  ∀ p hp t ps qs, R (tagsTo (some z) p) → z.at? p = some (.agg hp t ps) → x.at? p = some (.agg hp t qs) →
    qs.length ≤ ps.length

theorem TakesAt.child {hp hp' : Bool} {t t' i : Nat} {rs xs : Parts} {w u : Owned}
    (h : TakesAt N (.agg hp t rs) (.agg hp' t' xs)) (hw : (rs.get? i).join = some w) (hu : (xs.get? i).join = some u) :
    TakesAt (placesBelow N [(some t, i)]) w u := by
  have atw : (Owned.agg hp t rs).at? [i] = some w := (at_part hp t rs i).trans hw
  have atu : (Owned.agg hp' t' xs).at? [i] = some u := (at_part hp' t' xs i).trans hu
  intro p n fits
  have one := h (i :: p) (by rw [tagsTo_agg, hw]; exact n) ?_
  · rw [at_cons, atw, at_cons, atu] at one
    exact one
  · rcases fits with rfl | ⟨q, j, hp1, hp2, t1, t2, ps, qs, rfl, h1, h2, h3⟩
    · refine .inr ⟨[], i, hp, hp', t, t', rs, xs, rfl, by simp [Owned.at?], ?_, by simp [Owned.at?]⟩
      cases hg : rs.get? i with
      | none =>
        rw [hg] at hw
        cases hw
      | some o => exact get?_lt rs i o hg
    · refine .inr ⟨i :: q, j, hp1, hp2, t1, t2, ps, qs, rfl, ?_, h2, ?_⟩
      · rw [at_cons, atw]
        exact h1
      · rw [at_cons, atu]
        exact h3

theorem Roomy.child {hp hp' : Bool} {t t' i : Nat} {rs xs : Parts} {w u : Owned}
    (h : Roomy R (.agg hp t rs) (.agg hp' t' xs)) (hw : (rs.get? i).join = some w) (hu : (xs.get? i).join = some u) :
    Roomy (placesBelow R [(some t, i)]) w u := by
  intro p hp1 t1 ps qs r h1 h2
  refine h (i :: p) hp1 t1 ps qs (by rw [tagsTo_agg, hw]; exact r) ?_ ?_
  · rw [at_cons, at_part, hw]
    exact h1
  · rw [at_cons, at_part, hu]
    exact h2

/-- What differs from a sequence is one, of the same tag. -/
theorem DiffersAt.from_agg {hp : Bool} {t : Nat} {ps : Parts} {b : Owned} (h : DiffersAt N R (.agg hp t ps) b) :
    N [] ∨ ∃ qs, b = .agg hp t qs ∧ (ps.length = qs.length ∨ (R [] ∧ ps.length ≤ qs.length)) ∧
      (∀ i, ¬ N [(some t, i)] → ((ps.get? i).join = none ↔ (qs.get? i).join = none)) ∧
      ∀ i u v, (ps.get? i).join = some u → (qs.get? i).join = some v →
        DiffersAt (placesBelow N [(some t, i)]) (placesBelow R [(some t, i)]) u v := by
  cases h with
  | named here => exact .inl here
  | same =>
    refine .inr ⟨ps, rfl, .inl rfl, fun _ _ => Iff.rfl, fun i u v hu hv => ?_⟩
    rw [hu] at hv
    cases hv
    exact .same u
  | parts room one kids => exact .inr ⟨_, rfl, room, one, kids⟩

/-- And so is what a sequence differs from. -/
theorem DiffersAt.to_agg {hp : Bool} {t : Nat} {qs : Parts} {a : Owned} (h : DiffersAt N R a (.agg hp t qs)) :
    N [] ∨ ∃ ps, a = .agg hp t ps ∧ (ps.length = qs.length ∨ (R [] ∧ ps.length ≤ qs.length)) ∧
      (∀ i, ¬ N [(some t, i)] → ((ps.get? i).join = none ↔ (qs.get? i).join = none)) ∧
      ∀ i u v, (ps.get? i).join = some u → (qs.get? i).join = some v →
        DiffersAt (placesBelow N [(some t, i)]) (placesBelow R [(some t, i)]) u v := by
  cases h with
  | named here => exact .inl here
  | same =>
    refine .inr ⟨qs, rfl, .inl rfl, fun _ _ => Iff.rfl, fun i u v hu hv => ?_⟩
    rw [hu] at hv
    cases hv
    exact .same u
  | parts room one kids => exact .inr ⟨_, rfl, room, one, kids⟩

/-- A content that is no sequence differs from another only as a whole. -/
theorem DiffersAt.plain {a b : Owned} (h : DiffersAt N R a b) (no : ∀ hp t ps, a ≠ .agg hp t ps) : N [] ∨ a = b := by
  cases h with
  | named here => exact .inl here
  | same => exact .inr rfl
  | parts => exact absurd rfl (no _ _ _)

end StateProof
end Kernel
