module

public import Whitefoot.StateProof.CallWrites.Mixed
public import Whitefoot.StateProof.Header.Observed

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
- `DiffersAt.at_`: and what they hold there differs so too.
- `DiffersAt.refill`, `DiffersAt.write`, `DiffersAt.grow`: a content with one
  part replaced, or a sequence of it made longer.
- `TakesAt`, `Roomy`: what an overlay of the first content takes of a third.
-/

@[expose] public section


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

  | keyed {N R : PlaceSet} {ps qs : Sparse}
      (layout : ps.numbers = qs.numbers)
      (one : ∀ i, ¬ N [(none, i)] → (ps.get i = none ↔ qs.get i = none))
      (kids : ∀ i u v, ps.get i = some u → qs.get i = some v →
        DiffersAt (placesBelow N [(none, i)]) (placesBelow R [(none, i)]) u v) :
      DiffersAt N R (.keyed ps) (.keyed qs)

/-- `DiffersAt` of contents that may be absent. -/
def SlotDiffers (N R : PlaceSet) (x y : Option Owned) : Prop :=
  N [] ∨ (x = none ∧ y = none) ∨ ∃ u v, x = some u ∧ y = some v ∧ DiffersAt N R u v

variable {N R N' R' : PlaceSet}

/-- Combine the comparisons of all logical keys, including unstored defaults. -/
theorem DiffersAt.of_slots {a b : Sparse} (layout : a.numbers = b.numbers)
    (slots : ∀ i, SlotDiffers (placesBelow N [(none, i)]) (placesBelow R [(none, i)]) (a.get i) (b.get i)) :
    DiffersAt N R (.keyed a) (.keyed b) := by
  refine .keyed layout (fun i out => ?_) fun i u v hu hv => ?_
  · rcases slots i with here | ⟨ha, hb⟩ | ⟨_, _, ha, hb, _⟩
    · exact absurd here out
    · rw [ha, hb]
    · simp [ha, hb]
  · rcases slots i with here | ⟨ha, _⟩ | ⟨_, _, ha, hb, d⟩
    · exact .named here
    · rw [ha] at hu
      cases hu
    · rw [ha] at hu
      rw [hb] at hv
      cases hu
      cases hv
      exact d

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

  | @keyed _ _ _ mid layout one kids ih =>
    intro c next
    cases next with
    | named here => exact .named here
    | same => exact .keyed layout one kids
    | keyed layout' one' kids' =>
      refine .keyed (layout.trans layout') (fun i n => (one i n).trans (one' i n)) fun i u w hu hw => ?_
      · refine Classical.byCases (fun n => .named n) fun n => ?_
        cases hv : mid.get i with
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

  | keyed layout one kids ih =>
    intro N' R' more rooms
    exact .keyed layout (fun i n => one i fun m => n (more _ m))
      fun i u v hu hv => ih i u v hu hv (fun r => more _) fun r => rooms _

theorem at_keyed (s : Sparse) (i : Nat) : (Owned.keyed s).at? [i] = s.get i := by
  simp only [Owned.at?]
  cases s.get i <;> rfl

theorem tagsTo_cons (w : Option Owned) (i : Nat) (p : Path) :
    tagsTo w (i :: p) = (w.bind Owned.tag?, i) :: tagsTo (w.bind fun a => a.at? [i]) p := rfl

theorem tagsTo_agg (hp : Bool) (t : Nat) (ps : Parts) (i : Nat) (p : Path) :
    tagsTo (some (.agg hp t ps)) (i :: p) = (some t, i) :: tagsTo (ps.get? i).join p := by
  rw [tagsTo_cons, Option.bind_some, Option.bind_some, at_part]
  rfl

theorem tagsTo_keyed (ps : Sparse) (i : Nat) (p : Path) :
    tagsTo (some (.keyed ps)) (i :: p) = (none, i) :: tagsTo (ps.get i) p := by
  rw [tagsTo_cons, Option.bind_some, Option.bind_some, at_keyed]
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

/-- A change of tag below a listed prefix leaves the path listed
in both versions, even though the rest of the tags may differ. -/
theorem DiffersAt.listed_or_tags {a b : Owned} (h : DiffersAt N R a b) : (∀ r s, N r → N (r ++ s)) → ∀ p : Path,
    (N (tagsTo (some a) p) ∧ N (tagsTo (some b) p)) ∨ tagsTo (some a) p = tagsTo (some b) p := by
  induction h with
  | named here => exact fun closed p => .inl ⟨closed [] _ here, closed [] _ here⟩
  | same a => exact fun _ _ => .inr rfl
  | @parts N R hp t ps qs room one kids ih =>
    intro closed p
    cases p with
    | nil => exact .inr rfl
    | cons i p =>
      rw [tagsTo_agg, tagsTo_agg]
      refine Classical.byCases (fun n => .inl ⟨closed [(some t, i)] _ n, closed [(some t, i)] _ n⟩) fun n => ?_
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

  | @keyed N R ps qs _ one _ ih =>
    intro closed p
    cases p with
    | nil => exact .inr rfl
    | cons i p =>
      rw [tagsTo_keyed, tagsTo_keyed]
      refine Classical.byCases (fun n => .inl ⟨closed [(none, i)] _ n, closed [(none, i)] _ n⟩) fun n => ?_
      cases hu : (ps.get i) with
      | none =>
        rw [(one i n).1 hu]
        exact .inr rfl
      | some u =>
        cases hv : (qs.get i) with
        | none =>
          rw [(one i n).2 hv] at hu
          cases hu
        | some v =>
          rcases ih i u v hu hv (fun r s => closed ((none, i) :: r) s) p with h | h
          · exact .inl h
          · exact .inr (congrArg _ h)

/-- Along a path that leads into no place of `N` the two contents have the
same tags. -/
theorem DiffersAt.tags {a b : Owned} (h : DiffersAt N R a b) : (∀ r s, N r → N (r ++ s)) → ∀ p : Path,
    N (tagsTo (some a) p) ∨ tagsTo (some a) p = tagsTo (some b) p := by
  exact fun closed p => (h.listed_or_tags closed p).imp_left And.left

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

theorem DiffersAt.to_keyed {qs : Sparse} {a : Owned} (h : DiffersAt N R a (.keyed qs)) :
    N [] ∨ ∃ ps, a = .keyed ps ∧ ps.numbers = qs.numbers ∧
      (∀ i, ¬ N [(none, i)] → ((ps.get i) = none ↔ (qs.get i) = none)) ∧
      ∀ i u v, (ps.get i) = some u → (qs.get i) = some v →
        DiffersAt (placesBelow N [(none, i)]) (placesBelow R [(none, i)]) u v := by
  cases h with
  | named here => exact .inl here
  | same =>
    refine .inr ⟨qs, rfl, rfl, fun _ _ => Iff.rfl, fun i u v hu hv => ?_⟩
    rw [hu] at hv
    cases hv
    exact .same u
  | keyed layout one kids => exact .inr ⟨_, rfl, layout, one, kids⟩

/-- What two such contents hold along a path differs so too. -/
theorem DiffersAt.at_ {a b : Owned} (h : DiffersAt N R a b) : (∀ r s, N r → N (r ++ s)) → ∀ p : Path,
    SlotDiffers (placesBelow N (tagsTo (some a) p)) (placesBelow R (tagsTo (some a) p)) (a.at? p) (b.at? p) := by
  induction h with
  | named here => exact fun closed p => .inl (by simpa [placesBelow] using closed [] (tagsTo _ p) here)
  | same a =>
    intro _ p
    cases a.at? p with
    | none => exact .inr (.inl ⟨rfl, rfl⟩)
    | some u => exact .inr (.inr ⟨u, u, rfl, rfl, .same u⟩)
  | @parts N R hp t ps qs room one kids ih =>
    intro closed p
    cases p with
    | nil => exact .inr (.inr ⟨.agg hp t ps, .agg hp t qs, by simp [Owned.at?], by simp [Owned.at?], .parts room one kids⟩)
    | cons i p =>
      rw [tagsTo_agg, at_cons (.agg hp t ps) i p, at_cons (.agg hp t qs) i p, at_part, at_part]
      by_cases n : N [(some t, i)]
      · exact .inl (by simpa [placesBelow] using closed [(some t, i)] (tagsTo (ps.get? i).join p) n)
      · cases hu : (ps.get? i).join with
        | none =>
          rw [(one i n).1 hu]
          exact .inr (.inl ⟨rfl, rfl⟩)
        | some u =>
          cases hv : (qs.get? i).join with
          | none =>
            rw [(one i n).2 hv] at hu
            cases hu
          | some v => exact ih i u v hu hv (fun r s => closed ((some t, i) :: r) s) p

  | @keyed N R ps qs layout one kids ih =>
    intro closed p
    cases p with
    | nil => exact .inr (.inr ⟨.keyed ps, .keyed qs, by simp [Owned.at?], by simp [Owned.at?], .keyed layout one kids⟩)
    | cons i p =>
      rw [tagsTo_keyed, at_cons (.keyed ps) i p, at_cons (.keyed qs) i p, at_keyed, at_keyed]
      by_cases n : N [(none, i)]
      · exact .inl (by simpa [placesBelow] using closed [(none, i)] (tagsTo (ps.get i) p) n)
      · cases hu : (ps.get i) with
        | none =>
          rw [(one i n).1 hu]
          exact .inr (.inl ⟨rfl, rfl⟩)
        | some u =>
          cases hv : (qs.get i) with
          | none =>
            rw [(one i n).2 hv] at hu
            cases hu
          | some v => exact ih i u v hu hv (fun r s => closed ((none, i) :: r) s) p

/-- The second of two contents that differ at the places of `N'`, with a part
replaced by one that differs from the first content's there as `N` admits:
the two then differ at the places of `N`, where every other place of `N'` is
one. -/
theorem DiffersAt.refill : ∀ (q : Path) {N' N R : PlaceSet} {a b c : Owned} {v : Option Owned},
    DiffersAt N' R a b → (∀ s, N' s → N s ∨ tagsTo (some a) q <+: s) → b.setAt q v = some c →
    SlotDiffers (placesBelow N (tagsTo (some a) q)) (placesBelow R (tagsTo (some a) q)) (a.at? q) v →
      DiffersAt N R a c := by
  intro q
  induction q with
  | nil =>
    intro _ _ _ _ b _ _ _ _ h
    cases b <;> simp [Owned.setAt] at h
  | cons i rest ih =>
    intro N' N R a b c v differs places set inner
    refine Classical.byCases (p := N []) (.named ·) fun apart => ?_
    have apart' : ¬ N' [] := fun n => (places [] n).elim apart fun h => by simp [tagsTo] at h
    cases b with
    | keyed qs =>
      rcases differs.to_keyed with h | ⟨ps, rfl, layout, one, kids⟩
      · exact absurd h apart'
      rw [tagsTo_keyed] at places inner
      have beside : ∀ j r, j ≠ i → N' ((none, j) :: r) → N ((none, j) :: r) := fun j r ne n =>
        (places _ n).elim id fun h => absurd (Prod.mk.inj (List.cons_prefix_cons.1 h).1).2.symm ne
      have step : ∀ v' : Option Owned, (Owned.keyed qs).setAt [i] v' = some c →
          SlotDiffers (placesBelow N [(none, i)]) (placesBelow R [(none, i)]) (ps.get i) v' →
          DiffersAt N R (.keyed ps) c := by
        intro v' h inner
        change qs.set? i v' = some c at h
        obtain ⟨rs, rfl, get⟩ := Sparse.set_spec h
        have mine : rs.get i = v' := by simp [get]
        refine .keyed (layout.trans (Sparse.set_numbers h rs rfl).symm) (fun j n => ?_) fun j u w hu hw => ?_
        · by_cases e : j = i
          · subst e
            rw [mine]
            rcases inner with n' | ⟨h1, h2⟩ | ⟨_, _, h1, h2, _⟩
            · exact absurd n' n
            · rw [h1, h2]
            · rw [h1, h2]
              exact ⟨(nomatch ·), (nomatch ·)⟩
          · rw [get j, ite_eq_right e]
            exact one j fun n' => n (beside j [] e n')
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
          · rw [get j, ite_eq_right e] at hw
            exact (kids j u w hu hw).mono (fun r => beside j r e) fun _ r => .inl r
      cases rest with
      | nil =>
        rw [at_keyed] at inner
        exact step v set inner
      | cons k ks =>
        obtain ⟨c0, c1, hc, hset, hz⟩ := setAt_cons set
        refine step (some c1) hz ?_
        refine Classical.byCases (fun n => .inl n) fun n => ?_
        have n' : ¬ N' [(none, i)] := fun m => (places _ m).elim n fun h => by
          simp [tagsTo, List.cons_prefix_cons] at h
        have hc' : (qs.get i) = some c0 := (at_keyed qs i).symm.trans hc
        cases hu : (ps.get i) with
        | none =>
          rw [(one i n').1 hu] at hc'
          cases hc'
        | some u =>
          rw [hu] at places inner
          rw [at_cons, at_keyed, hu, Option.bind_some] at inner
          refine .inr (.inr ⟨u, c1, rfl, rfl, ih (kids i u c0 hu hc') (fun s m => ?_) hset inner⟩)
          · exact (places _ m).imp id fun h => (List.cons_prefix_cons.1 h).2
    | agg hp t qs =>
      rcases differs.to_agg with h | ⟨ps, rfl, room, one, kids⟩
      · exact absurd h apart'
      rw [tagsTo_agg] at places inner
      have beside : ∀ j r, j ≠ i → N' ((some t, j) :: r) → N ((some t, j) :: r) := fun j r ne n =>
        (places _ n).elim id fun h => absurd (Prod.mk.inj (List.cons_prefix_cons.1 h).1).2.symm ne
      have step : ∀ v' : Option Owned, (Owned.agg hp t qs).setAt [i] v' = some c →
          SlotDiffers (placesBelow N [(some t, i)]) (placesBelow R [(some t, i)]) (ps.get? i).join v' →
          DiffersAt N R (.agg hp t ps) c := by
        intro v' h inner
        obtain ⟨rs, hs, rfl⟩ := WinFacts.setAt_one_agg h
        have mine : (rs.get? i).join = v' := by rw [WinFacts.get?_set?_self qs i v' rs hs]; rfl
        have len := parts_set_length i qs rs v' hs
        refine .parts (by rw [← len]; exact room) (fun j n => ?_) fun j u w hu hw => ?_
        · by_cases e : j = i
          · subst e
            rw [mine]
            rcases inner with n' | ⟨h1, h2⟩ | ⟨_, _, h1, h2, _⟩
            · exact absurd n' n
            · rw [h1, h2]
            · rw [h1, h2]
              exact ⟨(nomatch ·), (nomatch ·)⟩
          · rw [WinFacts.get?_set?_ne qs i v' rs j hs e]
            exact one j fun n' => n (beside j [] e n')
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
          · rw [WinFacts.get?_set?_ne qs i v' rs j hs e] at hw
            exact (kids j u w hu hw).mono (fun r => beside j r e) fun _ r => .inl r
      cases rest with
      | nil =>
        rw [at_part] at inner
        exact step v set inner
      | cons k ks =>
        obtain ⟨c0, c1, hc, hset, hz⟩ := setAt_cons set
        refine step (some c1) hz ?_
        refine Classical.byCases (fun n => .inl n) fun n => ?_
        have n' : ¬ N' [(some t, i)] := fun m => (places _ m).elim n fun h => by
          simp [tagsTo, List.cons_prefix_cons] at h
        have hc' : (qs.get? i).join = some c0 := (at_part hp t qs i).symm.trans hc
        cases hu : (ps.get? i).join with
        | none =>
          rw [(one i n').1 hu] at hc'
          cases hc'
        | some u =>
          rw [hu] at places inner
          rw [at_cons, at_part, hu, Option.bind_some] at inner
          refine .inr (.inr ⟨u, c1, rfl, rfl, ih (kids i u c0 hu hc') (fun s m => ?_) hset inner⟩)
          · exact (places _ m).imp id fun h => (List.cons_prefix_cons.1 h).2
    | _ => simp [Owned.setAt] at set

/-- A write at a place of `N`. -/
theorem DiffersAt.write {a b c : Owned} {q : Path} {v : Option Owned} (h : DiffersAt N R a b)
    (named : N (tagsTo (some a) q)) (set : b.setAt q v = some c) :
    DiffersAt N R a c :=
  h.refill q (fun _ => .inl) set
    (.inl (by simpa [placesBelow] using named))

/-- A sequence made longer at a place of `R`, by vacant parts. -/
theorem DiffersAt.grow {a b c : Owned} {q : Path} {hp : Bool} {t n : Nat} {ps : Parts}
    (closed : ∀ r s, N r → N (r ++ s)) (h : DiffersAt N R a b)
    (named : N (tagsTo (some a) q) ∨ R (tagsTo (some a) q)) (at_ : b.at? q = some (.agg hp t ps))
    (set : b.setAt q (some (.agg hp t (ps.withRoom n))) = some c) :
    DiffersAt N R a c := by
  rcases named with named | room
  · exact h.write named set
  refine h.refill q (fun _ => .inl) set ?_
  rcases h.at_ closed q with h | ⟨_, h2⟩ | ⟨u, w, h1, h2, d⟩
  · exact .inl h
  · rw [at_] at h2
    cases h2
  · rw [at_] at h2
    cases h2
    refine .inr (.inr ⟨u, _, h1, rfl, d.trans (.parts (.inr ⟨by simpa [placesBelow] using room, ?_⟩) (fun i _ => ?_)
      fun i x y hx hy => ?_)⟩)
    · rw [withRoom_length]
      omega
    · rw [withRoom_get]
    · rw [withRoom_get, hx] at hy
      cases hy
      exact .same x

/-! ## What an overlay of the first content is -/

/-- The values above the path in `w` are sequences, each with the part the path
goes on to. -/
def Reaches (w : Owned) (p : Path) : Prop :=
  ∀ q i, q ++ [i] <+: p → ∃ hp t ps, w.at? q = some (.agg hp t ps) ∧ i < ps.length

/-- A keyed table has a logical slot even for an unstored key. -/
def ReachesWithKeys (w : Owned) (p : Path) : Prop :=
  ∀ q i, q ++ [i] <+: p →
    (∃ hp t ps, w.at? q = some (.agg hp t ps) ∧ i < ps.length) ∨
    ∃ s, w.at? q = some (.keyed s)

theorem Reaches.withKeys {w : Owned} {p : Path} (h : Reaches w p) : ReachesWithKeys w p :=
  fun q i pre => .inl (h q i pre)

namespace ReachesWithKeys

theorem key (s : Sparse) (i : Nat) : ReachesWithKeys (.keyed s) [i] := by
  intro q j pre
  cases q with
  | nil => exact .inr ⟨s, rfl⟩
  | cons => simp [List.cons_prefix_cons] at pre

theorem step {x w : Owned} {i : Nat} {p : Path} (h : ReachesWithKeys w p)
    (first : ReachesWithKeys x [i]) (hw : x.at? [i] = some w) : ReachesWithKeys x (i :: p) := by
  intro q j pre
  cases q with
  | nil =>
    obtain rfl := (List.cons_prefix_cons.1 pre).1
    exact first [] _ (List.prefix_refl _)
  | cons k q =>
    obtain ⟨rfl, tail⟩ := List.cons_prefix_cons.1 pre
    rw [at_cons, hw, Option.bind_some]
    exact h q j tail

end ReachesWithKeys

/-- The content has a value where a part at the path is directly in. -/
def HasAbove (x : Owned) (p : Path) : Prop :=
  (x.at? p.dropLast).isSome = true

/-- The value `z` holds what `x` does at the places of `N`, where `z` has the
part and `x` the value the part is directly in. -/
def TakesAt (N : PlaceSet) (z x : Owned) : Prop :=
  ∀ p, N (tagsTo (some z) p) → ReachesWithKeys z p → HasAbove x p → z.at? p = x.at? p

/-- The sequences of `z` at the places of `R` are as long as those of `x` with the same
tag, however each is stored. -/
def Roomy (R : PlaceSet) (z x : Owned) : Prop :=
  ∀ p hp hp' t ps qs, R (tagsTo (some z) p) → ReachesWithKeys z p → z.at? p = some (.agg hp t ps) →
    x.at? p = some (.agg hp' t qs) → qs.length ≤ ps.length

theorem Reaches.nil (w : Owned) : Reaches w [] := fun q i h => by simp at h

theorem Reaches.above {w : Owned} {p q : Path} (h : Reaches w q) (le : p <+: q) : Reaches w p :=
  fun x i pre => h x i (pre.trans le)

theorem Reaches.one {hp : Bool} {t i : Nat} {ps : Parts} (h : i < ps.length) : Reaches (.agg hp t ps) [i] := by
  intro q j pre
  cases q with
  | nil =>
    obtain rfl : j = i := (List.cons_prefix_cons.1 pre).1
    exact ⟨hp, t, ps, by simp [Owned.at?], h⟩
  | cons k q => simp [List.cons_prefix_cons] at pre

theorem ReachesWithKeys.nil (w : Owned) : ReachesWithKeys w [] := (Reaches.nil w).withKeys

theorem ReachesWithKeys.one {hp : Bool} {t i : Nat} {ps : Parts} (h : i < ps.length) :
    ReachesWithKeys (.agg hp t ps) [i] := (Reaches.one h).withKeys

theorem ReachesWithKeys.cons {hp : Bool} {t i : Nat} {ps : Parts} {w : Owned} {p : Path}
    (hw : (ps.get? i).join = some w) (h : ReachesWithKeys w p) :
    ReachesWithKeys (.agg hp t ps) (i :: p) := by
  refine h.step (.one ?_) ((at_part hp t ps i).trans hw)
  cases got : ps.get? i with
  | none => rw [got] at hw; cases hw
  | some x => exact get?_lt _ _ _ got

theorem setAt_reaches {o w : Owned} {p : Path} {y : Option Owned}
    (set : o.setAt p y = some w) : ReachesWithKeys o p := by
  induction p generalizing o w with
  | nil => exact .nil _
  | cons i rest ih =>
    have first : ∀ {z : Owned} {v : Option Owned}, o.setAt [i] v = some z → ReachesWithKeys o [i] := by
      intro z v put
      cases o
      case keyed => exact .key _ _
      case agg hp t ps =>
        obtain ⟨_, hs, _⟩ := WinFacts.setAt_one_agg put
        exact .one ((set?_isSome ps i v).1 (by rw [hs]; rfl))
      all_goals cases put
    cases rest with
    | nil => exact first set
    | cons k ks =>
      obtain ⟨_, _, got, changed, put⟩ := setAt_cons set
      exact (ih changed).step (first put) got

theorem Reaches.cons {hp : Bool} {t i : Nat} {ps : Parts} {w : Owned} {p : Path} (hw : (ps.get? i).join = some w)
    (h : Reaches w p) : Reaches (.agg hp t ps) (i :: p) := by
  intro q j pre
  cases q with
  | nil =>
    obtain rfl : j = i := (List.cons_prefix_cons.1 pre).1
    refine ⟨hp, t, ps, by simp [Owned.at?], ?_⟩
    cases hg : ps.get? j with
    | none =>
      rw [hg] at hw
      cases hw
    | some o => exact get?_lt ps j o hg
  | cons k q =>
    obtain ⟨rfl, tail⟩ := List.cons_prefix_cons.1 pre
    rw [at_cons, at_part, hw]
    exact h q j tail

theorem Reaches.value {o : Owned} {x y : Path} (h : Reaches o (x ++ y)) (hy : y ≠ [] ∨ x = []) :
    ∃ w, o.at? x = some w := by
  by_cases hx : x = []
  · exact ⟨o, by rw [hx]; simp [Owned.at?]⟩
  · cases y with
    | nil => exact absurd rfl (hy.resolve_right hx)
    | cons i y =>
      obtain ⟨_, _, _, h1, _⟩ := h x i ⟨y, by rw [List.append_assoc]; rfl⟩
      exact ⟨_, h1⟩

theorem Reaches.below {o w : Owned} {x y : Path} (h : Reaches o (x ++ y)) (hw : o.at? x = some w) : Reaches w y := by
  intro q i pre
  obtain ⟨hp, t, ps, h1, h2⟩ := h (x ++ q) i (by
    rw [List.append_assoc]
    exact (List.prefix_append_right_inj x).2 pre)
  rw [rel_at?_append, hw] at h1
  exact ⟨hp, t, ps, h1, h2⟩

theorem Reaches.part {w : Owned} {p : Path} (h : Reaches w p) (x : Option Owned) :
    p = [] ∨ ((w.setAt p x).isSome = true ∧ (w.at? p.dropLast).isSome = true ∧ w.unmapped p = true) := by
  by_cases hp : p = []
  · exact .inl hp
  obtain ⟨q, i, rfl⟩ := snoc_of_ne hp
  obtain ⟨hp', t, ps, h1, h2⟩ := h q i (List.prefix_refl _)
  refine .inr ⟨(setAt_isSome q w i x).2 ⟨_, h1, setAt_lt h2 x⟩, by rw [List.dropLast_concat, h1]; rfl,
    unmapped_iff.2 fun a r e hr m hm => ?_⟩
  cases r with
  | nil => exact hr rfl
  | cons j r =>
    obtain ⟨_, _, _, h3, _⟩ := h a j ⟨r, by rw [e, List.append_assoc]; rfl⟩
    rw [hm] at h3
    cases h3

theorem HasAbove.nil (x : Owned) : HasAbove x [] := by simp [HasAbove, Owned.at?]

theorem HasAbove.one (x : Owned) (i : Nat) : HasAbove x [i] := by simp [HasAbove, Owned.at?]

theorem HasAbove.above {x : Owned} {p q : Path} (h : HasAbove x q) (le : p <+: q) : HasAbove x p := by
  obtain ⟨r, rfl⟩ := le
  by_cases hr : r = []
  · rwa [hr, List.append_nil] at h
  · unfold HasAbove at h ⊢
    rw [List.dropLast_append_of_ne_nil hr] at h
    obtain ⟨s, hs⟩ := List.dropLast_prefix p
    cases e : x.at? p.dropLast with
    | some _ => rfl
    | none =>
      rw [show p ++ r.dropLast = p.dropLast ++ (s ++ r.dropLast) by rw [← List.append_assoc, hs],
        rel_at?_append, e] at h
      cases h

theorem HasAbove.cons {x u : Owned} {i : Nat} {p : Path} (hu : x.at? [i] = some u) (h : HasAbove u p) :
    HasAbove x (i :: p) := by
  cases p with
  | nil => exact .one x i
  | cons j p =>
    show (x.at? (i :: (j :: p).dropLast)).isSome = true
    rw [at_cons, hu]
    exact h

theorem HasAbove.of_value {x u : Owned} {p : Path} (h : x.at? p = some u) : HasAbove x p := by
  have more : HasAbove x (p ++ [0]) := by
    unfold HasAbove
    rw [List.dropLast_concat, h]
    rfl
  exact more.above (List.prefix_append p [0])

theorem TakesAt.child {hp : Bool} {t i : Nat} {rs : Parts} {w u x : Owned}
    (h : TakesAt N (.agg hp t rs) x) (hw : (rs.get? i).join = some w) (hu : x.at? [i] = some u) :
    TakesAt (placesBelow N [(some t, i)]) w u := by
  intro p n r1 r2
  have one := h (i :: p) (by rw [tagsTo_agg, hw]; exact n) (r1.cons hw) (r2.cons hu)
  rw [at_cons, at_part, hw, at_cons, hu] at one
  exact one

/-- At a listed part of a sequence `z` holds what `x` does, or nothing. -/
theorem TakesAt.at_one {hp : Bool} {t i : Nat} {rs : Parts} {x : Owned} (h : TakesAt N (.agg hp t rs) x)
    (n : N [(some t, i)]) : (rs.get? i).join = x.at? [i] ∨ (rs.length ≤ i ∧ (rs.get? i).join = none) := by
  by_cases lt : i < rs.length
  · left
    have one := h [i] (by rw [tagsTo_agg]; exact n) (.one lt) (.one x i)
    rwa [at_part] at one
  · refine .inr ⟨Nat.le_of_not_lt lt, ?_⟩
    cases hg : rs.get? i with
    | none => rfl
    | some o => exact absurd (get?_lt rs i o hg) lt

theorem Roomy.child {hp : Bool} {t i : Nat} {rs : Parts} {w u x : Owned}
    (h : Roomy R (.agg hp t rs) x) (hw : (rs.get? i).join = some w) (hu : x.at? [i] = some u) :
    Roomy (placesBelow R [(some t, i)]) w u := by
  intro p hp1 hp2 t1 ps qs r r1 h1 h2
  refine h (i :: p) hp1 hp2 t1 ps qs (by rw [tagsTo_agg, hw]; exact r) (r1.cons hw) ?_ ?_
  · rw [at_cons, at_part, hw]
    exact h1
  · rw [at_cons, hu]
    exact h2

/-- Nothing lies past the last part. -/
theorem past_end {ps : Parts} {i : Nat} (h : ps.length ≤ i) : (ps.get? i).join = none := by
  cases hg : ps.get? i with
  | none => rfl
  | some o =>
    have := get?_lt ps i o hg
    omega

/-- A content that differs from another only at the listed places and holds what the
other does there is that other. -/
theorem DiffersAt.settled {o x : Owned} (d : DiffersAt N R o x) : TakesAt N o x → Roomy R o x → o = x := by
  induction d with
  | named here => exact fun takes _ => by simpa [Owned.at?] using takes [] here (.nil _) (.nil _)
  | same => exact fun _ _ => rfl
  | @parts N R hp t ps qs room one kids ih =>
    intro takes roomy
    have len : ps.length = qs.length := by
      rcases room with h | ⟨r, h⟩
      · exact h
      · exact Nat.le_antisymm h (roomy [] hp hp t ps qs r (.nil _) (by simp [Owned.at?]) (by simp [Owned.at?]))
    refine congrArg (Owned.agg hp t) (parts_ext ps qs len fun i => ?_)
    by_cases n : N [(some t, i)]
    · rcases takes.at_one n with h | ⟨le, h⟩
      · rw [h, at_part]
      · rw [h, past_end (len ▸ le)]
    · cases hu : (ps.get? i).join with
      | none => rw [(one i n).1 hu]
      | some u =>
        cases hv : (qs.get? i).join with
        | none =>
          rw [(one i n).2 hv] at hu
          cases hu
        | some v =>
          have at_ := (at_part hp t qs i).trans hv
          rw [ih i u v hu hv (takes.child hu at_) (roomy.child hu at_)]

  | @keyed N R ps qs _ one kids ih =>
    intro takes roomy
    refine congrArg Owned.keyed (Sparse.get_ext fun i => ?_)
    by_cases n : N [(none, i)]
    · have eq := takes [i] (by rw [tagsTo_keyed]; exact n) (.key ps i) (.one _ _)
      rwa [at_keyed, at_keyed] at eq
    cases hu : ps.get i with
    | none => exact ((one i n).1 hu).symm
    | some u =>
      cases hv : qs.get i with
      | none => rw [(one i n).2 hv] at hu; cases hu
      | some v =>
        have left := (at_keyed ps i).trans hu
        have right := (at_keyed qs i).trans hv
        refine congrArg some (ih i u v hu hv ?_ ?_)
        · intro p name reach above
          have eq := takes (i :: p) (by rw [tagsTo_keyed, hu]; exact name)
            (reach.step (.key ps i) left) (above.cons right)
          rw [at_cons, left, at_cons, right] at eq
          exact eq
        · intro p h k t a b name reach ha hb
          refine roomy (i :: p) h k t a b (by rw [tagsTo_keyed, hu]; exact name)
            (reach.step (.key ps i) left) ?_ ?_
          · rw [at_cons, left]; exact ha
          · rw [at_cons, right]; exact hb

/-- Where the other content differs from the first only at the listed places, an
overlay of the first that takes those places from it is the other content. -/
theorem Mix.settled {o x z : Owned} (m : Mix o x z) : ∀ {N R : PlaceSet}, DiffersAt N R o x → DiffersAt N R o z →
    TakesAt N z x → Roomy R z x → z = x := by
  induction m with
  | left o x => exact fun d _ takes roomy => d.settled takes roomy
  | right => exact fun _ _ _ _ => rfl
  | parts o x z head heap one both mixed ih =>
    intro N R d laid takes roomy
    by_cases here : N []
    · simpa [Owned.at?] using takes [] here (.nil _) (.nil _)
    cases d with
    | named h => exact absurd h here
    | same => exact Mix.self (.parts _ _ _ head heap one both mixed) rfl
    | @keyed _ _ ps qs layout one1 kids =>
      have keyed : ∃ rs, z = .keyed rs := by
        rcases head with h | h <;> cases h <;> exact ⟨_, rfl⟩
      obtain ⟨rs, rfl⟩ := keyed
      obtain ⟨one2, kids2⟩ : (∀ i, ¬ N [(none, i)] → (ps.get i = none ↔ rs.get i = none)) ∧
          ∀ i u w, ps.get i = some u → rs.get i = some w →
            DiffersAt (placesBelow N [(none, i)]) (placesBelow R [(none, i)]) u w := by
        rcases laid.to_keyed with h | ⟨_, eq, _, a, b⟩
        · exact absurd h here
        cases eq
        exact ⟨a, b⟩
      refine congrArg Owned.keyed (Sparse.get_ext fun i => ?_)
      by_cases n : N [(none, i)]
      · have eq := takes [i] (by rw [tagsTo_keyed]; exact n) (.key rs i) (.one _ _)
        rwa [at_keyed, at_keyed] at eq
      cases hu : ps.get i with
      | none => rw [(one2 i n).1 hu, (one1 i n).1 hu]
      | some u =>
        cases hv : qs.get i with
        | none => rw [(one1 i n).2 hv] at hu; cases hu
        | some v =>
          cases hw : rs.get i with
          | none => rw [(one2 i n).2 hw] at hu; cases hu
          | some w =>
            have left := (at_keyed rs i).trans hw
            have right := (at_keyed qs i).trans hv
            refine congrArg some (ih i u v w ((at_keyed ps i).trans hu) right left
              (kids i u v hu hv) (kids2 i u w hu hw) ?_ ?_)
            · intro p name reach above
              have eq := takes (i :: p) (by rw [tagsTo_keyed, hw]; exact name)
                (reach.step (.key rs i) left) (above.cons right)
              rw [at_cons, left, at_cons, right] at eq
              exact eq
            · intro p h k t a b name reach ha hb
              refine roomy (i :: p) h k t a b (by rw [tagsTo_keyed, hw]; exact name)
                (reach.step (.key rs i) left) ?_ ?_
              · rw [at_cons, left]; exact ha
              · rw [at_cons, right]; exact hb
    | @parts _ _ hp t ps qs room one1 kids =>
      rcases laid.from_agg with h | ⟨rs, rfl, _, one2, kids2⟩
      · exact absurd h here
      have len : rs.length = qs.length := by
        have grow : R [] → qs.length ≤ rs.length := fun r =>
          roomy [] hp hp t rs qs r (.nil _) (by simp [Owned.at?]) (by simp [Owned.at?])
        have e : ps.length = rs.length ∨ qs.length = rs.length := by
          rcases head with h | h
          · exact .inl h.header.2
          · exact .inr h.header.2
        rcases e with e | e
        · rcases room with h | ⟨r, h⟩
          · omega
          · have := grow r
            omega
        · exact e.symm
      refine congrArg (Owned.agg hp t) (parts_ext rs qs len fun i => ?_)
      by_cases n : N [(some t, i)]
      · rcases takes.at_one n with h | ⟨le, h⟩
        · rw [h, at_part]
        · rw [h, past_end (len ▸ le)]
      · cases hu : (ps.get? i).join with
        | none => rw [(one2 i n).1 hu, (one1 i n).1 hu]
        | some u =>
          cases hv : (qs.get? i).join with
          | none =>
            rw [(one1 i n).2 hv] at hu
            cases hu
          | some v =>
            cases hw : (rs.get? i).join with
            | none =>
              rw [(one2 i n).2 hw] at hu
              cases hu
            | some w =>
              have at_ := (at_part hp t qs i).trans hv
              rw [ih i u v w ((at_part hp t ps i).trans hu) at_ ((at_part hp t rs i).trans hw) (kids i u v hu hv)
                (kids2 i u w hu hw) (takes.child hw at_) (roomy.child hw at_)]

/-- A content that is no sequence differs from another only as a whole. -/
theorem DiffersAt.plain {a b : Owned} (h : DiffersAt N R a b) (no : ∀ hp t ps, a ≠ .agg hp t ps) (unkeyed : ∀ s, a ≠ .keyed s) : N [] ∨ a = b := by
  cases h with
  | named here => exact .inl here
  | same => exact .inr rfl
  | parts => exact absurd rfl (no _ _ _)
  | keyed => exact absurd rfl (unkeyed _)

/-- Away from listed changes a map above a path is present in both
contents or neither. Map keys are not numbered parts of an aggregate. -/
theorem DiffersAt.map_at {a b : Owned} (d : DiffersAt N R a b) (closed : ∀ r s, N r → N (r ++ s))
    (x : Path) (out : ¬ N (tagsTo (some a) x)) :
    (∃ m, a.at? x = some (.keyed m)) ↔ ∃ m, b.at? x = some (.keyed m) := by
  have no : ¬ placesBelow N (tagsTo (some a) x) [] := by simpa [placesBelow] using out
  rcases d.at_ closed x with here | ⟨ha, hb⟩ | ⟨u, v, ha, hb, part⟩
  · exact absurd here no
  · simp [ha, hb]
  · rw [ha, hb]
    cases part with
    | named here => exact absurd here no
    | same => exact Iff.rfl
    | parts => simp
    | keyed => simp

/-- A row selects its places before the first write and may update the same
root several times. At a part outside the list, the current content cannot
have lost a map the content before the call had above that part. -/
theorem DiffersAt.unmapped_before {o w a : Owned} {q : Path} (closed : ∀ r s, N r → N (r ++ s))
    (before : DiffersAt N R o w) (current : DiffersAt N R o a)
    (out : ¬ N (tagsTo (some o) q)) (clear : a.unmapped q = true) : w.unmapped q = true := by
  refine unmapped_iff.2 fun x r eq ne m hm => ?_
  have away : ¬ N (tagsTo (some o) x) := by
    intro here
    apply out
    rw [eq, tagsTo_append]
    exact closed _ _ here
  obtain ⟨s, hs⟩ := (current.map_at closed x away).1 ((before.map_at closed x away).2 ⟨m, hm⟩)
  exact unmapped_iff.1 clear x r eq ne s hs

/-- The effect of a row at one selected path. When a part is taken, the
shape check gives an aggregate at each step above it. -/
theorem DiffersAt.takeShared {o a post : Owned} {q : Path} (current : DiffersAt N R o a)
    (listed : a.unmapped q = true → N (tagsTo (some o) q)) :
    DiffersAt N R o (Kernel.takeShared post a q) := by
  unfold Kernel.takeShared
  split
  · next alike =>
    have clear : a.unmapped q = true := by
      refine unmapped_iff.2 fun x r eq ne m hm => ?_
      have shorter : x ≠ q := by
        have pos := List.length_pos_iff.2 ne
        have len := congrArg List.length eq
        rw [List.length_append] at len
        intro same
        have := congrArg List.length same
        omega
      have shape := ((CallWrites.takes_of_alike alike).above x ⟨r, eq.symm⟩ shorter).2
      simp [shapeAt, hm, Owned.shape] at shape
    have here := listed clear
    cases q with
    | nil => exact .named here
    | cons i rest =>
      show DiffersAt N R o ((a.setAt (i :: rest) (post.at? (i :: rest))).getD a)
      cases set : a.setAt (i :: rest) (post.at? (i :: rest)) with
      | none => exact current
      | some b => exact current.write here set
  · exact current

namespace HeaderPlaces

theorem take_differs {N R : PlaceSet} {h o w : Owned} {q : Path} (d : DiffersAt N R o w)
    (named : N (tagsTo (some o) q)) : DiffersAt N R o (takeFrom h w q) := by
  cases q with
  | nil => exact .named named
  | cons i rest =>
    unfold takeFrom
    split
    · show DiffersAt N R o ((w.setAt (i :: rest) (h.at? (i :: rest))).getD w)
      cases hs : w.setAt (i :: rest) (h.at? (i :: rest)) with
      | none => exact d
      | some z => exact d.write named hs
    · exact d

end HeaderPlaces
end StateProof
end Kernel
