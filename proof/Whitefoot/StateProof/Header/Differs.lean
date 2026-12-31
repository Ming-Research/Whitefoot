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

/-- The second of two contents that differ at the places of `N'`, with a part
replaced by one that differs from the first content's there as `N` admits:
the two then differ at the places of `N`, where every other place of `N'` is
one. A map above the part is at a place of `N`. -/
theorem DiffersAt.refill : ∀ (q : Path) {N' N R : PlaceSet} {a b c : Owned} {v : Option Owned},
    DiffersAt N' R a b → (∀ s, N' s → N s ∨ tagsTo (some a) q <+: s) → b.setAt q v = some c →
    (∀ x r m, q = x ++ r → r ≠ [] → b.at? x = some (.keyed m) → N (tagsTo (some a) x)) →
    SlotDiffers (placesBelow N (tagsTo (some a) q)) (placesBelow R (tagsTo (some a) q)) (a.at? q) v →
      DiffersAt N R a c := by
  intro q
  induction q with
  | nil =>
    intro _ _ _ _ b _ _ _ _ h
    cases b <;> simp [Owned.setAt] at h
  | cons i rest ih =>
    intro N' N R a b c v differs places set plain inner
    refine Classical.byCases (p := N []) (.named ·) fun apart => ?_
    have apart' : ¬ N' [] := fun n => (places [] n).elim apart fun h => by simp [tagsTo] at h
    cases b with
    | keyed m =>
      exact absurd (plain [] (i :: rest) m rfl (List.cons_ne_nil _ _) (by simp [Owned.at?])) apart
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
          refine .inr (.inr ⟨u, c1, rfl, rfl, ih (kids i u c0 hu hc') (fun s m => ?_) hset ?_ inner⟩)
          · exact (places _ m).imp id fun h => (List.cons_prefix_cons.1 h).2
          · intro x r m e hr hm
            have above := plain (i :: x) r m (by rw [e]; rfl) hr (by rw [at_cons, hc]; exact hm)
            rw [tagsTo_agg, hu] at above
            exact above
    | _ => simp [Owned.setAt] at set

/-- A write at a place of `N`. -/
theorem DiffersAt.write {a b c : Owned} {q : Path} {v : Option Owned} (h : DiffersAt N R a b)
    (named : N (tagsTo (some a) q)) (set : b.setAt q v = some c) (plain : b.unmapped q = true) :
    DiffersAt N R a c :=
  h.refill q (fun _ => .inl) set (fun x r m e hr hm => absurd hm (unmapped_iff.1 plain x r e hr m))
    (.inl (by simpa [placesBelow] using named))

/-- A sequence made longer at a place of `R`, by vacant parts. -/
theorem DiffersAt.grow {a b c : Owned} {q : Path} {hp : Bool} {t n : Nat} {ps : Parts}
    (closed : ∀ r s, N r → N (r ++ s)) (h : DiffersAt N R a b)
    (named : N (tagsTo (some a) q) ∨ R (tagsTo (some a) q)) (at_ : b.at? q = some (.agg hp t ps))
    (set : b.setAt q (some (.agg hp t (ps.withRoom n))) = some c) (plain : b.unmapped q = true) :
    DiffersAt N R a c := by
  rcases named with named | room
  · exact h.write named set plain
  refine h.refill q (fun _ => .inl) set (fun x r m e hr hm => absurd hm (unmapped_iff.1 plain x r e hr m)) ?_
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

/-- The content has a value where a part at the path is directly in. -/
def HasAbove (x : Owned) (p : Path) : Prop :=
  (x.at? p.dropLast).isSome = true

/-- The value `z` holds what `x` does at the places of `N`, where `z` has the
part and `x` the value the part is directly in. -/
def TakesAt (N : PlaceSet) (z x : Owned) : Prop :=
  ∀ p, N (tagsTo (some z) p) → Reaches z p → HasAbove x p → z.at? p = x.at? p

/-- The sequences of `z` at the places of `R` are as long as those of `x` with the same
tag, however each is stored. -/
def Roomy (R : PlaceSet) (z x : Owned) : Prop :=
  ∀ p hp hp' t ps qs, R (tagsTo (some z) p) → Reaches z p → z.at? p = some (.agg hp t ps) →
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
theorem DiffersAt.plain {a b : Owned} (h : DiffersAt N R a b) (no : ∀ hp t ps, a ≠ .agg hp t ps) : N [] ∨ a = b := by
  cases h with
  | named here => exact .inl here
  | same => exact .inr rfl
  | parts => exact absurd rfl (no _ _ _)

/-- Away from listed changes a map above a path is present in both
contents or neither. Map keys are not numbered parts of an aggregate. -/
theorem DiffersAt.map_at {a b : Owned} (d : DiffersAt N R a b) (closed : ∀ r s, N r → N (r ++ s))
    (x : Path) (out : ¬ N (tagsTo (some a) x)) (m : Sparse) :
    a.at? x = some (.keyed m) ↔ b.at? x = some (.keyed m) := by
  have no : ¬ placesBelow N (tagsTo (some a) x) [] := by simpa [placesBelow] using out
  rcases d.at_ closed x with here | ⟨ha, hb⟩ | ⟨u, v, ha, hb, part⟩
  · exact absurd here no
  · simp [ha, hb]
  · rw [ha, hb]
    cases part with
    | named here => exact absurd here no
    | same => exact Iff.rfl
    | parts => simp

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
  exact unmapped_iff.1 clear x r eq ne m
    ((current.map_at closed x away m).1 ((before.map_at closed x away m).2 hm))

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
      | some b => exact current.write here set clear
  · exact current

end StateProof
end Kernel
