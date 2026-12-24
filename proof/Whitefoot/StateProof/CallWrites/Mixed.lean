import Whitefoot.StateProof.CallWrites.Observed
import Whitefoot.StateProof.Header.Observed

/-!
# A version with some of its parts taken from another content

`RangeSource.applyRegion` gives a root's version the parts of one input at the
places of an entry of a call's row, one after another. `Mixed` says what the
version is then, whatever the order: the input at and below the places, the
version before the call beside them, and the shapes of that version above
them. `takeParts_mixed` proves it of one entry, over what the entries before
it left, where the version and the input have aggregates of one shape above
each place (`Takes`).
-/

namespace Kernel
namespace StateProof
namespace CallWrites

/-! ## Values that agree at every path -/

theorem shapeAt_some (a : Owned) (x : Path) : shapeAt (some a) x = (a.at? x).map Owned.shape := rfl

theorem shapeAt_nil (A : Option Owned) : shapeAt A [] = A.map Owned.shape := by
  unfold shapeAt
  rw [Writes.bind_at_nil]

theorem part_size : ∀ (ps : Parts) (i : Nat) (v : Owned), ps.get? i = some (some v) → v.size ≤ ps.size
  | .nil, _, _, h => by simp [Parts.get?] at h
  | .vacant _, 0, _, h => by simp [Parts.get?] at h
  | .full w r, 0, v, h => by
    simp only [Parts.get?, Option.some.injEq] at h
    subst h
    simp only [Parts.size]
    omega
  | .vacant r, i + 1, v, h => by
    have := part_size r i v (by simpa [Parts.get?] using h)
    simp only [Parts.size]
    omega
  | .full w r, i + 1, v, h => by
    have := part_size r i v (by simpa [Parts.get?] using h)
    simp only [Parts.size]
    omega

/-- Two values are one where at each path they hold one value, or aggregates
of one shape. -/
theorem value_ext : ∀ (n : Nat) (a b : Owned), a.size ≤ n →
    (∀ x : Path, a.at? x = b.at? x ∨ (shapeAt (some a) x = shapeAt (some b) x ∧ (shapeAt (some a) x).join.isSome = true)) →
    a = b
  | 0, a, _, h, _ => by cases a <;> simp [Owned.size] at h
  | n + 1, a, b, hn, h => by
    rcases h [] with h0 | ⟨h1, h2⟩
    · rw [Writes.at_nil, Writes.at_nil] at h0
      exact Option.some.inj h0
    · rw [shapeAt_nil] at h2
      rw [shapeAt_nil, shapeAt_nil] at h1
      cases a with
      | agg hp t ps =>
        cases b with
        | agg hp' t' qs =>
          simp only [Option.map_some, Owned.shape, Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl, hl⟩ := h1
          congr 1
          refine parts_ext ps qs hl fun i => ?_
          rw [← at_part hp t ps i, ← at_part hp t qs i]
          rcases h [i] with e | ⟨e1, e2⟩
          · exact e
          · rw [shapeAt_some] at e1 e2
            rw [shapeAt_some] at e1
            cases ha : (Owned.agg hp t ps).at? [i] with
            | none =>
              rw [ha] at e2
              cases e2
            | some u =>
              cases hb : (Owned.agg hp t qs).at? [i] with
              | none =>
                rw [ha, hb] at e1
                cases e1
              | some u' =>
                have hs : u.size ≤ n := by
                  rw [at_part] at ha
                  have hg : ps.get? i = some (some u) := by
                    cases hg : ps.get? i with
                    | none =>
                      rw [hg] at ha
                      cases ha
                    | some o =>
                      rw [hg] at ha
                      exact congrArg some ha
                  have := part_size ps i u hg
                  simp only [Owned.size] at hn
                  omega
                have hx : ∀ x : Path, (Owned.agg hp t ps).at? ([i] ++ x) = u.at? x ∧
                    (Owned.agg hp t qs).at? ([i] ++ x) = u'.at? x := by
                  intro x
                  rw [rel_at?_append, rel_at?_append, ha, hb]
                  exact ⟨rfl, rfl⟩
                rw [value_ext n u u' hs fun x => ?_]
                have := h ([i] ++ x)
                simp only [shapeAt_some, (hx x).1, (hx x).2] at this ⊢
                exact this
        | _ => simp [Owned.shape] at h1
      | _ => simp [Owned.shape] at h2

/-- `value_ext` for contents that may be absent. -/
theorem content_ext {A B : Option Owned} (h : ∀ x : Path, (A.bind fun w => w.at? x) = (B.bind fun w => w.at? x) ∨
    (shapeAt A x = shapeAt B x ∧ (shapeAt A x).join.isSome = true)) : A = B := by
  cases A with
  | none =>
    cases B with
    | none => rfl
    | some b =>
      rcases h [] with h0 | ⟨_, h2⟩
      · rw [Writes.bind_at_nil, Writes.bind_at_nil] at h0
        exact h0
      · rw [shapeAt_nil] at h2
        cases h2
  | some a =>
    cases B with
    | none =>
      rcases h [] with h0 | ⟨h1, _⟩
      · rw [Writes.bind_at_nil, Writes.bind_at_nil] at h0
        exact h0
      · rw [shapeAt_nil, shapeAt_nil] at h1
        cases h1
    | some b => rw [value_ext a.size a b (Nat.le_refl _) h]

/-! ## Taking one part -/

/-- A part can be taken at the path `q`: the version and the input have
aggregates of one shape above it, and the version has the part. -/
structure Takes (w p : Owned) (q : Path) : Prop where
  above : ∀ y : Path, y <+: q → y ≠ q → shapeAt (some w) y = shapeAt (some p) y ∧ (shapeAt (some w) y).join.isSome = true
  part : q ≠ [] → (w.setAt q none).isSome = true

/-- `m` is `w` with the parts at the paths of `Q` taken from `p`. -/
structure Mixed (Q : Path → Prop) (w p m : Owned) : Prop where
  under : ∀ q x : Path, Q q → q <+: x → m.at? x = p.at? x
  above : ∀ x : Path, (∀ q, Q q → ¬ q <+: x) → shapeAt (some m) x = shapeAt (some w) x
  beside : ∀ x : Path, (∀ q, Q q → ¬ q <+: x ∧ ¬ x <+: q) → m.at? x = w.at? x

theorem Mixed.start (w p : Owned) : Mixed (fun _ => False) w p w :=
  ⟨fun _ _ h => h.elim, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Mixed.congr {Q Q' : Path → Prop} {w p m : Owned} (h : Mixed Q w p m) (he : ∀ x, Q x ↔ Q' x) :
    Mixed Q' w p m :=
  ⟨fun q x hq hx => h.under q x ((he q).2 hq) hx, fun x hx => h.above x fun q hq => hx q ((he q).1 hq),
    fun x hx => h.beside x fun q hq => hx q ((he q).1 hq)⟩

/-- With no part taken, the version is as it was. -/
theorem Mixed.untouched {Q : Path → Prop} {w p m : Owned} (h : Mixed Q w p m) (hn : ∀ x, ¬ Q x) : m = w :=
  value_ext m.size m w (Nat.le_refl _) fun x => Or.inl (h.beside x fun q hq => absurd hq (hn q))

theorem setAt_shape_eq {a b : Owned} {i : Nat} {rest : Path} {x : Option Owned}
    (h : a.setAt (i :: rest) x = some b) : a.shape = b.shape := by
  have hc := (setAt_shape h).2
  cases a
  case agg hp tg ps =>
    have hb : ∃ ys, b = .agg hp tg ys := by
      cases rest with
      | nil =>
        rw [Owned.setAt] at h
        obtain ⟨ys, _, rfl⟩ := WinFacts.map_some h
        exact ⟨ys, rfl⟩
      | cons k ks =>
        simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        next child hchild =>
          split at h
          next changed hchanged =>
            obtain ⟨ys, _, rfl⟩ := WinFacts.map_some h
            exact ⟨ys, rfl⟩
          next => cases h
        next => cases h
    obtain ⟨ys, rfl⟩ := hb
    simp only [Owned.partCount] at hc
    simp only [Owned.shape, hc]
  case keyed s =>
    rcases setAt_tag h with ⟨t, ht, _⟩ | ⟨_, _, _, rfl⟩
    · simp [Owned.tag?] at ht
    · rfl
  all_goals simp [Owned.setAt] at h

/-- Above the part it sets, a put leaves the shape it met. -/
theorem setAt_shape_above {a b : Owned} {q y : Path} {x : Option Owned} (h : a.setAt q x = some b) (hy : y <+: q)
    (hne : y ≠ q) : shapeAt (some b) y = shapeAt (some a) y := by
  obtain ⟨r, rfl⟩ := hy
  cases r with
  | nil => exact absurd (List.append_nil y).symm hne
  | cons i r =>
    obtain ⟨c, d, h1, h2, h3⟩ := setAt_above y i r a b x h
    rw [shapeAt_some, shapeAt_some, h1, h2, Option.map_some, Option.map_some, setAt_shape_eq h3]

/-- An aggregate of the same shape has the part another has. -/
theorem setAt_shaped {a b : Owned} {i : Nat} {x y : Option Owned} (hs : a.shape = b.shape)
    (ha : a.shape.isSome = true) (h : (a.setAt [i] x).isSome = true) : (b.setAt [i] y).isSome = true := by
  refine setAt_lt ?_ y
  rw [← (shape_parts hs).2]
  cases a
  case agg hp tg ps => simpa [Owned.setAt, Owned.partCount, set?_isSome] using h
  all_goals simp [Owned.shape] at ha

/-- A part set to itself changes nothing where only aggregates lie above it. A
map reads an absent key as `none`, and a write there adds an entry. -/
theorem setAt_self {a b : Owned} {q : Path} (h : a.setAt q (a.at? q) = some b)
    (ha : ∀ y : Path, y <+: q → y ≠ q → (shapeAt (some a) y).join.isSome = true) : b = a := by
  cases q with
  | nil => cases a <;> simp [Owned.setAt] at h
  | cons k rest =>
    obtain ⟨h1, h2⟩ := Owned.setAt_reads rest k a b _ h
    refine value_ext b.size b a (Nat.le_refl _) fun x => ?_
    by_cases hx : (k :: rest) <+: x
    · obtain ⟨r, rfl⟩ := hx
      refine Or.inl ?_
      rw [rel_at?_append, rel_at?_append, h1]
    · by_cases hx' : x <+: (k :: rest)
      · have hne : x ≠ k :: rest := fun he => hx (he ▸ List.prefix_refl _)
        have hs := setAt_shape_above h hx' hne
        exact Or.inr ⟨hs, by rw [hs]; exact ha x hx' hne⟩
      · exact Or.inl (h2 x hx hx')

/-- One part more taken. -/
theorem take_mixed {Q : Path → Prop} {w p m : Owned} {q : Path} (M : Mixed Q w p m) (T : Takes w p q) :
    ∃ m', p.takePart q m = some m' ∧ Mixed (fun x => Q x ∨ x = q) w p m' := by
  cases q with
  | nil =>
    refine ⟨p, rfl, fun _ _ _ _ => rfl, fun x h => ?_, fun x h => ?_⟩
    · exact absurd List.nil_prefix (h [] (Or.inr rfl))
    · exact absurd List.nil_prefix (h [] (Or.inr rfl)).1
  | cons k rest =>
    have hne : k :: rest ≠ [] := List.cons_ne_nil _ _
    obtain ⟨q', i, hq⟩ := snoc_of_ne hne
    have hq' : q' <+: k :: rest := ⟨[i], hq.symm⟩
    have hq'ne : q' ≠ k :: rest := by
      intro he
      have h1 := congrArg List.length hq
      rw [← he, List.length_append, List.length_singleton] at h1
      omega
    have habove : ∀ y : Path, y <+: k :: rest → y ≠ k :: rest → shapeAt (some m) y = shapeAt (some w) y := by
      intro y hy hyne
      by_cases hcov : ∃ q0, Q q0 ∧ q0 <+: y
      · obtain ⟨q0, h2, h3⟩ := hcov
        rw [shapeAt_some, M.under q0 y h2 h3, ← shapeAt_some]
        exact (T.above y hy hyne).1.symm
      · exact M.above y fun q0 h2 h3 => hcov ⟨q0, h2, h3⟩
    have hset : (m.setAt (k :: rest) (p.at? (k :: rest))).isSome = true := by
      have h1 := T.part hne
      rw [hq] at h1 ⊢
      obtain ⟨c, hc, hi⟩ := (setAt_isSome q' w i none).1 h1
      have hs := habove q' hq' hq'ne
      have hw := (T.above q' hq' hq'ne).2
      rw [shapeAt_some, shapeAt_some, hc, Option.map_some] at hs
      rw [shapeAt_some, hc] at hw
      obtain ⟨c', hc', hsc⟩ := Option.map_eq_some_iff.1 hs
      exact (setAt_isSome q' m i _).2 ⟨c', hc', setAt_shaped hsc.symm hw hi⟩
    obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.1 hset
    obtain ⟨r1, r2⟩ := Owned.setAt_reads rest k m m' _ hm'
    have below : ∀ x : Path, (k :: rest) <+: x → m'.at? x = p.at? x := by
      rintro x ⟨r, rfl⟩
      rw [rel_at?_append, rel_at?_append, r1]
    have shape : ∀ x : Path, ¬ (k :: rest) <+: x → shapeAt (some m') x = shapeAt (some m) x := by
      intro x hx
      by_cases hx' : x <+: (k :: rest)
      · exact setAt_shape_above hm' hx' fun he => hx (he ▸ List.prefix_refl _)
      · rw [shapeAt_some, shapeAt_some, r2 x hx hx']
    refine ⟨m', hm', ?_, fun x h => ?_, fun x h => ?_⟩
    · intro q1 x h1 hp
      rcases h1 with h1 | rfl
      · by_cases hx : (k :: rest) <+: x
        · exact below x hx
        · by_cases hx' : x <+: (k :: rest)
          · rw [← M.under q1 _ h1 (hp.trans hx')] at hm'
            rw [setAt_self hm' fun y hy hyne => by rw [habove y hy hyne]; exact (T.above y hy hyne).2]
            exact M.under q1 x h1 hp
          · rw [r2 x hx hx']
            exact M.under q1 x h1 hp
      · exact below x hp
    · rw [shape x (h _ (Or.inr rfl))]
      exact M.above x fun q1 h1 => h q1 (Or.inl h1)
    · obtain ⟨h1, h2⟩ := h _ (Or.inr rfl)
      rw [r2 x h1 h2]
      exact M.beside x fun q1 h3 => h q1 (Or.inl h3)

/-- The parts at the places of one entry, each at its path. -/
theorem takeParts_mixed {w p : Owned} (f : Place → Option Path) : ∀ (ps : List Place) {Q : Path → Prop} {m : Owned},
    Mixed Q w p m → (∀ z ∈ ps, ∃ q, f z = some q ∧ Takes w p q) →
    ∃ m', ps.foldlM (fun (acc : Owned) z => (f z).bind (p.takePart · acc)) m = some m' ∧
      Mixed (fun x => Q x ∨ ∃ z ∈ ps, f z = some x) w p m'
  | [], Q, m, M, _ => ⟨m, rfl, M.congr fun x => ⟨Or.inl, fun h => h.elim id fun ⟨_, h, _⟩ => nomatch h⟩⟩
  | z :: ps, Q, m, M, h => by
    obtain ⟨q, hq, T⟩ := h z List.mem_cons_self
    obtain ⟨m1, h1, M1⟩ := take_mixed M T
    obtain ⟨m2, h2, M2⟩ := takeParts_mixed f ps M1 fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨m2, ?_, M2.congr fun x => ⟨?_, ?_⟩⟩
    · show ((f z).bind fun q => p.takePart q m).bind _ = _
      rw [hq]
      show (p.takePart q m).bind _ = _
      rw [h1]
      exact h2
    · rintro ((h3 | rfl) | ⟨y, hy, h3⟩)
      · exact Or.inl h3
      · exact Or.inr ⟨z, List.mem_cons_self, hq⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h3⟩
    · rintro (h3 | ⟨y, hy, h3⟩)
      · exact Or.inl (Or.inl h3)
      · rcases List.mem_cons.1 hy with rfl | hy
        · rw [hq] at h3
          exact Or.inl (Or.inr (Option.some.inj h3).symm)
        · exact Or.inr ⟨y, hy, h3⟩

end CallWrites
end StateProof
end Kernel
