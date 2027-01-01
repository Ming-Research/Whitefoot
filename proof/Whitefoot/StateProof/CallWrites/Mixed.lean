module

public import Whitefoot.StateProof.CallWrites.Observed
public import Whitefoot.StateProof.Header

/-!
# A version with some of its parts taken from another content

`RangeSource.applyRegion` gives a root's version the parts of one input at the
places of an entry of a call's row, one after another. `Mixed` says what the
version is then, whatever the order: the input at and below the places, the
version before the call beside them, and the shapes of that version above
them. `takeParts_mixed` proves it of one entry, over what the entries before
it left. A place lies where the version and the input have matching parents above it (`Takes`), or below another written place, where they need not
(`Due`): the call then left that other place absent or of another shape, and
what is below it is the input's too (`taken_at`).
-/

@[expose] public section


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

theorem prefix_antisymm {x y : Path} (h : x <+: y) (h' : y <+: x) : x = y :=
  h.eq_of_length (Nat.le_antisymm h.length_le h'.length_le)

theorem writeShapeAt_some (a : Owned) (x : Path) :
    writeShapeAt (some a) x = (a.at? x).map Owned.writeShape := rfl

theorem shape_of_writeShape {a b : Owned} (h : a.writeShape = b.writeShape) : a.shape = b.shape := by
  cases a <;> cases b <;> simp_all [Owned.writeShape, Owned.shape]

/-- A part can be taken at the path `q`: the version and the input have
matching parents above it, and the version has the part. -/
structure Takes (w p : Owned) (q : Path) : Prop where
  above : ∀ y : Path, y <+: q → y ≠ q →
    writeShapeAt (some w) y = writeShapeAt (some p) y ∧ (writeShapeAt (some w) y).join.isSome = true
  part : q ≠ [] → (w.setAt q none).isSome = true

theorem Takes.whole (w p : Owned) : Takes w p [] :=
  ⟨fun _ hy hne => absurd (List.prefix_nil.1 hy) hne, fun h => absurd rfl h⟩

theorem takes_of_alike {w s : Owned} {q : Path} (h : writesAlike w s q = true) : Takes w s q := by
  unfold writesAlike at h
  rw [Bool.and_eq_true] at h
  refine ⟨fun y hy hne => ?_, fun hq => ?_⟩
  · have hlt : y.length < q.length := by
      rcases Nat.lt_or_ge y.length q.length with h1 | h1
      · exact h1
      · exact absurd (hy.eq_of_length (Nat.le_antisymm hy.length_le h1)) hne
    have h1 : (writeShapeAt (some w) (q.take y.length) == writeShapeAt (some s) (q.take y.length) &&
        (writeShapeAt (some w) (q.take y.length)).join.isSome) = true :=
      List.all_eq_true.1 h.1 y.length (List.mem_range.2 hlt)
    rw [← List.prefix_iff_eq_take.1 hy, Bool.and_eq_true, beq_iff_eq] at h1
    exact h1
  · rcases Bool.or_eq_true_iff.1 h.2 with h1 | h1
    · exact absurd (List.isEmpty_iff.1 h1) hq
    · exact h1

theorem Takes.alike {w s : Owned} {q : Path} (T : Takes w s q) : writesAlike w s q = true := by
  unfold writesAlike
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.2 fun i hi => ?_, ?_⟩
  · have hlt := List.mem_range.1 hi
    have h1 := T.above (q.take i) (List.take_prefix i q) fun he => by
      have h2 := congrArg List.length he
      rw [List.length_take] at h2
      omega
    show (writeShapeAt (some w) (q.take i) == writeShapeAt (some s) (q.take i) &&
      (writeShapeAt (some w) (q.take i)).join.isSome) = true
    rw [Bool.and_eq_true, beq_iff_eq]
    exact h1
  · cases q with
    | nil => rfl
    | cons k rest => exact T.part (List.cons_ne_nil _ _)

/-- A part can be taken wherever a part below it can. -/
theorem Takes.upper {w p : Owned} {q q0 : Path} (T : Takes w p q) (h : q0 <+: q) (hne : q0 ≠ q) : Takes w p q0 := by
  refine ⟨fun y hy _ => T.above y (hy.trans h) fun he => hne (prefix_antisymm h (he ▸ hy)), fun h0 => ?_⟩
  have h1 := (T.above q0 h hne).2
  rw [writeShapeAt_some] at h1
  cases hc : w.at? q0 with
  | none =>
    rw [hc] at h1
    cases h1
  | some c => exact setAt_of_at h0 hc

/-- `m` is `w` with the parts at the paths of `Q` taken from `p`. A path with
no matching parents above it in `w` and `p` lies below another path of
`Q` in the calls this is used for (`Due`), and the claim is made of that
one. -/
structure Mixed (Q : Path → Prop) (w p m : Owned) : Prop where
  under : ∀ q x : Path, Q q → Takes w p q → q <+: x → m.at? x = p.at? x
  parents : ∀ x : Path, (∀ q, Q q → ¬ q <+: x) → writeShapeAt (some m) x = writeShapeAt (some w) x
  beside : ∀ x : Path, (∀ q, Q q → ¬ q <+: x ∧ ¬ x <+: q) → m.at? x = w.at? x

theorem Mixed.start (w p : Owned) : Mixed (fun _ => False) w p w :=
  ⟨fun _ _ h => h.elim, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Mixed.congr {Q Q' : Path → Prop} {w p m : Owned} (h : Mixed Q w p m) (he : ∀ x, Q x ↔ Q' x) :
    Mixed Q' w p m :=
  ⟨fun q x hq ht hx => h.under q x ((he q).2 hq) ht hx, fun x hx => h.parents x fun q hq => hx q ((he q).1 hq),
    fun x hx => h.beside x fun q hq => hx q ((he q).1 hq)⟩

/-- With no part taken, the version is as it was. -/
theorem Mixed.untouched {Q : Path → Prop} {w p m : Owned} (h : Mixed Q w p m) (hn : ∀ x, ¬ Q x) : m = w :=
  value_ext m.size m w (Nat.le_refl _) fun x => Or.inl (h.beside x fun q hq => absurd hq (hn q))

theorem shapeAt_of_parents {a b : Option Owned} {x : Path}
    (same : writeShapeAt a x = writeShapeAt b x) : shapeAt a x = shapeAt b x := by
  unfold writeShapeAt at same
  unfold shapeAt
  cases ha : a.bind (fun w => w.at? x) <;> cases hb : b.bind (fun w => w.at? x) <;>
    simp only [ha, hb, Option.map_some, Option.map_none, Option.some.injEq] at same ⊢
  all_goals first | rfl | contradiction | exact shape_of_writeShape same

theorem Mixed.above {Q : Path → Prop} {w p m : Owned} (h : Mixed Q w p m) (x : Path)
    (outside : ∀ q, Q q → ¬ q <+: x) : shapeAt (some m) x = shapeAt (some w) x :=
  shapeAt_of_parents (h.parents x outside)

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

/-- Setting a child preserves the interpretation of every other slot. -/
theorem setAt_writeShape {a b : Owned} {i : Nat} {rest : Path} {x : Option Owned}
    (h : a.setAt (i :: rest) x = some b) : a.writeShape = b.writeShape := by
  rcases setAt_tag h with ⟨t, ha, hb⟩ | ⟨s, u, rfl, rfl⟩
  · have same := setAt_shape_eq h
    cases a <;> cases b <;> simp_all [Owned.tag?, Owned.shape, Owned.writeShape]
  · simp only [Owned.writeShape, setAt_numbers h]

theorem setAt_parents {a b : Owned} {q y : Path} {x : Option Owned} (h : a.setAt q x = some b)
    (hy : y <+: q) (hne : y ≠ q) : writeShapeAt (some b) y = writeShapeAt (some a) y := by
  obtain ⟨r, rfl⟩ := hy
  cases r with
  | nil => exact absurd (List.append_nil y).symm hne
  | cons i r =>
    obtain ⟨c, d, h1, h2, h3⟩ := setAt_above y i r a b x h
    rw [writeShapeAt_some, writeShapeAt_some, h1, h2, Option.map_some, Option.map_some, setAt_writeShape h3]

theorem setAt_room {a b : Owned} {i : Nat} (hs : a.writeShape = b.writeShape)
    (ha : a.writeShape.isSome = true) (h : (a.setAt [i] none).isSome = true) :
    (b.setAt [i] none).isSome = true := by
  cases a
  case keyed s =>
    cases b <;> try rfl
    all_goals simp [Owned.writeShape] at hs
  case agg => exact setAt_shaped (shape_of_writeShape hs) rfl h
  all_goals cases ha

/-- A part the version before the call could be given can still be taken once
others were. -/
theorem Mixed.takes {Q : Path → Prop} {w p m : Owned} {q : Path} (M : Mixed Q w p m) (T : Takes w p q) :
    Takes m p q := by
  have habove : ∀ y : Path, y <+: q → y ≠ q → writeShapeAt (some m) y = writeShapeAt (some w) y := by
    intro y hy hyne
    by_cases hcov : ∃ q0, Q q0 ∧ q0 <+: y
    · obtain ⟨q0, h2, h3⟩ := hcov
      have T0 := T.upper (h3.trans hy) fun he => hyne (prefix_antisymm hy (he ▸ h3))
      rw [writeShapeAt_some, M.under q0 y h2 T0 h3, ← writeShapeAt_some]
      exact (T.above y hy hyne).1.symm
    · exact M.parents y fun q0 h2 h3 => hcov ⟨q0, h2, h3⟩
  refine ⟨fun y hy hyne => ?_, fun hne => ?_⟩
  · rw [habove y hy hyne]
    exact T.above y hy hyne
  · obtain ⟨q', i, hq⟩ := snoc_of_ne hne
    have hq' : q' <+: q := ⟨[i], hq.symm⟩
    have hq'ne : q' ≠ q := by
      intro he
      have h1 := congrArg List.length hq
      rw [← he, List.length_append, List.length_singleton] at h1
      omega
    have h1 := T.part hne
    have hs := habove q' hq' hq'ne
    have hw := (T.above q' hq' hq'ne).2
    rw [hq] at h1 ⊢
    obtain ⟨c, hc, hi⟩ := (setAt_isSome q' w i none).1 h1
    rw [writeShapeAt_some, writeShapeAt_some, hc, Option.map_some] at hs
    rw [writeShapeAt_some, hc] at hw
    obtain ⟨c', hc', hsc⟩ := Option.map_eq_some_iff.1 hs
    exact (setAt_isSome q' m i _).2 ⟨c', hc', setAt_room hsc.symm hw hi⟩

/-- A part taken, or left where it is no place of the input. -/
theorem takeShared_cases (p m : Owned) (k : Nat) (rest : Path) :
    (takeShared p m (k :: rest) = m ∧ ¬ Takes m p (k :: rest)) ∨
      ∃ m', takeShared p m (k :: rest) = m' ∧ m.setAt (k :: rest) (p.at? (k :: rest)) = some m' ∧
        Takes m p (k :: rest) := by
  unfold takeShared
  cases hG : writesAlike m p (k :: rest) with
  | false =>
    refine Or.inl ⟨rfl, fun T => ?_⟩
    rw [T.alike] at hG
    cases hG
  | true =>
    have T := takes_of_alike hG
    have hset : (m.setAt (k :: rest) (p.at? (k :: rest))).isSome = true := by
      have h1 := T.part (List.cons_ne_nil _ _)
      refine setAt_fits h1 ?_
      intro r j s eq cell
      have ne : r ≠ k :: rest := by
        intro e
        rw [← e] at eq
        have len := congrArg List.length eq
        simp at len
      have same := (T.above r ⟨[j], eq.symm⟩ ne).1
      rw [writeShapeAt_some, writeShapeAt_some, cell, Option.map_some] at same
      obtain ⟨c, found, layout⟩ := Option.map_eq_some_iff.mp same.symm
      rw [eq, rel_at?_append, found, Option.bind_some]
      cases c
      case keyed t =>
        simp only [Owned.writeShape, Option.some.injEq, WriteShape.keyed.injEq] at layout
        rw [at_entry, ← layout, Sparse.get, Sparse.pack_unpack]
        rfl
      all_goals cases layout
    obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.1 hset
    refine Or.inr ⟨m', ?_, hm', T⟩
    show (m.setAt (k :: rest) (p.at? (k :: rest))).getD m = m'
    rw [hm']
    rfl

/-- One part more taken. -/
theorem take_mixed {Q : Path → Prop} {w p m : Owned} (M : Mixed Q w p m) (q : Path) :
    Mixed (fun x => Q x ∨ x = q) w p (takeShared p m q) := by
  cases q with
  | nil =>
    have he : takeShared p m [] = p := by
      unfold takeShared
      rw [(Takes.whole m p).alike]
      rfl
    rw [he]
    refine ⟨fun _ _ _ _ _ => rfl, fun x h => ?_, fun x h => ?_⟩
    · exact absurd List.nil_prefix (h [] (Or.inr rfl))
    · exact absurd List.nil_prefix (h [] (Or.inr rfl)).1
  | cons k rest =>
    rcases takeShared_cases p m k rest with ⟨he, hno⟩ | ⟨m', he, hm', _⟩
    · rw [he]
      refine ⟨fun q1 x h1 T1 hp => ?_, fun x h => M.parents x fun q1 h1 => h q1 (Or.inl h1),
        fun x h => M.beside x fun q1 h1 => h q1 (Or.inl h1)⟩
      rcases h1 with h1 | rfl
      · exact M.under q1 x h1 T1 hp
      · exact absurd (M.takes T1) hno
    rw [he]
    obtain ⟨r1, r2⟩ := setAt_reads rest k m m' _ hm'
    have below : ∀ x : Path, (k :: rest) <+: x → m'.at? x = p.at? x := by
      rintro x ⟨r, rfl⟩
      rw [rel_at?_append, rel_at?_append, r1]
    have shape : ∀ x : Path, ¬ (k :: rest) <+: x → writeShapeAt (some m') x = writeShapeAt (some m) x := by
      intro x hx
      by_cases hx' : x <+: (k :: rest)
      · exact setAt_parents hm' hx' fun he => hx (he ▸ List.prefix_refl _)
      · rw [writeShapeAt_some, writeShapeAt_some, r2 x hx hx']
    refine ⟨?_, fun x h => ?_, fun x h => ?_⟩
    · intro q1 x h1 T1 hp
      rcases h1 with h1 | rfl
      · by_cases hx : (k :: rest) <+: x
        · exact below x hx
        · by_cases hx' : x <+: (k :: rest)
          · rw [← M.under q1 _ h1 T1 (hp.trans hx')] at hm'
            rw [setAt_same rest k m m' hm']
            exact M.under q1 x h1 T1 hp
          · rw [r2 x hx hx']
            exact M.under q1 x h1 T1 hp
      · exact below x hp
    · rw [shape x (h _ (Or.inr rfl))]
      exact M.parents x fun q1 h1 => h q1 (Or.inl h1)
    · obtain ⟨h1, h2⟩ := h _ (Or.inr rfl)
      rw [r2 x h1 h2]
      exact M.beside x fun q1 h3 => h q1 (Or.inl h3)

/-- The parts at the places of one entry, each at its path. -/
theorem takeParts_mixed {w p : Owned} (f : Place → Option Path) : ∀ (ps : List Place) {Q : Path → Prop} {m : Owned},
    Mixed Q w p m → (∀ z ∈ ps, ∃ q, f z = some q) →
    ∃ m', ps.foldlM (fun (acc : Owned) z => (f z).map (takeShared p acc)) m = some m' ∧
      Mixed (fun x => Q x ∨ ∃ z ∈ ps, f z = some x) w p m'
  | [], Q, m, M, _ => ⟨m, rfl, M.congr fun x => ⟨Or.inl, fun h => h.elim id fun ⟨_, h, _⟩ => nomatch h⟩⟩
  | z :: ps, Q, m, M, h => by
    obtain ⟨q, hq⟩ := h z List.mem_cons_self
    obtain ⟨m2, h2, M2⟩ := takeParts_mixed f ps (take_mixed M q) fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨m2, ?_, M2.congr fun x => ⟨?_, ?_⟩⟩
    · show ((f z).map (takeShared p m)).bind _ = _
      rw [hq]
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

/-! ## The outermost written paths -/

/-- The part at `q` can be taken where no other path of `F` is above it. -/
def Due (F : Path → Prop) (w p : Owned) (q : Path) : Prop :=
  (∀ q', F q' → q' <+: q → q' = q) → Takes w p q

/-- Every path of `Q` lies at or below one no other path of `Q` is above. -/
theorem outermost {Q : Path → Prop} : ∀ (n : Nat) (q : Path), q.length ≤ n → Q q →
    ∃ q', Q q' ∧ q' <+: q ∧ ∀ q'', Q q'' → q'' <+: q' → q'' = q' := by
  intro n
  induction n with
  | zero =>
    intro q hn hq
    have h0 : q = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
    subst h0
    exact ⟨[], hq, List.prefix_refl _, fun _ _ h => List.prefix_nil.1 h⟩
  | succ n ih =>
    intro q hn hq
    by_cases h : ∃ q', Q q' ∧ q' <+: q ∧ q' ≠ q
    · obtain ⟨q', h1, h2, h3⟩ := h
      have hlt : q'.length < q.length := by
        rcases Nat.lt_or_ge q'.length q.length with h4 | h4
        · exact h4
        · exact absurd (h2.eq_of_length (Nat.le_antisymm h2.length_le h4)) h3
      obtain ⟨q0, h4, h5, h6⟩ := ih q' (by omega) h1
      exact ⟨q0, h4, h5.trans h2, h6⟩
    · exact ⟨q, hq, List.prefix_refl _, fun q' h1 h2 => Classical.byContradiction fun h3 => h ⟨q', h1, h2, h3⟩⟩

theorem taken_at {Q : Path → Prop} {w p : Owned} (T : ∀ q, Q q → Due Q w p q) {q : Path} (hq : Q q) :
    ∃ q', Q q' ∧ q' <+: q ∧ Takes w p q' := by
  obtain ⟨q', h1, h2, h3⟩ := outermost q.length q (Nat.le_refl _) hq
  exact ⟨q', h1, h2, T q' h1 h3⟩

/-- Above a written path, where no written path is, the version before the
call and the input have aggregates of one shape. -/
theorem shape_over {Q : Path → Prop} {w p : Owned} (T : ∀ q, Q q → Due Q w p q) {q y : Path} (hq : Q q)
    (hy : y <+: q) (hno : ∀ q', Q q' → ¬ q' <+: y) :
    writeShapeAt (some w) y = writeShapeAt (some p) y ∧ (writeShapeAt (some w) y).join.isSome = true := by
  obtain ⟨q', h1, h2, h3⟩ := taken_at T hq
  exact h3.above y ((List.prefix_or_prefix_of_prefix hy h2).resolve_right (hno q' h1)) fun he =>
    hno q' h1 (he ▸ List.prefix_refl _)

end CallWrites
end StateProof
end Kernel
