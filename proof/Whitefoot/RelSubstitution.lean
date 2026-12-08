import Whitefoot.RelStatements

/-!
# The substitution theorems of part L7

Proofs of `InstanceIsSubstitution` and `OwedInstancesHold`
(`RelStatements.lean`). The core is a simulation between two frames: when
each name a term contains reads in the first frame as its image under a
substitution reads in the second, the term and its instance have one type and
one value, and their reads are read alike by every later step and every
relation (`sim`, `simRel`). An instance binds a root to the value a read
gives; a call binds each parameter to its argument, and a range clause's
bound variables, renamed apart from the arguments first, take the same
integers in both frames. The lemmas live in `Kernel.RelSubst`, apart from
the names of the other relation proofs.
-/

namespace Kernel
namespace RelSubst

variable {σ : RelSetting}

/-! ## The names a term contains, and where its entry formers stand -/

mutual
/-- Every name a term contains: its root, its subscripts' names and its
operands' names. -/
def rawNames : Term → List String
  | .lit .. => []
  | .name x => [x]
  | .entry t => rawNames t
  | .field t _ => rawNames t
  | .payload t _ _ => rawNames t
  | .deref t => rawNames t
  | .index t i => rawNames t ++ rawNames i
  | .measure t _ => rawNames t
  | .row _ _ args => rawNamesTs args
  | .add a b => rawNames a ++ rawNames b
  | .sub a b => rawNames a ++ rawNames b
  | .mul a b => rawNames a ++ rawNames b

/-- Every name operands contain. -/
def rawNamesTs : Terms → List String
  | .nil => []
  | .cons t r => rawNames t ++ rawNamesTs r
end

/-- Every name a relation contains. -/
def relNames : Rel → List String
  | .truth1 _ a => relNames a
  | .truth2 _ a b => relNames a ++ relNames b
  | .cmp _ a b => rawNames a ++ rawNames b
  | .defined _ a b => rawNames a ++ rawNames b
  | .isV t _ _ => rawNames t
  | .unchanged t => rawNames t
  | .bare t => rawNames t

mutual
/-- Each entry former of the term encloses a term whose spine begins at no
name, so that it reads nothing in any frame. -/
def EntryOk : Term → Prop
  | .lit .. => True
  | .name _ => True
  | .entry t => t.root? = none
  | .field t _ => EntryOk t
  | .payload t _ _ => EntryOk t
  | .deref t => EntryOk t
  | .index t i => EntryOk t ∧ EntryOk i
  | .measure t _ => EntryOk t
  | .row _ _ args => EntryOkTs args
  | .add a b => EntryOk a ∧ EntryOk b
  | .sub a b => EntryOk a ∧ EntryOk b
  | .mul a b => EntryOk a ∧ EntryOk b

/-- The same of operands. -/
def EntryOkTs : Terms → Prop
  | .nil => True
  | .cons t r => EntryOk t ∧ EntryOkTs r
end

/-- The same of a relation; `P unchanged` reads at both versions, so its read
too begins at no name. -/
def RelOk : Rel → Prop
  | .truth1 _ a => RelOk a
  | .truth2 _ a b => RelOk a ∧ RelOk b
  | .cmp _ a b => EntryOk a ∧ EntryOk b
  | .defined _ a b => EntryOk a ∧ EntryOk b
  | .isV t _ _ => EntryOk t
  | .unchanged t => t.root? = none
  | .bare t => EntryOk t

mutual
/-- The term has no entry former, as formation at a requirement gives. -/
def NoEntry : Term → Prop
  | .lit .. => True
  | .name _ => True
  | .entry _ => False
  | .field t _ => NoEntry t
  | .payload t _ _ => NoEntry t
  | .deref t => NoEntry t
  | .index t i => NoEntry t ∧ NoEntry i
  | .measure t _ => NoEntry t
  | .row _ _ args => NoEntryTs args
  | .add a b => NoEntry a ∧ NoEntry b
  | .sub a b => NoEntry a ∧ NoEntry b
  | .mul a b => NoEntry a ∧ NoEntry b

/-- The same of operands. -/
def NoEntryTs : Terms → Prop
  | .nil => True
  | .cons t r => NoEntry t ∧ NoEntryTs r
end

/-- A relation with no entry former and no `unchanged`. -/
def RelNoEntry : Rel → Prop
  | .truth1 _ a => RelNoEntry a
  | .truth2 _ a b => RelNoEntry a ∧ RelNoEntry b
  | .cmp _ a b => NoEntry a ∧ NoEntry b
  | .defined _ a b => NoEntry a ∧ NoEntry b
  | .isV t _ _ => NoEntry t
  | .unchanged _ => False
  | .bare t => NoEntry t

/-! ## Reads so far that are read alike -/

/-- Each read so far the option holds reads an integer. -/
abbrev IntCur (o : Option (ReadSoFar σ)) : Prop :=
  ∀ c ty e, o = some (c, ty, e) → ∃ b s z, c.value? = some (.int b s z)

/-- Two reads so far of one type that every later step reads alike: they read
one value; or each is a reference root naming one place, with the same
validity in its frame's history and no entry former on its spine; or they are
one place. -/
abbrev CurRel (h1 h2 : σ.History) (r1 r2 : ReadSoFar σ) : Prop :=
  r1.2.1 = r2.2.1 ∧
    ((∃ w, r1.1.value? = some w ∧ r2.1.value? = some w) ∨
     (∃ x1 x2 p, r1.1 = .held x1 (.ref p) ∧ r2.1 = .held x2 (.ref p) ∧ r1.2.2 = false ∧
        r2.2.2 = false ∧ σ.refValid h1 x1 = σ.refValid h2 x2) ∨
     (∃ s p, r1.1 = .place s p ∧ r2.1 = .place s p))

/-- Both reads undefined, or both defined and read alike. -/
abbrev Strong (h1 h2 : σ.History) : Option (ReadSoFar σ) → Option (ReadSoFar σ) → Prop
  | none, none => True
  | some r1, some r2 => CurRel h1 h2 r1 r2
  | _, _ => False

/-- `Strong`, or each read undefined or an integer: a relation reads an
integer only through its value, and no later step is defined on one. -/
abbrev Weak (h1 h2 : σ.History) (o1 o2 : Option (ReadSoFar σ)) : Prop :=
  Strong h1 h2 o1 o2 ∨ (IntCur o1 ∧ IntCur o2)

theorem strong_none (h1 h2 : σ.History) : Strong h1 h2 none none := trivial

theorem strong_some {h1 h2 : σ.History} {r1 r2 : ReadSoFar σ} (h : CurRel h1 h2 r1 r2) :
    Strong h1 h2 (some r1) (some r2) := h

theorem weak_none (h1 h2 : σ.History) : Weak h1 h2 none none := Or.inl trivial

/-- A step that takes a part of what a read reads, chosen from the read's type
and value. -/
def partStep (sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)) (r : ReadSoFar σ) :
    Option (ReadSoFar σ) :=
  (sel r.2.1 r.1.value?).bind fun p => (r.1.part p.1).map fun c => (c, p.2, r.2.2)

/-- The part a payload selection takes. -/
def selPayload (σ : RelSetting) (v fl : String) (ty : σ.Ty) (vo : Option Owned) :
    Option (Nat × σ.Ty) :=
  match σ.variants ty, vo with
  | some vs, some w =>
    match indexIn v vs, w.tag?, σ.payloadField ty v fl with
    | some n, some tag, some p => if tag == n then some p else none
    | _, _, _ => none
  | _, _ => none

/-- The part a subscript takes. -/
def selIndex (σ : RelSetting) (z : Int) (ty : σ.Ty) (vo : Option Owned) : Option (Nat × σ.Ty) :=
  match σ.element ty, vo with
  | some ty', some w => (σ.slot ty w z).map fun k => (k, ty')
  | _, _ => none

/-- The value a read so far reads. -/
def curVal (r : ReadSoFar σ) : Option Owned := r.1.value?

/-- A measure of what a read so far reads. -/
def measureVal (σ : RelSetting) (m : String) (r : ReadSoFar σ) : Option Val :=
  (r.1.value?.bind (σ.measure r.2.1 m)).map Val.int

/-- A variant atom of what a read so far reads. -/
def isVOf (σ : RelSetting) (neg : Bool) (v : String) (r : ReadSoFar σ) : Option Bool :=
  match σ.variants r.2.1, r.1.value? with
  | some vs, some w =>
    match indexIn v vs, w.tag? with
    | some n, some tag => some (if neg then tag != n else tag == n)
    | _, _ => none
  | _, _ => none

/-- The entry former's mark on a read so far. -/
def markEntry (r : ReadSoFar σ) : ReadSoFar σ := (r.1, r.2.1, true)

/-- The term a substitution puts in place of a name. -/
def img (m : List (String × Term)) (y : String) : Term := (Term.name y).substMany m

/-- A name reads in `g1` as its image reads in `g2`: one type, one value,
reads read alike, and the image is a read. -/
abbrev NameRel (g1 g2 : RelFrame σ) (m : List (String × Term)) (y : String) : Prop :=
  g1.tyOf y = typeOf σ g2.tyOf (img m y) ∧
  evalVal σ g1 (.name y) = evalVal σ g2 (img m y) ∧
  Weak g1.history g2.history (readAt σ g1 false (.name y)) (readAt σ g2 false (img m y)) ∧
  (img m y).isRead = true

/-! ## Values, parts and places -/

theorem at?_append : ∀ (v : Owned) (p q : Path), v.at? (p ++ q) = (v.at? p).bind fun w => w.at? q
  | v, [], q => by simp [Owned.at?]
  | .agg h t ps, i :: rest, q => by
    simp only [List.cons_append, Owned.at?]
    rcases ps.get? i with _ | (_ | w)
    · rfl
    · rfl
    · exact at?_append w rest q
  | .int .., _ :: _, _ => rfl
  | .unit, _ :: _, _ => rfl
  | .handle _, _ :: _, _ => rfl

theorem get?_snoc (s : Store) (p : Place) (w : Owned) (i : Nat) (h : s.get? p = some (.owned w)) :
    s.get? ⟨p.root, p.path ++ [i]⟩ = (w.at? [i]).map Held.owned := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    simp [Store.get?] at h
    simp [Store.get?, h]
  | cons j rest =>
    rcases hr : s.root? r with _ | (v | q)
    · simp [Store.get?, hr] at h
    · simp [Store.get?, hr] at h ⊢
      have := at?_append v (j :: rest) [i]
      simp [h] at this
      simp [this]
    · simp [Store.get?, hr] at h

theorem part_value (c : Cursor) (w : Owned) (i : Nat) (h : c.value? = some w) :
    (c.part i).map Cursor.value? = (w.at? [i]).map some := by
  cases c with
  | held x hd =>
    cases hd with
    | owned v =>
      simp only [Cursor.value?, Option.some.injEq] at h
      subst h
      simp only [Cursor.part]
      rcases v.at? [i] with _ | u <;> rfl
    | ref p => simp [Cursor.value?] at h
  | value v =>
    simp only [Cursor.value?, Option.some.injEq] at h
    subst h
    simp only [Cursor.part]
    rcases v.at? [i] with _ | u <;> rfl
  | place s p =>
    have hg : s.get? p = some (.owned w) := by
      simp only [Cursor.value?] at h
      split at h <;> simp_all
    have hq := get?_snoc s p w i hg
    rcases hw : w.at? [i] with _ | u
    · simp [Cursor.part, hq, hw]
    · simp [Cursor.part, Cursor.value?, hq, hw]

theorem part_of_valued {c : Cursor} {w : Owned} (h : c.value? = some w) (i : Nat) :
    (c.part i = none ∧ w.at? [i] = none) ∨
      ∃ c' w', c.part i = some c' ∧ c'.value? = some w' ∧ w.at? [i] = some w' := by
  have hp := part_value c w i h
  rcases hc : c.part i with _ | c' <;> rcases hw : w.at? [i] with _ | w'
  · exact Or.inl ⟨rfl, rfl⟩
  · rw [hc, hw] at hp; simp at hp
  · rw [hc, hw] at hp; simp at hp
  · rw [hc, hw] at hp
    simp at hp
    exact Or.inr ⟨c', w', rfl, hp, rfl⟩

theorem part_of_int {c : Cursor} {b : Nat} {s : Bool} {z : Int} (h : c.value? = some (.int b s z))
    (i : Nat) : c.part i = none := by
  rcases part_of_valued h i with ⟨hn, _⟩ | ⟨c', w', _, _, hw⟩
  · exact hn
  · first
      | simp [Owned.at?] at hw
      | cases hw

theorem place_part {s : Store} {p : Place} {k : Nat} {c' : Cursor}
    (h : (Cursor.place s p).part k = some c') : ∃ q, c' = .place s q := by
  simp only [Cursor.part] at h
  split at h
  · exact ⟨_, (Option.some.inj h).symm⟩
  · cases h

theorem ofOwned_other {v w : Owned} (h : Val.ofOwned v = .other w) : v = w := by
  cases v <;> simp_all [Val.ofOwned]

theorem ofOwned_int {v : Owned} {z : Int} (h : Val.ofOwned v = .int z) : ∃ b s, v = .int b s z := by
  cases v <;> simp_all [Val.ofOwned]

/-! ## The steps of a read -/

theorem stepField_eq (fl : String) : stepField σ fl = partStep (fun ty _ => σ.field ty fl) := by
  funext r
  obtain ⟨c, ty, e⟩ := r
  simp only [stepField, partStep]
  rcases σ.field ty fl with _ | ⟨i, ty'⟩ <;> rfl

theorem stepPayload_eq (v fl : String) : stepPayload σ v fl = partStep (selPayload σ v fl) := by
  funext r
  obtain ⟨c, ty, e⟩ := r
  simp only [stepPayload, partStep, selPayload]
  rcases σ.variants ty with _ | vs <;> rcases c.value? with _ | w <;> try rfl
  rcases indexIn v vs with _ | n <;> rcases w.tag? with _ | tag <;>
    rcases σ.payloadField ty v fl with _ | ⟨i, ty'⟩ <;> try rfl
  by_cases h : tag == n <;> simp [h]

theorem stepIndex_eq (z : Int) : stepIndex σ z = partStep (selIndex σ z) := by
  funext r
  obtain ⟨c, ty, e⟩ := r
  simp only [stepIndex, partStep, selIndex]
  rcases σ.element ty with _ | ty' <;> rcases c.value? with _ | w <;> try rfl
  rcases σ.slot ty w z with _ | k <;> rfl

theorem partStep_some {sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)} {c : Cursor} {ty : σ.Ty}
    {e : Bool} {r : ReadSoFar σ} (h : partStep sel (c, ty, e) = some r) :
    ∃ k, sel ty c.value? = some (k, r.2.1) ∧ c.part k = some r.1 ∧ r.2.2 = e := by
  simp only [partStep] at h
  rcases hs : sel ty c.value? with _ | ⟨k, ty'⟩
  · rw [hs] at h; cases h
  · rw [hs] at h
    rcases hp : c.part k with _ | c'
    · simp [hp] at h
    · simp [hp] at h
      subst h
      exact ⟨k, rfl, rfl, rfl⟩

theorem intCur_partStep {sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)}
    {o : Option (ReadSoFar σ)} (h : IntCur o) : o.bind (partStep sel) = none := by
  rcases o with _ | ⟨c, ty, e⟩
  · rfl
  · obtain ⟨b, s, z, hv⟩ := h c ty e rfl
    show partStep sel (c, ty, e) = none
    cases hp : partStep sel (c, ty, e) with
    | none => rfl
    | some r =>
      obtain ⟨k, -, hk, -⟩ := partStep_some hp
      rw [part_of_int hv k] at hk
      cases hk

theorem partStep_valued {c1 c2 : Cursor} {w : Owned} (hw1 : c1.value? = some w)
    (hw2 : c2.value? = some w) (sel : σ.Ty → Option Owned → Option (Nat × σ.Ty)) (ty : σ.Ty)
    (e1 e2 : Bool) (h1 h2 : σ.History) :
    Strong h1 h2 (partStep sel (c1, ty, e1)) (partStep sel (c2, ty, e2)) := by
  simp only [partStep, hw1, hw2]
  rcases sel ty (some w) with _ | ⟨k, ty'⟩
  · exact trivial
  · show Strong h1 h2 ((c1.part k).map _) ((c2.part k).map _)
    rcases part_of_valued hw1 k with ⟨n1, a1⟩ | ⟨c1', w1, p1, v1, a1⟩ <;>
      rcases part_of_valued hw2 k with ⟨n2, a2⟩ | ⟨c2', w2, p2, v2, a2⟩
    · rw [n1, n2]; exact trivial
    · rw [a1] at a2; cases a2
    · rw [a1] at a2; cases a2
    · rw [p1, p2]
      rw [a1] at a2
      cases a2
      exact strong_some ⟨rfl, Or.inl ⟨w1, v1, v2⟩⟩

theorem partStep_strong (h1 h2 : σ.History) (sel : σ.Ty → Option Owned → Option (Nat × σ.Ty))
    {o1 o2 : Option (ReadSoFar σ)} (h : Weak h1 h2 o1 o2) :
    Strong h1 h2 (o1.bind (partStep sel)) (o2.bind (partStep sel)) := by
  rcases h with hs | ⟨i1, i2⟩
  · rcases o1 with _ | ⟨c1, ty1, e1⟩ <;> rcases o2 with _ | ⟨c2, ty2, e2⟩
    · exact trivial
    · exact hs.elim
    · exact hs.elim
    · show Strong h1 h2 (partStep sel (c1, ty1, e1)) (partStep sel (c2, ty2, e2))
      obtain ⟨hty, ⟨w, hw1, hw2⟩ | ⟨x1, x2, p, hc1, hc2, -, -, -⟩ | ⟨s, p, hc1, hc2⟩⟩ := hs
      · dsimp only at hty hw1 hw2
        subst hty
        exact partStep_valued hw1 hw2 sel ty1 e1 e2 h1 h2
      · dsimp only at hty hc1 hc2
        subst hty hc1 hc2
        simp only [partStep, Cursor.value?, Cursor.part]
        rcases sel ty1 none with _ | q <;> exact trivial
      · dsimp only at hty hc1 hc2
        subst hty hc1 hc2
        simp only [partStep]
        rcases sel ty1 (Cursor.place s p).value? with _ | ⟨k, ty'⟩
        · exact trivial
        · show Strong h1 h2 (((Cursor.place s p).part k).map _) (((Cursor.place s p).part k).map _)
          rcases hq : (Cursor.place s p).part k with _ | c'
          · exact trivial
          · obtain ⟨q, rfl⟩ := place_part hq
            exact strong_some ⟨rfl, Or.inr (Or.inr ⟨s, q, rfl, rfl⟩)⟩
  · rw [intCur_partStep i1, intCur_partStep i2]
    exact trivial

theorem deref_valued (g : RelFrame σ) (a : Bool) {c : Cursor} {w : Owned} (h : c.value? = some w)
    (ty : σ.Ty) (e : Bool) : stepDeref σ g a (c, ty, e) = none := by
  cases c with
  | held x hd =>
    cases hd with
    | owned v => simp only [stepDeref] <;> rcases σ.referent ty <;> rfl
    | ref p => simp [Cursor.value?] at h
  | value v => simp only [stepDeref] <;> rcases σ.referent ty <;> rfl
  | place s p => simp only [stepDeref] <;> rcases σ.referent ty <;> rfl

theorem intCur_deref (g : RelFrame σ) (a : Bool) {o : Option (ReadSoFar σ)} (h : IntCur o) :
    o.bind (stepDeref σ g a) = none := by
  rcases o with _ | ⟨c, ty, e⟩
  · rfl
  · obtain ⟨b, s, z, hv⟩ := h c ty e rfl
    exact deref_valued g a hv ty e

theorem deref_strong (g1 g2 : RelFrame σ) (hnow : g1.now = g2.now) {o1 o2 : Option (ReadSoFar σ)}
    (h : Weak g1.history g2.history o1 o2) :
    Strong g1.history g2.history (o1.bind (stepDeref σ g1 false)) (o2.bind (stepDeref σ g2 false)) := by
  rcases h with hs | ⟨i1, i2⟩
  · rcases o1 with _ | ⟨c1, ty1, e1⟩ <;> rcases o2 with _ | ⟨c2, ty2, e2⟩
    · exact trivial
    · exact hs.elim
    · exact hs.elim
    · show Strong _ _ (stepDeref σ g1 false (c1, ty1, e1)) (stepDeref σ g2 false (c2, ty2, e2))
      obtain ⟨hty, ⟨w, hw1, hw2⟩ | ⟨x1, x2, p, hc1, hc2, he1, he2, hv⟩ | ⟨s, p, hc1, hc2⟩⟩ := hs
      · rw [deref_valued g1 false hw1, deref_valued g2 false hw2]
        exact trivial
      · dsimp only at hty hc1 hc2 he1 he2
        subst hty hc1 hc2 he1 he2
        simp only [stepDeref]
        rcases σ.referent ty1 with _ | ty'
        · exact trivial
        · dsimp only
          rw [hv]
          cases σ.refValid g2.history x2
          · exact trivial
          · show CurRel _ _ (.place g1.now p, ty', false) (.place g2.now p, ty', false)
            exact ⟨rfl, Or.inr (Or.inr ⟨g2.now, p, by rw [hnow], rfl⟩)⟩
      · dsimp only at hc1 hc2
        subst hc1 hc2
        simp only [stepDeref] <;> rcases σ.referent ty1 <;> rcases σ.referent ty2 <;> exact trivial
  · rw [intCur_deref g1 false i1, intCur_deref g2 false i2]
    exact trivial

theorem weak_measure (hmeas : σ.IntsHaveNoMeasure) (m : String) {h1 h2 : σ.History}
    {o1 o2 : Option (ReadSoFar σ)} (h : Weak h1 h2 o1 o2) :
    o1.bind (measureVal σ m) = o2.bind (measureVal σ m) := by
  have hint : ∀ {o : Option (ReadSoFar σ)}, IntCur o → o.bind (measureVal σ m) = none := by
    intro o ho
    rcases o with _ | ⟨c, ty, e⟩
    · rfl
    · obtain ⟨b, s, z, hv⟩ := ho c ty e rfl
      show measureVal σ m (c, ty, e) = none
      simp only [measureVal, hv]
      show (σ.measure ty m (.int b s z)).map Val.int = none
      rw [hmeas]
      rfl
  rcases h with hs | ⟨i1, i2⟩
  · rcases o1 with _ | ⟨c1, ty1, e1⟩ <;> rcases o2 with _ | ⟨c2, ty2, e2⟩
    · rfl
    · exact hs.elim
    · exact hs.elim
    · show measureVal σ m (c1, ty1, e1) = measureVal σ m (c2, ty2, e2)
      obtain ⟨hty, ⟨w, hw1, hw2⟩ | ⟨x1, x2, p, hc1, hc2, -, -, -⟩ | ⟨s, p, hc1, hc2⟩⟩ := hs
      · dsimp only at hty hw1 hw2
        subst hty
        simp only [measureVal, hw1, hw2]
      · dsimp only at hty hc1 hc2
        subst hty hc1 hc2
        rfl
      · dsimp only at hty hc1 hc2
        subst hty hc1 hc2
        rfl
  · rw [hint i1, hint i2]

theorem weak_isV (neg : Bool) (v : String) {h1 h2 : σ.History} {o1 o2 : Option (ReadSoFar σ)}
    (h : Weak h1 h2 o1 o2) : o1.bind (isVOf σ neg v) = o2.bind (isVOf σ neg v) := by
  have hint : ∀ {o : Option (ReadSoFar σ)}, IntCur o → o.bind (isVOf σ neg v) = none := by
    intro o ho
    rcases o with _ | ⟨c, ty, e⟩
    · rfl
    · obtain ⟨b, s, z, hv⟩ := ho c ty e rfl
      show isVOf σ neg v (c, ty, e) = none
      simp only [isVOf, hv]
      rcases σ.variants ty with _ | vs
      · rfl
      · rcases indexIn v vs <;> rfl
  rcases h with hs | ⟨i1, i2⟩
  · rcases o1 with _ | ⟨c1, ty1, e1⟩ <;> rcases o2 with _ | ⟨c2, ty2, e2⟩
    · rfl
    · exact hs.elim
    · exact hs.elim
    · show isVOf σ neg v (c1, ty1, e1) = isVOf σ neg v (c2, ty2, e2)
      obtain ⟨hty, ⟨w, hw1, hw2⟩ | ⟨x1, x2, p, hc1, hc2, -, -, -⟩ | ⟨s, p, hc1, hc2⟩⟩ := hs
      · dsimp only at hty hw1 hw2
        subst hty
        simp only [isVOf, hw1, hw2]
      · dsimp only at hty hc1 hc2
        subst hty hc1 hc2
        rfl
      · dsimp only at hty hc1 hc2
        subst hty hc1 hc2
        rfl
  · rw [hint i1, hint i2]

theorem strong_curVal {h1 h2 : σ.History} {o1 o2 : Option (ReadSoFar σ)} (h : Strong h1 h2 o1 o2) :
    o1.bind curVal = o2.bind curVal := by
  rcases o1 with _ | ⟨c1, ty1, e1⟩ <;> rcases o2 with _ | ⟨c2, ty2, e2⟩
  · rfl
  · exact h.elim
  · exact h.elim
  · show c1.value? = c2.value?
    obtain ⟨-, ⟨w, hw1, hw2⟩ | ⟨x1, x2, p, hc1, hc2, -, -, -⟩ | ⟨s, p, hc1, hc2⟩⟩ := h
    · exact hw1.trans hw2.symm
    · dsimp only at hc1 hc2
      subst hc1 hc2
      rfl
    · dsimp only at hc1 hc2
      subst hc1 hc2
      rfl

theorem strong_isSome {h1 h2 : σ.History} {o1 o2 : Option (ReadSoFar σ)} (h : Strong h1 h2 o1 o2) :
    o1.isSome = o2.isSome := by
  rcases o1 with _ | ⟨c1, ty1, e1⟩ <;> rcases o2 with _ | ⟨c2, ty2, e2⟩
  · rfl
  · exact h.elim
  · exact h.elim
  · rfl

/-- A read so far whose reference roots carry no entry former is read alike
with itself in one history. -/
theorem weak_self (h : σ.History) (o : Option (ReadSoFar σ))
    (he : ∀ c ty e, o = some (c, ty, e) → e = false) : Weak h h o o := by
  rcases o with _ | ⟨c, ty, e⟩
  · exact weak_none h h
  · refine Or.inl (strong_some ⟨rfl, ?_⟩)
    cases c with
    | held x hd =>
      cases hd with
      | owned v => exact Or.inl ⟨v, rfl, rfl⟩
      | ref p => exact Or.inr (Or.inl ⟨x, x, p, rfl, rfl, he _ _ _ rfl, he _ _ _ rfl, rfl⟩)
    | value v => exact Or.inl ⟨v, rfl, rfl⟩
    | place s p => exact Or.inr (Or.inr ⟨s, p, rfl, rfl⟩)

/-- A read so far that is a place is read alike with itself in any two
histories. -/
theorem weak_place (h1 h2 : σ.History) (o : Option (ReadSoFar σ))
    (hp : ∀ c ty e, o = some (c, ty, e) → ∃ s p, c = .place s p) : Weak h1 h2 o o := by
  rcases o with _ | ⟨c, ty, e⟩
  · exact weak_none h1 h2
  · obtain ⟨s, p, rfl⟩ := hp c ty e rfl
    exact Or.inl (strong_some ⟨rfl, Or.inr (Or.inr ⟨s, p, rfl, rfl⟩)⟩)

/-! ## Reads and values unfolded one step -/

theorem readAt_entry (g : RelFrame σ) (a : Bool) (t : Term) :
    readAt σ g a (.entry t) = (readAt σ g true t).map markEntry := by
  simp only [readAt]
  rcases readAt σ g true t with _ | ⟨c, ty, e⟩ <;> rfl

theorem readAt_field (g : RelFrame σ) (a : Bool) (t : Term) (fl : String) :
    readAt σ g a (.field t fl) = (readAt σ g a t).bind (stepField σ fl) := by
  simp only [readAt]

theorem readAt_payload (g : RelFrame σ) (a : Bool) (t : Term) (v fl : String) :
    readAt σ g a (.payload t v fl) = (readAt σ g a t).bind (stepPayload σ v fl) := by
  simp only [readAt]

theorem readAt_deref (g : RelFrame σ) (a : Bool) (t : Term) :
    readAt σ g a (.deref t) = (readAt σ g a t).bind (stepDeref σ g a) := by
  simp only [readAt]

theorem readAt_index (g : RelFrame σ) (a : Bool) (t i : Term) :
    readAt σ g a (.index t i) =
      ((evalVal σ g i).bind Val.asInt).bind fun z => (readAt σ g a t).bind (stepIndex σ z) := by
  simp only [readAt]
  rcases (evalVal σ g i).bind Val.asInt with _ | z <;> rfl

theorem readAt_measure (g : RelFrame σ) (a : Bool) (t : Term) (m : String) :
    readAt σ g a (.measure t m) = none := by
  simp [readAt]

theorem ev_field (g : RelFrame σ) (t : Term) (fl : String) :
    evalVal σ g (.field t fl) =
      (((readAt σ g false t).bind (stepField σ fl)).bind curVal).map Val.ofOwned := by
  simp only [evalVal]
  rcases (readAt σ g false t).bind (stepField σ fl) with _ | ⟨c, ty, e⟩ <;> rfl

theorem ev_payload (g : RelFrame σ) (t : Term) (v fl : String) :
    evalVal σ g (.payload t v fl) =
      (((readAt σ g false t).bind (stepPayload σ v fl)).bind curVal).map Val.ofOwned := by
  simp only [evalVal]
  rcases (readAt σ g false t).bind (stepPayload σ v fl) with _ | ⟨c, ty, e⟩ <;> rfl

theorem ev_deref (g : RelFrame σ) (t : Term) :
    evalVal σ g (.deref t) =
      (((readAt σ g false t).bind (stepDeref σ g false)).bind curVal).map Val.ofOwned := by
  simp only [evalVal]
  rcases (readAt σ g false t).bind (stepDeref σ g false) with _ | ⟨c, ty, e⟩ <;> rfl

theorem ev_index (g : RelFrame σ) (t i : Term) :
    evalVal σ g (.index t i) = ((evalVal σ g i).bind Val.asInt).bind fun z =>
      (((readAt σ g false t).bind (stepIndex σ z)).bind curVal).map Val.ofOwned := by
  simp only [evalVal]
  rcases (evalVal σ g i).bind Val.asInt with _ | z
  · rfl
  · simp only [Option.bind]
    rcases (readAt σ g false t).bind (stepIndex σ z) with _ | ⟨c, ty, e⟩ <;> rfl

theorem ev_measure (g : RelFrame σ) (t : Term) (m : String) :
    evalVal σ g (.measure t m) = (readAt σ g false t).bind (measureVal σ m) := by
  simp only [evalVal]
  rcases readAt σ g false t with _ | ⟨c, ty, e⟩
  · rfl
  · simp only [Option.bind, measureVal]
    rcases c.value? with _ | w <;> rfl

theorem ev_entryEntry (g : RelFrame σ) (t : Term) :
    evalVal σ g (.entry (.entry t)) = evalVal σ g (.entry t) := by
  simp only [evalVal]

theorem ev_entryMeasure (g : RelFrame σ) (t : Term) (m : String) :
    evalVal σ g (.entry (.measure t m)) = (readAt σ g true t).bind (measureVal σ m) := by
  simp only [evalVal]
  rcases readAt σ g true t with _ | ⟨c, ty, e⟩
  · rfl
  · simp only [Option.bind, measureVal]
    rcases c.value? with _ | w <;> rfl

/-- An entry former over a term that is neither an entry former nor a measure
reads the term at the entry version. -/
theorem ev_entry (g : RelFrame σ) (t : Term) (h1 : ∀ s, t ≠ .entry s) (h2 : ∀ s m, t ≠ .measure s m) :
    evalVal σ g (.entry t) = ((readAt σ g true t).bind curVal).map Val.ofOwned := by
  cases t with
  | entry s => exact absurd rfl (h1 s)
  | measure s m => exact absurd rfl (h2 s m)
  | lit b s z =>
    first
      | rfl
      | (simp only [evalVal]; rcases readAt σ g true (.lit b s z) with _ | ⟨c, ty, e⟩ <;> rfl)
  | name x =>
    first
      | rfl
      | (simp only [evalVal]; rcases readAt σ g true (.name x) with _ | ⟨c, ty, e⟩ <;> rfl)
  | field s fl =>
    first
      | rfl
      | (simp only [evalVal]; rcases readAt σ g true (.field s fl) with _ | ⟨c, ty, e⟩ <;> rfl)
  | payload s v fl =>
    first
      | rfl
      | (simp only [evalVal]; rcases readAt σ g true (.payload s v fl) with _ | ⟨c, ty, e⟩ <;> rfl)
  | deref s =>
    first
      | rfl
      | (simp only [evalVal]; rcases readAt σ g true (.deref s) with _ | ⟨c, ty, e⟩ <;> rfl)
  | index s i =>
    first
      | rfl
      | (simp only [evalVal]; rcases readAt σ g true (.index s i) with _ | ⟨c, ty, e⟩ <;> rfl)
  | row r tys args =>
    first
      | rfl
      | (simp only [evalVal]; rcases readAt σ g true (.row r tys args) with _ | ⟨c, ty, e⟩ <;> rfl)
  | add a b =>
    first
      | rfl
      | (simp only [evalVal]; rcases readAt σ g true (.add a b) with _ | ⟨c, ty, e⟩ <;> rfl)
  | sub a b =>
    first
      | rfl
      | (simp only [evalVal]; rcases readAt σ g true (.sub a b) with _ | ⟨c, ty, e⟩ <;> rfl)
  | mul a b =>
    first
      | rfl
      | (simp only [evalVal]; rcases readAt σ g true (.mul a b) with _ | ⟨c, ty, e⟩ <;> rfl)

theorem measureVal_int {m : String} {o : Option (ReadSoFar σ)} {w : Val}
    (h : o.bind (measureVal σ m) = some w) : ∃ z, w = .int z := by
  rcases o with _ | ⟨c, ty, e⟩
  · cases h
  · have h' : ((c.value?).bind (σ.measure ty m)).map Val.int = some w := h
    rcases hk : (c.value?).bind (σ.measure ty m) with _ | k
    · rw [hk] at h'; cases h'
    · rw [hk] at h'; cases h'; exact ⟨k, rfl⟩

theorem curVal_some {o : Option (ReadSoFar σ)} {w : Val} (h : (o.bind curVal).map Val.ofOwned = some w) :
    ∃ c ty e v, o = some (c, ty, e) ∧ c.value? = some v ∧ w = Val.ofOwned v := by
  rcases o with _ | ⟨c, ty, e⟩
  · cases h
  · have h' : (c.value?).map Val.ofOwned = some w := h
    rcases hv : c.value? with _ | v
    · rw [hv] at h'; cases h'
    · rw [hv] at h'; cases h'; exact ⟨c, ty, e, v, rfl, rfl, rfl⟩

/-! ## A name read in a frame -/

theorem tyOf_bound {g : RelFrame σ} {y : String} {z : Int} (hb : List.lookup y g.bound = some z) :
    g.tyOf y = some (σ.int 64 true) := by
  simp [RelFrame.tyOf, hb]

theorem tyOf_root {g : RelFrame σ} {y : String} {e : RootEntry σ} (hb : List.lookup y g.bound = none)
    (hl : g.lookup y = some e) : g.tyOf y = some e.ty := by
  simp [RelFrame.tyOf, hb, hl]

theorem tyOf_const {g : RelFrame σ} {y : String} (hb : List.lookup y g.bound = none)
    (hl : g.lookup y = none) : g.tyOf y = (σ.constant y).map (·.1) := by
  simp [RelFrame.tyOf, hb, hl]

theorem readAt_name_bound (g : RelFrame σ) (a : Bool) {y : String} {z : Int}
    (hb : List.lookup y g.bound = some z) : readAt σ g a (.name y) = none := by
  simp [readAt, hb]

theorem readAt_name_root (g : RelFrame σ) (a : Bool) {y : String} {e : RootEntry σ}
    (hb : List.lookup y g.bound = none) (hl : g.lookup y = some e) :
    readAt σ g a (.name y) = some (.held e.root e.held, e.ty, false) := by
  simp [readAt, hb, hl]

theorem readAt_name_const (g : RelFrame σ) (a : Bool) {y : String}
    (hb : List.lookup y g.bound = none) (hl : g.lookup y = none) :
    readAt σ g a (.name y) = constRead σ g a y := by
  simp [readAt, hb, hl]

theorem ev_name_bound (g : RelFrame σ) {y : String} {z : Int} (hb : List.lookup y g.bound = some z) :
    evalVal σ g (.name y) = some (.int z) := by
  simp [evalVal, hb]

theorem ev_name_owned (g : RelFrame σ) {y : String} {e : RootEntry σ} {v : Owned}
    (hb : List.lookup y g.bound = none) (hl : g.lookup y = some e) (hh : e.held = .owned v) :
    evalVal σ g (.name y) = some (Val.ofOwned v) := by
  simp [evalVal, hb, hl, hh]

theorem ev_name_ref (g : RelFrame σ) {y : String} {e : RootEntry σ} {p : Place}
    (hb : List.lookup y g.bound = none) (hl : g.lookup y = some e) (hh : e.held = .ref p) :
    evalVal σ g (.name y) = none := by
  simp [evalVal, hb, hl, hh]

theorem ev_name_constSome (g : RelFrame σ) {y : String} {c : Cursor} {ty : σ.Ty} {e : Bool}
    (hb : List.lookup y g.bound = none) (hl : g.lookup y = none)
    (hc : constRead σ g false y = some (c, ty, e)) :
    evalVal σ g (.name y) = c.value?.map Val.ofOwned := by
  simp [evalVal, hb, hl, hc]

theorem ev_name_constNone (g : RelFrame σ) {y : String} (hb : List.lookup y g.bound = none)
    (hl : g.lookup y = none) (hc : constRead σ g false y = none) :
    evalVal σ g (.name y) = ((σ.constant y).bind (·.2)).map Val.int := by
  simp [evalVal, hb, hl, hc]

theorem constRead_place {g : RelFrame σ} {a : Bool} {y : String} {c : Cursor} {ty : σ.Ty} {e : Bool}
    (h : constRead σ g a y = some (c, ty, e)) :
    (∃ s p, c = .place s p) ∧ e = false ∧ ∃ k, σ.constant y = some (ty, k) := by
  simp only [constRead] at h
  rcases hk : σ.constant y with _ | ⟨ty0, k⟩
  · rw [hk] at h; cases h
  · rw [hk] at h
    simp only at h
    split at h
    · cases h; exact ⟨⟨_, _, rfl⟩, rfl, k, rfl⟩
    · cases h

/-- A name's read carries no entry former. -/
theorem readAt_name_flag (g : RelFrame σ) (a : Bool) (y : String) :
    ∀ c ty e, readAt σ g a (.name y) = some (c, ty, e) → e = false := by
  intro c ty e h
  rcases hb : List.lookup y g.bound with _ | z
  · rcases hl : g.lookup y with _ | r
    · rw [readAt_name_const g a hb hl] at h
      exact (constRead_place h).2.1
    · rw [readAt_name_root g a hb hl] at h
      cases h; rfl
  · rw [readAt_name_bound g a hb] at h; cases h

/-! ## Reads whose spine begins at no name -/

theorem readAt_rootNone (g : RelFrame σ) : ∀ (a : Bool) (t : Term), t.root? = none → readAt σ g a t = none
  | _, .lit .., _ => by simp [readAt]
  | _, .name _, h => by simp [Term.root?] at h
  | _, .entry t, h => by
    rw [readAt_entry, readAt_rootNone g true t (by simpa [Term.root?] using h)] <;> rfl
  | a, .field t _, h => by
    rw [readAt_field, readAt_rootNone g a t (by simpa [Term.root?] using h)] <;> rfl
  | a, .payload t _ _, h => by
    rw [readAt_payload, readAt_rootNone g a t (by simpa [Term.root?] using h)] <;> rfl
  | a, .deref t, h => by
    rw [readAt_deref, readAt_rootNone g a t (by simpa [Term.root?] using h)] <;> rfl
  | a, .index t i, h => by
    rw [readAt_index, readAt_rootNone g a t (by simpa [Term.root?] using h)]
    rcases (evalVal σ g i).bind Val.asInt <;> rfl
  | a, .measure t m, _ => readAt_measure g a t m
  | _, .row .., _ => by simp [readAt]
  | _, .add .., _ => by simp [readAt]
  | _, .sub .., _ => by simp [readAt]
  | _, .mul .., _ => by simp [readAt]

theorem rootNone_subst (m : List (String × Term)) :
    ∀ t : Term, t.root? = none → (t.substMany m).root? = none
  | .lit .., _ => by simp [Term.substMany, Term.root?]
  | .name _, h => by simp [Term.root?] at h
  | .entry t, h => by
    simp only [Term.substMany, Term.root?] at h ⊢; exact rootNone_subst m t h
  | .field t _, h => by
    simp only [Term.substMany, Term.root?] at h ⊢; exact rootNone_subst m t h
  | .payload t _ _, h => by
    simp only [Term.substMany, Term.root?] at h ⊢; exact rootNone_subst m t h
  | .deref t, h => by
    simp only [Term.substMany, Term.root?] at h ⊢; exact rootNone_subst m t h
  | .index t _, h => by
    simp only [Term.substMany, Term.root?] at h ⊢; exact rootNone_subst m t h
  | .measure t _, h => by
    simp only [Term.substMany, Term.root?] at h ⊢; exact rootNone_subst m t h
  | .row .., _ => by simp [Term.substMany, Term.root?]
  | .add .., _ => by simp [Term.substMany, Term.root?]
  | .sub .., _ => by simp [Term.substMany, Term.root?]
  | .mul .., _ => by simp [Term.substMany, Term.root?]

theorem evalEntry_rootNone (g : RelFrame σ) : ∀ t : Term, t.root? = none → evalVal σ g (.entry t) = none
  | .entry t, h => by
    rw [ev_entryEntry]; exact evalEntry_rootNone g t (by simpa [Term.root?] using h)
  | .measure t m, h => by
    rw [ev_entryMeasure, readAt_rootNone g true t (by simpa [Term.root?] using h)]; rfl
  | .name _, h => by simp [Term.root?] at h
  | .lit b s z, h => by
    rw [ev_entry g _ (by simp) (by simp), readAt_rootNone g true _ h]; rfl
  | .field t fl, h => by
    rw [ev_entry g _ (by simp) (by simp), readAt_rootNone g true _ h]; rfl
  | .payload t v fl, h => by
    rw [ev_entry g _ (by simp) (by simp), readAt_rootNone g true _ h]; rfl
  | .deref t, h => by
    rw [ev_entry g _ (by simp) (by simp), readAt_rootNone g true _ h]; rfl
  | .index t i, h => by
    rw [ev_entry g _ (by simp) (by simp), readAt_rootNone g true _ h]; rfl
  | .row r tys args, h => by
    rw [ev_entry g _ (by simp) (by simp), readAt_rootNone g true _ h]; rfl
  | .add a b, h => by
    rw [ev_entry g _ (by simp) (by simp), readAt_rootNone g true _ h]; rfl
  | .sub a b, h => by
    rw [ev_entry g _ (by simp) (by simp), readAt_rootNone g true _ h]; rfl
  | .mul a b, h => by
    rw [ev_entry g _ (by simp) (by simp), readAt_rootNone g true _ h]; rfl

theorem unchanged_rootNone (g : RelFrame σ) (t : Term) (h : t.root? = none) :
    evalRel σ g (.unchanged t) = none := by
  have h1 := readAt_rootNone g false t h
  have h2 := evalEntry_rootNone g t h
  simp only [evalRel, evalInt, h1, h2]
  split
  · rcases (evalVal σ g t).bind Val.asInt <;> rfl
  · rfl

theorem rootSome_entry : ∀ (t : Term) (x : String), t.root? = some x →
    ∃ r ∈ (t.normAt true).formedReads, r.hasEntry = true
  | .name y, _, _ => ⟨.entry (.name y), by simp [Term.normAt, Term.formedReads], rfl⟩
  | .entry t, x, h => by
    simp only [Term.root?] at h
    simp only [Term.normAt]
    exact rootSome_entry t x h
  | .field t fl, x, h => by
    simp only [Term.root?] at h
    obtain ⟨r, hr, he⟩ := rootSome_entry t x h
    exact ⟨r, by simp [Term.normAt, Term.formedReads, hr], he⟩
  | .payload t v fl, x, h => by
    simp only [Term.root?] at h
    obtain ⟨r, hr, he⟩ := rootSome_entry t x h
    exact ⟨r, by simp [Term.normAt, Term.formedReads, hr], he⟩
  | .deref t, x, h => by
    simp only [Term.root?] at h
    obtain ⟨r, hr, he⟩ := rootSome_entry t x h
    exact ⟨r, by simp [Term.normAt, Term.formedReads, hr], he⟩
  | .index t i, x, h => by
    simp only [Term.root?] at h
    obtain ⟨r, hr, he⟩ := rootSome_entry t x h
    exact ⟨r, by simp [Term.normAt, Term.formedReads, hr], he⟩
  | .measure t m, x, h => by
    simp only [Term.root?] at h
    obtain ⟨r, hr, he⟩ := rootSome_entry t x h
    exact ⟨r, by simp [Term.normAt, Term.formedReads, hr], he⟩
  | .lit .., _, h => by simp [Term.root?] at h
  | .row .., _, h => by simp [Term.root?] at h
  | .add .., _, h => by simp [Term.root?] at h
  | .sub .., _, h => by simp [Term.root?] at h
  | .mul .., _, h => by simp [Term.root?] at h

/-- An entry former whose formed reads carry no entry former encloses no
name on its spine. -/
theorem rootNone_of_reads (t : Term) (h : ∀ r ∈ (t.normAt true).formedReads, r.hasEntry = false) :
    t.root? = none := by
  cases hr : t.root? with
  | none => rfl
  | some x =>
    obtain ⟨r, hr', he⟩ := rootSome_entry t x hr
    rw [h r hr'] at he
    cases he

mutual
theorem entryOk_of_reads : ∀ t : Term, (∀ r ∈ (t.normAt false).formedReads, r.hasEntry = false) → EntryOk t
  | .lit .., _ => trivial
  | .name _, _ => trivial
  | .entry t, h => rootNone_of_reads t (fun r hr => h r (by simpa [Term.normAt] using hr))
  | .field t _, h => entryOk_of_reads t (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr]))
  | .payload t _ _, h => entryOk_of_reads t (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr]))
  | .deref t, h => entryOk_of_reads t (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr]))
  | .index t i, h => And.intro
      (entryOk_of_reads t (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr])))
      (entryOk_of_reads i (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr])))
  | .measure t _, h => entryOk_of_reads t (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr]))
  | .row _ _ args, h => entryOkTs_of_reads args (fun r hr => h r (by simpa [Term.normAt, Term.formedReads] using hr))
  | .add a b, h => And.intro
      (entryOk_of_reads a (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr])))
      (entryOk_of_reads b (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr])))
  | .sub a b, h => And.intro
      (entryOk_of_reads a (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr])))
      (entryOk_of_reads b (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr])))
  | .mul a b, h => And.intro
      (entryOk_of_reads a (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr])))
      (entryOk_of_reads b (fun r hr => h r (by simp [Term.normAt, Term.formedReads, hr])))

theorem entryOkTs_of_reads : ∀ ts : Terms, (∀ r ∈ (Terms.normAt ts).formedReads, r.hasEntry = false) →
    EntryOkTs ts
  | .nil, _ => trivial
  | .cons t r, h => And.intro
      (entryOk_of_reads t (fun x hx => h x (by simp [Terms.normAt, Terms.formedReads, hx])))
      (entryOkTs_of_reads r (fun x hx => h x (by simp [Terms.normAt, Terms.formedReads, hx])))
end

theorem relOk_of_reads : ∀ r : Rel, (∀ t ∈ r.reads, t.hasEntry = false) → RelOk r
  | .truth1 _ a, h => relOk_of_reads a (fun t ht => h t (by simpa [Rel.reads] using ht))
  | .truth2 _ a b, h => And.intro
      (relOk_of_reads a fun t ht => h t (by simp [Rel.reads, ht]))
      (relOk_of_reads b fun t ht => h t (by simp [Rel.reads, ht]))
  | .cmp _ a b, h => And.intro
      (entryOk_of_reads a fun t ht => h t (by simp [Rel.reads, Term.reads, Term.norm, ht]))
      (entryOk_of_reads b fun t ht => h t (by simp [Rel.reads, Term.reads, Term.norm, ht]))
  | .defined _ a b, h => And.intro
      (entryOk_of_reads a fun t ht => h t (by simp [Rel.reads, Term.reads, Term.norm, ht]))
      (entryOk_of_reads b fun t ht => h t (by simp [Rel.reads, Term.reads, Term.norm, ht]))
  | .isV t _ _, h => entryOk_of_reads t fun x hx => h x (by simpa [Rel.reads, Term.reads, Term.norm] using hx)
  | .unchanged t, h => rootNone_of_reads t fun x hx =>
      h x (by simp [Rel.reads, Term.reads, Term.norm, Term.normAt, hx])
  | .bare t, h => entryOk_of_reads t fun x hx => h x (by simpa [Rel.reads, Term.reads, Term.norm] using hx)

-- @@PART3@@

end RelSubst
end Kernel
