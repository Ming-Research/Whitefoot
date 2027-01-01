module

public import Whitefoot.OwnProofs.ReachRoots
public import Whitefoot.OwnProofs.RowCreate
public import Whitefoot.OwnProofs.WordPlaces
public import Whitefoot.OwnProofs.Cover
public import Whitefoot.OwnProofs.RowEdit
public import Whitefoot.OpProof.WindowFacts
public import Whitefoot.OwnProofs.RowSteps

/-!
# What a surviving reference keeps across one row access

The access may change the contents of a target. Existence and the type of
its position read only its proper prefixes. The selection, its bounds and
the typed positions along its known path are replayed by `RowEditWalk`,
from the classification of the edit the matched static access gives.
`RowSelection.lean` joins these clauses into `RowSelectionKept`.
-/

@[expose] public section


namespace Kernel

variable {kw : ReadWidths}
namespace RowKept

variable {Ty : Type} {s t : Store} {p q : Place}

/-! ## A store edit seen from a place it does not cover -/

theorem length_set {ps ps' : Parts} {i : Nat} {x : Option Owned}
    (h : ps.set? i x = some ps') : ps'.length = ps.length := by
  induction i generalizing ps ps' with
  | zero => cases ps <;> cases x <;> simp [Parts.set?] at h <;> subst ps' <;> rfl
  | succ i ih =>
    cases ps <;> simp [Parts.set?] at h
    all_goals
      obtain ⟨r, hr, rfl⟩ := h
      simp only [Parts.length, ih hr]

/-- Split off the first part of an edit of a value other than a map's
entries, including replacement of the part itself. -/
theorem edit_part {v v' : Owned} {i : Nat} {rest : Path} {w : Option Owned}
    (h : v.setAt (i :: rest) w = some v') (agg : ∀ e, v ≠ .keyed e) :
    ∃ hp tag ps ps' x, v = .agg hp tag ps ∧ v' = .agg hp tag ps' ∧
      ps.set? i x = some ps' ∧
      (rest = [] ∧ x = w ∨ ∃ a b, ps.get? i = some (some a) ∧ x = some b ∧ a.setAt rest w = some b) := by
  cases v with
  | agg hp tag ps =>
    cases rest with
    | nil =>
      rw [Owned.setAt] at h
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, _, _, _, _, rfl, rfl, hr, .inl ⟨rfl, rfl⟩⟩
    | cons j js =>
      rw [Owned.setAt] at h
      cases hg : ps.get? i with
      | none => simp [hg] at h
      | some u =>
        cases u with
        | none => simp [hg] at h
        | some a =>
          cases ha : a.setAt (j :: js) w with
          | none => simp [hg, ha] at h
          | some b =>
            simp only [hg, ha] at h
            obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
            exact ⟨_, _, _, _, _, rfl, rfl, hr, .inr ⟨a, b, by simp [hg], rfl, ha⟩⟩
  | keyed e => exact absurd rfl (agg e)
  | _ => cases rest <;> simp [Owned.setAt] at h

/-- Split off the entry of a map's entries that an edit changes [PRE-1]. -/
theorem edit_keyed {e : Sparse} {v' : Owned} {i : Nat} {rest : Path} {w : Option Owned}
    (h : (Owned.keyed e).setAt (i :: rest) w = some v') :
    ∃ x, e.set? i x = some v' ∧
      (rest = [] ∧ x = w ∨ ∃ a b, e.get i = some a ∧ x = some b ∧ a.setAt rest w = some b) := by
  cases rest with
  | nil =>
    simp only [Owned.setAt, List.isEmpty_nil, ↓reduceIte] at h
    exact ⟨w, h, .inl ⟨rfl, rfl⟩⟩
  | cons j js =>
    simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ite_false] at h
    cases ha : e.get i with
    | none => simp [ha] at h
    | some a =>
      cases hb : a.setAt (j :: js) w with
      | none => simp [ha, hb] at h
      | some b =>
        simp only [ha, hb] at h
        exact ⟨some b, h, .inr ⟨a, b, rfl, rfl, hb⟩⟩

theorem edit_at {v v' : Owned} {a b : Path} {w : Option Owned}
    (h : v.setAt a w = some v') (hn : ¬ a <+: b) :
    v.at? b = v'.at? b ∨
      ∃ u u' l, v.at? b = some u ∧ v'.at? b = some u' ∧ a = b ++ l ∧ u.setAt l w = some u' := by
  induction b generalizing v v' a with
  | nil => exact .inr ⟨v, v', a, rfl, rfl, rfl, h⟩
  | cons j js ih =>
    cases a with
    | nil => simp [Owned.setAt] at h
    | cons i rest =>
      by_cases hk : ∃ e, v = .keyed e
      · obtain ⟨e, rfl⟩ := hk
        obtain ⟨x, set, hx⟩ := edit_keyed h
        obtain ⟨e', rfl, same⟩ := Sparse.set_spec set
        by_cases hj : j = i
        · subst j
          have hn' : ¬ rest <+: js := by
            rintro ⟨l, hl⟩
            exact hn ⟨l, by simp [hl]⟩
          rcases hx with ⟨rfl, _⟩ | ⟨u, u', hu, rfl, hw⟩
          · exact False.elim (hn' ⟨js, rfl⟩)
          have e1 : (Owned.keyed e).at? (i :: js) = u.at? js := by simp [Owned.at?, hu]
          have e2 : (Owned.keyed e').at? (i :: js) = u'.at? js := by simp [Owned.at?, same]
          rw [e1, e2]
          rcases ih hw hn' with eq | ⟨y, z, l, hy, hz, hl, hset⟩
          · exact .inl eq
          · exact .inr ⟨y, z, l, hy, hz, by simp [hl], hset⟩
        · exact .inl (by simp [Owned.at?, same, hj])
      obtain ⟨hp, tag, ps, ps', x, rfl, rfl, he, hx⟩ := edit_part h (fun e h => hk ⟨e, h⟩)
      by_cases hj : j = i
      · subst j
        have hn' : ¬ rest <+: js := by
          rintro ⟨l, hl⟩
          exact hn ⟨l, by simp [hl]⟩
        rcases hx with ⟨rfl, _⟩ | ⟨u, u', hu, rfl, hw⟩
        · exact False.elim (hn' ⟨js, rfl⟩)
        simp only [Owned.at?, hu, WinFacts.get?_set?_self _ _ _ _ he]
        rcases ih hw hn' with eq | ⟨y, z, l, hy, hz, hl, hset⟩
        · exact .inl eq
        · exact .inr ⟨y, z, l, hy, hz, by simp [hl], hset⟩
      · exact .inl (by simp only [Owned.at?, WinFacts.get?_set?_ne _ _ _ _ _ he hj])

/-- A read or unsuccessful claim is the identity. -/
def Edit (s t : Store) (p : Place) : Prop :=
  s = t ∨ ∃ w, s.put p w = some t

theorem Edit.acts (h : Edit s t p) : s.acts = t.acts := by
  rcases h with rfl | ⟨w, hw⟩
  · rfl
  unfold Store.put at hw
  split at hw
  · cases hw
    cases w <;> rfl
  · split at hw <;> try contradiction
    all_goals obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hw; rfl

theorem Edit.at_place (h : Edit s t p) (hn : p.covers q ≠ true) :
    s.get? q = t.get? q ∨ ∃ u v l w, s.get? q = some (.owned u) ∧ t.get? q = some (.owned v) ∧
      p = q.below l ∧ u.setAt l w = some v := by
  rcases h with rfl | ⟨w, hw⟩
  · exact .inl rfl
  by_cases hr : q.root = p.root
  · have hnp : ¬ p.path <+: q.path := fun e => hn (ov_covers_iff.mpr ⟨hr, e⟩)
    have sub : ∃ v v' x, s.root? p.root = some (.owned v) ∧ v.setAt p.path x = some v' ∧
        t = s.setRoot p.root (some (.owned v')) := by
      unfold Store.put at hw
      split at hw
      · rename_i he
        exact False.elim (hnp (by rw [he]; exact ⟨q.path, rfl⟩))
      · split at hw <;> try contradiction
        all_goals
          obtain ⟨v', he, rfl⟩ := Option.map_eq_some_iff.mp hw
          exact ⟨_, v', _, by assumption, he, rfl⟩
    obtain ⟨v, v', x, hv, he, rfl⟩ := sub
    have get (st : Store) (a : Owned) (ha : st.root? p.root = some (.owned a)) :
        st.get? q = (a.at? q.path).map Held.owned := by
      unfold Store.get?
      rw [hr, ha]
      cases q.path <;> rfl
    rw [get _ _ hv, get _ _ (Store.root?_setRoot_self ..)]
    rcases edit_at he hnp with eq | ⟨u, u', l, hu, hu', hl, hset⟩
    · exact .inl (by rw [eq])
    · exact .inr ⟨u, u', l, x, by rw [hu]; rfl, by rw [hu']; rfl,
        by
          cases p; cases q
          simp only [Place.below, Place.mk.injEq]
          exact ⟨hr.symm, hl⟩, hset⟩
  · left
    unfold Store.put at hw
    split at hw
    · cases hw
      exact (Store.get?_setRoot_other _ _ hr).symm
    · split at hw <;> try contradiction
      all_goals
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hw
        exact (Store.get?_setRoot_other _ _ hr).symm

/-- Proper descendants can change only the parts of an aggregate. -/
inductive SameHead : Option Held → Option Held → Prop
  | same (a) : SameHead a a
  | agg {hp tag} {ps ps' : Parts} (len : ps.length = ps'.length) :
      SameHead (some (.owned (.agg hp tag ps))) (some (.owned (.agg hp tag ps')))
  | keyed {e e' : Sparse} (numbers : e'.numbers = e.numbers) :
      SameHead (some (.owned (.keyed e))) (some (.owned (.keyed e')))

/-- Two values of one head back a selecting set alike. -/
theorem SameHead.backed_eq {a b : Option Held} (h : SameHead a b) : selectorBacked b = selectorBacked a := by
  cases h with
  | same => rfl
  | keyed => rfl
  | @agg hp tag => cases hp <;> cases tag <;> rfl

theorem Edit.head (h : Edit s t p) (hn : p.covers q ≠ true) : SameHead (s.get? q) (t.get? q) := by
  rcases h.at_place hn with eq | ⟨u, v, l, w, hu, hv, _, he⟩
  · rw [eq]; exact .same _
  cases l with
  | nil => cases u <;> simp [Owned.setAt] at he
  | cons i rest =>
    by_cases hk : ∃ e, u = .keyed e
    · obtain ⟨e, rfl⟩ := hk
      obtain ⟨_, set, _⟩ := edit_keyed he
      obtain ⟨_, rfl, _⟩ := Sparse.set_spec set
      rw [hu, hv]
      exact .keyed (Sparse.set_numbers set _ rfl)
    obtain ⟨_, _, _, _, _, rfl, rfl, hs, _⟩ := edit_part he (fun e h => hk ⟨e, h⟩)
    rw [hu, hv]
    exact .agg (length_set hs).symm

def Protected (p q : Place) : Prop :=
  ∀ r, r.covers q = true → r.path.length < q.path.length → p.covers r ≠ true

theorem protect {p q : Place} (h : p.covers q = true → q.path.length ≤ p.path.length) :
    Protected p q := by
  intro r hr lt he
  have len := (ov_covers_iff.mp he).2.length_le
  exact (Nat.not_lt_of_ge (h (ov_covers_trans he hr))) (Nat.lt_of_le_of_lt len lt)

theorem SameHead.present {x y : Option Held} (h : SameHead x y) : x.isSome = y.isSome := by
  cases h <;> rfl

def inBounds (i : Nat) : Option Held → Bool
  | some (.owned (.agg _ _ a)) => decide (i < a.length)
  | some (.owned (.keyed _)) => true
  | _ => false

theorem SameHead.bounds {x y : Option Held} (h : SameHead x y) (i : Nat) :
    inBounds i x = inBounds i y := by
  cases h with
  | same => rfl
  | agg len => simp [inBounds, len]
  | keyed => rfl

theorem last_eq {q : Place} {i : Nat} (hl : q.path.getLast? = some i) :
    lastPart s q = inBounds i (s.get? ⟨q.root, q.path.dropLast⟩) := by
  unfold lastPart
  rw [hl]
  generalize s.get? ⟨q.root, q.path.dropLast⟩ = y
  cases y with
  | none => rfl
  | some z =>
    cases z with
    | owned v => cases v <;> rfl
    | ref | range => rfl

theorem last_parent {q : Place} {i : Nat} (hl : q.path.getLast? = some i) :
    (⟨q.root, q.path.dropLast⟩ : Place).covers q = true ∧ q.path.dropLast.length < q.path.length := by
  obtain ⟨l, hq⟩ := List.getLast?_eq_some_iff.mp hl
  have hd : q.path.dropLast ++ [i] = q.path := by simp [hq]
  refine ⟨ov_covers_iff.mpr ⟨rfl, [i], hd⟩, ?_⟩
  have lt := congrArg List.length hd
  simp only [List.length_append, List.length_cons, List.length_nil] at lt
  omega

/-- An edit at or below no place above `q` leaves `q` a part of its parent. -/
theorem Edit.last (h : Edit s t p) (safe : Protected p q) : lastPart t q = lastPart s q := by
  cases hl : q.path.getLast? with
  | none => simp [lastPart, hl]
  | some i =>
    obtain ⟨cover, lt⟩ := last_parent hl
    rw [last_eq hl, last_eq hl]
    exact ((h.head (safe _ cover lt)).bounds i).symm

theorem Edit.existsAt (h : Edit s t p) (safe : Protected p q) (old : s.placeExists q = true) :
    t.placeExists q = true := by
  simp only [Store.placeExists, Bool.and_eq_true, List.all_eq_true, List.mem_range] at old ⊢
  refine ⟨⟨by simpa only [Store.rootExists, h.acts] using old.1.1, ?_⟩, ?_⟩
  · intro n hn
    have hs := h.head (safe ⟨q.root, q.path.take n⟩
      (ov_covers_iff.mpr ⟨rfl, List.take_prefix _ _⟩) (by simp; omega))
    exact hs.present.symm.trans (old.1.2 n hn)
  · cases hl : q.path.getLast? with
    | none => rfl
    | some i =>
      have hd : q.path.dropLast ++ [i] = q.path := by
        obtain ⟨l, hq⟩ := List.getLast?_eq_some_iff.mp hl
        simp [hq]
      have lt := congrArg List.length hd
      simp only [List.length_append, List.length_cons, List.length_nil] at lt
      have hs := h.head (safe ⟨q.root, q.path.dropLast⟩ (ov_covers_iff.mpr ⟨rfl, [i], hd⟩) (by change q.path.dropLast.length < q.path.length; omega))
      have last := old.2
      rw [hl] at last
      have hlast : inBounds i (s.get? ⟨q.root, q.path.dropLast⟩) = true := by
        generalize s.get? ⟨q.root, q.path.dropLast⟩ = y at last ⊢
        cases y with
        | none => exact last
        | some z =>
          cases z <;> first | exact last | rename_i v; cases v <;> exact last
      have hn := (hs.bounds i).symm.trans hlast
      generalize t.get? ⟨q.root, q.path.dropLast⟩ = y at hn ⊢
      cases y with
      | none => exact hn
      | some z =>
        cases z <;> first | exact hn | rename_i v; cases v <;> exact hn


/-! ## The type along a path

At the end of the path no value need be present. A step through storage
uses two indices at once, so no intermediate descriptor word is a part.
-/

variable {tc : TypeCells Ty} {rt : Root → Option Ty} {ty : Ty}

def walk (tc : TypeCells Ty) (s : Store) (a : Place) (ty : Ty) (l : Path) : Option Ty :=
  if l.isEmpty then some ty else
    match s.get? a with
    | some (.owned v) => typeAtPath tc ty v l
    | _ => none

theorem walk_root [DecidableEq Ty] (tc : TypeCells Ty) (s : Store) (q : Place) (ty : Ty) :
    typeUnder tc s ty ⟨q.root, []⟩ q = walk tc s ⟨q.root, []⟩ ty q.path := by
  have hr : Place.covers ⟨q.root, []⟩ q = true :=
    ov_covers_iff.mpr ⟨rfl, q.path, rfl⟩
  simp only [typeUnder, hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    List.length_nil, List.drop_zero, walk]
  rfl

theorem walk_owned {v : Owned} (hv : s.get? q = some (.owned v)) (tc : TypeCells Ty) (ty : Ty) (l : Path) :
    walk tc s q ty l = typeAtPath tc ty v l := by
  cases l <;> simp [walk, hv, typeAtPath]

/-- The type of part `i` of the value at `a`, of type `ty`: none where `ty` is
a primitive or a handle, which the walk steps from no more than a route does. -/
def fieldType (tc : TypeCells Ty) (s : Store) (a : Place) (ty : Ty) (i : Nat) : Option Ty :=
  if tc.primitive ty || tc.handle ty then none else
  match s.get? a with
  | some (.owned v) => partTy tc ty v i
  | _ => none

theorem walk_field {a : Place} (he : tc.elem ty = none) (i : Nat) (l : Path) :
    walk tc s a ty (i :: l) =
      (fieldType tc s a ty i).bind (fun t => walk tc s (a.below [i]) t l) := by
  cases hg : s.get? a with
  | none => simp [walk, fieldType, hg]
  | some x =>
    cases x with
    | owned v =>
      cases hp : (tc.primitive ty || tc.handle ty) with
      | true => cases l <;> simp [walk, fieldType, hg, typeAtPath, hp]
      | false =>
        cases l with
        | nil => simp [walk, fieldType, hg, he, typeAtPath, hp]
        | cons j js =>
          simp only [walk, fieldType, hg, ov_get_below hg i, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, typeAtPath, he, hp]
          cases partTy tc ty v i <;> cases v.at? [i] <;> rfl
    | _ => simp [walk, fieldType, hg]

open scoped Classical in
theorem walk_slot {a : Place} {e : Ty} (he : tc.elem ty = some e) (i j : Nat) (l : Path) :
    walk tc s a ty (i :: j :: l) =
      if i = Layout.slots ∧ (tc.primitive ty || tc.handle ty) = false ∧ (∃ v, s.get? a = some (.owned v)) then
        walk tc s (a.below [i, j]) e l else none := by
  classical
  cases hg : s.get? a with
  | none => simp [walk, hg]
  | some x =>
    cases x with
    | owned v =>
      have get : s.get? (a.below [i, j]) = (v.at? [i, j]).map Held.owned := by
        obtain ⟨r, path⟩ := a
        cases path with
        | nil =>
          have hr : s.root? r = some (.owned v) := hg
          simp [Place.below, Store.get?, hr]
        | cons k ks =>
          cases hh : s.root? r with
          | none => simp [Store.get?, hh] at hg
          | some z =>
            cases z <;> simp [Store.get?, hh] at hg
            rename_i z
            unfold Store.get?
            simp only [Place.below, hh]
            change (z.at? ((k :: ks) ++ [i, j])).map Held.owned = _
            rw [ov_at?_append, hg]; rfl
      cases hp : (tc.primitive ty || tc.handle ty) with
      | true => simp [walk, hg, typeAtPath, hp]
      | false =>
        by_cases hi : i = Layout.slots
        · subst i
          cases l <;> simp [walk, hg, typeAtPath, he, get, hp]
          cases v.at? [Layout.slots, j] <;> rfl
        · simp [walk, hg, typeAtPath, he, hi, hp]
    | _ => simp [walk, hg]

theorem walk_short {a : Place} {e : Ty} (he : tc.elem ty = some e) (i : Nat) :
    walk tc s a ty [i] = none := by
  unfold walk
  cases s.get? a with
  | none => rfl
  | some x => cases x <;> simp [typeAtPath, he]

theorem SameHead.field {a : Place} (h : SameHead (s.get? a) (t.get? a)) (tc : TypeCells Ty)
    (ty : Ty) (i : Nat) : fieldType tc s a ty i = fieldType tc t a ty i := by
  unfold fieldType
  generalize s.get? a = u, t.get? a = v at h ⊢
  cases h <;> rfl

theorem SameHead.owned {x y : Option Held} (h : SameHead x y) :
    (∃ v, x = some (.owned v)) ↔ (∃ v, y = some (.owned v)) := by
  cases h <;> simp

private theorem route_field_step {a : Place} (he : tc.elem ty = none) (i : Nat) (l : Path) :
    RowEdit.route tc s a ty (i :: l) =
      (fieldType tc s a ty i).bind (fun u => RowEdit.route tc s (a.below [i]) u l) := by
  rw [RowEdit.route]
  unfold fieldType
  split
  · rfl
  · rw [he]
    cases s.get? a with
    | none => rfl
    | some h => cases h <;> rfl

/-- Address typing consults the heads of proper ancestors. Unlike a
value lookup, the route can remain typed even at a vacant slot. -/
theorem Edit.route (h : Edit s t p) (safe : Protected p q) (tc : TypeCells Ty) :
    ∀ (l : Path) (a : Place) (ty : Ty), q = a.below l →
      RowEdit.route tc s a ty l = RowEdit.route tc t a ty l
  | [], _, _, _ => rfl
  | i :: rest, a, ty, eq => by
    cases he : tc.elem ty with
    | none =>
      have same := h.head (safe a (by rw [eq]; exact ov_covers_below a (i :: rest))
        (by rw [eq]; simp [Place.below]))
      rw [route_field_step he, route_field_step he, same.field tc ty i]
      exact congrArg (Option.bind _) (funext fun u =>
        h.route safe tc rest (a.below [i]) u (by simp [eq, Place.below]))
    | some e =>
      rw [RowEdit.route, RowEdit.route, he]
      cases rest with
      | nil => rfl
      | cons j tail =>
        simp only [h.route safe tc tail (a.below [i, j]) e (by simp [eq, Place.below])]
termination_by l => l.length

theorem Edit.address (h : Edit s t p) (safe : Protected p q) {rt' : Root → Option Ty}
    (decl : rt' q.root = rt q.root) :
    RowEdit.addressTy tc t rt' q = RowEdit.addressTy tc s rt q := by
  unfold RowEdit.addressTy
  rw [decl]
  exact congrArg (Option.bind _) (funext fun u =>
    (h.route safe tc q.path ⟨q.root, []⟩ u (by cases q; rfl)).symm)

theorem Edit.walk (h : Edit s t p) (safe : Protected p q) (tc : TypeCells Ty) :
    ∀ (l : Path) (a : Place) (ty : Ty), q = a.below l →
      RowKept.walk tc s a ty l = RowKept.walk tc t a ty l
  | [], _, _, _ => rfl
  | i :: l, a, ty, eq => by
    have hh := h.head (safe a (by rw [eq]; exact ov_covers_below a (i :: l)) (by rw [eq]; simp [Place.below]))
    cases he : tc.elem ty with
    | none =>
      rw [walk_field he, walk_field he, hh.field tc ty i]
      exact congrArg (Option.bind _) (funext fun u =>
        h.walk safe tc l (a.below [i]) u (by simp [eq, Place.below]))
    | some e =>
      cases l with
      | nil => rw [walk_short he, walk_short he]
      | cons j rest =>
        classical
        rw [walk_slot he, walk_slot he, propext hh.owned,
          h.walk safe tc rest (a.below [i,j]) e (by simp [eq, Place.below])]

/-- An edit of no proper prefix of a place keeps the type its root's walk gives. -/
theorem Edit.under [DecidableEq Ty] (h : Edit s t p) (safe : Protected p q) (tc : TypeCells Ty) (u : Ty) :
    typeUnder tc s u ⟨q.root, []⟩ q = typeUnder tc t u ⟨q.root, []⟩ q := by
  rw [walk_root, walk_root, h.walk safe tc q.path _ u (by cases q; rfl)]

theorem Edit.typed [DecidableEq Ty] (h : Edit s t p) (safe : Protected p q) (old : typedAt tc s rt ty q = true) :
    typedAt tc t rt ty q = true := by
  have eq (u : Ty) : typeUnder tc s u ⟨q.root, []⟩ q = typeUnder tc t u ⟨q.root, []⟩ q := h.under safe tc u
  unfold typedAt at old ⊢
  generalize hr : q.root = r at *
  cases r <;> first | exact old | simp only [eq] at old; exact old

/-- An edit of no proper prefix of a place edits none of a place above it. -/
theorem Protected.above {l : Path} (safe : Protected p (q.below l)) : Protected p q :=
  fun r cover lt => safe r (ov_covers_trans cover (ov_covers_below q l)) (by
    simp only [Place.below, List.length_append]
    omega)

/-- A descriptor word stays one under an edit of no proper prefix of it. -/
theorem Edit.word [DecidableEq Ty] (h : Edit s t p) (safe : Protected p q) (old : wordTyped tc s rt ty q = true) :
    wordTyped tc t rt ty q = true := by
  obtain ⟨z, ws, T, u, rfl, path, word, root, under⟩ := wordTyped_iff.mp old
  exact wordTyped_iff.mpr ⟨z, ws, T, u, rfl, path, word, root, (h.under safe.above tc T).symm.trans under⟩

theorem Edit.place [DecidableEq Ty] (h : Edit s t p) (safe : Protected p q) (old : placeTyped tc s rt ty q = true) :
    placeTyped tc t rt ty q = true := by
  rcases Bool.or_eq_true_iff.mp old with part | word
  · exact Bool.or_eq_true_iff.mpr (.inl (h.typed safe part))
  · exact Bool.or_eq_true_iff.mpr (.inr (h.word safe word))

/-- Two typed positions on the same root agree on their common prefix. -/
theorem walk_suffix (r : Path) : ∀ (l : Path) {a : Place} {ty e : Ty},
    walk tc s a ty l = some e → walk tc s a ty (l ++ r) = walk tc s (a.below l) e r
  | [], a, ty, e, h => by
    have eq : ty = e := Option.some.inj h
    simp [Place.below, eq]
  | i :: l, a, ty, e, h => by
    cases he : tc.elem ty with
    | none =>
      rw [walk_field he] at h
      rw [List.cons_append, walk_field he]
      cases hf : fieldType tc s a ty i <;> rw [hf] at h
      · contradiction
      · rename_i u
        simpa [Place.below] using walk_suffix r l (a := a.below [i]) (ty := u) (e := e) h
    | some u =>
      cases l with
      | nil => rw [walk_short he] at h; contradiction
      | cons j rest =>
        rw [walk_slot he] at h
        rw [List.cons_append, List.cons_append, walk_slot he]
        split at h
        · rw [ite_eq_left (by assumption)]
          simpa [Place.below] using walk_suffix r rest (a := a.below [i,j]) (ty := u) (e := e) h
        · contradiction

section
variable [DecidableEq Ty]

/-! ## The reference in the trace

The last record of the reference identifies the targets and base checked by
`refValid` with the ones in `keepsTests`.
-/

open Creation

variable {C P : Type} [Code C P] {d : RowInput C P Ty} {x : RowAccess d.toRowRun}
  {h : Holder Ty} {w : RowSelection Ty}

theorem trace_after (m : Machine P) (hr : m.record = true) (id : StrandId) (u : Store)
    (es : List RowEvent) :
    (m.afterRow id u es).trace = appendEvents m.trace id (m.originOf id) (es.map RowEvent.toEvKind) := by
  have claims (xs : List Access) (m₀ : Machine P) : (m₀.noteClaims xs).trace = m₀.trace := by
    induction xs generalizing m₀ with
    | nil => rfl
    | cons a xs ih =>
      unfold Machine.noteClaims at ih ⊢
      rw [List.foldl_cons, ih]
      split <;> first | rfl | split <;> rfl
  unfold Machine.afterRow
  rw [claims, Machine.emit, ite_eq_left hr]
  rfl

omit [DecidableEq Ty] in
theorem valid_access {r : Root} {tr : History} {i : Nat} {a : Access} {id origin : StrandId}
    (last : lastBind tr r = some (i, w.targets, w.held.support)) (old : refValid tr r = true)
    (keep : keepsTests id origin a w = true) (raw : a.deferred = []) :
    refValid (tr.push ⟨id, .access a, origin, false⟩) r = true := by
  refine valid_push last old _ (by rw [last_push]) ?_
  intro ev he
  have same : invEvOf (fun _ => none) (⟨id, .access a, origin, false⟩ : Event) =
      invEvOf (fun _ => none) (⟨id, .access a, origin, false⟩ : Event) (some (r, w.targets, w.held.support)) := by
    simp [invEvOf, raw]
  unfold keepsTests at keep
  rw [same, he] at keep
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at keep
  refine ⟨keep.1, keep.2, ?_⟩
  cases ha : a.kind <;> cases hm : a.updateTarget <;> simp [invEvOf, ha, hm, raw] at he <;> subst ev <;> rfl

omit [DecidableEq Ty] in
theorem valid_advance {r : Root} {tr : History} {i : Nat} {id origin : StrandId} {a : Access}
    {reach : StrandReach} {row next : Row P} {added : List RowEvent}
    (last : lastBind tr r = some (i, w.targets, w.held.support)) (old : refValid tr r = true)
    (keep : keepsTests id origin a w = true) (adv : RowAdvance reach row s a added next t)
    (free : ¬ BindsRoot r added) :
    refValid (appendEvents tr id origin (added.map RowEvent.toEvKind)) r = true := by
  have raw : a.deferred = [] := by
    cases adv with
    | read ha => rw [ha]
    | consume ha => rw [ha]
    | write ha => rw [ha]
    | claim ha => rw [ha]
  have valid := valid_access last old keep raw
  have form : (∃ v, added = [.access a v]) ∨
      ∃ r' ts base, added = [.access a none, .refBind r' ts base] := by
    cases adv with
    | write =>
      unfold RowEvent.ofWrite
      split
      · exact .inr ⟨_, _, _, rfl⟩
      · exact .inl ⟨_, rfl⟩
    | _ => exact .inl ⟨_, rfl⟩
  rcases form with ⟨v, rfl⟩ | ⟨r', ts, base, rfl⟩
  · simpa only [List.map_cons, List.map_nil, RowEvent.toEvKind, append_cons, append_nil] using valid
  · have ne : r' ≠ r := by
      intro eq
      exact free ⟨ts, base, by simp [eq]⟩
    simp only [List.map_cons, List.map_nil, RowEvent.toEvKind, append_cons, append_nil]
    exact valid_push (by rw [last_push]; exact last) valid _
      (by simp [last_push, ne]) (by simp [invEvOf])

theorem valid (record : d.m.record = true)
    (last : ∃ i, lastBind (d.m.afterRow d.strand x.before x.prior).trace (.binding d.f.act h.name) =
      some (i, w.targets, w.held.support))
    (hv : refValid (d.m.afterRow d.strand x.before x.prior).trace (.binding d.f.act h.name) = true)
    (free : ¬ BindsRoot (.binding d.f.act h.name) x.added)
    (keep : keepsTests d.strand (d.m.originOf d.strand) x.access w = true) :
    refValid (d.m.afterRow d.strand x.after (x.prior ++ x.added)).trace (.binding d.f.act h.name) = true := by
  obtain ⟨i, last⟩ := last
  rw [trace_after _ record] at hv last ⊢
  rw [List.map_append, append_more]
  exact valid_advance last hv keep x.advance free

end

/-! ## Shape outside the places reserved by the row

An arbitrary machine path would not suffice as an exemption. In storage,
a typed proper part goes through the slots and an element index. Thus an
edit under a typed exemption leaves the descriptor intact.
-/

def Under (tc : TypeCells Ty) (ty : Ty) (holes : List Path) (v v' : Owned) : Prop :=
  v = v' ∨ ∃ l ∈ holes, ∃ rest x e, typeAtPath tc ty v l = some e ∧ v.setAt (l ++ rest) x = some v'

def Child (tc : TypeCells Ty) (ty : Ty) (holes : List Path)
    (x y : Option (Option Owned)) : Prop :=
  holes.contains [] = true ∨
    match x, y with
    | some (some a), some (some b) => Under tc ty holes a b
    | _, _ => x = y

theorem child_same (tc : TypeCells Ty) (ty : Ty) (holes : List Path) (x : Option (Option Owned)) :
    Child tc ty holes x x := by
  right
  rcases x with _ | (_ | a)
  · rfl
  · rfl
  · exact .inl rfl

theorem down {holes : List Path} {i : Nat} {l : Path} (h : i :: l ∈ holes) :
    l ∈ pathsUnder holes i :=
  List.mem_filterMap.mpr ⟨_, h, by simp⟩

/-- Project an edit to one part. The type information for a nonempty
suffix is read at the old child, before it is changed. -/
theorem project {holes : List Path} {l rest : Path} {i : Nat} {w : Option Owned}
    {hp tag} {ps ps' : Parts} (mem : i :: l ∈ holes)
    (edit : (Owned.agg hp tag ps).setAt (i :: (l ++ rest)) w = some (.agg hp tag ps'))
    (type : ∀ a, ps.get? i = some (some a) → l ≠ [] → ∃ e, typeAtPath tc ty a l = some e) :
    ∀ j, Child tc ty (pathsUnder holes j) (ps.get? j) (ps'.get? j) := by
  obtain ⟨_, _, _, _, x, eq, eq', set, sub⟩ := edit_part edit (fun _ h => by cases h)
  cases eq
  cases eq'
  intro j
  by_cases hj : j = i
  · subst j
    by_cases empty : l = []
    · left
      subst l
      exact List.contains_iff_mem.mpr (down mem)
    rcases sub with ⟨nil, _⟩ | ⟨a, b, ha, rfl, he⟩
    · exact False.elim (empty (List.append_eq_nil_iff.mp nil).1)
    obtain ⟨e, ht⟩ := type a ha empty
    rw [ha, WinFacts.get?_set?_self _ _ _ _ set]
    exact .inr (.inr ⟨l, down mem, rest, w, e, ht, he⟩)
  · rw [WinFacts.get?_set?_ne _ _ _ _ _ set hj]
    exact child_same ..

theorem fields {hp tag} {ps ps' : Parts} {holes : List Path} {fs : List Ty}
    (rel : Under tc ty holes (.agg hp tag ps) (.agg hp tag ps'))
    (no : holes.contains [] = false) (elem : tc.elem ty = none)
    (ft : ∀ i, partTy tc ty (.agg hp tag ps) i = fs[i]?) :
    ps'.length = ps.length ∧ ∀ i u, fs[i]? = some u →
      Child tc u (pathsUnder holes i) (ps.get? i) (ps'.get? i) := by
  rcases rel with eq | ⟨l, mem, rest, w, e, ht, edit⟩
  · cases eq
    exact ⟨rfl, fun _ _ _ => child_same ..⟩
  cases l with
  | nil => exact False.elim (by rw [List.contains_iff_mem.mpr mem] at no; contradiction)
  | cons j l =>
    obtain ⟨_, _, _, _, _, eq, eq', set, _⟩ := edit_part edit (fun _ h => by cases h)
    cases eq
    cases eq'
    refine ⟨length_set set, ?_⟩
    intro i u hi
    by_cases same : j = i
    · subst j
      refine project mem edit ?_ i
      intro a ha hn
      cases l with
      | nil => contradiction
      | cons k ks =>
        have hs := typeAtPath_steps ht
        simp only [typeAtPath, hs, Bool.false_eq_true, ↓reduceIte, elem, ft, hi, Owned.at?, ha,
          Option.bind] at ht
        exact ⟨e, ht⟩
    · rw [WinFacts.get?_set?_ne _ _ _ _ _ set (Ne.symm same)]
      exact child_same ..

/-- The induction hypothesis allows any sufficient output fuel. An edit
can shrink a value, including a subtree skipped by the fit test. -/
def Transport (tc : TypeCells Ty) (n : Nat) : Prop :=
  ∀ (ty : Ty) (ps : List Path) (a b : Owned), Under tc ty ps a b →
    fitsF tc n ty a ps = true → ∀ k, b.size < k → fitsF tc k ty b ps = true

theorem parts_fit {n k : Nat} (ih : Transport tc n) (holes : List Path)
    (start : Nat) (fs : List Ty) (xs ys : Parts) (len : ys.length = xs.length)
    (rel : ∀ i u, fs[i]? = some u →
      Child tc u (pathsUnder holes (start + i)) (xs.get? i) (ys.get? i))
    (old : partsFitF (fitsF tc n) holes start fs xs = true) (fuel : ys.size ≤ k) :
    partsFitF (fitsF tc k) holes start fs ys = true := by
  induction fs generalizing start xs ys with
  | nil => cases xs <;> cases ys <;> simp_all only [Parts.length, partsFitF, reduceCtorEq, Nat.succ_ne_zero]
  | cons u fs tail =>
    have head := rel 0 u rfl
    cases xs <;> cases ys <;> simp only [Parts.length, Nat.succ.injEq, Nat.zero_ne_add_one,
      Nat.succ_ne_zero, partsFitF, Bool.and_eq_true, Bool.false_eq_true] at len old ⊢ <;> try contradiction
    all_goals
      refine ⟨?_, tail (start + 1) _ _ len ?_ old.2 (by simp only [Parts.size] at fuel; omega)⟩
      · simp only [Child, Nat.add_zero, Parts.get?, reduceCtorEq, Option.some.injEq,
          Bool.or_eq_true, or_false] at head old ⊢
        first
        | exact old.1
        | exact head
        | exact .inl head
        | rcases head with free | under
          · exact .inl free
          · rcases old.1 with free | fit
            · exact .inl free
            · exact .inr (ih _ _ _ _ under fit k (by simp only [Parts.size] at fuel; omega))
      · intro i v hv
        have step := rel (i + 1) v (by simpa using hv)
        rw [show start + 1 + i = start + (i + 1) by omega]
        exact step

theorem slots_fit {n k : Nat} (ih : Transport tc n) (holes : List Path)
    (start : Nat) (e : Ty) (xs ys : Parts) (len : ys.length = xs.length)
    (rel : ∀ i, Child tc e (pathsUnder holes (start + i)) (xs.get? i) (ys.get? i))
    (old : slotsFitF (fitsF tc n e) holes start xs = true) (fuel : ys.size ≤ k) :
    slotsFitF (fitsF tc k e) holes start ys = true := by
  generalize depth : xs.length = count
  induction count generalizing start xs ys with
  | zero => cases xs <;> cases ys <;> simp [Parts.length, slotsFitF] at depth len ⊢
  | succ _ tail =>
    have head := rel 0
    cases xs <;> cases ys <;> simp only [Parts.length, Nat.succ.injEq, Nat.zero_ne_add_one,
      Nat.succ_ne_zero, slotsFitF, Bool.and_eq_true] at len old depth ⊢ <;>
      first | contradiction | rfl | skip
    all_goals
      simp only [Parts.size] at fuel
      have ok := tail (start + 1) _ _ len (by
        intro i
        rw [show start + 1 + i = start + (i + 1) by omega]
        exact rel (i + 1))
        (by first | exact old.2 | exact old) (by omega) depth
      first
      | exact ok
      | refine ⟨?_, ok⟩
        simp only [Child, Nat.add_zero, Parts.get?, reduceCtorEq, Option.some.injEq,
          Bool.or_eq_true, or_false] at head old ⊢
        first
        | exact .inl head
        | rcases head with free | under
          · exact .inl free
          · rcases old.1 with free | fit
            · exact .inl free
            · exact .inr (ih _ _ _ _ under fit k (by omega))

def storage (hp : Bool) (tag : Nat) (a b c : Owned) (sh : Bool) (st : Nat) (xs rest : Parts) : Owned :=
  .agg hp tag (.full a (.full b (.full c (.full (.agg sh st xs) rest))))

theorem storage_edit {holes : List Path} {e : Ty} {hp tag a b c sh st xs rest} {y : Owned}
    (rel : Under tc ty holes (storage hp tag a b c sh st xs rest) y)
    (no : holes.contains [] = false) (elem : tc.elem ty = some e) :
    ∃ ys, y = storage hp tag a b c sh st ys rest ∧ ys.length = xs.length ∧
      ∀ i, Child tc e (pathsUnder (pathsUnder holes Layout.slots) i) (xs.get? i) (ys.get? i) := by
  rcases rel with rfl | ⟨l, mem, rest, w, u, ht, edit⟩
  · exact ⟨xs, rfl, rfl, fun _ => child_same ..⟩
  rcases l with _ | ⟨i, _ | ⟨j, l⟩⟩
  · rw [List.contains_iff_mem.mpr mem] at no; contradiction
  · simp [typeAtPath, elem] at ht
  have eq : i = Layout.slots := by
    by_cases hn : i = Layout.slots
    · exact hn
    · simp [typeAtPath, elem, hn] at ht
  subst i
  obtain ⟨_, _, _, _, _, h, hy, set, sub⟩ := edit_part edit (fun _ h => by cases h)
  cases h
  rcases sub with ⟨nil, _⟩ | ⟨z, z', read, rfl, inner⟩
  · contradiction
  change some (some (Owned.agg sh st xs)) = some (some z) at read
  cases read
  obtain ⟨_, _, _, ys, _, eq, hz, set', _⟩ := edit_part inner (fun _ h => by cases h)
  cases eq
  subst z'
  refine ⟨ys, ?_, length_set set', ?_⟩
  · rw [hy]
    simp [Layout.slots, Parts.set?] at set
    subst_vars
    rfl
  · refine project (down mem) inner ?_
    intro v hv hn
    refine ⟨u, ?_⟩
    cases l with
    | nil => contradiction
    | cons k ks =>
      have hs := typeAtPath_steps ht
      simpa [typeAtPath, hs, elem, storage, Layout.slots, Owned.at?, Parts.get?, hv] using ht

theorem storage_shape {holes : List Path} {e : Ty} {hp tag a b c sh st xs ys rest}
    (len : Parts.length ys = Parts.length xs)
    (rel : ∀ i, Child tc e (pathsUnder holes i) (xs.get? i) (ys.get? i))
    (old : windowShapedExcept tc ty (storage hp tag a b c sh st xs rest)
      (fun i => (pathsUnder holes i).contains []) = true) :
    windowShapedExcept tc ty (storage hp tag a b c sh st ys rest)
      (fun i => (pathsUnder holes i).contains []) = true := by
  unfold storage windowShapedExcept at old ⊢
  cases a <;> try contradiction
  cases b <;> try contradiction
  cases c <;> try contradiction
  simp only [Bool.and_eq_true, List.all_eq_true, len] at old ⊢
  refine ⟨old.1, ?_⟩
  intro j hj
  have ok := old.2 j hj
  rcases rel j with free | pair
  · exact Bool.or_eq_true_iff.mpr (.inl free)
  split at pair
  · rename_i x y hx hy
    rw [hx] at ok
    rw [hy]
    exact ok
  · rw [← pair]
    exact ok

/-- A key set's type has no fields, so no typed exemption reaches below
one of its values [PRE-1]. -/
theorem under_fieldless {hp tag} {ps ps' : Parts} {holes : List Path}
    (rel : Under tc ty holes (.agg hp tag ps) (.agg hp tag ps'))
    (no : holes.contains [] = false) (elem : tc.elem ty = none) (hv : tc.variants ty = [])
    (empty : (tc.fields ty).isEmpty = true) : ps' = ps := by
  rcases rel with eq | ⟨l, mem, rest, w, e, ht, _⟩
  · cases eq; rfl
  have nil : tc.fields ty = [] := by simpa using empty
  cases l with
  | nil => rw [List.contains_iff_mem.mpr mem] at no; contradiction
  | cons i l =>
    cases l with
    | nil => simp [typeAtPath, elem, partTy, hv, nil] at ht
    | cons j l => simp [typeAtPath, elem, partTy, hv, nil] at ht

/-- The parts of a map: no length word, its capacity, no head word, its
entries [PRE-1] and the numbers its selections' lengths read. -/
def mapParts (cap : Int) (s : Sparse) : Parts :=
  .full .unit (.full (.int 64 false cap) (.full .unit (.full (.keyed s) (.full (.keyed (.nil true)) .nil))))

theorem find_size : ∀ (s : Sparse) (j : Nat) (ps : Parts), s.find? j = some ps → ps.size + 1 ≤ s.size
  | .nil _, _, _, h => by simp [Sparse.find?] at h
  | .cell gap qs tail, j, ps, h => by
    simp only [Sparse.find?] at h
    simp only [Sparse.size]
    by_cases lt : j < gap
    · rw [ite_eq_left lt] at h; cases h
    rw [ite_eq_right lt] at h
    by_cases eq : j = gap
    · rw [ite_eq_left eq] at h; cases h; omega
    · rw [ite_eq_right eq] at h
      have := find_size tail _ _ h
      omega

/-- What `Sparse.fits` asks of each stored entry. -/
theorem find_of_fits {fit : Owned → List Path → Bool} {holes : List Path} :
    ∀ (s : Sparse) (start : Nat), s.fits fit holes start = true → ∀ j ps, s.find? j = some ps →
      (pathsUnder holes (start + j)).contains [] = true ∨
        (ps ≠ .nil ∧ fit (.agg false 1 ps) (pathsUnder holes (start + j)) = true)
  | .nil _, _, _, j, ps, hj => by simp [Sparse.find?] at hj
  | .cell gap qs tail, start, h, j, ps, hj => by
    simp only [Sparse.fits, Bool.and_eq_true] at h
    simp only [Sparse.find?] at hj
    by_cases lt : j < gap
    · rw [ite_eq_left lt] at hj; cases hj
    rw [ite_eq_right lt] at hj
    by_cases eq : j = gap
    · rw [ite_eq_left eq] at hj
      cases hj
      subst eq
      rcases Bool.or_eq_true_iff.mp h.1 with free | fits
      · exact .inl free
      · right
        cases qs with
        | nil => cases fits
        | vacant r => exact ⟨by simp, fits⟩
        | full v r => exact ⟨by simp, fits⟩
    · rw [ite_eq_right eq] at hj
      have := find_of_fits tail _ h.2 _ _ hj
      rwa [show start + gap + 1 + (j - (gap + 1)) = start + j by omega] at this

theorem fits_of_find {fit : Owned → List Path → Bool} {holes : List Path} :
    ∀ (s : Sparse) (start : Nat), s.numbers = false → (∀ j ps, s.find? j = some ps →
      (pathsUnder holes (start + j)).contains [] = true ∨
        (ps ≠ .nil ∧ fit (.agg false 1 ps) (pathsUnder holes (start + j)) = true)) →
      s.fits fit holes start = true
  | .nil _, _, entries, _ => by simpa [Sparse.fits, Sparse.numbers] using entries
  | .cell gap qs tail, start, entries, h => by
    simp only [Sparse.fits, Bool.and_eq_true]
    refine ⟨?_, fits_of_find tail _ entries fun j ps hj => ?_⟩
    · have head := h gap qs (by simp [Sparse.find?])
      rcases head with free | ⟨ne, fits⟩
      · exact Bool.or_eq_true_iff.mpr (.inl free)
      · refine Bool.or_eq_true_iff.mpr (.inr ?_)
        cases qs with
        | nil => exact absurd rfl ne
        | vacant r => exact fits
        | full v r => exact fits
    · have := h (j + (gap + 1)) ps (by
        simp only [Sparse.find?]
        rw [ite_eq_right (show ¬ j + (gap + 1) < gap by omega), ite_eq_right (show ¬ j + (gap + 1) = gap by omega),
          show j + (gap + 1) - (gap + 1) = j by omega]
        exact hj)
      rwa [show start + (j + (gap + 1)) = start + gap + 1 + j by omega] at this

/-- How an edit under a typed exemption changes one key of a map's
entries: below an exemption, not at all, by removing it, or by an edit
under a typed exemption of the entry itself. -/
def EntryChange (tc : TypeCells Ty) (e : Ty) (below : List Path) (old new : Option Parts) : Prop :=
  below.contains [] = true ∨ new = old ∨ new = none ∨
    ∃ ps qs, old = some ps ∧ new = some qs ∧ qs ≠ .nil ∧
      Under tc e below (.agg false 1 ps) (.agg false 1 qs)

theorem map_edit {holes : List Path} {e : Ty} {hp tag} {cap : Int} {s : Sparse} {y : Owned}
    (rel : Under tc ty holes (.agg hp tag (mapParts cap s)) y)
    (no : holes.contains [] = false) (elem : tc.elem ty = some e) (plain : s.numbers = .map false) :
    ∃ s', y = .agg hp tag (mapParts cap s') ∧ s'.numbers = s.numbers ∧
      ∀ j, EntryChange tc e (pathsUnder (pathsUnder holes Layout.slots) j) (s.find? j) (s'.find? j) := by
  rcases rel with rfl | ⟨l, mem, rest, w, u, ht, edit⟩
  · exact ⟨s, rfl, rfl, fun _ => .inr (.inl rfl)⟩
  rcases l with _ | ⟨i, _ | ⟨j, l⟩⟩
  · rw [List.contains_iff_mem.mpr mem] at no; contradiction
  · simp [typeAtPath, elem] at ht
  have eq : i = Layout.slots := by
    by_cases hn : i = Layout.slots
    · exact hn
    · simp [typeAtPath, elem, hn] at ht
  subst i
  obtain ⟨_, _, _, ps', x, h, hy, set, sub⟩ := edit_part edit (fun _ h => by cases h)
  cases h
  rcases sub with ⟨nil, _⟩ | ⟨z, z', read, rfl, inner⟩
  · contradiction
  change some (some (Owned.keyed s)) = some (some z) at read
  cases read
  obtain ⟨x', set', hx'⟩ := edit_keyed inner
  unfold Sparse.set? at set'
  obtain ⟨pw, hpw, rfl⟩ := Option.map_eq_some_iff.mp set'
  refine ⟨s.put j pw, ?_, Sparse.numbers_put s j pw, fun k => ?_⟩
  · rw [hy]
    simp [Layout.slots, Parts.set?, mapParts] at set
    subst_vars
    rfl
  by_cases hk : k = j
  · subst k
    have hf : (s.put j pw).find? j = pw := by simp [Sparse.find_put]
    rw [hf]
    by_cases empty : l = []
    · subst empty
      exact .inl (List.contains_iff_mem.mpr (down (down mem)))
    rcases hx' with ⟨nil, _⟩ | ⟨a, b, get, rfl, edit'⟩
    · exact absurd (List.append_eq_nil_iff.mp nil).1 empty
    change a.setAt (l ++ rest) w = some b at edit'
    have ht' : typeAtPath tc e a l = some u := by
      cases l with
      | nil => exact absurd rfl empty
      | cons k ks =>
        have stepped := ht
        simp [typeAtPath, elem, mapParts, Layout.slots, Owned.at?, Parts.get?, get] at stepped
        exact stepped.2
    have entry : ∃ ps, s.find? j = some ps ∧ a = .agg false 1 ps := by
      unfold Sparse.get at get
      cases hf : s.find? j with
      | none =>
        rw [hf] at get
        simp only [Sparse.unpack, Option.some.injEq] at get
        subst get
        exfalso
        cases hl : l ++ rest with
        | nil => exact empty (List.append_eq_nil_iff.mp hl).1
        | cons k ks =>
          rw [hl] at edit'
          cases ks <;> simp [plain, Sparse.absent, Owned.setAt, Parts.set?, Parts.get?] at edit'
      | some ps =>
        rw [hf] at get
        cases ps with
        | nil => simp [Sparse.unpack] at get
        | vacant r =>
          simp only [Sparse.unpack, plain, Sparse.present, Option.some.injEq] at get
          exact ⟨_, rfl, get.symm⟩
        | full v r =>
          simp only [Sparse.unpack, plain, Sparse.present, Option.some.injEq] at get
          exact ⟨_, rfl, get.symm⟩
    obtain ⟨ps, hps, rfl⟩ := entry
    have shape : ∃ qs, b = .agg false 1 qs := by
      cases hl : l ++ rest with
      | nil => exact absurd (List.append_eq_nil_iff.mp hl).1 empty
      | cons k ks =>
        rw [hl] at edit'
        obtain ⟨_, _, _, qs, _, h1, h2, _, _⟩ := edit_part edit' (fun _ h => by cases h)
        cases h1
        exact ⟨qs, h2⟩
    obtain ⟨qs, rfl⟩ := shape
    have packed : pw = some qs ∧ qs ≠ .nil := by
      cases qs with
      | nil => simp [Sparse.pack, Sparse.packOther, Sparse.absent, plain] at hpw
      | vacant r =>
        simp only [Sparse.pack, plain, Sparse.stored, Option.some.injEq] at hpw
        exact ⟨hpw.symm, by simp⟩
      | full v r =>
        simp only [Sparse.pack, plain, Sparse.stored, Option.some.injEq] at hpw
        exact ⟨hpw.symm, by simp⟩
    obtain ⟨rfl, nn⟩ := packed
    exact .inr (.inr (.inr ⟨ps, qs, hps, rfl, nn, .inr ⟨l, down (down mem), rest, w, u, ht', edit'⟩⟩))
  · have hf : (s.put j pw).find? k = s.find? k := by simp [Sparse.find_put, hk]
    exact .inr (.inl hf)

theorem transport (tc : TypeCells Ty) (n : Nat) : Transport tc n := by
  induction n with
  | zero => intro ty holes a b h fit; simp [fitsF] at fit
  | succ n ih =>
    intro ty holes a b rel old k fuel
    cases k with
    | zero => omega
    | succ k =>
      by_cases free : holes.contains [] = true
      · simp only [fitsF, ite_eq_left free]
      have no := Bool.eq_false_iff.mpr free
      have form : a = b ∨ ∃ hp tag ps ps', a = .agg hp tag ps ∧ b = .agg hp tag ps' := by
        rcases rel with same | ⟨l, mem, rest, w, u, _, edit⟩
        · exact .inl same
        cases l with
        | nil => exact False.elim (free (List.contains_iff_mem.mpr mem))
        | cons =>
          cases a with
          | keyed e =>
            exfalso
            simp [fitsF] at old
            first
              | exact free (List.contains_iff_mem.mpr old)
              | exact free old
          | _ =>
            obtain ⟨_, _, _, _, _, ha, hb, _⟩ := edit_part edit (fun _ h => by cases h)
            exact .inr ⟨_, _, _, _, ha, hb⟩
      have agg : ∀ hp tag ps ps', a = .agg hp tag ps → b = .agg hp tag ps' →
          fitsF tc (k + 1) ty b holes = true := by
        intro hp tag ps ps' ha hb
        subst a b
        simp only [fitsF, ite_eq_right free, Bool.and_eq_true] at old ⊢
        refine ⟨⟨old.1.1, old.1.2.1, ?_⟩, ?_⟩
        · have node := old.1.2.2
          cases closed : ((tc.elem ty).isNone || tc.keyed ty) with
          | true => exact (nodeFits_parts closed).trans node
          | false =>
            obtain ⟨some_, dense⟩ := Bool.or_eq_false_iff.mp closed
            obtain ⟨e, he⟩ : ∃ e, tc.elem ty = some e := by
              cases h : tc.elem ty with
              | none =>
                rw [h] at some_
                cases some_
              | some e => exact ⟨e, rfl⟩
            have body := old.2
            simp only [he, dense, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at body
            have slots := body.2.1
            split at slots
            · rename_i a b c sh st xs rest
              obtain ⟨ys, hy, _, _⟩ :=
                storage_edit (hp := hp) (tag := tag) (a := a) (b := b) (c := c) (sh := sh)
                  (st := st) (xs := xs) (rest := rest) rel no he
              unfold storage at hy
              cases hy
              exact nodeFits_slots.trans node
            · contradiction
        have body := old.2
        cases he : tc.elem ty with
        | none =>
          have size : ps'.size ≤ k := by simp only [Owned.size] at fuel; omega
          cases hv : tc.variants ty with
          | nil =>
            simp only [he, hv] at body ⊢
            split at body
            · rename_i ks
              have same := under_fieldless rel no he hv ks.2
              subst same
              rw [ite_eq_left ks]
              exact body
            · rename_i ks
              rw [ite_eq_right ks]
              obtain ⟨len, children⟩ := fields (fs := tc.fields ty) rel no he (by simp [partTy, hv])
              exact parts_fit ih holes 0 _ _ _ len (by simpa using children) body size
          | cons f fs =>
            cases hh : (f :: fs)[tag]? with
            | none => simp [he, hv, hh] at body
            | some ts =>
              simp only [he, hv, hh, Bool.and_eq_true] at body ⊢
              obtain ⟨len, children⟩ := fields (fs := ts) rel no he (by simp [partTy, hv, hh])
              exact ⟨body.1, parts_fit ih holes 0 _ _ _ len (by simpa using children) body.2 size⟩
        | some e =>
          simp only [he] at body ⊢
          split at body
          · rename_i keyed
            rw [ite_eq_left keyed]
            obtain ⟨cap, s, rfl⟩ : ∃ cap s, ps = mapParts cap s := by
              split at body
              · first | exact ⟨_, _, rfl⟩ | (refine ⟨_, _, ?_⟩; assumption)
              · contradiction
            have plain : s.numbers = .map false := by
              simp only [mapParts, Bool.and_eq_true] at body
              exact Sparse.fits_numbers s 0 body.2
            obtain ⟨s', hy, kind, children⟩ := map_edit (hp := hp) (tag := tag) (cap := cap) (s := s) rel no he plain
            cases hy
            simp only [mapParts, Bool.and_eq_true, decide_eq_true_eq] at body ⊢
            simp [Owned.size, Parts.size, mapParts] at fuel
            refine ⟨⟨body.1.1, ih e [] _ _ (.inl rfl) body.1.2 k (by simp [Owned.size, Parts.size]; omega)⟩, ?_⟩
            have oldFits : ∀ j ps, s.find? j = some ps →
                (pathsUnder (pathsUnder holes Layout.slots) j).contains [] = true ∨
                  (ps ≠ .nil ∧ fitsF tc n e (.agg false 1 ps) (pathsUnder (pathsUnder holes Layout.slots) j) = true) := by
              intro j ps hj
              have := find_of_fits s 0 body.2 j ps hj
              rwa [Nat.zero_add] at this
            refine fits_of_find s' 0 (kind.trans (Sparse.fits_numbers s 0 body.2)) fun j qs hq => ?_
            rw [Nat.zero_add]
            have small : (Owned.agg false 1 qs).size < k := by
              have := find_size s' j qs hq
              simp only [Owned.size]
              omega
            rcases children j with free' | same | gone | ⟨ps₀, qs₀, h0, h1, nn, under⟩
            · exact .inl free'
            · rcases oldFits j qs (same.symm.trans hq) with free' | ⟨nn, fit⟩
              · exact .inl free'
              · exact .inr ⟨nn, ih e _ _ _ (.inl rfl) fit k small⟩
            · rw [gone] at hq
              cases hq
            · rw [h1] at hq
              cases hq
              rcases oldFits j ps₀ h0 with free' | ⟨_, fit⟩
              · exact .inl free'
              · exact .inr ⟨nn, ih e _ _ _ under fit k small⟩
          · rename_i keyed
            rw [ite_eq_right keyed]
            simp only [Bool.and_eq_true] at body ⊢
            have slots := body.2.1
            split at slots
            · rename_i a b c sh st xs rest
              obtain ⟨ys, hy, len, children⟩ :=
                storage_edit (hp := hp) (tag := tag) (a := a) (b := b) (c := c) (sh := sh)
                  (st := st) (xs := xs) (rest := rest) rel no he
              unfold storage at hy
              cases hy
              refine ⟨storage_shape len children body.1, ?_, body.2.2⟩
              have size : ys.size ≤ k := by simp only [Owned.size, Parts.size] at fuel; omega
              exact slots_fit ih _ 0 e _ _ len (by simpa using children) slots size
            · contradiction
      rcases form with rfl | ⟨hp, tag, ps, ps', ha, hb⟩
      · cases a with
        | agg => exact agg _ _ _ _ rfl rfl
        | _ => simpa only [fitsF, ite_eq_right free] using old
      · exact agg hp tag ps ps' ha hb

/-! ## Each write to another activation has a typed exemption -/

variable [DecidableEq Ty] {C P : Type} [Code C P] {d : RowInput C P Ty}
  {x : RowAccess d.toRowRun} {h : Holder Ty} {w : RowSelection Ty}

abbrev holes (d : RowInput C P Ty) :=
  rowHoles d.m.store d.b d.f.act d.ctl.pendingDest

/-- The declared types of the stack's roots, read in the store the row
starts from. -/
abbrev startTy (d : RowInput C P Ty) : Root → Option Ty :=
  d.R.rootTy d.st.frames d.m.store

/-- Each write of the row at a root that satisfies `F` lies under a reached
entry target of a parameter, a typed position of the store `s`. -/
def Covered (d : RowInput C P Ty) (F : Root → Prop) (s : Store) : Prop :=
  ∀ a ∈ RowEvent.accesses d.events, a.writes = true → F a.place.root →
    ∃ q ∈ rowHoles d.m.store d.b d.f.act [], q.covers a.place = true ∧
      ∃ ty, typedAt d.R.tc s (startTy d) ty q = true

/-- The root is a binding of another activation. -/
def OutsideRoot (act : ActId) (r : Root) : Prop :=
  ∃ a x, r = .binding a x ∧ a ≠ act

/-- What a parameter in the row selects when the row starts is a part of its
root's type, or, where no entry writes it, a descriptor word. -/
theorem entry_placed {b : Body Ty} {act : ActId} {name : String} {u : Ty}
    (entries : entriesTyped tc s rt b act = true) (param : (name, u, BindMode.ref) ∈ b.params)
    (row : b.inRow name = true) (target : q ∈ heldTargets s (.binding act (entryName name))) :
    ∃ ty, typedAt tc s rt ty q = true ∨ (b.writesParam name = false ∧ wordTyped tc s rt ty q = true) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp param
  have ok := List.all_eq_true.mp entries i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
  simp only [hi, row, Bool.not_true, Bool.false_or] at ok
  rcases Bool.or_eq_true_iff.mp ok with typed | word
  case inr =>
    obtain ⟨unwritten, word⟩ := Bool.and_eq_true_iff.mp word
    obtain ⟨p, ks, root, word⟩ := bindingWord_iff.mp word
    obtain rfl : q = p := by simpa [heldTargets, root, Held.targets] using target
    exact ⟨u, .inr ⟨by simpa using unwritten, word⟩⟩
  suffices strict : ∃ ty, typedAt tc s rt ty q = true from strict.imp fun _ => .inl
  unfold bindingTyped at typed
  unfold heldTargets at target
  cases hr : s.root? (.binding act (entryName name)) with
  | none => simp [hr] at target
  | some v =>
    cases v with
    | owned => simp [hr, Held.targets] at target
    | ref p =>
      simp [hr, Held.targets] at target
      subst q
      exact ⟨u, by simpa only [hr] using typed⟩
    | range base es =>
      simp [hr, Held.targets] at target
      cases he : tc.elem u with
      | none => simp [hr, he] at typed
      | some e =>
        simp only [hr, he] at typed
        exact ⟨e, List.all_eq_true.mp typed q target⟩

/-- What a `writes` entry of the row selects lies below an entry target, which
is typed when the row starts. -/
theorem entry_hole (d : RowInput C P Ty) {e : RowEntry} (he : e ∈ d.b.row) (writes : e.cat = .writes) {r : Place}
    (hr : r ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param)))) (dests : List Place) :
    ∃ q ∈ rowHoles d.m.store d.b d.f.act dests, r = q.below e.path.below ∧
      ∃ ty, typedAt d.R.tc d.m.store (startTy d) ty q = true := by
  obtain ⟨q, hq, eqr⟩ : ∃ q ∈ heldTargets d.m.store (.binding d.f.act (entryName e.path.param)),
      r = q.below e.path.below := by
    unfold heldTargets
    cases root : d.m.store.root? (.binding d.f.act (entryName e.path.param)) with
    | none => simp [root] at hr
    | some v =>
      rw [root] at hr
      exact heldRowPlaces_target hr
  have rows : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.reached.1.2.1).2).1
  have inBody := List.mem_of_getElem? d.body
  have param := List.all_eq_true.mp (List.all_eq_true.mp rows d.b inBody) e he
  obtain ⟨⟨name, u, m⟩, hm, eq⟩ := List.any_eq_true.mp param
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  have inRow : d.b.inRow e.path.param = true := List.any_eq_true.mpr ⟨e, he, by simp⟩
  have entries : entriesTyped d.R.tc d.m.store (startTy d) d.b d.f.act = true := by
    have agree := d.agrees
    simp only [frameAgrees, refsTyped, Bool.and_eq_true] at agree
    exact agree.1.2.1.2.1
  have written : d.b.writesParam e.path.param = true := List.any_eq_true.mpr ⟨e, he, by simp [writes]⟩
  have typed : ∃ ty, typedAt d.R.tc d.m.store (startTy d) ty q = true := by
    obtain ⟨ty, typed | ⟨unwritten, _⟩⟩ := entry_placed entries hm inRow hq
    · exact ⟨ty, typed⟩
    · rw [written] at unwritten
      cases unwritten
  refine ⟨q, ?_, eqr, typed⟩
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨_, hm, by simpa [inRow] using hq⟩

/-- A place under what a `writes` entry selected when the row started lies
under a reached entry target, a typed position of the row's first store. -/
theorem entry_covered (d : RowInput C P Ty) {e : RowEntry} (he : e ∈ d.b.row) (writes : e.cat = .writes)
    {r a : Place}
    (hr : r ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))))
    (cover : r.covers a = true) :
    ∃ q ∈ rowHoles d.m.store d.b d.f.act [], q.covers a = true ∧
      ∃ ty, typedAt d.R.tc d.m.store (startTy d) ty q = true := by
  obtain ⟨q, hq, rfl, typed⟩ := entry_hole d he writes hr []
  exact ⟨q, hq, ov_covers_trans (ov_covers_below _ _) cover, typed⟩

theorem entry (d : RowInput C P Ty) : Covered d (OutsideRoot d.f.act) d.m.store := by
  intro a ha hw ho
  obtain ⟨e, he, writes, r, hr, cover⟩ :=
    d.toRowRun.write_cover ha hw ho
  exact entry_covered d he writes hr cover

theorem nonread_edit {r : StrandReach} {row next : Row P} {a : Access} {added : List RowEvent}
    (adv : RowAdvance r row s a added next t) (nr : a.kind ≠ .read) :
    a.writes = true ∧ Edit s t a.place ∧ ∀ c, a.place.root ≠ .constant c := by
  have hw : a.writes = true := by simpa [Access.writes] using nr
  have fixed {holding : List ObjId} (hd : a.defined s holding = true) : ∀ c, a.place.root ≠ .constant c := by
    intro c eq
    have admits := (Bool.and_eq_true_iff.mp hd).2
    simp [Access.admitted, eq] at admits
    exact nr admits
  cases adv with
  | read ha => exact (nr (by rw [ha])).elim
  | consume _ hd _ hp => exact ⟨hw, .inr ⟨_, hp⟩, fixed hd⟩
  | write _ hd hp => exact ⟨hw, .inr ⟨_, hp⟩, fixed hd⟩
  | claim _ hd _ _ hp =>
    refine ⟨hw, ?_, fixed hd⟩
    split at hp
    · exact .inl (Option.some.inj hp)
    · exact .inr ⟨_, hp⟩

theorem edit_of_advance {r : StrandReach} {row next : Row P} {a : Access} {added : List RowEvent}
    (adv : RowAdvance r row s a added next t) :
    s = t ∨ (a.writes = true ∧ Edit s t a.place ∧ ∀ c, a.place.root ≠ .constant c) := by
  by_cases read : a.kind = .read
  · exact .inl (adv.read_store read).symm
  · exact .inr (nonread_edit adv read)

/-- The induction ranges over all the writes of this execution, including
the ones still to come. An edit above a witness contributes its own witness. -/
theorem Covered.advance {F : Root → Prop} {a : Access} (cov : Covered d F s) (mem : a ∈ RowEvent.accesses d.events)
    (wr : a.writes = true) (he : Edit s t a.place) : Covered d F t := by
  intro b hb wb out
  obtain ⟨q, hq, hqb, ty, tq⟩ := cov b hb wb out
  by_cases safe : Protected a.place q
  · exact ⟨q, hq, hqb, ty, he.typed safe tq⟩
  have above : a.place.covers q = true := by
    by_cases ha : a.place.covers q = true
    · exact ha
    · exact False.elim (safe (protect (by intro h; contradiction)))
  have ab := ov_covers_trans above hqb
  have oa : F a.place.root := by
    rw [← (ov_covers_iff.mp ab).1]; exact out
  obtain ⟨z, hz, za, u, tz⟩ := cov a mem wr oa
  exact ⟨z, hz, ov_covers_trans za ab, u, he.typed
    (protect (fun _ => (ov_covers_iff.mp za).2.length_le)) tz⟩

theorem covered_prefix {F : Root → Prop} (start_covered : Covered d F d.m.store) {start row : Row P}
    {prior : List RowEvent}
    (path : RowPrefix d.st.reach start d.m.store row s prior)
    (sub : ∀ a ∈ RowEvent.accesses prior, a ∈ RowEvent.accesses d.events) : Covered d F s := by
  induction path with
  | entry => exact start_covered
  | @step _ _ _ a _ _ _ _ adv ih =>
    have app (xs ys : List RowEvent) : RowEvent.accesses (xs ++ ys) =
        RowEvent.accesses xs ++ RowEvent.accesses ys := by simp [RowEvent.accesses]
    rw [app, adv.one_access] at sub
    have cov := ih (fun b hb => sub b (List.mem_append_left _ hb))
    rcases edit_of_advance adv with eq | ⟨wr, edit, _⟩
    · rw [← eq]; exact cov
    · exact cov.advance (sub a (List.mem_append_right _ (by simp))) wr edit

private theorem accesses_split (x : RowAccess d.toRowRun) :
    ∃ tail, RowEvent.accesses d.events = RowEvent.accesses x.prior ++ [x.access] ++ tail := by
  obtain ⟨tail, full⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
  have app (xs ys : List RowEvent) : RowEvent.accesses (xs ++ ys) =
      RowEvent.accesses xs ++ RowEvent.accesses ys := by simp [RowEvent.accesses]
  have eq := congrArg RowEvent.accesses full
  rw [app, app, x.advance.one_access] at eq
  exact ⟨_, eq⟩

theorem access_mem (x : RowAccess d.toRowRun) : x.access ∈ RowEvent.accesses d.events := by
  obtain ⟨_, eq⟩ := accesses_split x
  rw [eq]; simp

theorem covered_here {F : Root → Prop} (start_covered : Covered d F d.m.store) (x : RowAccess d.toRowRun) :
    Covered d F x.before := by
  obtain ⟨_, eq⟩ := accesses_split x
  refine covered_prefix start_covered x.path fun a ha => ?_
  rw [eq]
  exact List.mem_append_left _ (List.mem_append_left _ ha)

/-- A typed position under a declared root that is no constant is the type its
walk from the root's type gives. -/
theorem typed_walk (ht : typedAt tc s rt ty q = true) (nc : ∀ c, q.root ≠ .constant c)
    (top : (rt q.root).isSome = true) :
    ∃ u, rt q.root = some u ∧ walk tc s ⟨q.root, []⟩ u q.path = some ty := by
  obtain ⟨u, hu, tu⟩ := RowEdit.typedAt_type nc top ht
  exact ⟨u, hu, (walk_root tc s q u).symm.trans tu⟩

theorem typed_binding {act : ActId} {name : String}
    (hr : q.root = .binding act name) (ht : typedAt tc s rt ty q = true) :
    ∃ u, rt q.root = some u ∧ walk tc s ⟨q.root, []⟩ u q.path = some ty :=
  have nc : ∀ c, q.root ≠ .constant c := fun c h => by rw [hr] at h; cases h
  typed_walk ht nc (RowEdit.typedAt_some nc (by rw [hr]; rfl) ht)

theorem relative {a : Place} {e : Ty} {v : Owned}
    (nc : ∀ c, q.root ≠ .constant c) (top : (rt q.root).isSome = true) (hq : typedAt tc s rt ty q = true)
    (ha : typedAt tc s rt e a = true) (below : q.covers a = true) (hv : s.get? q = some (.owned v)) :
    ∃ l, a.path = q.path ++ l ∧ typeAtPath tc ty v l = some e := by
  obtain ⟨same, l, eq⟩ := ov_covers_iff.mp below
  obtain ⟨u, hu, h⟩ := typed_walk hq nc top
  obtain ⟨u', hu', h'⟩ := typed_walk ha (fun c h => nc c (same.symm.trans h)) (by rw [same]; exact top)
  rw [same, hu] at hu'
  cases hu'
  rw [same, ← eq, walk_suffix l _ h] at h'
  have root : Place.below ⟨q.root, []⟩ q.path = q := by cases q; rfl
  rw [root, walk_owned hv] at h'
  exact ⟨l, eq.symm, h'⟩

theorem exemption {a : Place} {xs : List Place} {l : Path} (mem : a ∈ xs)
    (hr : a.root = q.root) (eq : a.path = q.path ++ l) : l ∈ exemptUnder q xs := by
  refine List.mem_filterMap.mpr ⟨a, mem, ?_⟩
  have cover := ov_covers_iff.mpr (show a.root = q.root ∧ q.path <+: a.path from ⟨hr, l, eq.symm⟩)
  simp [cover, eq]

theorem exempt {a : Place} {xs : List Place} (mem : a ∈ xs) (cover : a.covers q = true) :
    (exemptUnder q xs).contains [] = true := by
  apply List.contains_iff_mem.mpr
  by_cases rev : q.covers a = true
  · have len := (ov_covers_iff.mp cover).2.length_le
    exact List.mem_filterMap.mpr ⟨a, mem, by simp [rev, List.drop_eq_nil_of_le len]⟩
  · exact List.mem_filterMap.mpr ⟨a, mem, by simp [rev, cover]⟩

/-- No part of a type lies at or below a descriptor word. -/
theorem word_apart {a : Place} {e : Ty} (nc : ∀ c, q.root ≠ .constant c) (word : wordTyped tc s rt ty q = true)
    (typed : typedAt tc s rt e a = true) (below : q.covers a = true) : False := by
  obtain ⟨z, ws, T, u, rfl, path, _, root, under⟩ := wordTyped_iff.mp word
  obtain ⟨same, l, eq⟩ := ov_covers_iff.mp below
  change a.root = z.root at same
  change (z.path ++ ws) ++ l = a.path at eq
  obtain ⟨U, declared, walked⟩ := typed_walk typed (fun c h => nc c (same.symm.trans h)) (by rw [same, root]; rfl)
  rw [same, root] at declared
  cases declared
  rw [walk_root] at under
  rw [same, ← eq, List.append_assoc, walk_suffix _ _ under] at walked
  obtain ⟨i, rest, rfl, _, none⟩ := wordPath_head path
  rw [List.cons_append] at walked
  unfold walk at walked
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at walked
  split at walked
  · rw [none] at walked
    cases walked
  · cases walked

/-- An edit at or under a typed place the fit exempts keeps the fit. An edit
of a descriptor word is under a place above it, which exempts the word. -/
theorem Edit.fit (he : Edit s t p) (nc : ∀ c, p.root ≠ .constant c) (nf : p.root.isFrozen = false) {xs : List Place}
    (cov : p.root = q.root → ∃ a ∈ xs, a.covers p = true ∧ ∃ e, typedAt tc s rt e a = true)
    (typed : placeTyped tc s rt ty q = true) (fit : holdsFitExcept tc s ty q xs = true) :
    holdsFitExcept tc t ty q xs = true := by
  unfold holdsFitExcept at fit ⊢
  by_cases free : (exemptUnder q xs).contains [] = true
  · exact Bool.or_eq_true_iff.mpr (.inl free)
  have notAbove : p.covers q ≠ true := by
    intro above
    obtain ⟨z, hz, za, _⟩ := cov (ov_covers_iff.mp above).1.symm
    exact free (exempt hz (ov_covers_trans za above))
  rcases he.at_place notAbove with same | ⟨v, v', l, val, hv, hv', addr, edit⟩
  · rw [← same]; exact fit
  have root : p.root = q.root := by rw [addr]; rfl
  obtain ⟨a, mem, under, e, ht⟩ := cov root
  rw [addr] at under
  obtain ⟨ra, pref⟩ := ov_covers_iff.mp under
  have qa : q.covers a = true := by
    rcases ov_prefix_total _ _ _ (ov_covers_iff.mp (ov_covers_below q l)).2 pref with pq | pa
    · exact ov_covers_iff.mpr ⟨ra.symm, pq⟩
    · exact False.elim (free (exempt mem (ov_covers_iff.mpr ⟨ra, pa⟩)))
  have nq : ∀ c, q.root ≠ .constant c := fun c h => nc c (root.trans h)
  have typed : typedAt tc s rt ty q = true :=
    (Bool.or_eq_true_iff.mp typed).resolve_right fun word => word_apart nq word ht qa
  have top : (rt q.root).isSome = true := RowEdit.typedAt_some nq (by rw [← root]; exact nf) typed
  obtain ⟨path, hp, htype⟩ := relative (fun c h => nc c (root.trans h)) top typed ht qa hv
  obtain ⟨rest, eq⟩ := pref
  change a.path ++ rest = q.path ++ l at eq
  rw [hp, List.append_assoc] at eq
  have rel : Under tc ty (exemptUnder q xs) v v' :=
    .inr ⟨path, exemption mem ra.symm hp, rest, val, e, htype,
      by rw [List.append_cancel_left eq]; exact edit⟩
  rw [hv] at fit
  rw [hv']
  exact Bool.or_eq_true_iff.mpr (.inr
    (transport _ _ _ _ _ _ rel ((Bool.or_eq_true_iff.mp fit).resolve_left free) _ (Nat.lt_succ_self _)))

/-- The row's writes cannot break the fit of `q` except at the places `xs`:
`q` is a constant's or lies in a frozen object's value, is under one of `xs`,
or its root satisfies `F`. -/
def Guarded (F : Root → Prop) (xs : List Place) (q : Place) : Prop :=
  (q.root.isFrozen = true ∨ ∃ c, q.root = .constant c) ∨ (∃ a ∈ xs, a.covers q = true) ∨ F q.root

/-- A row access keeps the fit of a typed place except at `xs`, where the
row's writes at the roots `F` lie under reached entry targets (`Covered`)
and those are among `xs`. -/
theorem fit_place {F : Root → Prop} (cov : Covered d F d.m.store) (x : RowAccess d.toRowRun)
    {xs : List Place} (sub : ∀ z ∈ rowHoles d.m.store d.b d.f.act [], z ∈ xs) (out : Guarded F xs q)
    (typed : placeTyped d.R.tc x.before (startTy d) ty q = true)
    (fit : holdsFitExcept d.R.tc x.before ty q xs = true) :
    holdsFitExcept d.R.tc x.after ty q xs = true := by
  rcases edit_of_advance x.advance with eq | ⟨wr, he, nc⟩
  · rw [← eq]; exact fit
  have nf := x.unfrozen (Access.not_read wr)
  rcases out with (inside | ⟨c, hc⟩) | ⟨a, mem, cover⟩ | out
  · exact he.fit nc nf (fun root => by rw [root, inside] at nf; cases nf) typed fit
  · exact he.fit nc nf (fun root => absurd (root.trans hc) (nc c)) typed fit
  · exact Bool.or_eq_true_iff.mpr (.inl (exempt mem cover))
  refine he.fit nc nf (fun root => ?_) typed fit
  obtain ⟨a, mem, under, typedA⟩ := covered_here cov x _ (access_mem x) wr (by rw [root]; exact out)
  exact ⟨a, sub a mem, under, typedA⟩

/-! ## The key sets of a selection -/

omit [DecidableEq Ty] in
theorem selector_not_covered {a : Access} {strand origin : StrandId}
    (keep : keepsTests strand origin a w = true) (wr : a.writes = true)
    (mem : q ∈ w.held.selectors) : a.place.covers q ≠ true := by
  intro covers
  have part : q ∈ w.held.support.places := List.mem_append_right _ mem
  have ends (inv : InvEv Place Root) (bad : w.held.support.endedBy inv = true)
      (event : invEvOf (fun _ => none) ⟨strand, .access a, origin, false⟩ = some inv) : False := by
    simp [keepsTests, event, bad] at keep
  have written : w.held.support.endedBy (.write a.place) = true :=
    List.any_eq_true.mpr ⟨q, part, covers⟩
  cases hk : a.kind with
  | read => simp [Access.writes, hk] at wr
  | write => exact ends _ written (by simp [invEvOf, hk])
  | consume =>
    cases hu : a.updateTarget with
    | true => exact ends _ written (by simp [invEvOf, hk, hu])
    | false =>
      exact ends (.consume a.place) (List.any_eq_true.mpr ⟨q, part, covers⟩)
        (by simp [invEvOf, hk, hu])

theorem SameHead.backed {a b : Option Held} (head : SameHead a b)
    (backed : selectorBacked a = true) : selectorBacked b = true := by
  cases head with
  | same => exact backed
  | @agg hp tag _ _ _ => cases hp <;> cases tag <;> exact backed
  | keyed => contradiction

/-- A handle is no aggregate, so what heads one is the same handle. -/
theorem SameHead.handle {a b : Option Held} (head : SameHead a b) {o : ObjId} (h : a = some (.owned (.handle o))) :
    b = some (.owned (.handle o)) := by
  subst h
  cases head
  rfl

theorem SameHead.handle_back {a b : Option Held} (head : SameHead a b) {o : ObjId}
    (h : b = some (.owned (.handle o))) : a = some (.owned (.handle o)) := by
  subst h
  cases head
  rfl

/-- A reference stays live where nothing replaces a key set or handle it depends
on, and the frozen values stored handles name stay. -/
theorem live_heads {lent : ObjId → Bool} {s t : Store} {h : Held}
    (heads : ∀ q ∈ h.selectors, SameHead (s.get? q) (t.get? q))
    (kept : Anchors.ValuesKept s t) (live : selectorRootsLive lent s h = true) : selectorRootsLive lent t h = true :=
  Anchors.live_moved (fun q hq => (heads q hq).backed) (fun q hq _ _ => (heads q hq).handle) kept live

theorem rowSelectorRootsKeptFromInput :
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowInput C P Ty) (x : RowAccess d.toRowRun)
    (h : Holder Ty) (w : RowSelection Ty), x.Keeps h w →
    selectorRootsLive d.R.lent x.before w.held = true → selectorRootsLive d.R.lent x.after w.held = true := by
  intro C P Ty _ _ d x h w keep live
  rcases edit_of_advance x.advance with same | ⟨wr, edit, _⟩
  · rw [← same]
    exact live
  have tests := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp keep).1).1
  exact live_heads (fun q mem => edit.head (selector_not_covered tests wr mem))
    (.of_roots (RowEdit.advance_frozen x.advance)) live

theorem rowSelectorRootsKept : RowSelectorRootsKept := by
  intro C P Ty _ _ d
  exact rowSelectorRootsKeptFromInput C P Ty d.toInput

/-- `fit_place` for each place of a selection whose key sets stay held. -/
theorem fit_held {F : Root → Prop} (cov : Covered d F d.m.store) (x : RowAccess d.toRowRun)
    {xs : List Place} (sub : ∀ z ∈ rowHoles d.m.store d.b d.f.act [], z ∈ xs) {held : Held}
    (root : x.before.root? (.binding d.f.act h.name) = some held)
    (typed : holderTyped d.R.tc x.before (startTy d) d.b d.f.act h = true)
    (outside : ∀ q ∈ held.targets.getD [], ∀ ty, placeTyped d.R.tc x.before (startTy d) ty q = true →
      Guarded F xs q)
    (live : selectorRootsLive d.R.lent x.before held = true → selectorRootsLive d.R.lent x.after held = true)
    (fit : heldFits d.R.lent d.R.tc x.before xs d.b h.name held = true) :
    heldFits d.R.lent d.R.tc x.after xs d.b h.name held = true := by
  have one : ∀ q ∈ held.targets.getD [], ∀ ty, placeTyped d.R.tc x.before (startTy d) ty q = true →
      holdsFitExcept d.R.tc x.before ty q xs = true → holdsFitExcept d.R.tc x.after ty q xs = true :=
    fun q mem ty typed fit => fit_place cov x sub (outside q mem ty typed) typed fit
  unfold heldFits at fit ⊢
  unfold holderTyped at typed
  split at fit
  · rename_i u decl
    simp only [decl] at typed ⊢
    obtain ⟨fit, backed⟩ := Bool.and_eq_true_iff.mp fit
    refine Bool.and_eq_true_iff.mpr ⟨?_, live backed⟩
    cases held with
    | owned => simp [Held.sel?, selFitsExcept] at fit
    | ref q =>
      refine one q (by simp [Held.targets]) u (Bool.or_eq_true_iff.mpr ?_) fit
      rcases Bool.or_eq_true_iff.mp typed with part | word
      · exact .inl (by simpa only [bindingTyped, root] using part)
      · obtain ⟨p, ks, eq, word⟩ := bindingWord_iff.mp (Bool.and_eq_true_iff.mp word).2
        cases root.symm.trans eq
        exact .inr word
    | range base es =>
      cases he : d.R.tc.rangeElem? u with
      | none => simp [Held.sel?, selFitsExcept, he] at fit
      | some e =>
        have elem : d.R.tc.elem u = some e := by
          unfold TypeCells.rangeElem? at he
          split at he <;> first | contradiction | exact he
        have part : bindingTyped d.R.tc x.before (startTy d) d.f.act u h.name = true := by
          refine (Bool.or_eq_true_iff.mp typed).resolve_right fun word => ?_
          obtain ⟨p, ks, eq, _⟩ := bindingWord_iff.mp (Bool.and_eq_true_iff.mp word).2
          cases root.symm.trans eq
        simp only [bindingTyped, root, elem, List.all_eq_true] at part
        simp only [Held.sel?, selFitsExcept, he, List.all_eq_true] at fit ⊢
        exact fun q mem => one q mem e (Bool.or_eq_true_iff.mpr (.inl (part q mem))) (fit q mem)
  · contradiction

/-! ## The typed positions of a selection

The declared types of the roots may be read in two stores: an atomic begin
gives the state it opens a type. -/

theorem typed_held {rt' : Root → Option Ty} {b : Body Ty} {act : ActId} {held : Held}
    (before : s.root? (.binding act h.name) = some held)
    (after : t.root? (.binding act h.name) = some held)
    (pres : ∀ q ∈ held.targets.getD [], ∀ ty, typedAt tc s rt ty q = true → typedAt tc t rt' ty q = true)
    (words : ∀ q ∈ held.targets.getD [], ∀ ty, wordTyped tc s rt ty q = true → wordTyped tc t rt' ty q = true)
    (old : holderTyped tc s rt b act h = true) : holderTyped tc t rt' b act h = true := by
  unfold holderTyped at old ⊢
  split
  · rename_i u hd
    simp only [hd] at old
    rcases Bool.or_eq_true_iff.mp old with part | word
    case inr =>
      obtain ⟨mark, word⟩ := Bool.and_eq_true_iff.mp word
      obtain ⟨q, ks, root, word⟩ := bindingWord_iff.mp word
      cases before.symm.trans root
      exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr
        ⟨mark, bindingWord_iff.mpr ⟨q, ks, after, words q (by simp [Held.targets]) u word⟩⟩))
    refine Bool.or_eq_true_iff.mpr (.inl ?_)
    have old := part
    simp only [bindingTyped, before, after] at old ⊢
    cases held with
    | owned => rfl
    | ref q => exact pres q (by simp [Held.targets]) u old
    | range base es =>
      cases he : tc.elem u with
      | none => simp [he] at old
      | some e =>
        simp only [he, List.all_eq_true] at old ⊢
        exact fun q mem => pres q mem e (old q mem)
  · rfl

omit [DecidableEq Ty] in
theorem protected_targets {a : Access} {strand origin : StrandId} (keep : keepsPathTests strand origin a w = true)
    (wr : a.writes = true) (mem : q ∈ w.targets) : Protected a.place q := by
  apply protect
  intro cover
  have pre := (ov_covers_iff.mp cover).2
  apply Nat.le_of_not_lt
  intro lt
  have above : machineRel.properPrefix a.place q = true := by
    simp [machineRel, (ov_covers_iff.mp cover).1, lt, List.isPrefixOf_iff_prefix.mpr pre]
  have ends (ev : InvEv Place Root) (bad : invalidates machineRel ev q = true)
      (which : invEvOf (fun _ => none) ⟨strand, .access a, origin, false⟩ = some ev) : False := by
    have someBad := List.any_eq_true.mpr ⟨q, mem, bad⟩
    simp [keepsPathTests, which, someBad] at keep
  cases ha : a.kind with
  | read => simp [Access.writes, ha] at wr
  | write => exact ends (.write a.place) above (by simp [invEvOf, ha])
  | consume =>
    cases hu : a.updateTarget with
    | false => exact ends (.consume a.place) cover (by simp [invEvOf, ha, hu])
    | true => exact ends (.write a.place) above (by simp [invEvOf, ha, hu])

/-! ## The edit an access makes

A static access with no written place selects whole bindings, so the
access it matches writes a whole binding. One with a written place is at
a typed address, or at the length word of a storage whose slots the
selection does not step through: the access writes no place the selection
is read at (`wordsKept`).
-/

/-- A static access with no written place selects whole bindings, unless it
reads the bytes of a key. -/
def Bound (sa : SAccess Ty) : Prop :=
  sa.place = none → sa.kind ≠ .read → ∀ l ∈ sa.locs, ∃ y, l = bindingLoc y

def AllBound (xs : List (SAccess Ty)) : Prop := ∀ sa ∈ xs, Bound sa

omit [DecidableEq Ty] in
theorem AllBound.nil : AllBound ([] : List (SAccess Ty)) := fun _ mem => by cases mem

omit [DecidableEq Ty] in
theorem AllBound.cons {a : SAccess Ty} {xs : List (SAccess Ty)} (ha : Bound a) (hs : AllBound xs) :
    AllBound (a :: xs) := by
  intro sa mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ha
  · exact hs sa mem

omit [DecidableEq Ty] in
theorem AllBound.append {xs ys : List (SAccess Ty)} (hx : AllBound xs) (hy : AllBound ys) :
    AllBound (xs ++ ys) := by
  intro sa mem
  rcases List.mem_append.mp mem with mem | mem
  · exact hx sa mem
  · exact hy sa mem

omit [DecidableEq Ty] in
theorem AllBound.flatMap {α : Type} {xs : List α} {f : α → List (SAccess Ty)}
    (h : ∀ a ∈ xs, AllBound (f a)) : AllBound (xs.flatMap f) := by
  intro sa mem
  obtain ⟨a, ha, mem⟩ := List.mem_flatMap.mp mem
  exact h a ha sa mem

omit [DecidableEq Ty] in
theorem AllBound.map {α : Type} {xs : List α} {f : α → SAccess Ty}
    (h : ∀ a ∈ xs, Bound (f a)) : AllBound (xs.map f) := by
  intro sa mem
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
  exact h a ha

omit [DecidableEq Ty] in
theorem bound_placed {k : AccessKind} {ls : List (Loc Ty)} {u : Bool} {p : RPlace Ty} :
    Bound ⟨k, ls, u, some p, none⟩ := fun h => by simp at h

omit [DecidableEq Ty] in
theorem bound_binding {k : AccessKind} {u : Bool} {y : String} :
    Bound (Ty := Ty) ⟨k, [bindingLoc y], u, none, none⟩ := fun _ _ _ hl => ⟨y, List.mem_singleton.mp hl⟩

omit [DecidableEq Ty] in
theorem bound_empty {k : AccessKind} {u : Bool} : Bound (Ty := Ty) ⟨k, [], u, none, none⟩ :=
  fun _ _ _ hl => by cases hl

omit [DecidableEq Ty] in
theorem bound_word (ls : List (Loc Ty)) (p : RPlace Ty) (n : Nat) : Bound (wordRead ls p n) :=
  fun h => by simp [wordRead] at h

omit [DecidableEq Ty] in
theorem bound_resolve (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : AllBound (resolveAccesses kw c st p) :=
  fun _ h _ nonread => absurd (resolveAccesses_read h) nonread

omit [DecidableEq Ty] in
theorem bound_valueRead (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : AllBound (valueRead kw c st p) :=
  fun _ h _ nonread => absurd (valueRead_read h) nonread

omit [DecidableEq Ty] in
theorem bound_leaf (c : Ctx Ty) (st : AState Ty) (l : Leaf Ty) : AllBound (leafAccesses kw c st l) := by
  cases l with
  | lit => exact .nil
  | use p mode =>
    cases mode with
    | bare =>
      simp only [leafAccesses]
      exact .append (bound_resolve c st p) (bound_valueRead c st p)
    | move =>
      simp only [leafAccesses]
      exact .append (bound_resolve c st p) (.cons bound_placed .nil)

theorem bound_event (c : Ctx Ty) (st : AState Ty) (k : Nat) (e : Ev Ty) :
    AllBound (evAccesses kw c st k e) := by
  have leaves (ls : List (Leaf Ty)) : AllBound (ls.flatMap (leafAccesses kw c st)) :=
    .flatMap fun l _ => bound_leaf c st l
  cases e <;> simp only [evAccesses]
  all_goals
    repeat' first
      | exact AllBound.nil
      | exact leaves _
      | exact bound_resolve _ _ _
      | exact bound_valueRead _ _ _
      | exact bound_leaf _ _ _
      | exact bound_word _ _ _
      | exact bound_binding
      | exact bound_empty
      | exact bound_placed
      | refine AllBound.append ?_ ?_
      | refine AllBound.cons ?_ ?_
      | (refine AllBound.map ?_; intro _ _)
      | (refine AllBound.flatMap ?_; intro _ _)
      | split
      | (intro hn _ _ hl; simp_all)

/-- A written place whose last step is a measure is a word of the place the
steps before it select, or the length of the entries they select. -/
theorem fresh_measure {c : Ctx Ty} {val : Valuation} {entry now : Store} {rt : Root → Option Ty}
    {act : ActId} {refs : List (String × Option Sel)} {root : SRoot} {ys : List (StepR Ty)} {i : Nat}
    {sel : Sel} (h : RowEdit.fresh c val entry now rt act refs ⟨root, ys ++ [.measure i]⟩ = some sel) :
    (∃ q, RowEdit.parentFits c.tc now rt (.one q) (.measure i) = true ∧ sel = .one (q.below [i])) ∨
      ∃ q, RowEdit.lengthPlace c.tc now rt q = true ∧ sel = .one q := by
  unfold RowEdit.fresh at h
  change resolvePlaceWith _ _ _ _ _ (RPlace.extend ⟨root, ys⟩ [.measure i]) = some sel at h
  rw [resolve_final_step _ _ _ _ _ ⟨root, ys⟩ (.measure i) (by intro e; cases e)] at h
  obtain ⟨z, _, hz⟩ := Option.bind_eq_some_iff.mp h
  simp only [RowEdit.freshStep] at hz
  split at hz
  · rename_i fits
    simp only [formationStep] at hz
    split at hz
    · cases z with
      | one q =>
        simp only [selStep, Option.some.injEq] at hz
        exact .inl ⟨q, fits, hz.symm⟩
      | elems b es =>
        simp only [selStep] at hz
        split at hz
        · exact .inr ⟨_, measure_length fits, (Option.some.inj hz).symm⟩
        · cases hz
    · contradiction
  · contradiction

omit [DecidableEq Ty] in
theorem no_cover {tc : TypeCells Ty} {val : Valuation} {s : Store} {act : ActId} {name : String}
    {a : Access} (words : wordsKept tc val s act name a w = true) (nread : (a.kind == .read) = false) :
    a.place.covers (Place.binding act name) = false ∧
      ∀ z ∈ selectionReads tc val s act w.loc, a.place.covers z = false := by
  simp only [wordsKept, nread, Bool.false_or, Bool.not_eq_true', Bool.or_eq_false_iff] at words
  refine ⟨words.1, fun z mem => ?_⟩
  cases hc : a.place.covers z
  · rfl
  · have fail := List.any_eq_true.mpr ⟨z, mem, hc⟩
    rw [words.2] at fail
    contradiction

/-- The edit of an access that keeps the selection, from the static access
it matches. -/
theorem classify (x : RowAccess d.toRowRun) (matched : x.Matched)
    (words : wordsKept d.R.tc (d.R.val d.m d.f) x.before d.f.act h.name x.access w = true) :
    RowEdit.classified d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access
      (w.loc.knownStorageStep d.R.tc (d.R.val d.m d.f) x.before d.f.act) := by
  obtain ⟨pre, e, post, left, sa, right, _, hacc, _, hmatch, hheld⟩ := matched
  unfold RowEdit.classified
  by_cases rd : x.access.kind = .read
  · exact .inl rd
  right
  have nread : (x.access.kind == .read) = false := Bool.eq_false_iff.mpr fun e => rd (beq_iff_eq.mp e)
  obtain ⟨_, nocover⟩ := no_cover words nread
  cases hp : sa.place with
  | none =>
    left
    have mem : sa ∈ left ++ sa :: right := by simp
    rw [← hacc] at mem
    have kind := (matched_kind hmatch).1
    rcases matched_cases hmatch with ⟨_, _, word, _⟩ | ⟨_, located⟩
    · obtain ⟨o, place⟩ := Access.word_of word
      exact (congrArg Place.path place).trans rfl
    obtain ⟨l, hl, here⟩ := List.any_eq_true.mp located
    have hcon := (Bool.and_eq_true_iff.mp here).1
    have nread' : sa.kind ≠ .read := fun h => rd (kind.trans h)
    obtain ⟨y, rfl⟩ := bound_event _ _ _ e sa mem hp nread' l hl
    have place : x.access.place = Place.binding d.f.act y := by
      simp [concretizesB, bindingLoc, concretize, rootSel, Sel.places, Loc.known,
        formationStore] at hcon
      first | exact hcon | exact hcon.symm
    exact (congrArg Place.path place).trans rfl
  | some p =>
    simp only [accessHeld, hp] at hheld
    split at hheld
    · rename_i sel hsel
      obtain ⟨mem, typed⟩ := heldAddressParts hheld
      simp only [RowEdit.editTyped, nread, Bool.false_eq_true, ↓reduceIte] at typed
      split at typed
      · rename_i i hlast
        obtain ⟨edit, base⟩ := Bool.and_eq_true_iff.mp typed
        obtain ⟨kw, il⟩ := Bool.and_eq_true_iff.mp edit
        obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
        obtain ⟨root, steps⟩ := p
        dsimp only at hys
        subst hys
        have il : i = Layout.len := by simpa using il
        subst il
        rcases fresh_measure hsel with ⟨q, fits, rfl⟩ | ⟨q, len, rfl⟩
        rotate_left
        · obtain ⟨b, n, t, eq, storage, ⟨keyed, _⟩, _⟩ := lengthPlace_iff.mp len
          have place : x.access.place = b.below [Layout.lengths, n] := by
            rw [← eq]
            simpa [Sel.places] using List.contains_iff_mem.mp mem
          have above : (⟨x.access.place.root, x.access.place.path.dropLast⟩ : Place) = b.below [Layout.lengths] := by
            rw [place]
            simp [Place.below]
          rw [above] at base
          obtain ⟨u, there⟩ := Option.isSome_iff_exists.mp base
          obtain ⟨address, plain, e, el⟩ := RowEdit.storage_facts storage
          obtain ⟨here, _⟩ := RowEdit.storage_facts there
          have none := RowEdit.word_route (wordPath_length (n := 0) plain el keyed (by decide)) address
            (l := [Layout.lengths]) ⟨[0], rfl⟩ (by simp) []
          rw [List.append_nil, here] at none
          cases none
        have place : x.access.place = q.below [Layout.len] := by
          simpa [Sel.places] using List.contains_iff_mem.mp mem
        rw [place] at base
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp base
        have ht : RowEdit.storageAt d.R.tc x.before (d.R.rootTy d.st.frames x.before) q = some t := by
          simp only [Place.below, List.dropLast_concat] at ht
          refine (RowOperands.storageAt_congr rfl (d.typesAfter_of (s := x.before) (prior := x.prior)
            (p := ⟨root, ys ++ [(StepR.measure Layout.len : StepR Ty)]⟩) ?_)).symm.trans ht
          rw [show q.root = x.access.place.root by rw [place]; rfl]
          exact x.unfrozen rd
        refine .inr (.inr ⟨q, t, by simpa using kw, place, ht, ?_⟩)
        rintro step ⟨slot, n, hi, hc⟩
        have reads : q.below [Layout.len] ∈
            selectionReads d.R.tc (d.R.val d.m d.f) x.before d.f.act w.loc := by
          apply List.mem_append.mpr
          right
          apply List.mem_flatMap.mpr
          refine ⟨n, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1, ?_⟩
          simp only [hc, hi]
          cases step <;> simp [StepR.isSlot] at slot ⊢
        have cover : x.access.place.covers (q.below [Layout.len]) = true := by
          rw [place]
          exact ov_covers_iff.mpr ⟨rfl, List.prefix_refl _⟩
        rw [nocover _ reads] at cover
        contradiction
      · obtain ⟨t, _, ht⟩ := any_witness typed
        exact .inr (.inl ⟨t, x.typed_under rd (p := p) rfl (beq_iff_eq.mp ht)⟩)
    · contradiction

/-! ## The bindings the selection is read through -/

theorem put_owned {p : Place} {v : Option Held} (hput : s.put p v = some t) (hp : p.path ≠ []) :
    ∃ o, s.root? p.root = some (.owned o) := by
  unfold Store.put at hput
  split at hput
  · contradiction
  · split at hput <;> first | exact ⟨_, by assumption⟩ | contradiction

omit [DecidableEq Ty] in
theorem fold_none (tc : TypeCells Ty) (val : Valuation) (st : Store) (xs : List (StepR Ty)) :
    xs.foldl (fun acc s => acc.bind fun sel => selStep tc val st sel s) none = none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

omit [DecidableEq Ty] in
theorem root_some {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId} {p : RPlace Ty}
    {z : Sel} (h : concretize tc val st act p = some z) : ∃ y, rootSel st act p.root = some y := by
  unfold concretize at h
  cases hr : rootSel st act p.root with
  | none => rw [hr, fold_none] at h; cases h
  | some y => exact ⟨y, rfl⟩

omit [DecidableEq Ty] in
/-- A held reference's location selects in the store, even when it holds
no element: its base is then selected. -/
theorem known_some {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId} {l : Loc Ty}
    {held : Held} {ts : List Place} (places : held.targets = some ts)
    (sel : locSelects tc val st act l ts held.base = true) :
    ∃ z, concretize tc val st act l.known = some z := by
  cases l with
  | path p =>
    cases hc : concretize tc val st act p with
    | none => simp [locSelects, hc] at sel
    | some z => exact ⟨z, hc⟩
  | cover a k suf _ =>
    cases hc : concretize tc val st act a with
    | some z => exact ⟨z, hc⟩
    | none =>
      exfalso
      cases held with
      | owned => simp [Held.targets] at places
      | ref q =>
        simp only [Held.targets, Option.some.injEq] at places
        subst places
        simp [locSelects, concretizesB, hc] at sel
      | range b es =>
        simp [locSelects, concretizesB, hc, Held.base] at sel

omit [DecidableEq Ty] in
theorem root_known (l : Loc Ty) : l.root = l.known.root := by
  cases l <;> rfl

/-- A write that keeps the selection writes neither the reference's
binding nor the binding its location's root is read from: a whole binding
covers the place `wordsKept` names, and a part of one is under an owned
value, which no binding holding a reference is. -/
theorem bindings_kept (before : RowSelected d.toRowRun h x.before x.prior w) {v : Option Held}
    (hput : x.before.put x.access.place v = some x.after)
    (words : wordsKept d.R.tc (d.R.val d.m d.f) x.before d.f.act h.name x.access w = true) :
    RowEdit.bindingsKept d.f.act h.name w.loc.root x.access := by
  unfold RowEdit.bindingsKept
  by_cases rd : x.access.kind = .read
  · exact .inl rd
  right
  obtain ⟨self, nocover⟩ := no_cover words (Bool.eq_false_iff.mpr fun e => rd (beq_iff_eq.mp e))
  have away (act : ActId) (n : String) (cover : x.access.place.covers (Place.binding act n) = false)
      (held : ∀ o, x.before.root? (.binding act n) ≠ some (.owned o)) :
      x.access.place.root ≠ .binding act n := by
    intro eq
    by_cases hp : x.access.place.path = []
    · have hc : x.access.place.covers (Place.binding act n) = true :=
        ov_covers_iff.mpr ⟨eq.symm, by rw [hp]; exact ⟨_, rfl⟩⟩
      rw [cover] at hc
      contradiction
    · obtain ⟨o, ho⟩ := put_owned hput hp
      rw [eq] at ho
      exact held o ho
  have selfHeld : ∀ o, x.before.root? (.binding d.f.act h.name) ≠ some (.owned o) := by
    intro o ho
    have places := before.places
    rw [before.root] at ho
    rw [Option.some.inj ho] at places
    simp [Held.targets] at places
  refine ⟨away _ _ self selfHeld, ?_⟩
  obtain ⟨z, hz⟩ := known_some before.places (Bool.and_eq_true_iff.mp before.selection).1
  obtain ⟨y, hy⟩ := root_some hz
  rw [root_known]
  split
  · rename_i n hr
    rw [hr] at hy
    refine away _ _ (nocover _ (by simp [selectionReads, hr])) ?_
    intro o ho
    simp [rootSel, ho] at hy
  · rename_i n hr
    rw [hr] at hy
    refine away _ _ (nocover _ (by simp [selectionReads, hr])) ?_
    intro o ho
    simp [rootSel, ho] at hy
  · trivial

end RowKept

end Kernel
