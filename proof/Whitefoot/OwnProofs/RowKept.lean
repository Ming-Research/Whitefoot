import Whitefoot.OwnProofs.RowCreate
import Whitefoot.OwnProofs.Cover
import Whitefoot.OpProof.WindowFacts

/-!
# What a surviving reference keeps across one row access

The access may change the contents of a target. Existence and the type of
its position read only its proper prefixes. The location can also read
words beside the target, which are protected separately by `wordsKept`.
-/

namespace Kernel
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

/-- Split off the first part of an edit, including replacement of the part itself. -/
theorem edit_part {v v' : Owned} {i : Nat} {rest : Path} {w : Option Owned}
    (h : v.setAt (i :: rest) w = some v') :
    ∃ hp tag ps ps' x, v = .agg hp tag ps ∧ v' = .agg hp tag ps' ∧
      ps.set? i x = some ps' ∧
      (rest = [] ∧ x = w ∨ ∃ a b, ps.get? i = some (some a) ∧ x = some b ∧ a.setAt rest w = some b) := by
  cases v with
  | agg hp tag ps =>
    cases rest with
    | nil =>
      simp only [Owned.setAt, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      exact ⟨_, _, _, _, _, rfl, rfl, hr, .inl ⟨rfl, rfl⟩⟩
    | cons j js =>
      simp only [Owned.setAt] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, _, _, _, _, rfl, rfl, hr, .inr ⟨_, _, by assumption, rfl, by assumption⟩⟩
  | _ => cases rest <;> simp [Owned.setAt] at h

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
      obtain ⟨hp, tag, ps, ps', x, rfl, rfl, he, hx⟩ := edit_part h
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

theorem Edit.head (h : Edit s t p) (hn : p.covers q ≠ true) : SameHead (s.get? q) (t.get? q) := by
  rcases h.at_place hn with eq | ⟨u, v, l, w, hu, hv, _, he⟩
  · rw [eq]; exact .same _
  cases l with
  | nil => cases u <;> simp [Owned.setAt] at he
  | cons i rest =>
    obtain ⟨_, _, _, _, _, rfl, rfl, hs, _⟩ := edit_part he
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
  | _ => false

theorem SameHead.bounds {x y : Option Held} (h : SameHead x y) (i : Nat) :
    inBounds i x = inBounds i y := by
  cases h with
  | same => rfl
  | agg len => simp [inBounds, len]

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

variable [DecidableEq Ty] {tc : TypeCells Ty} {rt : Root → Option Ty} {ty : Ty}

def walk (tc : TypeCells Ty) (s : Store) (a : Place) (ty : Ty) (l : Path) : Option Ty :=
  if l.isEmpty then some ty else
    match s.get? a with
    | some (.owned v) => typeAtPath tc ty v l
    | _ => none

theorem walk_root (tc : TypeCells Ty) (s : Store) (q : Place) (ty : Ty) :
    typeUnder tc s ty ⟨q.root, []⟩ q = walk tc s ⟨q.root, []⟩ ty q.path := by
  have hr : Place.covers ⟨q.root, []⟩ q = true :=
    ov_covers_iff.mpr ⟨rfl, q.path, rfl⟩
  simp only [typeUnder, hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    List.length_nil, List.drop_zero, walk]

theorem walk_owned {v : Owned} (hv : s.get? q = some (.owned v)) (tc : TypeCells Ty) (ty : Ty) (l : Path) :
    walk tc s q ty l = typeAtPath tc ty v l := by
  cases l <;> simp [walk, hv, typeAtPath]

def fieldType (tc : TypeCells Ty) (s : Store) (a : Place) (ty : Ty) (i : Nat) : Option Ty :=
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
      cases l with
      | nil => simp [walk, fieldType, hg, he, typeAtPath]
      | cons j js =>
        simp only [walk, fieldType, hg, ov_get_below hg i, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte, typeAtPath, he]
        cases partTy tc ty v i <;> cases v.at? [i] <;> rfl
    | _ => simp [walk, fieldType, hg]

open scoped Classical in
theorem walk_slot {a : Place} {e : Ty} (he : tc.elem ty = some e) (i j : Nat) (l : Path) :
    walk tc s a ty (i :: j :: l) =
      if i = Layout.slots ∧ (∃ v, s.get? a = some (.owned v)) then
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
      by_cases hi : i = Layout.slots
      · subst i
        cases l <;> simp [walk, hg, typeAtPath, he, get]
        cases v.at? [Layout.slots, j] <;> rfl
      · simp [walk, hg, typeAtPath, he, hi]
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

theorem Edit.typed (h : Edit s t p) (safe : Protected p q) (old : typedAt tc s rt ty q = true) :
    typedAt tc t rt ty q = true := by
  have eq (u : Ty) : typeUnder tc s u ⟨q.root, []⟩ q = typeUnder tc t u ⟨q.root, []⟩ q := by
    rw [walk_root, walk_root, h.walk safe tc q.path _ u (by cases q; rfl)]
  unfold typedAt at old ⊢
  generalize hr : q.root = r at *
  cases r <;> first | exact old | simp only [eq] at old; exact old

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
        simpa [Place.below] using walk_suffix l (a := a.below [i]) (ty := u) (e := e) h
    | some u =>
      cases l with
      | nil => rw [walk_short he] at h; contradiction
      | cons j rest =>
        rw [walk_slot he] at h
        rw [List.cons_append, List.cons_append, walk_slot he]
        split at h
        · rw [if_pos (by assumption)]
          simpa [Place.below] using walk_suffix rest (a := a.below [i,j]) (ty := u) (e := e) h
        · contradiction

/-! ## Locations and their bounds -/

variable {val : Valuation} {act : ActId} {l : Loc Ty}

def ReadsSame (tc : TypeCells Ty) (val : Valuation) (act : ActId) (l : Loc Ty) (s t : Store) : Prop :=
  ∀ q ∈ selectionReads tc val s act l, SameHead (s.get? q) (t.get? q)

theorem ReadsSame.root (h : ReadsSame tc val act l s t) :
    rootSel s act l.known.root = rootSel t act l.known.root := by
  cases hr : l.known.root with
  | binding | constant => rfl
  | refParam x =>
    have hh : SameHead (s.root? (.binding act (entryName x))) (t.root? (.binding act (entryName x))) :=
      h (Place.binding act (entryName x)) (by simp [selectionReads, hr])
    unfold rootSel
    generalize s.root? (.binding act (entryName x)) = u, t.root? (.binding act (entryName x)) = v at hh ⊢
    cases hh <;> rfl
  | state x =>
    have hh : SameHead (s.root? (.binding act x)) (t.root? (.binding act x)) :=
      h (Place.binding act x) (by simp [selectionReads, hr])
    unfold rootSel
    generalize s.root? (.binding act x) = u, t.root? (.binding act x) = v at hh ⊢
    cases hh <;> rfl

theorem word_eq {i : Nat} (h : SameHead (s.get? (q.below [i])) (t.get? (q.below [i]))) :
    wordAt s q i = wordAt t q i := by
  unfold wordAt
  generalize s.get? (q.below [i]) = u, t.get? (q.below [i]) = v at h ⊢
  cases h <;> rfl

theorem ReadsSame.step (h : ReadsSame tc val act l s t) (hb : l.boundedAt tc val s act = true)
    {n : Nat} {step : StepR Ty} (hi : l.known.steps[n]? = some step) :
    let before := concretize tc val s act (l.known.take n)
    ovStep tc val s before step = ovStep tc val t before step ∧
    (match step with | .index .. | .range .. => ovLen s before = ovLen t before | _ => True) := by
  have hn := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1
  have bound := List.all_eq_true.mp hb n hn
  rw [hi] at bound
  dsimp only
  cases hc : concretize tc val s act (l.known.take n) with
  | none => cases step <;> exact ⟨rfl, by first | rfl | trivial⟩
  | some sel =>
    cases sel with
    | elems => cases step <;> exact ⟨rfl, by first | rfl | trivial⟩
    | one q =>
      have obs (z : Place) (hz : z ∈ (match step with
          | .index .. | .range .. | .page .. | .segAll _ | .part .. =>
            [q.below [Layout.len], q.below [Layout.head], q.below [Layout.cap]]
          | .segment .. => [q.below [Layout.len], q.below [Layout.head], q.below [Layout.cap]] ++ [q]
          | .deref => [q]
          | _ => [])) : SameHead (s.get? z) (t.get? z) := by
        apply h
        apply List.mem_append.mpr
        right
        apply List.mem_flatMap.mpr
        refine ⟨n, hn, ?_⟩
        simp only [hc, hi]
        exact hz
      cases step with
      | segment => contradiction
      | deref =>
        have hd := obs q (by simp)
        constructor
        · change selStep tc val s (.one q) .deref = selStep tc val t (.one q) .deref
          simp only [selStep]
          generalize s.get? q = u, t.get? q = v at hd ⊢
          cases hd <;> rfl
        · trivial
      | field | payload | measure => exact ⟨rfl, trivial⟩
      | index | range | page | segAll | part =>
        have len := word_eq (obs (q.below [Layout.len]) (by simp))
        have head := word_eq (obs (q.below [Layout.head]) (by simp))
        have cap := word_eq (obs (q.below [Layout.cap]) (by simp))
        simp [ovStep, selStep, descriptor, ovLen, len, head, cap]

theorem ReadsSame.prefix (h : ReadsSame tc val act l s t) (hb : l.boundedAt tc val s act = true)
    (n : Nat) (hn : n ≤ l.known.steps.length) :
    concretize tc val s act (l.known.take n) = concretize tc val t act (l.known.take n) := by
  induction n with
  | zero => simpa [RPlace.take, concretize] using h.root
  | succ n ih =>
    have hi := List.getElem?_eq_getElem (l := l.known.steps) (i := n) hn
    have next (u : Store) : concretize tc val u act (l.known.take (n + 1)) =
        ovStep tc val u (concretize tc val u act (l.known.take n)) l.known.steps[n] := by
      simp only [RPlace.take, List.take_add_one, hi, List.append_nil, Option.toList_some]
      exact ov_conc_snoc ..
    rw [next, next, ← ih (by omega)]
    exact (h.step hb hi).1

theorem ReadsSame.location {ts : List Place} {base : Option Place}
    (h : ReadsSame tc val act l s t) (old : locHolds tc val s act l ts base = true) :
    locHolds tc val t act l ts base = true := by
  simp only [locHolds, Bool.and_eq_true] at old ⊢
  obtain ⟨sel, bound⟩ := old
  constructor
  · have hc : concretize tc val s act l.known = concretize tc val t act l.known := by
      simpa [RPlace.take] using h.prefix bound l.known.steps.length (Nat.le_refl _)
    cases l with
    | path =>
      simp only [Loc.known] at hc
      simpa only [locSelects, hc] using sel
    | cover a k suffix =>
      simp only [Loc.known] at hc
      have same : concretizesB tc val s act (.cover a k suffix) =
          concretizesB tc val t act (.cover a k suffix) := by
        funext z
        simp only [concretizesB, hc]
      simpa only [locSelects, same, hc] using sel
  · apply List.all_eq_true.mpr
    intro n hn
    have oldn := List.all_eq_true.mp bound n hn
    have lt := List.mem_range.mp hn
    have hc := h.prefix bound n (by omega)
    obtain ⟨step, hi⟩ : ∃ step, l.known.steps[n]? = some step := ⟨_, List.getElem?_eq_getElem lt⟩
    have obs := (h.step bound hi).2
    rw [hi] at oldn ⊢
    cases step <;> simp only [Query.holds, ov_lenOf, ← hc] at oldn ⊢ <;>
      first | exact oldn | rw [← obs]; exact oldn

/-! ## The reference in the trace

Track all recorded bindings through the actual prefix. This identifies
the targets and base checked by `refValid` with the ones in `keepsTests`.
-/

open Creation

variable {C P : Type} [Code C P] {d : RowContext C P Ty} {x : RowAccess d}
  {h : Holder Ty} {w : RowSelection Ty}

theorem absent_id (xs : List (ObjId × Obj)) :
    ∃ n : Nat, ∀ pair ∈ xs, pair.1.2 < n := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨n, bound⟩ := ih
    refine ⟨n + x.1.2 + 1, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · omega
    · have := bound y mem
      omega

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
  rw [claims, Machine.emit, if_pos hr]
  rfl

theorem tracked_prefix {o : ObjId} {r : StrandReach} {start row : Row P} {u : Store}
    {es prior : List RowEvent} {tr : History} (id origin : StrandId)
    (tracked : Tracked o u tr) (records : Records o es) (writes : r.writeHolding = [])
    (path : RowPrefix r start u row s prior) (sub : ∀ e ∈ prior, e ∈ es) :
    Tracked o s (appendEvents tr id origin (prior.map RowEvent.toEvKind)) := by
  induction path with
  | entry => simpa using tracked
  | step _ advance ih =>
    rw [List.map_append, append_more]
    exact (ih (fun e he => sub e (List.mem_append_left _ he))).advance writes advance
      (fun e he => records e (sub e (List.mem_append_right _ he)))

theorem valid_access {r : Root} {tr : History} {i : Nat} {a : Access} {id origin : StrandId}
    (last : lastBind tr r = some (i, w.targets, w.held.base)) (old : refValid tr r = true)
    (keep : keepsTests id origin a w = true) :
    refValid (tr.push ⟨id, .access a, origin⟩) r = true := by
  refine valid_push last old _ (by rw [last_push]) ?_
  intro ev he
  unfold keepsTests at keep
  rw [he] at keep
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at keep
  refine ⟨keep.1, keep.2, ?_⟩
  cases ha : a.kind <;> cases hm : a.updateTarget <;> simp [invEvOf, ha, hm] at he <;> subst ev <;> rfl

theorem valid_advance {r : Root} {tr : History} {i : Nat} {id origin : StrandId} {a : Access}
    {reach : StrandReach} {row next : Row P} {added : List RowEvent}
    (last : lastBind tr r = some (i, w.targets, w.held.base)) (old : refValid tr r = true)
    (keep : keepsTests id origin a w = true) (adv : RowAdvance reach row s a added next t)
    (free : ¬ BindsRoot r added) :
    refValid (appendEvents tr id origin (added.map RowEvent.toEvKind)) r = true := by
  have valid := valid_access last old keep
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

theorem valid (before : RowSelected d h x.before x.prior w)
    (free : ¬ BindsRoot (.binding d.f.act h.name) x.added)
    (keep : keepsTests d.strand (d.m.originOf d.strand) x.access w = true) :
    refValid (d.m.afterRow d.strand x.after (x.prior ++ x.added)).trace (.binding d.f.act h.name) = true := by
  have real := d.reached.1
  have ho := origins (R := d.R) real
  have safe := safe_reached real ho d.reached.2.2.1
  obtain ⟨n, hn⟩ := absent_id d.m.objects
  have tr := safe.tracked ([], n) (fun ob mem => Nat.lt_irrefl n (hn _ mem))
  have recs := (ho _ _ _ _ _ _ _ d.running d.result _ tr).1
  have writes := (safe.strands d.st (List.mem_of_find?_eq_some d.running.2.2.1)).1
  obtain ⟨tail, full⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
  have atStart := tracked_prefix d.strand (d.m.originOf d.strand) tr recs writes x.path
    (by intro e he; rw [full]; exact List.mem_append_left _ (List.mem_append_left _ he))
  obtain ⟨i, last⟩ := (atStart.refs _ _ _ before.root before.places).2
  have hv := before.valid
  rw [trace_after _ safe.record] at hv ⊢
  rw [List.map_append, append_more]
  exact valid_advance last hv keep x.advance free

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
  obtain ⟨_, _, _, _, x, eq, eq', set, sub⟩ := edit_part edit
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
    obtain ⟨_, _, _, _, _, eq, eq', set, _⟩ := edit_part edit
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
        simp only [typeAtPath, elem, ft, hi, Owned.at?, ha, Option.bind] at ht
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
  | nil => cases xs <;> cases ys <;> simp_all only [Parts.length, partsFitF, reduceCtorEq, Nat.succ_ne_zero, Nat.zero_ne_succ]
  | cons u fs tail =>
    have head := rel 0 u rfl
    cases xs <;> cases ys <;> simp only [Parts.length, Nat.succ.injEq, Nat.zero_ne_succ,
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
        simpa only [Parts.get?, show start + (i + 1) = start + 1 + i by omega] using step

theorem slots_fit {n k : Nat} (ih : Transport tc n) (holes : List Path)
    (start : Nat) (e : Ty) (xs ys : Parts) (len : ys.length = xs.length)
    (rel : ∀ i, Child tc e (pathsUnder holes (start + i)) (xs.get? i) (ys.get? i))
    (old : slotsFitF (fitsF tc n e) holes start xs = true) (fuel : ys.size ≤ k) :
    slotsFitF (fitsF tc k e) holes start ys = true := by
  have head := rel 0
  cases xs <;> cases ys <;> simp only [Parts.length, Nat.succ.injEq, Nat.zero_ne_succ,
    Nat.succ_ne_zero, slotsFitF, Bool.and_eq_true, Bool.false_eq_true] at len old ⊢ <;>
    first | contradiction | rfl | skip
  all_goals
    have rest := fun i => rel (i + 1)
    simp only [Parts.get?, show ∀ i, start + (i + 1) = start + 1 + i from fun i => by omega] at rest
    simp only [Parts.size] at fuel
    have ok := slots_fit ih holes (start + 1) e _ _ len rest
      (by first | exact old.2 | exact old) (k := k) (by omega)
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
termination_by xs.length
decreasing_by all_goals simp [Parts.length]

def storage (hp : Bool) (tag : Nat) (a b c : Owned) (sh : Bool) (st : Nat) (xs : Parts) : Owned :=
  .agg hp tag (.full a (.full b (.full c (.full (.agg sh st xs) .nil))))

theorem storage_edit {holes : List Path} {e : Ty} {hp tag a b c sh st xs} {y : Owned}
    (rel : Under tc ty holes (storage hp tag a b c sh st xs) y)
    (no : holes.contains [] = false) (elem : tc.elem ty = some e) :
    ∃ ys, y = storage hp tag a b c sh st ys ∧ ys.length = xs.length ∧
      ∀ i, Child tc e (pathsUnder (pathsUnder holes Layout.slots) i) (xs.get? i) (ys.get? i) := by
  rcases rel with rfl | ⟨l, mem, rest, w, u, ht, edit⟩
  · exact ⟨xs, rfl, rfl, fun _ => child_same ..⟩
  rcases l with _ | ⟨i, _ | ⟨j, l⟩⟩
  · rw [List.contains_iff_mem.mpr mem] at no; contradiction
  · simp [typeAtPath, elem] at ht
  have eq : i = Layout.slots := by
    by_contra hn
    simp [typeAtPath, elem, hn] at ht
  subst i
  obtain ⟨_, _, _, _, _, h, hy, set, sub⟩ := edit_part edit
  cases h
  rcases sub with ⟨nil, _⟩ | ⟨z, z', read, rfl, inner⟩
  · contradiction
  change some (some (Owned.agg sh st xs)) = some (some z) at read
  cases read
  obtain ⟨_, _, _, ys, _, eq, hz, set', _⟩ := edit_part inner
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
      simpa [typeAtPath, elem, storage, Layout.slots, Owned.at?, Parts.get?, hv] using ht

theorem storage_shape {holes : List Path} {e : Ty} {hp tag a b c sh st xs ys}
    (len : Parts.length ys = Parts.length xs)
    (rel : ∀ i, Child tc e (pathsUnder holes i) (xs.get? i) (ys.get? i))
    (old : windowShapedExcept tc ty (storage hp tag a b c sh st xs)
      (fun i => (pathsUnder holes i).contains []) = true) :
    windowShapedExcept tc ty (storage hp tag a b c sh st ys)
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

theorem transport (tc : TypeCells Ty) (n : Nat) : Transport tc n := by
  induction n with
  | zero => intro ty holes a b h fit; simp [fitsF] at fit
  | succ n ih =>
    intro ty holes a b rel old k fuel
    cases k with
    | zero => omega
    | succ k =>
      by_cases free : holes.contains [] = true
      · simp [fitsF, free]
      have no := Bool.eq_false_iff.mpr free
      have form : a = b ∨ ∃ hp tag ps ps', a = .agg hp tag ps ∧ b = .agg hp tag ps' := by
        rcases rel with same | ⟨l, mem, rest, w, u, _, edit⟩
        · exact .inl same
        cases l with
        | nil => exact False.elim (free (List.contains_iff_mem.mpr mem))
        | cons =>
          obtain ⟨_, _, _, _, _, ha, hb, _⟩ := edit_part edit
          exact .inr ⟨_, _, _, _, ha, hb⟩
      have agg : ∀ hp tag ps ps', a = .agg hp tag ps → b = .agg hp tag ps' →
          fitsF tc (k + 1) ty b holes = true := by
        intro hp tag ps ps' ha hb
        subst a b
        simp only [fitsF, ite_eq_right free, Bool.and_eq_true] at old ⊢
        refine ⟨old.1, ?_⟩
        have body := old.2
        cases he : tc.elem ty with
        | none =>
          have size : ps'.size ≤ k := by simp only [Owned.size] at fuel; omega
          cases hv : tc.variants ty with
          | nil =>
            simp only [he, hv] at body ⊢
            obtain ⟨len, children⟩ := fields (fs := tc.fields ty) rel no he (by simp [partTy, hv])
            exact parts_fit ih holes 0 _ _ _ len (by simpa using children) body size
          | cons f fs =>
            cases hh : (f :: fs)[tag]? with
            | none => simp [he, hv, hh] at body
            | some ts =>
              simp only [he, hv, hh] at body ⊢
              obtain ⟨len, children⟩ := fields (fs := ts) rel no he (by simp [partTy, hv, hh])
              exact parts_fit ih holes 0 _ _ _ len (by simpa using children) body size
        | some e =>
          simp only [he, Bool.and_eq_true] at body ⊢
          have slots := body.2
          split at slots
          · rename_i a b c sh st xs
            obtain ⟨ys, hy, len, children⟩ :=
              storage_edit (hp := hp) (tag := tag) (a := a) (b := b) (c := c) (sh := sh)
                (st := st) (xs := xs) rel no he
            unfold storage at hy
            cases hy
            refine ⟨storage_shape len children body.1, ?_⟩
            have size : ys.size ≤ k := by simp only [Owned.size, Parts.size] at fuel; omega
            exact slots_fit ih _ 0 e _ _ len (by simpa using children) slots size
          · contradiction
      rcases form with rfl | ⟨hp, tag, ps, ps', ha, hb⟩
      · cases a with
        | agg => exact agg _ _ _ _ rfl rfl
        | _ => simpa only [fitsF, ite_eq_right free] using old
      · exact agg hp tag ps ps' ha hb

end RowKept
end Kernel
