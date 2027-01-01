module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.ConcurrencyProof.StepWalk
public import Whitefoot.OwnProofs.RowNext
public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.OpProof.WindowFacts
public import Whitefoot.Sparse

/-! # Existence and subtree lookup outside a step's footprint (#1118, #1160)

An access records a write or consumption. Binding arguments and removing
bindings instead change the set of activations. We follow the events and
the live roots through the intermediate stores of one successful step of
any source, a strand's or the host's, by the walk over every kind of step
(`StepWalk`, `HostWalk`). The walk keeps what a store shows at a path
(`Store.observe`) wherever no write covers the path, a write below it
included (`Finished.observes`); equal observations under a place give
agreement there (`observe_agrees`), so a place outside the footprint agrees
(`Finished.finish`).
-/

@[expose] public section


namespace Kernel
namespace PlaceFrame

/-- Preserve occupancy and the number of children, including at an ancestor
whose contents change. A map stays a map, whose every entry is addressable
[PRE-1]. -/
def shape (v : Option Held) : Option (Option Nat) :=
  v.map fun h => match h with
  | .owned (.agg _ _ ps) => some ps.length
  | .owned (.keyed _) => none
  | _ => some 0

/-- Whether part `i` exists under a parent of shape `k`, as
`Store.placeExists` reads the parent. -/
def partExists (i : Nat) : Option (Option Nat) → Bool
  | some (some n) => decide (i < n)
  | some none => true
  | none => false

theorem width {ps ps' : Parts} {i : Nat} {x : Option Owned}
    (put : ps.set? i x = some ps') : ps'.length = ps.length := by
  induction i generalizing ps ps' with
  | zero =>
    cases ps <;> cases x <;> simp [Parts.set?] at put <;> subst ps' <;> rfl
  | succ i ih =>
    cases ps with
    | nil => simp [Parts.set?] at put
    | vacant r =>
      obtain ⟨q, h, rfl⟩ := WinFacts.map_some
        (show (r.set? i x).map Parts.vacant = some ps' from put)
      exact congrArg Nat.succ (ih h)
    | full v r =>
      obtain ⟨q, h, rfl⟩ := WinFacts.map_some
        (show (r.set? i x).map (Parts.full v) = some ps' from put)
      exact congrArg Nat.succ (ih h)

def atPath (v : Owned) (q : Path) := (v.at? q).map Held.owned

theorem shape_whole {a b : Held} (e : a.shape = .whole b) : a = b := by
  revert e
  unfold Held.shape
  split
  · intro e
    cases e
  · intro e
    cases e
  · intro e
    exact HeldShape.whole.inj e

theorem shape_agg_inv {b : Held} {h : Bool} {t n : Nat} (e : b.shape = .agg h t n) :
    ∃ ps, b = .owned (.agg h t ps) ∧ ps.length = n := by
  revert e
  unfold Held.shape
  split
  · next h' t' ps =>
    intro e
    cases e
    exact ⟨ps, rfl, rfl⟩
  all_goals
    intro e
    cases e

theorem shape_map_inv {b : Held} {k : EntryDefault} (e : b.shape = .map k) :
    ∃ s, b = .owned (.keyed s) ∧ s.numbers = k := by
  revert e
  unfold Held.shape
  split
  · intro e
    cases e
  · next s =>
    intro e
    cases e
    exact ⟨s, rfl, rfl⟩
  · intro e
    cases e

/-- A held value that is neither an aggregate nor a map is its own shape. -/
theorem held_of_shape {a b : Held} (e : a.shape = b.shape)
    (hn : ∀ h t ps, a ≠ .owned (.agg h t ps)) (hk : ∀ s, a ≠ .owned (.keyed s)) : a = b := by
  have ha : a.shape = .whole a := by
    unfold Held.shape
    split
    · next h t ps => exact (hn h t ps rfl).elim
    · next s => exact (hk s rfl).elim
    · rfl
  exact (shape_whole (e.symm.trans ha)).symm

/-- What a write keeps at a path it does not cover: the heap bit, the tag
and the number of parts at a proper ancestor, that a map is one, the whole
value elsewhere (`Held.shape`). -/
def KeptShape (x y : Option Held) : Prop :=
  y.map Held.shape = x.map Held.shape

theorem set_part_held {ps ps' : Parts} {i : Nat} {x : Option Owned} {heap : Bool} {tag : Nat}
    {q : Path} (put : ps.set? i x = some ps')
    (same : ∀ t, q = i :: t →
      ∃ a b, ps.get? i = some (some a) ∧ x = some b ∧ KeptShape (atPath a t) (atPath b t)) :
    KeptShape (atPath (.agg heap tag ps) q) (atPath (.agg heap tag ps') q) := by
  cases q with
  | nil =>
    have e : (Held.owned (.agg heap tag ps')).shape = (Held.owned (.agg heap tag ps)).shape := by
      change HeldShape.agg heap tag ps'.length = HeldShape.agg heap tag ps.length
      rw [width put]
    unfold KeptShape
    simpa [atPath, Owned.at?] using e
  | cons j t =>
    by_cases h : j = i
    · subst j
      obtain ⟨a, b, ha, rfl, hab⟩ := same t rfl
      simp only [atPath, Owned.at?, WinFacts.get?_set?_self _ _ _ _ put, ha]
      exact hab
    · simp only [atPath, Owned.at?, WinFacts.get?_set?_ne _ _ _ _ _ put h]
      exact rfl

theorem set_entry_held {e : Sparse} {i : Nat} {x : Option Owned} {v' : Owned} {q : Path}
    (put : e.set? i x = some v')
    (same : ∀ t, q = i :: t →
      ∃ a b, e.get i = some a ∧ x = some b ∧ KeptShape (atPath a t) (atPath b t)) :
    KeptShape (atPath (.keyed e) q) (atPath v' q) := by
  have kept := Sparse.set_numbers put
  obtain ⟨e', rfl, get⟩ := Sparse.set_spec put
  cases q with
  | nil => simp [KeptShape, atPath, Owned.at?, Held.shape, kept e' rfl]
  | cons j t =>
    by_cases h : j = i
    · subst j
      obtain ⟨a, b, ha, rfl, hab⟩ := same t rfl
      have hb : e'.get i = some b := by rw [get]; simp
      simp only [atPath, Owned.at?, hb, ha]
      exact hab
    · have hj : e'.get j = e.get j := by rw [get]; simp [h]
      simp only [atPath, Owned.at?, hj]
      exact rfl

theorem set_shape_held {v v' : Owned} {w : Option Owned} {p q : Path}
    (put : v.setAt p w = some v') (away : ¬ p <+: q) : KeptShape (atPath v q) (atPath v' q) := by
  induction p generalizing v v' q with
  | nil => exact (away ⟨q, rfl⟩).elim
  | cons i t ih =>
    cases v
    case agg heap tag ps =>
      cases t with
      | nil =>
        obtain ⟨_, hp, rfl⟩ := WinFacts.setAt_one_agg put
        exact set_part_held hp (fun t he => (away ⟨t, he.symm⟩).elim)
      | cons j r =>
        simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at put
        split at put
        next a ha =>
          split at put
          next b hb =>
            obtain ⟨_, hp, rfl⟩ := WinFacts.map_some put
            apply set_part_held hp
            intro t ht
            refine ⟨a, b, ha, rfl, ih hb ?_⟩
            rintro ⟨s, hs⟩
            exact away ⟨s, (congrArg (List.cons i) hs).trans ht.symm⟩
          next => cases put
        next => cases put
    case keyed e =>
      cases t with
      | nil =>
        have hp : e.set? i w = some v' := by simpa [Owned.setAt] using put
        exact set_entry_held hp (fun t he => (away ⟨t, he.symm⟩).elim)
      | cons j r =>
        simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at put
        split at put
        next a ha =>
          split at put
          next b hb =>
            apply set_entry_held put
            intro t ht
            refine ⟨a, b, ha, rfl, ih hb ?_⟩
            rintro ⟨s, hs⟩
            exact away ⟨s, (congrArg (List.cons i) hs).trans ht.symm⟩
          next => cases put
        next => cases put
    all_goals simp [Owned.setAt] at put

/-- A write keeps the shape at every path it does not cover. -/
theorem put_held {s s' : Store} {p q : Place} {w : Option Held}
    (put : s.put p w = some s') (away : p.covers q ≠ true) :
    (s'.get? q).map Held.shape = (s.get? q).map Held.shape := by
  obtain ⟨r, t⟩ := p
  obtain ⟨u, l⟩ := q
  cases t with
  | nil =>
    have ne : u ≠ r := fun h => away (ov_covers_iff.mpr ⟨h, ⟨l, rfl⟩⟩)
    rw [Store.put_root] at put
    cases put
    rw [Store.get?_setRoot_other s w (p := ⟨u, l⟩) ne]
  | cons i t =>
    suffices h : ∀ v v' x, s.root? r = some (.owned v) → v.setAt (i :: t) x = some v' →
        s' = s.setRoot r (some (.owned v')) →
        (s'.get? ⟨u, l⟩).map Held.shape = (s.get? ⟨u, l⟩).map Held.shape by
      simp only [Store.put] at put
      split at put <;> try contradiction
      all_goals
        obtain ⟨_, hs, he⟩ := WinFacts.map_some put
        exact h _ _ _ (by assumption) hs he.symm
    rintro v v' x hv hs rfl
    by_cases he : u = r
    · subst u
      have h := set_shape_held (q := l) hs (fun hp => away (ov_covers_iff.mpr ⟨rfl, hp⟩))
      have k : KeptShape (s.get? ⟨r, l⟩) ((s.setRoot r (some (.owned v'))).get? ⟨r, l⟩) := by
        cases l <;> simpa only [Store.get?, Store.root?_setRoot_self, hv, atPath, Owned.at?,
          Option.map_some] using h
      exact k
    · rw [Store.get?_setRoot_other _ _ (p := ⟨u, l⟩) he]

/-- The occupancy and width `shape` records follow from `Held.shape`. -/
theorem shape_of_held {x y : Option Held} (e : x.map Held.shape = y.map Held.shape) :
    shape x = shape y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => simp at e
  | some a =>
    cases y with
    | none => simp at e
    | some b =>
      have e' : a.shape = b.shape := Option.some.inj e
      by_cases ha : ∃ h t ps, a = .owned (.agg h t ps)
      · obtain ⟨h, t, ps, rfl⟩ := ha
        have ea : (Held.owned (.agg h t ps)).shape = .agg h t ps.length := rfl
        obtain ⟨qs, rfl, len⟩ := shape_agg_inv (e'.symm.trans ea)
        simp [shape, len]
      · by_cases hk : ∃ s, a = .owned (.keyed s)
        · obtain ⟨s, rfl⟩ := hk
          have ek : (Held.owned (.keyed s)).shape = .map s.numbers := rfl
          obtain ⟨s', rfl, _⟩ := shape_map_inv (e'.symm.trans ek)
          rfl
        · rw [held_of_shape e' (fun h t ps he => ha ⟨h, t, ps, he⟩) (fun s he => hk ⟨s, he⟩)]

variable {s t u : Store} {p q : Place} {w : Option Held}

theorem put_acts (hp : s.put p w = some t) : t.acts = s.acts := by
  obtain ⟨r, l⟩ := p
  cases l with
  | nil => rw [Store.put_root] at hp; cases hp; cases w <;> rfl
  | cons i l =>
    simp only [Store.put] at hp
    split at hp <;> try contradiction
    all_goals obtain ⟨_, _, rfl⟩ := WinFacts.map_some hp; rfl

/-- Addressability depends only on proper ancestors. A write to the slot
itself may fill or empty it without changing whether it exists. -/
theorem put_exists_of_not_above {s s' : Store} {p q : Place} {w : Option Held}
    (put : s.put p w = some s') (away : p.covers q = true → q.path.length ≤ p.path.length) :
    s'.placeExists q = s.placeExists q := by
  have root : s'.rootExists q.root = s.rootExists q.root := by
    cases q.root <;> simp [Store.rootExists, put_acts put]
  have kept : ∀ l : Path, l <+: q.path → l.length < q.path.length →
      shape (s'.get? ⟨q.root, l⟩) = shape (s.get? ⟨q.root, l⟩) := by
    intro l hl lt
    refine shape_of_held (put_held (q := ⟨q.root, l⟩) put ?_)
    intro h
    exact (Nat.not_lt_of_ge (away (ov_covers_trans h (ov_covers_iff.mpr ⟨rfl, hl⟩))))
      (Nat.lt_of_le_of_lt (ov_covers_iff.mp h).2.length_le lt)
  have occ : (List.range q.path.length).all (fun n => s'.holds ⟨q.root, q.path.take n⟩) =
      (List.range q.path.length).all (fun n => s.holds ⟨q.root, q.path.take n⟩) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range]
    apply forall_congr'
    intro n
    apply forall_congr'
    intro hn
    have e := congrArg Option.isSome
      (kept (q.path.take n) (List.take_prefix _ _) (by simp; omega))
    have eq : s'.holds ⟨q.root, q.path.take n⟩ = s.holds ⟨q.root, q.path.take n⟩ := by
      simpa [Store.holds, shape] using e
    rw [eq]
  unfold Store.placeExists
  rw [root, occ]
  cases last : q.path.getLast? with
  | none => rfl
  | some i =>
    have hd : q.path.dropLast ++ [i] = q.path := by
      obtain ⟨l, hq⟩ := List.getLast?_eq_some_iff.mp last
      simp [hq]
    have lt := congrArg List.length hd
    simp only [List.length_append, List.length_cons, List.length_nil] at lt
    congr 1
    have test := congrArg (partExists i) (kept _ ⟨[i], hd⟩ (by omega))
    refine Eq.trans ?left (test.trans ?right)
    case' left => cases s'.get? ⟨q.root, q.path.dropLast⟩
    case' right => cases s.get? ⟨q.root, q.path.dropLast⟩
    all_goals
      first
      | solve | simp [shape, partExists]
      | rename_i h
        cases h with
        | owned v => cases v <;> simp [shape, partExists] <;> exact decide_eq_decide.mpr Iff.rfl
        | ref | range => simp [shape, partExists]

theorem put_exists {s s' : Store} {p q : Place} {w : Option Held}
    (put : s.put p w = some s') (away : p.covers q ≠ true) :
    s'.placeExists q = s.placeExists q :=
  put_exists_of_not_above put (fun h => (away h).elim)

theorem same (s : Store) (p : Place) : PlaceAgrees s s p :=
  ⟨rfl, fun _ _ => rfl⟩

theorem chain (h : PlaceAgrees s t p) (k : PlaceAgrees t u p) : PlaceAgrees s u p :=
  ⟨h.1.trans k.1, fun q hq => (h.2 q hq).trans (k.2 q hq)⟩

theorem by_root (ex : s.rootExists p.root = t.rootExists p.root)
    (eq : s.root? p.root = t.root? p.root) : PlaceAgrees s t p := by
  constructor
  · simp only [Store.placeExists, Store.holds, Store.get?, ex, eq]
  · intro q hq
    simp only [Store.get?, (ov_covers_iff.mp hq).1, eq]

theorem missing (hs : RootsExist s) {r : Root} (hr : s.rootExists r ≠ true) :
    s.root? r = none := by
  unfold Store.root?
  cases h : s.roots.find? (·.1 == r) with
  | none => rfl
  | some a =>
    have he : a.1 = r := by simpa using List.find?_some h
    subst r
    exact (hr (hs _ _ (List.mem_of_find?_eq_some h))).elim

/-! ## What a store shows at each path

`Store.observe` records at one path whether the place exists and the shape
it holds (`Held.shape`). Equal records at every path under a place give
agreement there, by induction over the value and its parts; a write keeps
the record at every path it does not cover, a proper ancestor's included. -/

theorem agrees_observe (h : PlaceAgrees s t p) : s.observe p = t.observe p := by
  unfold Store.observe
  rw [h.1, h.2 p (ov_covers_refl p)]

/-- What `Store.observe` records at path `l` under a value. -/
def shapeAt (v : Owned) (l : Path) : Option HeldShape :=
  ((v.at? l).map Held.owned).map Held.shape

/-- What it records at path `l` under part `i` of parts `ps`. -/
def partShape (ps : Parts) (i : Nat) (l : Path) : Option HeldShape :=
  match ps.get? i with
  | some (some w) => shapeAt w l
  | _ => none

theorem shapeAt_cons (h : Bool) (t : Nat) (ps : Parts) (i : Nat) (l : Path) :
    shapeAt (.agg h t ps) (i :: l) = partShape ps i l := by
  unfold shapeAt partShape
  simp only [Owned.at?]
  cases ps.get? i with
  | none => rfl
  | some x => cases x <;> rfl

theorem whole_of_shapes {v w : Owned} (hv : ∀ h t ps, v ≠ .agg h t ps) (hk : ∀ s, v ≠ .keyed s)
    (e : shapeAt v [] = shapeAt w []) : v = w := by
  have e' : (Held.owned v).shape = (Held.owned w).shape := by
    simpa [shapeAt, Owned.at?] using e
  exact Held.owned.inj (held_of_shape e' (fun h t ps he => hv h t ps (Held.owned.inj he))
    (fun s he => hk s (Held.owned.inj he)))

/-- What it records at path `l` under the entry a map's stored payload `x`
gives (`Sparse.get`). -/
def payloadShape (k : EntryDefault) (i : Nat) (x : Option Parts) (l : Path) : Option HeldShape :=
  match Sparse.unpack k i x with
  | some w => shapeAt w l
  | none => none

theorem shapeAt_keyed (s : Sparse) (i : Nat) (l : Path) :
    shapeAt (.keyed s) (i :: l) = payloadShape s.numbers i (s.find? i) l := by
  unfold shapeAt payloadShape
  simp only [Owned.at?, Sparse.get]
  cases Sparse.unpack s.numbers i (s.find? i) <;> rfl

/-- The records under a value fix it. -/
def Told (v : Owned) : Prop :=
  ∀ w, (∀ l, shapeAt v l = shapeAt w l) → v = w

/-- An aggregate is fixed by its records where its parts are. -/
theorem told_agg {h : Bool} {t : Nat} {ps : Parts}
    (ih : ∀ qs, ps.length = qs.length → (∀ i l, partShape ps i l = partShape qs i l) → ps = qs) :
    Told (.agg h t ps) := by
  intro w hs
  have e : (Held.owned (.agg h t ps)).shape = (Held.owned w).shape := by
    simpa [shapeAt, Owned.at?] using hs []
  have ea : (Held.owned (.agg h t ps)).shape = .agg h t ps.length := rfl
  obtain ⟨qs, hq, len⟩ := shape_agg_inv (e.symm.trans ea)
  cases Held.owned.inj hq
  exact congrArg (Owned.agg h t) (ih qs len.symm fun i l => by
    rw [← shapeAt_cons h t ps, ← shapeAt_cons h t qs]
    exact hs (i :: l))

theorem told_empty (h : Bool) (t : Nat) : Told (.agg h t .nil) :=
  told_agg fun qs len _ => by
    cases qs with
    | nil => rfl
    | _ => simp [Parts.length] at len

theorem told_fill (f : EntryFill) (qs : Parts) (len : f.parts.length = qs.length)
    (hs : ∀ i l, partShape f.parts i l = partShape qs i l) : f.parts = qs := by
  have width : f.parts.length = 1 := by cases f <;> rfl
  rw [width] at len
  have one : qs = .vacant .nil ∨ ∃ v, qs = .full v .nil := by
    cases qs with
    | nil => simp [Parts.length] at len
    | vacant r =>
      cases r with
      | nil => exact .inl rfl
      | _ => simp [Parts.length] at len
    | full v r =>
      cases r with
      | nil => exact .inr ⟨v, rfl⟩
      | _ => simp [Parts.length] at len
  rcases one with rfl | ⟨v, rfl⟩
  · have e := hs 0 []
    cases f with
    | hole => rfl
    | _ => simp [EntryFill.parts, partShape, Parts.get?, shapeAt, Owned.at?] at e
  · cases f with
    | hole =>
      have e := hs 0 []
      simp [EntryFill.parts, partShape, Parts.get?, shapeAt, Owned.at?] at e
    | int a b c =>
      have same : Owned.int a b c = v :=
        whole_of_shapes (fun _ _ _ e => by cases e) (fun _ e => by cases e) (hs 0 [])
      rw [EntryFill.parts, same]
    | bool b =>
      have same : Owned.agg false (if b then 1 else 0) .nil = v := told_empty _ _ v fun l => hs 0 l
      rw [EntryFill.parts, same]

/-- A default is fixed by its records. -/
theorem told_absent (k : EntryDefault) (i : Nat) : Told (Sparse.absent k i) := by
  cases k with
  | map b =>
    cases b with
    | false => exact told_empty _ _
    | true =>
      exact fun w hs => whole_of_shapes (fun _ _ _ e => by cases e) (fun _ e => by cases e) (hs [])
  | filled f => exact told_agg (told_fill f)

/-- The records under an entry whose value they fix fix the stored payload. -/
theorem told_entry {k : EntryDefault} {i : Nat} {x y : Option Parts} {v : Owned}
    (hx : Sparse.unpack k i x = some v) (told : Told v)
    (hs : ∀ l, payloadShape k i x l = payloadShape k i y l) : x = y := by
  have eq : Sparse.unpack k i x = Sparse.unpack k i y := by
    cases hy : Sparse.unpack k i y with
    | none =>
      have e := hs []
      simp [payloadShape, hx, hy, shapeAt, Owned.at?] at e
    | some w =>
      rw [hx, told w fun l => by simpa only [payloadShape, hx, hy] using hs l]
  have packed := congrArg (Sparse.pack k i) eq
  rw [Sparse.pack_unpack, Sparse.pack_unpack] at packed
  exact Option.some.inj packed

/-- The records under a key no cell stores, a default entry, fix the
stored payload. -/
theorem default_of_shapes {k : EntryDefault} {i : Nat} {y : Option Parts}
    (hs : ∀ l, payloadShape k i none l = payloadShape k i y l) :
    none = y :=
  told_entry rfl (told_absent k i) hs

/-- The records under a consumed entry fix the stored payload. -/
theorem consumed_of_shapes {k : EntryDefault} {i : Nat} {y : Option Parts}
    (hs : ∀ l, payloadShape k i (some .nil) l = payloadShape k i y l) : some .nil = y := by
  have gone : Sparse.unpack k i (some .nil) = none := rfl
  cases hy : Sparse.unpack k i y with
  | some w =>
    have e := hs []
    simp [payloadShape, gone, hy, shapeAt, Owned.at?] at e
  | none =>
    have packed := congrArg (Sparse.pack k i) (gone.trans hy.symm)
    rw [Sparse.pack_unpack, Sparse.pack_unpack] at packed
    exact Option.some.inj packed

/-- The records under an entry holding parts fix the stored payload, given
that equal records under two sequences of parts make them equal. -/
theorem payload_of_shapes {k : EntryDefault} {j : Nat} {ps : Parts} (hp : ps ≠ .nil) {y : Option Parts}
    (ih : ∀ qs, ps.length = qs.length → (∀ i l, partShape ps i l = partShape qs i l) → ps = qs)
    (hs : ∀ l, payloadShape k j (some ps) l = payloadShape k j y l) : some ps = y := by
  refine told_entry (Sparse.unpack_present hp) ?_ hs
  rcases Sparse.present_cases k ps with eq | ⟨eq, _⟩
  · rw [eq]
    exact told_agg ih
  · rw [eq]
    exact told_empty _ _

mutual
/-- Equal records at every path under two values make them equal. -/
theorem owned_of_shapes : ∀ (v w : Owned), (∀ l, shapeAt v l = shapeAt w l) → v = w
  | .int _ _ _, _, hs => whole_of_shapes (fun _ _ _ e => by cases e) (fun _ e => by cases e) (hs [])
  | .float _ _, _, hs => whole_of_shapes (fun _ _ _ e => by cases e) (fun _ e => by cases e) (hs [])
  | .unit, _, hs => whole_of_shapes (fun _ _ _ e => by cases e) (fun _ e => by cases e) (hs [])
  | .handle _, _, hs => whole_of_shapes (fun _ _ _ e => by cases e) (fun _ e => by cases e) (hs [])
  | .keyed s, w, hs => by
    have e : (Held.owned (.keyed s)).shape = (Held.owned w).shape := by
      simpa [shapeAt, Owned.at?] using hs []
    have ek : (Held.owned (.keyed s)).shape = .map s.numbers := rfl
    obtain ⟨s', hq, same⟩ := shape_map_inv (e.symm.trans ek)
    cases Held.owned.inj hq
    exact congrArg Owned.keyed (Sparse.find_ext s s' same.symm fun i =>
      find_of_shapes s s.numbers i i (s'.find? i) fun l => by
        have right := shapeAt_keyed s' i l
        rw [same] at right
        rw [← shapeAt_keyed s i l, ← right]
        exact hs (i :: l))
  | .agg _ _ ps, w, hs => told_agg (fun qs len h => parts_of_shapes ps qs len h) w hs

/-- Equal records under every part of two sequences of parts of one length
make them equal. -/
theorem parts_of_shapes : ∀ (ps qs : Parts), ps.length = qs.length →
    (∀ i l, partShape ps i l = partShape qs i l) → ps = qs
  | .nil, .nil, _, _ => rfl
  | .nil, .vacant _, len, _ => by simp [Parts.length] at len
  | .nil, .full _ _, len, _ => by simp [Parts.length] at len
  | .vacant _, .nil, len, _ => by simp [Parts.length] at len
  | .full _ _, .nil, len, _ => by simp [Parts.length] at len
  | .vacant r, .vacant r', len, hs => by
    rw [parts_of_shapes r r' (by simpa [Parts.length] using len) (fun i l => hs (i + 1) l)]
  | .vacant _, .full _ _, _, hs => by
    have e := hs 0 []
    simp [partShape, Parts.get?, shapeAt, Owned.at?] at e
  | .full _ _, .vacant _, _, hs => by
    have e := hs 0 []
    simp [partShape, Parts.get?, shapeAt, Owned.at?] at e
  | .full v r, .full w r', len, hs => by
    rw [owned_of_shapes v w (fun l => hs 0 l),
      parts_of_shapes r r' (by simpa [Parts.length] using len) (fun i l => hs (i + 1) l)]

/-- Equal records under the entry a map gives at one key make the stored
payloads equal. The entry is at index `j` of a map with default `d`; `i` is
its index in the tail reached. -/
theorem find_of_shapes : ∀ (s : Sparse) (d : EntryDefault) (j i : Nat) (y : Option Parts),
    (∀ l, payloadShape d j (s.find? i) l = payloadShape d j y l) → s.find? i = y
  | .nil _, _, _, _, _, hs => default_of_shapes (by simpa [Sparse.find?] using hs)
  | .cell k ps t, d, j, i, y, hs => by
    by_cases lt : i < k
    · have e : (Sparse.cell k ps t).find? i = none := by simp [Sparse.find?, lt]
      rw [e] at hs ⊢
      exact default_of_shapes hs
    by_cases eq : i = k
    · subst i
      have e : (Sparse.cell k ps t).find? k = some ps := by simp [Sparse.find?]
      rw [e] at hs ⊢
      by_cases hp : ps = .nil
      · subst hp
        exact consumed_of_shapes hs
      · exact payload_of_shapes hp (fun qs len h => parts_of_shapes ps qs len h) hs
    · have e : (Sparse.cell k ps t).find? i = t.find? (i - (k + 1)) := by
        simp [Sparse.find?, lt, eq]
      rw [e] at hs ⊢
      exact find_of_shapes t d j (i - (k + 1)) y hs
end

theorem at?_append : ∀ (v : Owned) (l m : Path), v.at? (l ++ m) = (v.at? l).bind (·.at? m)
  | v, [], m => by simp [Owned.at?]
  | .agg h t ps, i :: l, m => by
    simp only [List.cons_append, Owned.at?]
    cases ps.get? i with
    | none => rfl
    | some x =>
      cases x with
      | none => rfl
      | some w => exact at?_append w l m
  | .keyed s, i :: l, m => by
    simp only [List.cons_append, Owned.at?]
    cases s.get i with
    | none => rfl
    | some w => exact at?_append w l m
  | .int _ _ _, _ :: _, _ => by simp [Owned.at?]
  | .float _ _, _ :: _, _ => by simp [Owned.at?]
  | .unit, _ :: _, _ => by simp [Owned.at?]
  | .handle _, _ :: _, _ => by simp [Owned.at?]

theorem get?_root_owned {s : Store} {u : Root} {v : Owned} (hv : s.root? u = some (.owned v))
    (l : Path) : s.get? ⟨u, l⟩ = (v.at? l).map Held.owned := by
  cases l with
  | nil => simp [Store.get?, hv, Owned.at?]
  | cons i l => simp [Store.get?, hv]

theorem get?_root_other {s : Store} {u : Root} (hv : ∀ v, s.root? u ≠ some (.owned v))
    (i : Nat) (l : Path) : s.get? ⟨u, i :: l⟩ = none := by
  cases h : s.root? u with
  | none => simp [Store.get?, h]
  | some x =>
    cases x with
    | owned v => exact (hv v h).elim
    | ref _ => simp [Store.get?, h]
    | range _ _ => simp [Store.get?, h]

/-- Equal shapes at every path under a place give the same lookup there. -/
theorem lookup_of_shapes {s t : Store} {q : Place}
    (hs : ∀ r, q.covers r = true → (s.get? r).map Held.shape = (t.get? r).map Held.shape) :
    s.get? q = t.get? q := by
  obtain ⟨u, l⟩ := q
  have top := hs _ (ov_covers_refl _)
  by_cases both : ∃ v w, s.root? u = some (.owned v) ∧ t.root? u = some (.owned w)
  · obtain ⟨v, w, hv, hw⟩ := both
    rw [get?_root_owned hv, get?_root_owned hw]
    have sh : ∀ m, (((v.at? l).bind (·.at? m)).map Held.owned).map Held.shape =
        (((w.at? l).bind (·.at? m)).map Held.owned).map Held.shape := by
      intro m
      have e := hs ⟨u, l ++ m⟩ (ov_covers_iff.mpr ⟨rfl, ⟨m, rfl⟩⟩)
      rwa [get?_root_owned hv, get?_root_owned hw, at?_append, at?_append] at e
    cases ev : v.at? l with
    | none =>
      cases ew : w.at? l with
      | none => rfl
      | some y =>
        have e := sh []
        rw [ev, ew] at e
        simp [Owned.at?] at e
    | some x =>
      cases ew : w.at? l with
      | none =>
        have e := sh []
        rw [ev, ew] at e
        simp [Owned.at?] at e
      | some y =>
        rw [owned_of_shapes x y (fun m => by
          have e := sh m
          rw [ev, ew] at e
          exact e)]
  · cases l with
    | nil =>
      change s.root? u = t.root? u
      change (s.root? u).map Held.shape = (t.root? u).map Held.shape at top
      cases hsu : s.root? u with
      | none =>
        rw [hsu] at top
        cases htu : t.root? u with
        | none => rfl
        | some b => rw [htu] at top; simp at top
      | some a =>
        rw [hsu] at top
        cases htu : t.root? u with
        | none => rw [htu] at top; simp at top
        | some b =>
          rw [htu] at top
          have e : a.shape = b.shape := Option.some.inj top
          by_cases ha : ∃ h tg ps, a = .owned (.agg h tg ps)
          · obtain ⟨h, tg, ps, rfl⟩ := ha
            have ea : (Held.owned (.agg h tg ps)).shape = .agg h tg ps.length := rfl
            obtain ⟨qs, rfl, _⟩ := shape_agg_inv (e.symm.trans ea)
            exact (both ⟨_, _, hsu, htu⟩).elim
          · by_cases hk : ∃ ms, a = .owned (.keyed ms)
            · obtain ⟨ms, rfl⟩ := hk
              have ek : (Held.owned (.keyed ms)).shape = .map ms.numbers := rfl
              obtain ⟨ms', rfl, _⟩ := shape_map_inv (e.symm.trans ek)
              exact (both ⟨_, _, hsu, htu⟩).elim
            · exact congrArg some (held_of_shape e (fun h tg ps he => ha ⟨h, tg, ps, he⟩)
                (fun ms he => hk ⟨ms, he⟩))
    | cons i l =>
      by_cases hso : ∃ v, s.root? u = some (.owned v)
      · have ht : ∀ w, t.root? u ≠ some (.owned w) := by
          intro w hw
          obtain ⟨v, hv⟩ := hso
          exact both ⟨v, w, hv, hw⟩
        rw [get?_root_other ht] at top ⊢
        cases e : s.get? ⟨u, i :: l⟩ with
        | none => rfl
        | some x => rw [e] at top; simp at top
      · have hs' : ∀ v, s.root? u ≠ some (.owned v) := fun v hv => hso ⟨v, hv⟩
        rw [get?_root_other hs'] at top ⊢
        cases e : t.get? ⟨u, i :: l⟩ with
        | none => rfl
        | some x => rw [e] at top; simp at top

/-- Equal observations at every path under a place give agreement there
(the first part of `MemberJoinPaths`). -/
theorem observe_agrees (s t : Store) (p : Place)
    (h : ∀ q, p.covers q = true → s.observe q = t.observe q) : PlaceAgrees s t p :=
  ⟨congrArg Prod.fst (h p (ov_covers_refl p)), fun _ hq => lookup_of_shapes fun r hr =>
    congrArg Prod.snd (h r (ov_covers_trans hq hr))⟩

/-- A write keeps the observation at every path it does not cover. -/
theorem put_observe {s s' : Store} {p q : Place} {w : Option Held}
    (put : s.put p w = some s') (away : p.covers q = false) : s.observe q = s'.observe q := by
  have ne : p.covers q ≠ true := fun h => by rw [away] at h; cases h
  unfold Store.observe
  rw [put_exists put ne, put_held put ne]

/-! ## Agreement under a place

Whether a place one step below another exists is whether that one exists and
holds an aggregate with the part, so agreement at a place carries to every
place under it. -/

/-- Whether a store holds at a place an aggregate with part `i`, or a map,
whose entries any key may name: the last test of `Store.placeExists`. -/
def hasPart (s : Store) (p : Place) (i : Nat) : Bool :=
  match s.get? p with
  | some (.owned (.agg _ _ ps)) => decide (i < ps.length)
  | some (.owned (.keyed _)) => true
  | _ => false

theorem snoc_inj {l l' : Path} {i j : Nat} (e : l ++ [i] = l' ++ [j]) : l = l' ∧ i = j := by
  have h1 := congrArg List.dropLast e
  have h2 := congrArg List.getLast? e
  simp at h1 h2
  exact ⟨h1, h2⟩

/-- A path one step below a place holds a value only where the place holds an
aggregate with that part. -/
theorem holds_snoc {s : Store} {r : Root} {l : Path} {i : Nat}
    (h : s.holds ⟨r, l ++ [i]⟩ = true) : hasPart s ⟨r, l⟩ i = true := by
  unfold Store.holds at h
  by_cases ho : ∃ v, s.root? r = some (.owned v)
  · obtain ⟨v, hv⟩ := ho
    rw [get?_root_owned hv, at?_append] at h
    unfold hasPart
    rw [get?_root_owned hv]
    cases e : v.at? l with
    | none => rw [e] at h; simp at h
    | some w =>
      rw [e] at h
      cases w with
      | agg hp tg ps =>
        cases eg : ps.get? i with
        | none => simp [Owned.at?, eg] at h
        | some x => simpa using rel_parts_get?_lt ps i x eg
      | keyed es => rfl
      | int | float | unit | handle => simp [Owned.at?] at h
  · have other : ∀ v, s.root? r ≠ some (.owned v) := fun v hv => ho ⟨v, hv⟩
    cases l with
    | nil => rw [List.nil_append, get?_root_other other] at h; simp at h
    | cons j l => rw [List.cons_append, get?_root_other other] at h; simp at h

theorem holds_of_hasPart {s : Store} {p : Place} {i : Nat} (h : hasPart s p i = true) :
    s.holds p = true := by
  unfold hasPart at h
  unfold Store.holds
  cases e : s.get? p with
  | none => rw [e] at h; simp at h
  | some x => rfl

/-- `Store.placeExists` as three conditions: the root exists, every proper
prefix holds a value, and the last step names a part of its aggregate. -/
theorem exists_iff (s : Store) (p : Place) :
    s.placeExists p = true ↔ s.rootExists p.root = true ∧
      (∀ n, n < p.path.length → s.holds ⟨p.root, p.path.take n⟩ = true) ∧
      ∀ l j, p.path = l ++ [j] → hasPart s ⟨p.root, l⟩ j = true := by
  obtain ⟨r, path⟩ := p
  unfold Store.placeExists
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  cases last : path.getLast? with
  | none =>
    have e : path = [] := List.getLast?_eq_none_iff.mp last
    subst e
    simp
  | some j =>
    obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp last
    have dl : (l ++ [j]).dropLast = l := by simp
    change hasPart s ⟨r, (l ++ [j]).dropLast⟩ j = true ↔ _
    rw [dl]
    exact ⟨fun h l' j' e => by obtain ⟨rfl, rfl⟩ := snoc_inj e; exact h, fun h => h l j rfl⟩

theorem owns_holds {s : Store} {p : Place} (h : s.ownsValue p = true) : s.holds p = true := by
  unfold Store.ownsValue at h
  unfold Store.holds
  cases here : s.get? p with
  | none => simp [here] at h
  | some _ => rfl

/-- What a root holds alone decides whether it holds an owned value. -/
theorem owns_of_root {s t : Store} {r : Root} (h : s.root? r = t.root? r) :
    s.ownsValue ⟨r, []⟩ = t.ownsValue ⟨r, []⟩ := by
  have h : s.get? ⟨r, []⟩ = t.get? ⟨r, []⟩ := h
  unfold Store.ownsValue
  rw [h]

/-- A place with a part is one below a root that holds an owned value. -/
theorem owns_of_part {s : Store} {r : Root} {l : Path} {j : Nat} (h : hasPart s ⟨r, l⟩ j = true) :
    s.ownsValue ⟨r, []⟩ = true := by
  have some_ : ∃ v, s.get? ⟨r, l⟩ = some (.owned v) := by
    unfold hasPart at h
    split at h
    · next eq => exact ⟨_, eq⟩
    · next eq => exact ⟨_, eq⟩
    · cases h
  obtain ⟨v, here⟩ := some_
  cases l with
  | nil => simp [Store.ownsValue, here]
  | cons i l =>
    cases root : s.root? r with
    | none => simp [Store.get?, root] at here
    | some x =>
      cases x with
      | owned w =>
        have whole : s.get? ⟨r, []⟩ = some (.owned w) := root
        simp [Store.ownsValue, whole]
      | ref => simp [Store.get?, root] at here
      | range => simp [Store.get?, root] at here

/-- `Store.borrowedThere` asks that the place exists, and of a whole root that
it holds an owned value. -/
theorem borrowed_iff (s : Store) (p : Place) :
    s.borrowedThere p = true ↔ s.placeExists p = true ∧ (p.path = [] → s.ownsValue p = true) := by
  unfold Store.borrowedThere
  rw [Bool.and_eq_true]
  refine and_congr_right fun here => ⟨fun whole empty => ?_, fun whole => ?_⟩
  · obtain ⟨r, path⟩ := p
    obtain rfl : path = [] := empty
    exact whole
  · by_cases empty : p.path = []
    · obtain ⟨r, path⟩ := p
      obtain rfl : path = [] := empty
      exact whole rfl
    · have last := ((exists_iff s p).mp here).2.2 _ _ (List.dropLast_concat_getLast empty).symm
      exact owns_of_part last

/-- Below a root a reference can be formed wherever the place exists. -/
theorem borrowed_of_steps {s : Store} {p : Place} (steps : p.path ≠ []) :
    s.borrowedThere p = s.placeExists p :=
  Bool.eq_iff_iff.mpr ⟨fun h => ((borrowed_iff s p).mp h).1,
    fun h => (borrowed_iff s p).mpr ⟨h, fun empty => absurd empty steps⟩⟩

/-- The place one step below another exists where that one exists and holds
an aggregate with the part. -/
theorem exists_snoc (s : Store) (r : Root) (l : Path) (i : Nat) :
    s.placeExists ⟨r, l ++ [i]⟩ = (s.placeExists ⟨r, l⟩ && hasPart s ⟨r, l⟩ i) := by
  have tl : (l ++ [i]).take l.length = l := by simp
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, exists_iff, exists_iff]
  dsimp only
  constructor
  · rintro ⟨root, held, part⟩
    have whole : s.holds ⟨r, l⟩ = true := by
      have := held l.length (by simp)
      rwa [tl] at this
    refine ⟨⟨root, fun n hn => ?_, fun l' j e => ?_⟩, part l i rfl⟩
    · have := held n (by simp; omega)
      rwa [List.take_append_of_le_length (Nat.le_of_lt hn)] at this
    · subst e
      exact holds_snoc whole
  · rintro ⟨⟨root, held, _⟩, part⟩
    refine ⟨root, fun n hn => ?_, fun l' j e => ?_⟩
    · by_cases lt : n < l.length
      · rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
        exact held n lt
      · have : n = l.length := by simp at hn; omega
        subst this
        rw [tl]
        exact holds_of_hasPart part
    · obtain ⟨rfl, rfl⟩ := snoc_inj e
      exact part

/-- Existence under a place, from its existence and the values under it. -/
theorem exists_below {s t : Store} {r : Root} :
    ∀ (d l : Path), s.placeExists ⟨r, l⟩ = t.placeExists ⟨r, l⟩ →
      (∀ e, s.get? ⟨r, l ++ e⟩ = t.get? ⟨r, l ++ e⟩) →
      s.placeExists ⟨r, l ++ d⟩ = t.placeExists ⟨r, l ++ d⟩
  | [], l, ex, _ => by rw [List.append_nil]; exact ex
  | i :: d, l, ex, get => by
    have step : s.placeExists ⟨r, l ++ [i]⟩ = t.placeExists ⟨r, l ++ [i]⟩ := by
      have g := get []
      rw [List.append_nil] at g
      rw [exists_snoc, exists_snoc, ex]
      congr 1
      unfold hasPart
      rw [g]
    have rest := exists_below d (l ++ [i]) step (fun e => by
      rw [List.append_assoc]
      exact get ([i] ++ e))
    rwa [List.append_assoc, List.singleton_append] at rest

/-- Agreement at a place gives agreement at every place under it. -/
theorem agrees_below (h : PlaceAgrees s t p) (hq : p.covers q = true) : PlaceAgrees s t q := by
  refine ⟨?_, fun x hx => h.2 x (ov_covers_trans hq hx)⟩
  obtain ⟨er, d, hd⟩ := ov_covers_iff.mp hq
  obtain ⟨r, l⟩ := p
  obtain ⟨r', l'⟩ := q
  dsimp only at er hd
  subst er hd
  exact exists_below d l h.1 (fun e => h.2 _ (ov_covers_iff.mpr ⟨rfl, ⟨e, rfl⟩⟩))

/-- `hasPart` reads only the shape held at the place. -/
theorem hasPart_shape (s : Store) (p : Place) (i : Nat) :
    hasPart s p i = match (s.get? p).map Held.shape with
      | some (.agg _ _ w) => decide (i < w)
      | some (.map _) => true
      | _ => false := by
  unfold hasPart
  cases s.get? p with
  | none => rfl
  | some x =>
    cases x with
    | owned v => cases v <;> rfl
    | ref _ => rfl
    | range _ _ => rfl

theorem hasPart_of_shape {s t : Store} {p : Place} (i : Nat)
    (h : (s.get? p).map Held.shape = (t.get? p).map Held.shape) :
    hasPart s p i = hasPart t p i := by
  rw [hasPart_shape, hasPart_shape, h]

/-- Equal observations at a place give the same existence one step below it. -/
theorem exists_snoc_of_observe {s t : Store} {r : Root} {l : Path} (i : Nat)
    (h : s.observe ⟨r, l⟩ = t.observe ⟨r, l⟩) :
    s.placeExists ⟨r, l ++ [i]⟩ = t.placeExists ⟨r, l ++ [i]⟩ := by
  have e1 : s.placeExists ⟨r, l⟩ = t.placeExists ⟨r, l⟩ := congrArg Prod.fst h
  have e2 : (s.get? ⟨r, l⟩).map Held.shape = (t.get? ⟨r, l⟩).map Held.shape :=
    congrArg Prod.snd h
  rw [exists_snoc, exists_snoc, e1, hasPart_of_shape i e2]

/-- Equal values at a place give equal values at every place under it. -/
theorem get?_below {s t : Store} {r : Root} {l : Path} (same : s.get? ⟨r, l⟩ = t.get? ⟨r, l⟩)
    (d : Path) : s.get? ⟨r, l ++ d⟩ = t.get? ⟨r, l ++ d⟩ := by
  cases l with
  | nil =>
    rw [Store.get?_root, Store.get?_root] at same
    simp only [Store.get?, same]
  | cons i l =>
    have walk (s : Store) :
        s.get? ⟨r, (i :: l) ++ d⟩ =
          (s.get? ⟨r, i :: l⟩).bind (fun h => match h with
            | .owned v => (v.at? d).map Held.owned
            | _ => none) := by
      cases h : s.root? r with
      | none => simp [Store.get?, h]
      | some x =>
        cases x with
        | owned v =>
          simp only [Store.get?, h]
          change (v.at? ((i :: l) ++ d)).map Held.owned = _
          rw [rel_at?_append]
          cases v.at? (i :: l) <;> rfl
        | ref | range => simp [Store.get?, h]
    rw [walk, walk t, same]

/-- A store shows nothing at a place whose root does not exist. -/
theorem observe_absent (hs : RootsExist s) (hr : s.rootExists p.root = false) :
    s.observe p = (false, none) := by
  have absent : s.root? p.root = none := missing hs (by simp [hr])
  have ex : s.placeExists p = false := by simp [Store.placeExists, hr]
  unfold Store.observe
  rw [ex]
  obtain ⟨r, l⟩ := p
  cases l with
  | nil => simp [Store.get?, absent]
  | cons i l => simp [Store.get?, absent]

/-! ## From the entry of a step to an intermediate machine -/

variable {P : Type} {b m n : Machine P}

/-- A call takes the next activation number of its origin. A child
takes number zero on a new origin, even when run in order. -/
structure Bounds (acts : List ActId) (count : StrandId → Counts) : Prop where
  pos : ∀ o, 0 < (count o).acts
  number : ∀ a ∈ acts, a.2 < (count a.1).acts
  child : ∀ o i, (o ++ [i], 0) ∈ acts → i < (count o).started

def Valid (m : Machine P) : Prop :=
  m.record = true ∧ RootsExist m.store ∧ Bounds m.store.acts m.counts

/-- Within a step the counters only increase. An activation numbered by
them is therefore absent on entry, even after a drop earlier in the step. -/
def Grows (b m : Machine P) : Prop :=
  ∀ o, (b.counts o).acts ≤ (m.counts o).acts ∧ (b.counts o).started ≤ (m.counts o).started

theorem Grows.refl (m : Machine P) : Grows m m := fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem Grows.trans (h : Grows b m) (g : Grows m n) : Grows b n :=
  fun o => ⟨Nat.le_trans (h o).1 (g o).1, Nat.le_trans (h o).2 (g o).2⟩

theorem Grows.of_counts (e : n.counts = m.counts) : Grows m n := by
  intro o
  rw [e]
  exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem counts_of_origins {x y : Machine P} (e : x.origins = y.origins) : x.counts = y.counts := by
  funext o
  simp only [Machine.counts, e]

/-- No access among `ks` writes or consumes `p` or a place above it. -/
def Uncovered (ks : List EvKind) (p : Place) : Prop :=
  ∀ a : Access, .access a ∈ ks → a.writes = true → a.place.covers p = false

/-- We only need to compare live roots. A place no event of the step writes
at or above keeps its observation; at the end, unchanged activation
membership and populated roots' liveness also settle absent bindings. -/
def Observed (b m : Machine P) : Prop :=
  ∃ es : List Event, m.trace.toList = b.trace.toList ++ es ∧
    ∀ p, b.store.rootExists p.root = true → m.store.rootExists p.root = true →
      Uncovered (es.map Event.kind) p → b.store.observe p = m.store.observe p

def Progress (b m : Machine P) : Prop :=
  Valid b ∧ Valid m ∧ Grows b m ∧ Observed b m

/-- The counters grow up to the final retirement, which changes neither
the store nor the trace. Keep the cut so both bounds remain available. -/
def Finished (b m : Machine P) : Prop :=
  Valid b ∧ Valid m ∧ (Grows b m ∨ ∃ (v : Machine P) (g : GuardAttempt P),
    Progress b v ∧ m.counts = (g.retire v).counts ∧ m.store = v.store ∧ m.trace = v.trace) ∧
    Observed b m

theorem Finished.valid (h : Finished b m) : Valid m := h.2.1

theorem Progress.doneStep (h : Progress b m) : Finished b m :=
  ⟨h.1, h.2.1, .inl h.2.2.1, h.2.2.2⟩

theorem Progress.base (h : Progress b m) : Valid b := h.1

theorem Progress.valid (h : Progress b m) : Valid m := h.2.1

theorem Progress.grows (h : Progress b m) : Grows b m := h.2.2.1

theorem Progress.recorded (h : Progress b m) : m.record = true := h.2.1.1

theorem Progress.roots (h : Progress b m) : RootsExist m.store := h.2.1.2.1

theorem Progress.bounds (h : Progress b m) : Bounds m.store.acts m.counts := h.2.1.2.2

theorem entry (h : Valid m) : Progress m m :=
  ⟨h, h, Grows.refl m, [], by simp, fun _ _ _ _ => rfl⟩

/-- Each segment contributes its own events. Only the recorded writes of
this segment have to account for its changes to the store. -/
theorem Progress.advance (h : Progress b m) {n : Machine P} (new : List Event)
    (valid : Valid n) (grows : Grows m n) (trace : n.trace.toList = m.trace.toList ++ new)
    (frame : ∀ p, b.store.rootExists p.root = true → n.store.rootExists p.root = true →
      Uncovered (new.map Event.kind) p →
        m.store.rootExists p.root = true ∧ m.store.observe p = n.store.observe p) :
    Progress b n := by
  obtain ⟨base, _, grew, es, tr, prev⟩ := h
  refine ⟨base, valid, grew.trans grows, es ++ new, by rw [trace, tr, List.append_assoc], ?_⟩
  intro p first last away
  rw [List.map_append] at away
  obtain ⟨mid, agree⟩ := frame p first last fun a ha hw => away a (List.mem_append_right _ ha) hw
  exact (prev p first mid fun a ha hw => away a (List.mem_append_left _ ha) hw).trans agree

/-- A change of fields the invariant does not read. -/
theorem Progress.keep (h : Progress b m) {n : Machine P} (hr : n.record = m.record)
    (hs : n.store = m.store) (ho : n.origins = m.origins) (ht : n.trace = m.trace) :
    Progress b n := by
  have hc := counts_of_origins ho
  refine h.advance [] ⟨hr.trans h.recorded, ?_, ?_⟩ (Grows.of_counts hc)
    (by rw [ht, List.append_nil]) ?_
  · rw [hs]
    exact h.roots
  · rw [hs, hc]
    exact h.bounds
  · intro p _ last _
    rw [hs] at last ⊢
    exact ⟨last, rfl⟩

theorem Progress.strand (h : Progress b m) (x : Strand P) : Progress b (m.setStrand x) := h

/-- A step keeps the observation of a place none of its writes covers and
whose binding's activation neither begins nor ends (the second part of
`MemberJoinPaths`). -/
theorem Finished.observes (h : Finished b m)
    (uncovered : ∀ e ∈ stepEvents b m, ∀ a, e.kind = .access a → a.writes = true →
      a.place.covers p = false)
    (acts : ∀ act name, p.root = .binding act name → (act ∈ b.store.acts ↔ act ∈ m.store.acts)) :
    b.store.observe p = m.store.observe p := by
  obtain ⟨hb, hm, _, es, trace, frame⟩ := h
  have ex : b.store.rootExists p.root = m.store.rootExists p.root := by
    cases e : p.root with
    | binding a name => simp [Store.rootExists, acts a name e]
    | _ => rfl
  have events : stepEvents b m = es := by
    unfold stepEvents
    rw [trace, show b.trace.size = b.trace.toList.length by simp, List.drop_left]
  by_cases root : b.store.rootExists p.root = true
  · apply frame p root (ex ▸ root)
    intro a ha hw
    obtain ⟨e, he, hk⟩ := List.mem_map.mp ha
    exact uncovered e (by rw [events]; exact he) a hk hw
  · exact agrees_observe (by_root ex ((missing hb.2.1 root).trans
      (missing hm.2.1 (fun ht => root (ex.trans ht))).symm))

/-- Outside the footprint no write covers a place under `p`, so every
observation there is kept, and they give agreement. -/
theorem Finished.finish (h : Finished b m) (out : ¬ InFootprint b m p) :
    PlaceAgrees b.store m.store p := by
  apply observe_agrees
  intro q hq
  have hr : q.root = p.root := (ov_covers_iff.mp hq).1
  apply h.observes
  · intro e he a hk hw
    cases ho : a.place.overlaps p with
    | true => exact (out (.inl ⟨e, he, a, hk, hw, ho⟩)).elim
    | false =>
      have apart := ov_apart_of_covers ho (ov_covers_refl _) hq
      cases hc : a.place.covers q with
      | false => rfl
      | true => simp [Place.overlaps, hc] at apart
  · intro act name e
    exact Classical.byContradiction fun hn => out (.inr ⟨act, name, hr.symm.trans e, hn⟩)

theorem Progress.observes (h : Progress b m)
    (uncovered : ∀ e ∈ stepEvents b m, ∀ a, e.kind = .access a → a.writes = true →
      a.place.covers p = false)
    (acts : ∀ act name, p.root = .binding act name → (act ∈ b.store.acts ↔ act ∈ m.store.acts)) :
    b.store.observe p = m.store.observe p :=
  h.doneStep.observes uncovered acts

theorem Progress.finish (h : Progress b m) (out : ¬ InFootprint b m p) :
    PlaceAgrees b.store m.store p :=
  h.doneStep.finish out

theorem emit_trace (m : Machine P) (y : StrandId) (ks : List EvKind) (hr : m.record = true) :
    (m.emit y ks).trace.toList =
      m.trace.toList ++ ks.map fun k => ({ strand := y, kind := k, origin := m.originOf y } : Event) := by
  unfold Machine.emit
  simp [hr]

theorem Progress.written (h : Progress b m) (id : StrandId) (ks : List EvKind)
    (roots : RootsExist t) (acts : t.acts = m.store.acts)
    (frame : ∀ p, Uncovered ks p → m.store.observe p = t.observe p) :
    Progress b (({ m with store := t } : Machine P).emit id ks) := by
  have recOn : ({ m with store := t } : Machine P).record = true := h.recorded
  have hc : (({ m with store := t } : Machine P).emit id ks).counts = m.counts :=
    counts_of_origins (Machine.emit_origins _ _ _)
  refine h.advance _ ⟨(Machine.emit_record _ _ _).trans recOn, ?_, ?_⟩ (Grows.of_counts hc)
    (emit_trace _ id ks recOn) ?_
  · rw [Machine.emit_store]
    exact roots
  · rw [Machine.emit_store, hc]
    change Bounds t.acts m.counts
    rw [acts]
    exact h.bounds
  · intro p _ last away
    rw [Machine.emit_store] at last ⊢
    have old : m.store.rootExists p.root = true := by
      change t.rootExists p.root = true at last
      cases hr : p.root <;> simp [Store.rootExists, hr, acts] at last ⊢ <;> assumption
    refine ⟨old, frame p ?_⟩
    simpa [List.map_map, Function.comp_def] using away

theorem Progress.emit (h : Progress b m) (id : StrandId) (ks : List EvKind) :
    Progress b (m.emit id ks) :=
  h.written id ks h.roots rfl (fun _ _ => rfl)

theorem Progress.put (h : Progress b m) (id : StrandId) (ks : List EvKind)
    {a : Access} (hp : m.store.put a.place w = some t) (roots : RootsExist t)
    (ha : EvKind.access a ∈ ks) (hw : a.writes = true) :
    Progress b (({ m with store := t } : Machine P).emit id ks) :=
  h.written id ks roots (put_acts hp) fun _ away => put_observe hp (away a ha hw)

theorem write_mem (a : Access) (p : Place) (v : Held) :
    EvKind.access a ∈ EvKind.ofWrite a p v := by
  unfold EvKind.ofWrite RowEvent.ofWrite
  split <;> exact List.mem_cons_self

theorem Progress.lifecycle (h : Progress b m) {id : StrandId} {hs : List ObjId} {v : Held}
    (ok : lifecycleWrite m id hs p v = .ok n) : Progress b n := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t hd hp
    cases ok
    exact h.put id _ (a := { kind := .write, place := p }) hp
      (h.roots.of_access hd hp) (write_mem _ _ _) rfl
  · cases ok

theorem Progress.claims (h : Progress b m) (as : List Access) : Progress b (m.noteClaims as) :=
  h.keep (Machine.noteClaims_record _ _) (Machine.noteClaims_store _ _)
    (Machine.noteClaims_origins _ _) (trace_note _ _)

theorem rowFrame {r : StrandReach} {start : Row P} {es : List RowEvent} {ctl : Control P}
    (ok : execRow r start s [] = .ok t es ctl) :
    t.acts = s.acts ∧ ∀ p, Uncovered (es.map RowEvent.toEvKind) p → s.observe p = t.observe p := by
  refine execRow_induction _ _ _ _ _ _ ok (fun u acc => u.acts = s.acts ∧
    ∀ p, Uncovered (acc.map RowEvent.toEvKind) p → s.observe p = u.observe p)
    ⟨rfl, fun _ _ => rfl⟩ ?_
  intro instr u acc a added next v _ step _ ih
  suffices move : v.acts = u.acts ∧
      ∀ p, Uncovered (added.map RowEvent.toEvKind) p → u.observe p = v.observe p by
    refine ⟨move.1.trans ih.1, fun p away => ?_⟩
    rw [List.map_append] at away
    exact (ih.2 p fun x hx => away x (List.mem_append_left _ hx)).trans
      (move.2 p fun x hx => away x (List.mem_append_right _ hx))
  cases step with
  | read => exact ⟨rfl, fun _ _ => rfl⟩
  | consume ha _ _ hp =>
    subst a
    exact ⟨put_acts hp, fun _ away => put_observe hp (away _ List.mem_cons_self rfl)⟩
  | write ha _ hp =>
    subst a
    exact ⟨put_acts hp, fun _ away => put_observe hp (away _ (write_mem _ _ _) rfl)⟩
  | @claim _ _ _ _ _ _ value _ ha _ _ _ hp =>
    subst a
    cases value with
    | none => cases hp; exact ⟨rfl, fun _ _ => rfl⟩
    | some _ =>
      exact ⟨put_acts hp, fun _ away => put_observe hp (away _ List.mem_cons_self rfl)⟩

theorem Progress.row {stamp : WindowStamp} (h : Progress m m) {r : StrandReach} {code : Row P} {evs : List RowEvent}
    {ctl : Control P} (y : StrandId) (exec : execRow r code m.store [] = .ok t evs ctl) :
    Progress m ((({ m with store := t } : Machine P).emit y (stamp.kinds evs)).noteClaims
      (RowEvent.accesses evs)) := by
  obtain ⟨acts, frame⟩ := rowFrame exec
  exact (h.written y _ (h.roots.row exec) acts fun p away =>
    frame p fun a ha => away (stamp.access a) (stamp.of_raw ha)).claims _

/-! ## Beginning and ending activations -/

variable {o : StrandId} {a : ActId}

theorem counts_eq (m : Machine P) (o : StrandId) (c : Counts) :
    (m.setCounts o c).counts o = c := by
  simp [Machine.setCounts, Machine.counts]

theorem counts_ne (m : Machine P) {i o : StrandId} (c : Counts) (hne : i ≠ o) :
    (m.setCounts o c).counts i = m.counts i := by
  have keep := own_find?_filter_of_keeps (fun x : StrandId × Counts => x.1 != o)
    (fun x => x.1 == i) (fun x hx => by simp [beq_iff_eq.mp hx, hne]) m.origins
  have miss : (o == i) = false := by simp [Ne.symm hne]
  simp only [Machine.setCounts, Machine.counts, List.find?_cons, miss, keep]

theorem larger (m : Machine P) (o : StrandId) (c : Counts)
    (ha : (m.counts o).acts ≤ c.acts) (hs : (m.counts o).started ≤ c.started) (i : StrandId) :
    (m.counts i).acts ≤ ((m.setCounts o c).counts i).acts ∧
    (m.counts i).started ≤ ((m.setCounts o c).counts i).started := by
  by_cases eq : i = o
  · subst i; rw [counts_eq]; exact ⟨ha, hs⟩
  · rw [counts_ne _ _ eq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem Bounds.increase {acts : List ActId} {f g : StrandId → Counts} (h : Bounds acts f)
    (le : ∀ i, (f i).acts ≤ (g i).acts ∧ (f i).started ≤ (g i).started) :
    Bounds acts g :=
  ⟨fun i => Nat.lt_of_lt_of_le (h.pos i) (le i).1,
    fun x hx => Nat.lt_of_lt_of_le (h.number x hx) (le x.1).1,
    fun i k hx => Nat.lt_of_lt_of_le (h.child i k hx) (le i).2⟩

theorem Progress.count (h : Progress b m) {o : StrandId} {c : Counts}
    (ha : (m.counts o).acts ≤ c.acts) (hs : (m.counts o).started ≤ c.started) :
    Progress b (m.setCounts o c) := by
  have le := larger m o c ha hs
  refine h.advance [] ⟨h.recorded, h.roots, h.bounds.increase le⟩ le (List.append_nil _).symm ?_
  intro p _ last _
  exact ⟨last, rfl⟩

theorem Progress.countFrom (h : Progress b n) (eq : n.origins = m.origins) {o : StrandId} {d : Counts}
    (ha : (m.counts o).acts = d.acts) (hs : (m.counts o).started = d.started) :
    Progress b (n.setCounts o d) := by
  have sameCounts : n.counts o = m.counts o := by simp only [Machine.counts, eq]
  exact h.count (Nat.le_of_eq (by rw [sameCounts]; exact ha))
    (Nat.le_of_eq (by rw [sameCounts]; exact hs))

theorem bind_acts (s : Store) (a : ActId) (args : List (String × Held)) :
    (bindArgs s a args).acts = a :: s.acts := by
  suffices ∀ t : Store, (args.foldl (fun x nv => x.setRoot (.binding a nv.1) (some nv.2)) t).acts =
      t.acts from this (s.beginActivation a)
  induction args with
  | nil => exact fun _ => rfl
  | cons _ _ ih => intro t; exact ih _

theorem bind_root (s : Store) (a : ActId) (args : List (String × Held)) (r : Root)
    (ne : ∀ x, r ≠ .binding a x) : (bindArgs s a args).root? r = s.root? r := by
  suffices ∀ t : Store, (args.foldl (fun x nv => x.setRoot (.binding a nv.1) (some nv.2)) t).root? r =
      t.root? r from this (s.beginActivation a)
  induction args with
  | nil => exact fun _ => rfl
  | cons nv _ ih =>
    intro t
    rw [List.foldl_cons, ih, Store.root?_setRoot_other _ _ (ne nv.1)]

theorem fresh_call (hb : Valid b) (g : Grows b m) (o : StrandId) :
    (o, (m.counts o).acts) ∉ b.store.acts := fun ha =>
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hb.2.2.number _ ha) (g o).1)

theorem fresh_child (hb : Valid b) (g : Grows b m) (o : StrandId) :
    (o ++ [(m.counts o).started], 0) ∉ b.store.acts := fun ha =>
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hb.2.2.child o _ ha) (g o).2)

theorem bounds_call (hv : Valid m) (o : StrandId) :
    Bounds ((o, (m.counts o).acts) :: m.store.acts)
      (m.setCounts o { m.counts o with acts := (m.counts o).acts + 1 }).counts := by
  have bd := hv.2.2
  have old := bd.increase (larger m o { m.counts o with acts := (m.counts o).acts + 1 }
    (Nat.le_succ _) (Nat.le_refl _))
  refine ⟨old.pos, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [counts_eq]; exact Nat.lt_succ_self _
    · exact old.number x hx
  · intro i k hx
    rcases List.mem_cons.mp hx with eq | hx
    · exact (Nat.ne_of_gt (bd.pos o) (congrArg Prod.snd eq).symm).elim
    · exact old.child _ _ hx

theorem bounds_child (hv : Valid m) (o : StrandId) :
    Bounds ((o ++ [(m.counts o).started], 0) :: m.store.acts)
      (m.setCounts o { m.counts o with started := (m.counts o).started + 1 }).counts := by
  have bd := hv.2.2
  have old := bd.increase (larger m o { m.counts o with started := (m.counts o).started + 1 }
    (Nat.le_refl _) (Nat.le_succ _))
  refine ⟨old.pos, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact old.pos _
    · exact old.number x hx
  · intro i k hx
    rcases List.mem_cons.mp hx with eq | hx
    · have rev : k :: i.reverse = (m.counts o).started :: o.reverse := by
        simpa using congrArg List.reverse (congrArg Prod.fst eq)
      obtain ⟨hk, hi⟩ := List.cons.inj rev
      have io : i = o := by simpa using congrArg List.reverse hi
      rw [io, hk, counts_eq]
      exact Nat.lt_succ_self _
    · exact old.child _ _ hx

/-- Binding a fresh activation and advancing its counter. Each root live
at both ends of the step was live before the binding, since the new
activation is absent on entry. -/
theorem Progress.bindCount (h : Progress b m) {Z : Machine P} (a : ActId) {o : StrandId} {d : Counts}
    (hst : ∃ args, Z.store = bindArgs m.store a args) (hr : Z.record = m.record)
    (ho : Z.origins = m.origins) (ht : ∃ new : List Event, Z.trace.toList = m.trace.toList ++ new)
    (fresh : a ∉ b.store.acts) (ha : (m.counts o).acts ≤ d.acts) (hs : (m.counts o).started ≤ d.started)
    (bound : Bounds (a :: m.store.acts) (m.setCounts o d).counts) :
    Progress b (Z.setCounts o d) := by
  obtain ⟨args, hst⟩ := hst
  obtain ⟨new, ht⟩ := ht
  have counts : (Z.setCounts o d).counts = (m.setCounts o d).counts :=
    counts_of_origins (by simp only [Machine.setCounts, ho])
  have acts : Z.store.acts = a :: m.store.acts := by rw [hst, bind_acts]
  have grows : Grows m (Z.setCounts o d) := by
    intro i
    rw [counts]
    exact larger m o d ha hs i
  refine h.advance new ⟨hr.trans h.recorded, ?_, ?_⟩ grows ht ?_
  · show RootsExist Z.store
    rw [hst]
    exact h.roots.bind a args
  · show Bounds Z.store.acts (Z.setCounts o d).counts
    rw [acts, counts]
    exact bound
  · rintro ⟨r, l⟩ first last _
    change Z.store.rootExists r = true at last
    change b.store.rootExists r = true at first
    show m.store.rootExists r = true ∧ m.store.observe ⟨r, l⟩ = Z.store.observe ⟨r, l⟩
    rw [hst] at last ⊢
    have ne : ∀ x, r ≠ .binding a x := by
      rintro x rfl
      exact fresh (by simpa [Store.rootExists] using first)
    have old : m.store.rootExists r = true := by
      cases r with
      | binding act x =>
        have hn : act ∈ (bindArgs m.store a args).acts := by simpa [Store.rootExists] using last
        rw [bind_acts] at hn
        rcases List.mem_cons.mp hn with eq | hm
        · exact (ne x (by rw [eq])).elim
        · simpa [Store.rootExists] using hm
      | _ => rfl
    exact ⟨old, agrees_observe (by_root (old.trans last.symm) (bind_root _ _ _ _ ne).symm)⟩

/-- A call or a tail transfer binds the next activation of its origin. -/
theorem Progress.callAct (h : Progress b m) {Z : Machine P} {o : StrandId}
    (hst : ∃ args, Z.store = bindArgs m.store (o, (m.counts o).acts) args) (hr : Z.record = m.record)
    (ho : Z.origins = m.origins) (ht : ∃ new : List Event, Z.trace.toList = m.trace.toList ++ new) :
    Progress b (Z.setCounts o { m.counts o with acts := (m.counts o).acts + 1 }) :=
  h.bindCount _ hst hr ho ht (fresh_call h.base h.grows o) (Nat.le_succ _) (Nat.le_refl _)
    (bounds_call h.valid o)

/-- A start or a member binds activation zero of a new origin. -/
theorem Progress.child (h : Progress b m) {Z : Machine P} {o : StrandId}
    (hst : ∃ args, Z.store = bindArgs m.store (o ++ [(m.counts o).started], 0) args)
    (hr : Z.record = m.record) (ho : Z.origins = m.origins) (ht : Z.trace = m.trace) :
    Progress b (Z.setCounts o { m.counts o with started := (m.counts o).started + 1 }) :=
  h.bindCount _ hst hr ho ⟨[], by rw [ht, List.append_nil]⟩ (fresh_child h.base h.grows o)
    (Nat.le_refl _) (Nat.le_succ _) (bounds_child h.valid o)

theorem Progress.dropStore (h : Progress b m) (a : ActId) :
    Progress b { m with store := m.store.dropActivation a } := by
  refine h.advance [] ⟨h.recorded, h.roots.drop a, h.bounds.pos, ?_, ?_⟩ (Grows.refl m)
    (List.append_nil _).symm ?_
  · exact fun x hx => h.bounds.number x (List.mem_filter.mp hx).1
  · exact fun i k hx => h.bounds.child i k (List.mem_filter.mp hx).1
  intro p _ last _
  change (m.store.dropActivation a).rootExists p.root = true at last
  have old : m.store.rootExists p.root = true := by
    cases hr : p.root with
    | binding act x =>
      simp [hr, Store.dropActivation, Store.rootExists] at last
      simpa [Store.rootExists] using last.1
    | _ => rfl
  refine ⟨old, agrees_observe (by_root (old.trans last.symm) ?_)⟩
  let keep := fun x : Root × Held => match x.1 with
    | .binding i _ => i != a
    | _ => true
  have ok : ∀ x : Root × Held, x.1 == p.root → keep x = true := by
    rintro ⟨r, v⟩ eq
    have e : r = p.root := beq_iff_eq.mp eq
    subst r
    cases hr : p.root <;> simp [keep]
    simp [hr, Store.dropActivation, Store.rootExists] at last
    exact last.2
  change m.store.root? p.root =
    ((m.store.roots.filter keep).find? (·.1 == p.root)).map (·.2)
  rw [own_find?_filter_of_keeps _ _ ok]
  rfl

theorem Progress.drop (h : Progress b m) (a : ActId) : Progress b (m.dropActivation a) :=
  (h.dropStore a).keep rfl rfl rfl rfl

/-! ## Lifecycle and object events -/

variable {id : StrandId} {obj : ObjId} {pend : List Pending} {holding : List ObjId}
  {receiver : Option Place} {walk : Owned → List ObjId}

theorem Progress.handle (h : Progress b m) (ok : endHandle m id obj receiver = .ok (n, pend)) :
    Progress b n := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals cases ok
  all_goals apply Progress.emit; exact h

theorem Progress.handles (h : Progress b m) {os : List ObjId}
    (ok : endHandles m id os = .ok (n, pend)) : Progress b n := by
  induction os generalizing m n pend with
  | nil => cases ok; exact h
  | cons o os ih =>
    unfold endHandles at ok
    split at ok
    · cases ok
    · rename_i m₁ p h₁
      split at ok
      · cases ok
      · rename_i m₂ q h₂
        cases ok
        exact ih (h.handle h₁) h₂

theorem Progress.complete (h : Progress b m) {os : List ObjId}
    (ok : completeStatement m id os = .ok (n, pend)) : Progress b n := by
  induction os generalizing m n pend with
  | nil => cases ok; exact h
  | cons o os ih =>
    unfold completeStatement at ok
    split at ok
    · cases ok
    · rename_i m₁ p h₁
      split at ok
      · cases ok
      · rename_i m₂ q h₂
        cases ok
        exact ih ((h.emit id [.atomicEnd o]).handle h₁) h₂

theorem Progress.beginAtomic (h : Progress b m) (ok : beginStatement m id obj = .ok n) :
    Progress b n := by
  simp only [beginStatement] at ok
  repeat' split at ok
  all_goals cases ok
  apply Progress.emit; exact h

theorem Progress.shareObj (h : Progress b m) (ok : share m id holding obj p = .ok n) :
    Progress b n := by
  simp only [share] at ok
  split at ok
  · split at ok
    · apply Progress.lifecycle _ ok
      apply Progress.emit; exact h
    · cases ok
  · cases ok

theorem Progress.closeObj (h : Progress b m) (ok : close m id holding p q = .ok (n, pend)) :
    Progress b n := by
  simp only [close] at ok
  split at ok
  · rename_i o t hd _ _ hp
    apply Progress.handle _ ok
    let a : Access := { kind := .consume, place := p }
    exact h.put id [.access a, .close o] (a := a) hp (h.roots.of_access hd hp)
      List.mem_cons_self rfl
  · cases ok
  · cases ok

theorem Progress.releasePlace (h : Progress b m) (ok : release walk m id p = .ok (n, pend)) :
    Progress b n := by
  unfold release at ok
  split at ok
  · rename_i v t hg hp
    have hr : m.store.rootExists p.root = true := by
      cases he : m.store.root? p.root with
      | some x => exact h.roots _ _ (ov_root?_mem he)
      | none => cases ht : p.path <;> simp [Store.get?, ht, he] at hg
    let a : Access := { kind := .consume, place := p }
    have ht := h.put id [.access a] (a := a) hp (h.roots.put hr hp) List.mem_cons_self rfl
    split at ok
    · cases ok; exact ht
    · cases ok; exact ht
    · split at ok
      · exact ht.handles ok
      · apply Progress.handles _ ok
        apply Progress.emit ht
  · cases ok

theorem Progress.life (h : Progress b m) (ok : endOfLife m id obj receiver = .ok (n, pend)) :
    Progress b n := by
  simp only [endOfLife] at ok
  split at ok
  · cases ok
  · rename_i ob hob
    split at ok
    · cases ok
    · cases receiver with
      | none =>
        simp only [Option.isSome_none] at ok
        split at ok
        · cases ok; apply Progress.emit; exact h
        · cases ok
      | some r =>
        let x := (m.setObj obj { ob with live := false }).emit id [.endOfLife obj true]
        have hx : Progress b x := by unfold x; apply Progress.emit; exact h
        let root : Place := ⟨ob.kind.root obj, []⟩
        simp only [Option.isSome_some] at ok
        split at ok
        · cases ok
        · rename_i ex
          split at ok
          · cases ok
          · split at ok
            · cases ok
            · rename_i t hp
              cases ok
              have present : x.store.placeExists r = true := by simpa using ex
              simp [Store.placeExists] at present
              have roots := hx.roots.put_after_removal present.1.1 hp
              apply hx.written id _ roots
              · rw [put_acts hp]; rfl
              · intro p away
                let a : Access := { kind := .consume, place := root }
                let d : Access := { kind := .write, place := r }
                exact (put_observe (Store.put_root x.store root.root none)
                  (away a List.mem_cons_self rfl)).trans
                  (put_observe hp (away d (by simp [d]) rfl))

theorem lifecycle_origins {v : Held} (ok : lifecycleWrite m id holding p v = .ok n) :
    n.origins = m.origins := by
  simp only [lifecycleWrite] at ok
  split at ok
  · cases ok; rw [Machine.emit_origins]
  · cases ok

theorem Progress.createObj (h : Progress b m) {kind : ObjKind} {v : Owned}
    (ok : create m id holding obj kind walk v p = .ok n) :
    Progress b n ∧ n.origins = m.origins := by
  unfold create at ok
  constructor
  · apply Progress.lifecycle _ ok
    let root : Place := ⟨kind.root obj, []⟩
    let a : Access := { kind := .write, place := root }
    let y : Machine P := { m with
      objects := m.objects ++ [(obj, { kind, handles := 1 })]
      walks := m.walks ++ [(obj, walk)] }
    have hy : Progress b y := h
    exact hy.put id [.create obj, .access a] (a := a)
      (Store.put_root m.store root.root (some (.owned v)))
      (h.roots.set (fun _ _ => by cases kind <;> rfl)) (by simp) rfl
  · rw [lifecycle_origins ok, Machine.emit_origins]

/-! ## Both choices at an overlap site and the writes at a join -/

theorem Progress.launch (h : Progress b m) (y o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (k : Nat) (entries : List (P × List (String × Held))) :
    Progress b (startMembers m y o site cells r k entries).1 := by
  induction entries generalizing m k with
  | nil => exact h
  | cons e rest ih =>
    obtain ⟨point, args⟩ := e
    rw [startMembers_cons]
    apply ih
    apply Progress.emit
    refine h.child ?_ ?_ ?_ ?_
    · exact ⟨_, rfl⟩
    all_goals rfl

theorem Progress.inOrder (h : Progress b m) (o : StrandId) (site k : Nat)
    (entries : List (P × List (String × Held))) :
    Progress b (inOrderMembers m o site k entries).1 := by
  induction entries generalizing m k with
  | nil => exact h
  | cons e rest ih =>
    obtain ⟨point, args⟩ := e
    rw [inOrderMembers_cons]
    apply ih
    refine h.child ?_ ?_ ?_ ?_
    · exact ⟨_, rfl⟩
    all_goals rfl

variable {reach : StrandReach} {acts : List ActId}

theorem Progress.reduce (h : Progress b m) {c : CellPart}
    (ok : reduceCell m id reach acts c = .ok n) : Progress b n := by
  simp only [reduceCell] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | (apply Progress.lifecycle _ ok; apply Progress.emit h)
    | (cases ok; apply Progress.emit h)

theorem Progress.reductions (h : Progress b m) {i : Nat} {cells : List Cell}
    (ok : reduceCells m id reach acts i cells = .ok n) : Progress b n :=
  reduceCells_keeps (R := Progress b) ok (fun ks _ => h.emit id ks) (fun _ _ _ _ g first => g.reduce first)

theorem Progress.results (h : Progress b m) {ids : List StrandId}
    (ok : joinResults m id reach ids = .ok n) : Progress b n := by
  induction ids generalizing m with
  | nil => cases ok; exact h
  | cons i ids ih =>
    simp only [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact ih h ok
      | (rename_i hw; exact ih (h.lifecycle hw) ok)

/-! ## A whole step of any source -/

/-- The host's production marks the events it appended. Their kinds stay. -/
theorem Progress.mark (h : Progress b m) : Progress b (m.markHost b.trace.size) := by
  obtain ⟨hb, hm, grew, es, tr, prev⟩ := h
  refine ⟨hb, hm, grew, es.map fun e => { e with byHost := true }, Machine.markHost_append tr, ?_⟩
  intro p first last away
  apply prev p first last
  simpa [List.map_map, Function.comp_def] using away

/-- The host's termination appends its event and changes no store. -/
theorem Progress.hostEnded (h : Progress b m) (v : Held) :
    Progress b { m with ended := some [v], endedByHost := true,
                        trace := if m.record then m.trace.push
                          { strand := [], kind := .hostTermination v, origin := [], byHost := true }
                          else m.trace } := by
  refine h.advance [{ strand := [], kind := .hostTermination v, origin := [], byHost := true }]
    h.valid (Grows.refl m) ?_ ?_
  · show (if m.record then m.trace.push _ else m.trace).toList = _
    rw [ite_eq_left h.recorded, Array.toList_push]
  · intro p _ last _
    exact ⟨last, rfl⟩

variable {C : Type} [Code C P] {c : C} {env : Env} {st : Strand P} {effects : List Effect}

theorem Progress.pending (h : Progress m m) {owed : Pending}
    (ok : pendingStep m st owed = .next n effects) : Progress m n := by
  cases owed <;> simp only [pendingStep] at ok <;> split at ok
  all_goals first
    | (cases ok; done)
    | (rename_i hr; cases ok; exact (h.releasePlace hr).strand _)
    | (rename_i he; cases ok; exact (h.life he).strand _)
    | (cases ok; apply Progress.strand; apply Progress.drop; exact h.emit _ _)

theorem Progress.retire (h : Progress b m) {g : GuardAttempt P} {s : StrandId}
    (ready : g.canRetire m s = true) (t : Strand P) :
    Finished b ((g.retire m).setStrand t) := by
  refine ⟨h.base, ⟨h.recorded, h.roots, ?_⟩, .inr ⟨m, g, h, rfl, rfl, rfl⟩, h.2.2.2⟩
  change Bounds m.store.acts (g.retire m).counts
  simp only [GuardAttempt.canRetire, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ready
  have outside : ∀ a ∈ m.store.acts, g.localAct a = false := by
    intro a mem
    cases hit : g.localAct a with
    | false => rfl
    | true =>
      have bad : m.store.acts.any g.localAct = true := List.any_eq_true.mpr ⟨a, mem, hit⟩
      rw [ready.1.2] at bad
      contradiction
  constructor
  · intro o
    rw [StepWalk.counts_retire]
    split
    · exact Nat.zero_lt_succ _
    · split
      · exact ready.1.1.1.1.2
      · exact h.bounds.pos o
  · intro a mem
    have safe := outside a mem
    simp only [GuardAttempt.localAct, Bool.or_eq_false_iff] at safe
    rw [StepWalk.counts_retire, safe.1, ite_eq_right (by decide : ¬ false = true)]
    split
    · rename_i same
      simpa [same] using safe.2
    · exact h.bounds.number a mem
  · intro o i mem
    have safe : g.child (o ++ [i]) = false :=
      (Bool.or_eq_false_iff.mp (outside _ mem)).1
    have parent : g.child o = false := by
      cases hit : g.child o with
      | false => rfl
      | true =>
        have bad := StepWalk.child_below hit (List.prefix_append o [i])
        rw [safe] at bad
        contradiction
    rw [StepWalk.counts_retire, parent, ite_eq_right (by decide : ¬ false = true)]
    split
    · subst o
      apply Nat.lt_of_not_ge
      intro bound
      have bad := (StepWalk.child_iff g _).mpr ⟨i, bound, List.prefix_refl (g.origin ++ [i])⟩
      rw [safe] at bad
      contradiction
    · exact h.bounds.child o i mem

theorem Progress.guardReturn (h : Progress b m) {g : GuardAttempt P}
    {order : List StrandId} {eff : List Effect}
    (ok : finishGuard order eff m st g = .next n effects) : Finished b n := by
  unfold finishGuard at ok
  split at ok
  · cases ok
  · rename_i answer reads evaluated
    have cleared : Progress b (({ m with store := m.store.setRoot g.result none } :
        Machine P).emit st.id (g.resultEvents reads)) := by
      refine h.written _ _ (h.roots.set (fun _ eq => by cases eq)) rfl ?_
      intro p away
      have ne : p.root ≠ g.result := by
        intro eq
        have miss := away { kind := .consume, place := ⟨g.result, []⟩ }
          (List.mem_append_right _ List.mem_cons_self) rfl
        have hit : Place.covers ⟨g.result, []⟩ p = true :=
          ov_covers_iff.mpr ⟨eq, ⟨p.path, rfl⟩⟩
        exact Bool.noConfusion (hit.symm.trans miss)
      apply agrees_observe
      apply by_root
      · cases p.root <;> rfl
      · exact (Store.root?_setRoot_other _ _ ne).symm
    simp only [settleGuard] at ok
    split at ok
    · cases ok
      apply Progress.doneStep
      apply Progress.strand
      exact cleared.emit _ _
    · split at ok
      · rename_i ready
        cases ok
        exact cleared.retire ready _
      · cases ok

/-- The invariant is closed under every operation a strand's step composes. -/
theorem stepWalk (c : C) (env : Env) (s : StrandId) : StepWalk c env s (Progress (P := P)) Finished where
  pending := fun h _ ok _ _ _ _ _ _ => (h.pending ok).doneStep
  row := fun h exec _ => h.row _ exec
  set := fun h _ _ _ _ _ _ _ _ => (h.strand _).doneStep
  emit := fun h _ _ => h.emit _ _
  ended := fun h => h.keep rfl rfl rfl rfl
  drop := fun h _ _ => h.drop _
  write := fun h ok _ => h.lifecycle ok
  counts := fun h _ ha hs _ => h.count (Nat.le_of_eq ha.symm) (Nat.le_of_eq hs.symm)
  call := by
    intro a m y o args h _ _
    refine h.callAct ?_ ?_ ?_ ?_
    · exact ⟨args, Machine.emit_store _ _ _⟩
    · exact Machine.emit_record _ _ _
    · exact Machine.emit_origins _ _ _
    · exact ⟨_, emit_trace ({ m with store := bindArgs m.store (o, (m.counts o).acts) args } : Machine P)
        y _ h.recorded⟩
  start := by
    intro a m y o entry args dest walk h _ _ _
    apply Progress.emit
    refine h.child ?_ ?_ ?_ ?_
    · exact ⟨args, rfl⟩
    all_goals rfl
  launch := fun h _ _ => h.launch _ _ _ _ _ _ _
  inOrder := fun h _ _ => h.inOrder _ _ _ _
  create := by
    intro a m n y hs o k w v p h _ ok _ _ _
    obtain ⟨hn, eq⟩ := h.createObj ok
    exact hn.countFrom eq (o := o) (d := { m.counts o with creations := (m.counts o).creations + 1 })
      rfl rfl
  share := fun h ok _ _ => h.shareObj ok
  close := fun h ok _ _ _ _ _ _ _ _ _ _ => ((h.closeObj ok).strand _).doneStep
  begin := fun h ok _ => h.beginAtomic ok
  complete := fun h ok _ _ _ _ _ _ _ _ => ((h.complete ok).strand _).doneStep
  reduce := fun h ok _ => h.reductions ok
  results := fun h ok _ => h.results ok
  guardReturn := fun h _ _ _ _ _ _ _ _ _ _ _ _ _ ok => h.guardReturn ok
  finish := fun h => h.doneStep
  commit := fun h => h
  note := fun h => h.keep rfl rfl rfl rfl

/-- The invariant is closed under what the host's two steps add. -/
theorem hostWalk (s : StrandId) : HostWalk s (Progress (P := P)) where
  mark := fun h => h.mark
  produced := fun _ h _ _ _ => h.strand _
  hostEnded := fun h => h.hostEnded _

theorem step (h : Valid m) {src : StepSource} (ok : stepAt c env m src = some n) : Finished m n :=
  (stepWalk c env src.concerns).source (hostWalk src.concerns) (entry h) ok

theorem started (c : C) : Valid (Machine.start c : Machine P) := by
  refine ⟨rfl, ?_, Machine.start_acts_pos c true, ?_, ?_⟩
  · intro x v hm
    exact Machine.start_rootExists hm
  · intro a ha
    exact (Machine.start_acts ha).2
  · intro o k hk
    have e : o ++ [k] = [] := (Machine.start_acts hk).1
    simp at e

theorem reached (r : Reaches c env (Machine.start c) m) : Valid m :=
  reaches_invariant Valid (started c) (fun _ _ _ _ h ok => (step h ok).2.1) r

/-- One strand's run keeps the machine invariant. -/
theorem alone_valid {y : StrandId} {inside : Machine P → Prop} {w v : Machine P}
    (base : Valid w) (path : StepsAlone c env y inside w v) : Valid v := by
  induction path with
  | refl => exact base
  | step _ _ _ _ first _ ih => exact ih (step (src := .strand y) base first).valid

/-- Along one strand's run, a place keeps its observation where no event of
the run writes at or above it and no step begins or ends its binding's
activation. -/
theorem alone_observe {y : StrandId} {inside : Machine P → Prop} {w v : Machine P} {p : Place}
    (valid : Valid w) (path : StepsAlone c env y inside w v)
    (acts : ∀ a d, StepsAlone c env y inside w a → stepBy c env a y = some d →
      ∀ act name, p.root = .binding act name → (act ∈ a.store.acts ↔ act ∈ d.store.acts))
    (clear : ∀ e ∈ stepEvents w v, ∀ x, e.kind = .access x → x.writes = true →
      x.place.covers p = false) :
    w.store.observe p = v.store.observe p := by
  have frame : ∀ a d, StepsAlone c env y inside a d → StepsAlone c env y inside w a → Valid a →
      ∃ es, d.trace.toList = a.trace.toList ++ es ∧
        ((∀ e ∈ es, ∀ x, e.kind = .access x → x.writes = true → x.place.covers p = false) →
          a.store.observe p = d.store.observe p) := by
    intro a d steps pre good
    induction steps with
    | refl => exact ⟨[], (List.append_nil _).symm, fun _ => rfl⟩
    | step a d e here first _ ih =>
      have progress := step (src := .strand y) good first
      obtain ⟨head, grown, _⟩ := progress.2.2.2
      obtain ⟨tail, last, kept⟩ := ih (pre.trans (.step _ _ _ here first (.refl _))) progress.valid
      refine ⟨head ++ tail, by rw [last, grown, List.append_assoc], ?_⟩
      intro clean
      refine (progress.observes ?_ (acts _ _ pre first)).trans
        (kept fun ev he => clean ev (List.mem_append_right _ he))
      intro ev he x kind hw
      unfold stepEvents at he
      rw [grown, show a.trace.size = a.trace.toList.length by simp, List.drop_left] at he
      exact clean ev (List.mem_append_left _ he) x kind hw
  obtain ⟨es, trace, kept⟩ := frame _ _ path (.refl _) valid
  unfold stepEvents at clear
  rw [trace, show w.trace.size = w.trace.toList.length by simp, List.drop_left] at clear
  exact kept clear

end PlaceFrame

theorem memberPlaceFrame : MemberPlaceFrame := by
  intro C P inst c env u v src p r ok out
  exact (PlaceFrame.step (PlaceFrame.reached r) ok).finish out

/-! ## At a machine of a run -/

section
variable {C P Ty : Type} [Code C P] {R : SeqRun C P Ty} {m : Machine P}

theorem SeqRun.At.placed (h : R.At m) : PlaceFrame.Valid m := by
  refine h.invariant PlaceFrame.Valid (PlaceFrame.started R.code) fun u v src here old goes => ?_
  exact (StepWalk.goes (PlaceFrame.stepWalk R.code R.env src.concerns) (PlaceFrame.hostWalk src.concerns)
    (PlaceFrame.entry old) rfl rfl (here.steps goes) (fun _ act k => k.drop act) fun _ _ _ _ _ _ => ((PlaceFrame.entry old).strand _).doneStep).valid

end

end Kernel
