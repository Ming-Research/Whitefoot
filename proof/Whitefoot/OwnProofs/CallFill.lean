module

public import Whitefoot.OwnProofs.RowKept
public import Whitefoot.StateProof.Basics

/-!
# Filling a saved result place (L4, block F, part 3)

An update leaves exactly its result position exempt. First transport
the old fit through the edit with that exemption still in place. Then
remove the exemption in the resulting value, following the physical
path and restoring the occupied-slot test at its last component.
-/

@[expose] public section


namespace Kernel.CallFill

open RowKept

variable {Ty : Type} {tc : TypeCells Ty} {s u : Store} {rt : Root → Option Ty}
  {q d : Place} {t e : Ty} {i j n : Nat} {l : Path} {ps : List Path}

private theorem same : pathsUnder ((i :: l) :: ps) i = l :: pathsUnder ps i := by
  simp [pathsUnder]

private theorem other (ne : i ≠ j) : pathsUnder ((i :: l) :: ps) j = pathsUnder ps j := by
  simp [pathsUnder, ne]

private theorem free (i : Nat) (l : Path) (ps : List Path) :
    ((i :: l) :: ps).contains [] = ps.contains [] := by
  apply Bool.eq_iff_iff.mpr
  simp

/-- The occupied and vacant cases of a single field. -/
def check (tc : TypeCells Ty) (n : Nat) (t : Ty) (ps : List Path)
    (x : Option (Option Owned)) : Bool :=
  match x with
  | some (some v) => ps.contains [] || fitsF tc n t v ps
  | _ => ps.contains []

/-- It suffices to restore the test at the selected field. Every other
field sees exactly the same relative exemptions. -/
private theorem fields {start : Nat} {fs : List Ty} {xs : Parts}
    (h : partsFitF (fitsF tc n) ((i :: l) :: ps) start fs xs = true)
    (restore : ∀ k a, fs[k]? = some a → start + k = i →
      check tc n a (l :: pathsUnder ps i) (xs.get? k) = true →
      check tc n a (pathsUnder ps i) (xs.get? k) = true) :
    partsFitF (fitsF tc n) ps start fs xs = true := by
  induction fs generalizing start xs with
  | nil => cases xs <;> exact h
  | cons a fs ih =>
    have head : check tc n a (pathsUnder ((i :: l) :: ps) start) (xs.get? 0) = true →
        check tc n a (pathsUnder ps start) (xs.get? 0) = true := by
      by_cases hi : i = start
      · subst start
        rw [same]
        exact restore 0 a rfl rfl
      · rw [other hi]
        exact id
    cases xs with
    | nil => cases h
    | vacant rest | full _ rest =>
      simp only [partsFitF, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih h.2 ?_⟩
      · exact head h.1
      · intro k b hb eq
        exact restore (k + 1) b hb (by omega)

/-- Vacant slots have no element test. Occupancy itself is checked
separately by the window shape. -/
private theorem slots {start : Nat} {xs : Parts}
    (h : slotsFitF (fitsF tc n t) ((i :: l) :: ps) start xs = true)
    (restore : ∀ k, start + k = i →
      check tc n t (l :: pathsUnder ps i) (xs.get? k) = true →
      check tc n t (pathsUnder ps i) (xs.get? k) = true) :
    slotsFitF (fitsF tc n t) ps start xs = true := by
  generalize depth : xs.length = len
  induction len generalizing start xs with
  | zero => cases xs <;> simp [Parts.length, slotsFitF] at depth ⊢
  | succ _ ih =>
    cases xs with
    | nil => rfl
    | vacant rest =>
      exact ih (xs := rest) (start := start + 1) h (fun k eq => restore (k + 1) (by omega)) (Nat.succ.inj depth)
    | full v rest =>
      simp only [slotsFitF, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih h.2 (fun k eq => restore (k + 1) (by omega)) (Nat.succ.inj depth)⟩
      by_cases hi : i = start
      · subst start
        rw [same] at h
        exact restore 0 rfl h.1
      · rw [other hi] at h
        exact h.1

private theorem child_size {xs : Parts} {v : Owned} (get : xs.get? i = some (some v)) :
    v.size < xs.size := by
  induction i generalizing xs with
  | zero =>
    cases xs <;> simp [Parts.get?] at get
    subst v
    simp only [Parts.size]
    omega
  | succ i ih =>
    cases xs <;> simp [Parts.get?] at get
    all_goals
      have := ih get
      simp only [Parts.size]
      omega

theorem descend (address : RowEdit.addressTy tc s rt q = some t)
    (step : RowEdit.route tc s q t l = some e) :
    RowEdit.addressTy tc s rt (q.below l) = some e := by
  obtain ⟨a, ha, route⟩ := Option.bind_eq_some_iff.mp address
  have root : Place.below ⟨q.root, []⟩ q.path = q := by cases q; rfl
  unfold RowEdit.addressTy
  change (rt q.root).bind (fun b => RowEdit.route tc s ⟨q.root, []⟩ b (q.path ++ l)) = some e
  rw [ha, Option.bind_some, RowEdit.route_append route, root]
  exact step

/-- If the result is a slot itself its occupancy follows from the saved
position. For a deeper result the exemption never hid occupancy. -/
private theorem window {hp tag a b c sh st xs rest}
    (get : s.get? q = some (.owned (storage hp tag a b c sh st xs rest)))
    (addr : RowEdit.storageAt tc s rt q = some t) (nk : ¬ tc.keyed t = true)
    (filled : slotFilled tc s rt (q.below (Layout.slots :: j :: l)) = true)
    (present : ∃ v, Parts.get? xs j = some (some v))
    (h : windowShapedExcept tc t (storage hp tag a b c sh st xs rest)
      (fun k => (pathsUnder ((j :: l) :: ps) k).contains []) = true) :
    windowShapedExcept tc t (storage hp tag a b c sh st xs rest)
      (fun k => (pathsUnder ps k).contains []) = true := by
  unfold storage windowShapedExcept at h ⊢
  cases a <;> try contradiction
  cases b <;> try contradiction
  cases c <;> try contradiction
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨h.1, fun k hk => ?_⟩
  have test := h.2 k hk
  by_cases eq : j = k
  · subst k
    rw [same] at test
    cases l with
    | cons i l =>
      rw [free] at test
      exact test
    | nil =>
      obtain ⟨v, hv⟩ := present
      rw [hv]
      apply Bool.or_eq_true_iff.mpr
      right
      have base : (⟨q.root, q.path⟩ : Place) = q := by cases q; rfl
      have word (i : Nat) := ov_get_below get i
      simp only [slotFilled, Place.below, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.reverse_reverse, show (Layout.slots != Layout.slots) = false from rfl, Bool.false_eq_true,
        ↓reduceIte, base, addr] at filled
      simpa [Bool.eq_false_iff.mpr nk, descriptor, wordAt, word, storage, Layout.len, Layout.head, Layout.cap,
        Owned.at?, Parts.get?] using filled
  · rw [other eq] at test
    exact test

theorem below {v : Owned} (get : s.get? q = some (.owned v)) (l : Path) :
    s.get? (q.below l) = (v.at? l).map Held.owned := by
  obtain ⟨root, path⟩ := q
  cases path with
  | nil =>
    have hr : s.root? root = some (.owned v) := get
    cases l <;> simp [Store.get?, Place.below, hr, Owned.at?]
  | cons i path =>
    obtain ⟨a, rootVal, read⟩ := rel_get?_owned get
    simp only [Store.get?, Place.below, rootVal, List.cons_append]
    rw [← List.cons_append, ov_at?_append, read]
    rfl

/-- A physical route to a descendant also checks each parent that a
value-based walk reaches. The walk rules out stopping halfway through
the two components of a slot. -/
private theorem route_prefix {tail : Path} : ∀ (p : Path) {q : Place} {a : Ty},
    walk tc s q a p = some t → RowEdit.route tc s q a (p ++ tail) = some e →
    RowEdit.route tc s q a p = some t
  | [], _, _, short, _ => short
  | i :: is, q, a, short, long => by
    classical
    rw [List.cons_append, RowEdit.route] at long
    rw [RowEdit.route]
    split at long
    · contradiction
    rename_i data
    rw [ite_eq_right data]
    have steps : (tc.primitive a || tc.handle a) = false := Bool.eq_false_iff.mpr data
    cases elem : tc.elem a with
    | none =>
      rw [walk_field elem] at short
      obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp short
      cases hg : s.get? q with
      | none => simp [fieldType, hg] at hb
      | some val =>
        cases val with
        | owned v =>
          simp only [fieldType, steps, Bool.false_eq_true, ↓reduceIte, hg] at hb
          simp only [elem, hg, hb, Option.bind_some] at long ⊢
          exact route_prefix is rest long
        | _ => simp [fieldType, hg] at hb
    | some b =>
      cases is with
      | nil => rw [walk_short elem] at short; contradiction
      | cons j rest =>
        rw [walk_slot elem] at short
        split at short
        · rename_i found
          have eq := found.1
          subst i
          simp only [elem, List.cons_append, beq_self_eq_true, ↓reduceIte] at long ⊢
          exact route_prefix rest short long
        · contradiction

theorem address_prefix [DecidableEq Ty] (root : ∀ k, q.root ≠ .constant k) (here : typedAt tc s rt t q = true)
    (under : q.covers d = true) (there : RowEdit.addressTy tc s rt d = some e) :
    RowEdit.addressTy tc s rt q = some t := by
  obtain ⟨same, tail, path⟩ := ov_covers_iff.mp under
  obtain ⟨a, decl, short⟩ := typed_walk here root (RowEdit.address_some (ov_covers_iff.mp under).1.symm there)
  unfold RowEdit.addressTy at there ⊢
  rw [same, ← path, decl, Option.bind_some] at there
  rw [decl, Option.bind_some]
  exact route_prefix (tail := tail) q.path short there

/-- An address that goes on through a component of a place whose type is no
storage goes through a part of the value there. A map's entries have none. -/
theorem address_part {i : Nat} (addr : RowEdit.addressTy tc s rt q = some t) (el : tc.elem t = none)
    (under : (q.below [i]).covers d = true) (there : RowEdit.addressTy tc s rt d = some e) :
    ∃ v, s.get? q = some (.owned v) ∧ (partTy tc t v i).isSome = true := by
  obtain ⟨same, tail, path⟩ := ov_covers_iff.mp under
  obtain ⟨a, decl, short⟩ := Option.bind_eq_some_iff.mp addr
  have root : Place.below ⟨q.root, []⟩ q.path = q := by cases q; rfl
  unfold RowEdit.addressTy at there
  rw [same, ← path] at there
  change (rt q.root).bind (fun b => RowEdit.route tc s ⟨q.root, []⟩ b ((q.path ++ [i]) ++ tail)) =
    some e at there
  rw [decl, Option.bind_some, List.append_assoc, RowEdit.route_append short, root,
    List.singleton_append, RowEdit.route] at there
  split at there
  · contradiction
  simp only [el] at there
  split at there
  · rename_i v get
    obtain ⟨u, part, _⟩ := Option.bind_eq_some_iff.mp there
    exact ⟨v, get, by simp [part]⟩
  · contradiction

/-- A field step the walk takes is a step of the physical route. -/
private theorem route_field {a : Place} {ty u : Ty} {i : Nat} (he : tc.elem ty = none) (l : Path)
    (hf : fieldType tc s a ty i = some u) :
    RowEdit.route tc s a ty (i :: l) = RowEdit.route tc s (a.below [i]) u l := by
  unfold fieldType at hf
  cases hp : (tc.primitive ty || tc.handle ty) with
  | true =>
    rw [hp] at hf
    simp at hf
  | false =>
    rw [hp] at hf
    cases hg : s.get? a with
    | none => simp [hg] at hf
    | some x =>
      cases x with
      | owned v =>
        simp only [Bool.false_eq_true, ↓reduceIte, hg] at hf
        rw [RowEdit.route, hp]
        simp only [Bool.false_eq_true, ↓reduceIte, he, hg, hf, Option.bind_some]
      | ref _ => simp [hg] at hf
      | range _ _ => simp [hg] at hf

/-- Where the walk types a place, the physical route reaches it with the
same type: both step from no primitive or handle type, and read the same
parents. -/
theorem walk_route : ∀ (l : Path) {a : Place} {ty e : Ty},
    walk tc s a ty l = some e → RowEdit.route tc s a ty l = some e
  | [], _, _, _, h => by simpa [walk, RowEdit.route] using h
  | [i], a, ty, e, h => by
    cases he : tc.elem ty with
    | none =>
      rw [walk_field he] at h
      obtain ⟨u, hf, rest⟩ := Option.bind_eq_some_iff.mp h
      rw [route_field he [] hf]
      simpa [walk, RowEdit.route] using rest
    | some _ =>
      rw [walk_short he] at h
      contradiction
  | i :: j :: rest, a, ty, e, h => by
    cases he : tc.elem ty with
    | none =>
      rw [walk_field he] at h
      obtain ⟨u, hf, deeper⟩ := Option.bind_eq_some_iff.mp h
      rw [route_field he (j :: rest) hf]
      exact walk_route (j :: rest) deeper
    | some e' =>
      rw [walk_slot he] at h
      split at h
      · rename_i yes
        obtain ⟨hi, hp, _⟩ := yes
        subst hi
        rw [RowEdit.route, hp]
        simp only [Bool.false_eq_true, ↓reduceIte, he, beq_self_eq_true]
        exact walk_route rest h
      · contradiction

/-- A typed position at a root that is no constant has its physical address,
of the type the position test gives it: the walk and the route step from the
same types through the same parents. -/
theorem address_of_typed [DecidableEq Ty] (nc : ∀ c, q.root ≠ .constant c) (top : (rt q.root).isSome = true)
    (here : typedAt tc s rt t q = true) : RowEdit.addressTy tc s rt q = some t := by
  obtain ⟨a, decl, short⟩ := typed_walk here nc top
  unfold RowEdit.addressTy
  rw [decl, Option.bind_some]
  exact walk_route q.path short

/-- The same of a position under a binding. -/
theorem typed_address [DecidableEq Ty] {act : ActId} {name : String}
    (root : q.root = .binding act name) (here : typedAt tc s rt t q = true) :
    RowEdit.addressTy tc s rt q = some t :=
  have nc : ∀ c, q.root ≠ .constant c := fun c eq => by rw [root] at eq; cases eq
  address_of_typed nc (RowEdit.typedAt_some nc (by rw [root]; rfl) here) here

/-- A projection of a typed position has its relative type also when
read from the declaration. Only the parent needs to be present. -/
theorem typed_below [DecidableEq Ty] {path : Path} {v : Owned} {u : Ty}
    (here : typedAt tc s rt t q = true) (hg : s.get? q = some (.owned v))
    (part : typeAtPath tc t v path = some u) :
    typedAt tc s rt u (q.below path) = true := by
  have extend (a : Ty) (start : typeUnder tc s a ⟨q.root, []⟩ q = some t) :
      typeUnder tc s a ⟨q.root, []⟩ (q.below path) = some u := by
    rw [RowKept.walk_root] at start
    change typeUnder tc s a ⟨(q.below path).root, []⟩ (q.below path) = some u
    rw [RowKept.walk_root tc s (q.below path)]
    change RowKept.walk tc s ⟨q.root, []⟩ a (q.path ++ path) = some u
    rw [RowKept.walk_suffix path _ start]
    have self : Place.below ⟨q.root, []⟩ q.path = q := by cases q; rfl
    rw [self, RowKept.walk_owned hg, part]
  have declared :
      (match rt q.root with
       | some a => typeUnder tc s a ⟨q.root, []⟩ q == some t
       | none => false) = true →
      (match rt q.root with
       | some a => typeUnder tc s a ⟨q.root, []⟩ (q.below path) == some u
       | none => false) = true := by
    cases rt q.root with
    | none => exact id
    | some a => exact fun ht => beq_iff_eq.mpr (extend a (beq_iff_eq.mp ht))
  have inside :
      (match rt q.root with
       | some a => typeUnder tc s a ⟨q.root, []⟩ q == some t
       | none => true) = true →
      (match rt q.root with
       | some a => typeUnder tc s a ⟨q.root, []⟩ (q.below path) == some u
       | none => true) = true := by
    cases rt q.root with
    | none => exact id
    | some a => exact fun ht => beq_iff_eq.mpr (extend a (beq_iff_eq.mp ht))
  obtain ⟨r, l⟩ := q
  cases r <;> first | rfl | exact declared here | exact inside here

private theorem slot_child {hp tag a b c sh st xs rest w}
    (get : (storage hp tag a b c sh st xs rest).at? (Layout.slots :: j :: l) = some w) :
    ∃ v, Parts.get? xs j = some (some v) ∧ v.at? l = some w := by
  simp only [storage, Layout.slots, Owned.at?, Parts.get?] at get
  split at get
  · exact ⟨_, by assumption, get⟩
  · contradiction

/-- Remove one relative exemption in a value in which the selected
position now holds its checked result. The other exemptions, including
ones above the result, retain their original meaning. -/
private theorem close (n : Nat) {w : Owned} (fit : fitsTy tc e w = true) :
    ∀ {q : Place} {t : Ty} {v : Owned} {l : Path} {ps : List Path},
      s.get? q = some (.owned v) → RowEdit.addressTy tc s rt q = some t →
      walk tc s q t l = some e → slotFilled tc s rt (q.below l) = true →
      v.at? l = some w → v.size < n →
      ((l :: ps).contains [] || fitsF tc n t v (l :: ps)) = true →
      fitsF tc n t v ps = true := by
  induction n with
  | zero => intro q t v l ps _ _ _ _ _ fuel; omega
  | succ n ih =>
    intro q t v l ps get addr ty filled read fuel before
    cases l with
    | nil =>
      have ht : t = e := Option.some.inj ty
      have hv : v = w := Option.some.inj read
      subst t v
      exact fitsF_with_holes tc _ _ _ ps
        (transport tc _ _ [] w w (.inl rfl) fit _ fuel)
    | cons i rest =>
      by_cases exempt : ps.contains [] = true
      · simp only [fitsF, ite_eq_left exempt]
      rw [free] at before
      have h := (Bool.or_eq_true_iff.mp before).resolve_left exempt
      have no : ¬ ((i :: rest) :: ps).contains [] = true := by rwa [free]
      cases v with
      | agg hp tag xs =>
        have size : xs.size ≤ n := by simp only [Owned.size] at fuel; omega
        simp only [fitsF, ite_eq_right no, ite_eq_right exempt, Bool.and_eq_true] at h ⊢
        refine ⟨h.1, ?_⟩
        have data := h.2
        have outer : (tc.primitive t || tc.handle t) = false := by
          have hp := h.1.1
          have hh := h.1.2
          simp only [Bool.not_eq_true'] at hp hh
          simp [hp]
        cases el : tc.elem t with
        | none =>
          rw [walk_field el] at ty
          obtain ⟨a, ha, sub⟩ := Option.bind_eq_some_iff.mp ty
          have part : partTy tc t (.agg hp tag xs) i = some a := by
            simpa only [fieldType, outer, Bool.false_eq_true, ↓reduceIte, get] using ha
          obtain ⟨v, value, lower⟩ : ∃ v, xs.get? i = some (some v) ∧ v.at? rest = some w := by
            rw [Owned.at?] at read
            split at read
            · exact ⟨_, by assumption, read⟩
            · contradiction
          have step : RowEdit.route tc s q t [i] = some a := by
            simp [RowEdit.route, outer, el, get, part]
          have child : s.get? (q.below [i]) = some (.owned v) := by
            simp [ov_get_below get, Owned.at?, value]
          have limit := Nat.lt_of_lt_of_le (child_size value) size
          have restore (fs : List Ty) (atField : fs[i]? = some a)
              (old : partsFitF (fitsF tc n) ((i :: rest) :: ps) 0 fs xs = true) :
              partsFitF (fitsF tc n) ps 0 fs xs = true := by
            apply fields old
            intro k b hb eq
            rw [Nat.zero_add] at eq
            subst k
            obtain rfl := Option.some.inj (hb.symm.trans atField)
            rw [value]
            intro prior
            apply Bool.or_eq_true_iff.mpr
            exact .inr (ih child (descend addr step) sub
              (by simpa [Place.below] using filled) lower limit prior)
          cases hv : tc.variants t with
          | nil =>
            simp only [el, hv] at data ⊢
            by_cases ks : tc.keySet t = true ∧ (tc.fields t).isEmpty = true
            · have none : tc.fields t = [] := by simpa using ks.2
              simp [partTy, hv, none] at part
            rw [ite_eq_right ks] at data ⊢
            exact restore _ (by simpa only [partTy, hv] using part) data
          | cons fs more =>
            cases hh : (fs :: more)[tag]? with
            | none => simp [el, hv, hh] at data
            | some ts =>
              simp only [el, hv, hh, Bool.and_eq_true] at data ⊢
              exact ⟨data.1, restore ts (by simpa [partTy, hv, hh] using part) data.2⟩
        | some a =>
          cases rest with
          | nil => rw [walk_short el] at ty; contradiction
          | cons j suffix =>
            rw [walk_slot el] at ty
            split at ty
            · rename_i yes
              have eq := yes.1
              subst i
              have base : RowEdit.storageAt tc s rt q = some t := by
                simp only [RowEdit.storageAt, addr, Option.bind_some, outer, Bool.false_eq_true,
                  ↓reduceIte, el, Option.map_some]
              have step : RowEdit.route tc s q t [Layout.slots, j] = some a := by
                simp [RowEdit.route, outer, el]
              simp only [el, same] at data ⊢
              by_cases keyed : tc.keyed t = true
              · rw [ite_eq_left keyed] at data ⊢
                obtain ⟨cap, m, rfl⟩ : ∃ cap m, xs = mapParts cap m := by
                  split at data
                  · first | exact ⟨_, _, rfl⟩ | (refine ⟨_, _, ?_⟩; assumption)
                  · contradiction
                simp only [mapParts, Bool.and_eq_true, decide_eq_true_eq] at data ⊢
                refine ⟨data.1, ?_⟩
                obtain ⟨v, value, lower⟩ : ∃ v, m.get j = some v ∧ v.at? suffix = some w := by
                  simp only [mapParts, Layout.slots, Owned.at?, Parts.get?] at read
                  split at read
                  · exact ⟨_, by assumption, read⟩
                  · contradiction
                refine fits_of_find m 0 (Sparse.fits_numbers m 0 data.2) fun k qs hq => ?_
                have old := find_of_fits m 0 data.2 k qs hq
                rw [Nat.zero_add] at old ⊢
                by_cases eq : j = k
                · subst k
                  rw [same] at old
                  have shape : v = .agg false 1 qs ∧ qs ≠ .nil := by
                    cases qs with
                    | nil => simp [Sparse.get, hq, Sparse.unpack] at value
                    | vacant _ | full _ _ =>
                      simp only [Sparse.get, hq, Sparse.unpack, Sparse.fits_numbers m 0 data.2, Sparse.present,
                        Option.some.injEq] at value
                      exact ⟨value.symm, by simp⟩
                  have child : s.get? (q.below [Layout.slots, j]) = some (.owned v) := by
                    simp [below get, mapParts, Layout.slots, Owned.at?, Parts.get?, value]
                  obtain ⟨rfl, present⟩ := shape
                  have limit : (Owned.agg false 1 qs).size < n := by
                    have := find_size m j qs hq
                    simp only [mapParts, Parts.size, Owned.size] at size ⊢
                    omega
                  refine .inr ⟨present, ih child (descend addr step) ty
                    (by simpa [Place.below] using filled) lower limit ?_⟩
                  exact Bool.or_eq_true_iff.mpr (old.imp id And.right)
                · rw [other eq] at old
                  exact old
              rw [ite_eq_right keyed] at data ⊢
              simp only [Bool.and_eq_true] at data ⊢
              have elements := data.2.1
              split at elements
              · rename_i x y z sh st vals tail
                obtain ⟨v, value, lower⟩ := slot_child (hp := hp) (tag := tag) (a := x) (b := y)
                  (c := z) (sh := sh) (st := st) (xs := vals) (rest := tail) read
                have child : s.get? (q.below [Layout.slots, j]) = some (.owned v) := by
                  simp [below get, Layout.slots, Owned.at?, Parts.get?, value]
                refine ⟨window get base keyed filled ⟨v, value⟩ data.1, ?_, data.2.2⟩
                apply slots elements
                intro k eq
                rw [Nat.zero_add] at eq
                subst k
                rw [value]
                intro prior
                have limit : v.size < n := by
                  have := child_size value
                  simp only [Parts.size, Owned.size] at size
                  omega
                apply Bool.or_eq_true_iff.mpr
                exact .inr (ih child (descend addr step) ty
                  (by simpa [Place.below] using filled) lower limit prior)
              · contradiction
            · contradiction
      | keyed _ =>
        simp only [fitsF, ite_eq_right no, Bool.false_eq_true] at h
      | _ => cases read

/-- The edit at a pending slot changes no descriptor word of its
parent. The test also agrees when the suffix only resembles a slot. -/
theorem slot_eq (edit : Edit s u d) :
    slotFilled tc u rt d = slotFilled tc s rt d := by
  rcases edit with rfl | ⟨w, put⟩
  · rfl
  unfold slotFilled
  cases path : d.path.reverse with
  | nil => rfl
  | cons j rest =>
    cases rest with
    | nil => rfl
    | cons k tail =>
      by_cases hk : k = Layout.slots
      · subst k
        let base : Place := ⟨d.root, tail.reverse⟩
        have shape : d = base.below [Layout.slots, j] := by
          have rev := congrArg List.reverse path
          simp at rev
          exact congrArg (fun xs => (⟨d.root, xs⟩ : Place)) rev
        have len : base.path.length ≤ d.path.length := by
          calc
            _ ≤ (base.below [Layout.slots, j]).path.length :=
              (ov_covers_iff.mp (ov_covers_below _ _)).2.length_le
            _ = _ := congrArg (fun q : Place => q.path.length) shape.symm
        have addr : RowEdit.storageAt tc u rt base = RowEdit.storageAt tc s rt base :=
          RowEdit.storageAt_put put (fun _ => len)
        have sameWord (i : Nat) (hi : Layout.slots ≠ i) : wordAt u base i = wordAt s base i := by
          have sep : d.overlaps (base.below [i]) = false :=
            shape.symm ▸ ov_below_apart base [] [j] [] hi
          unfold wordAt
          rw [StateProof.get?_put_apart put sep]
        have desc : descriptor u base = descriptor s base := by
          unfold descriptor
          rw [sameWord Layout.len (by decide), sameWord Layout.head (by decide),
            sameWord Layout.cap (by decide)]
        simp only [base] at addr desc
        simp only [addr, desc]
      · simp [hk]

theorem typed_root [DecidableEq Ty] (same : u.root? d.root = s.root? d.root) :
    typedAt tc u rt t d = typedAt tc s rt t d := by
  obtain ⟨r, p⟩ := d
  have root := StateProof.get?_of_same_root (⟨r, []⟩ : Place) same
  cases r <;> simp only [typedAt, typeUnder, root]

/-- Argument moves of different bindings preserve both the physical
type and the window test, even when the saved slot itself is vacant. -/
theorem position_root [DecidableEq Ty] (same : u.root? d.root = s.root? d.root) :
    RowEdit.addressTy tc u rt d = RowEdit.addressTy tc s rt d ∧
      pendingPosition tc u rt t d = pendingPosition tc s rt t d := by
  obtain ⟨r, p⟩ := d
  have reads (q : Place) (hr : q.root = r) : u.get? q = s.get? q :=
    StateProof.get?_of_same_root q (by rw [hr]; exact same)
  have physical (l : Path) :
      RowEdit.addressTy tc u rt ⟨r, l⟩ = RowEdit.addressTy tc s rt ⟨r, l⟩ := by
    have path (a : Ty) := RowEdit.route_eq (tc := tc) ⟨r, []⟩ a l reads
    simp only [RowEdit.addressTy, path]
  have storage (l : Path) :
      RowEdit.storageAt tc u rt ⟨r, l⟩ = RowEdit.storageAt tc s rt ⟨r, l⟩ := by
    unfold RowEdit.storageAt
    rw [physical]
  have words (l : Path) : descriptor u ⟨r, l⟩ = descriptor s ⟨r, l⟩ := by
    have word (i : Nat) : wordAt u ⟨r, l⟩ i = wordAt s ⟨r, l⟩ i := by
      unfold wordAt
      rw [reads _ rfl]
    simp only [descriptor, word]
  have filled : slotFilled tc u rt ⟨r, p⟩ = slotFilled tc s rt ⟨r, p⟩ := by
    unfold slotFilled
    split
    · simp only [storage, words]
    · rfl
  have last : lastPart u ⟨r, p⟩ = lastPart s ⟨r, p⟩ := by
    simp only [lastPart, reads ⟨r, p.dropLast⟩ rfl]
  refine ⟨physical p, ?_⟩
  rw [pendingPosition, pendingPosition, filled, last, typed_root (d := ⟨r, p⟩) same]

/-- A place that holds a value is a part of the value above it. -/
theorem last_of_get {v : Owned} (get : s.get? d = some (.owned v)) : lastPart s d = true := by
  obtain ⟨r, path⟩ := d
  rcases rel_nil_or_snoc path with rfl | ⟨p, i, rfl⟩
  · rfl
  obtain ⟨a, root, read⟩ := rel_get?_owned get
  rw [ov_at?_append] at read
  obtain ⟨w, parent, part⟩ := Option.bind_eq_some_iff.mp read
  have parent := rel_get?_of_root root parent
  rw [RowKept.last_eq (rel_snoc_last p i).1]
  simp only [(rel_snoc_last p i).2, parent]
  cases w with
  | agg hp tag ps =>
    cases found : ps.get? i with
    | none => simp [Owned.at?, found] at part
    | some x => exact decide_eq_true (rel_parts_get?_lt ps i x found)
  | keyed e => rfl
  | _ => simp [Owned.at?] at part

/-- A place under an existing root that is a part of the value above it
exists. -/
theorem exists_of_last (root : s.rootExists d.root = true) (last : lastPart s d = true) :
    s.placeExists d = true := by
  obtain ⟨r, path⟩ := d
  unfold Store.placeExists
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨⟨root, fun n lt => ?_⟩, last⟩
  rcases rel_nil_or_snoc path with rfl | ⟨p, i, rfl⟩
  · cases lt
  rw [RowKept.last_eq (rel_snoc_last p i).1] at last
  simp only [(rel_snoc_last p i).2] at last
  obtain ⟨w, parent⟩ : ∃ w, s.get? ⟨r, p⟩ = some (.owned w) := by
    generalize s.get? ⟨r, p⟩ = y at last ⊢
    cases y with
    | none => cases last
    | some z =>
      cases z with
      | owned w => exact ⟨w, rfl⟩
      | ref | range => cases last
  obtain ⟨a, top, read⟩ := rel_get?_owned parent
  have short : n ≤ p.length := by
    simp only [List.length_append, List.length_cons, List.length_nil] at lt
    omega
  rw [List.take_append_of_le_length short]
  rw [← List.take_append_drop n p, ov_at?_append] at read
  obtain ⟨x, above, _⟩ := Option.bind_eq_some_iff.mp read
  simp [Store.holds, rel_get?_of_root top above]

variable [DecidableEq Ty] {holes : List Place}

/-- Reuse the row transport for the first half of filling. Its exemption
is still present, so the shape of the replacement is immaterial here. -/
private theorem keep (edit : Edit s u d) (nc : ∀ c, d.root ≠ .constant c) (top : (rt d.root).isSome = true)
    (here : typedAt tc s rt t q = true) (there : typedAt tc s rt e d = true)
    (prior : holdsFitExcept tc s t q (d :: holes) = true) :
    holdsFitExcept tc u t q (d :: holes) = true := by
  unfold holdsFitExcept at prior ⊢
  by_cases free : (exemptUnder q (d :: holes)).contains [] = true
  · exact Bool.or_eq_true_iff.mpr (.inl free)
  have safe : d.covers q ≠ true := fun h => free (exempt List.mem_cons_self h)
  rcases edit.at_place safe with eq | ⟨v, v', l, w, hv, hv', addr, changed⟩
  · rw [← eq]; exact prior
  have under : q.covers d = true := by rw [addr]; exact ov_covers_below ..
  obtain ⟨path, hp, ty⟩ := relative (fun c h => nc c (by rw [addr]; exact h)) (by rw [addr] at top; exact top) here there under hv
  have eq : path = l := by
    rw [addr] at hp
    exact List.append_cancel_left hp.symm
  subst path
  have rel : Under tc t (exemptUnder q (d :: holes)) v v' :=
    .inr ⟨l, exemption List.mem_cons_self (ov_covers_iff.mp under).1 hp,
      [], w, e, ty, by simpa using changed⟩
  rw [hv] at prior
  rw [hv']
  exact Bool.or_eq_true_iff.mpr (.inr
    (transport tc _ _ _ _ _ rel ((Bool.or_eq_true_iff.mp prior).resolve_left free)
      _ (Nat.lt_succ_self _)))

/-- Remove precisely the first exemption. The selected position can be
the enclosing value, a field or a slot at arbitrary depth, or disjoint.
A valid reference cannot start strictly inside the replacement. -/
theorem fill {w : Owned} (edit : Edit s u d) (nc : ∀ c, d.root ≠ .constant c)
    (pos : pendingPosition tc s rt e d = true)
    (value : u.get? d = some (.owned w)) (fit : fitsTy tc e w = true)
    (here : typedAt tc s rt t q = true)
    (addr : q.covers d = true → q ≠ d → RowEdit.addressTy tc s rt q = some t)
    (safe : d.covers q = true → q = d)
    (prior : holdsFitExcept tc s t q (d :: holes) = true) :
    holdsFitExcept tc u t q holes = true := by
  obtain ⟨there, both⟩ := Bool.and_eq_true_iff.mp pos
  have filled := (Bool.and_eq_true_iff.mp both).1
  have top : (rt d.root).isSome = true := RowEdit.typedAt_some nc (pending_unfrozen pos) there
  have after := keep edit nc top here there prior
  by_cases under : q.covers d = true
  · have hr := (ov_covers_iff.mp under).1
    have ht := edit.typed (protect (fun h => by rw [safe h]; exact Nat.le_refl _)) here
    have hd := edit.typed (protect (fun _ => Nat.le_refl _)) there
    by_cases eq : q = d
    · subst q
      obtain ⟨a, ha, ta⟩ := typed_walk ht nc top
      obtain ⟨b, hb, tb⟩ := typed_walk hd nc top
      cases ha.symm.trans hb
      have := Option.some.inj (ta.symm.trans tb)
      subst t
      unfold holdsFitExcept
      rw [value]
      exact Bool.or_eq_true_iff.mpr (.inr (fitsF_with_holes tc _ _ _ _ fit))
    have physical : RowEdit.addressTy tc u rt q = some t := by
      rcases edit with rfl | ⟨x, hx⟩
      · exact addr under eq
      rw [RowEdit.addressTy_put hx (fun h => (eq (safe h)).elim)]
      exact addr under eq
    obtain ⟨l, path⟩ := (ov_covers_iff.mp under).2
    have dest : d = q.below l := by
      cases d; cases q
      simp only [Place.below, Place.mk.injEq]
      exact ⟨hr, path.symm⟩
    have ne : l ≠ [] := by
      rintro rfl
      exact eq (by simpa [Place.below] using dest.symm)
    have ex : exemptUnder q (d :: holes) = l :: exemptUnder q holes := by
      simp [exemptUnder, under, ← path]
    unfold holdsFitExcept at after ⊢
    rw [ex] at after
    by_cases free : (exemptUnder q holes).contains [] = true
    · exact Bool.or_eq_true_iff.mpr (.inl free)
    apply Bool.or_eq_true_iff.mpr
    right
    have no : ¬ (l :: exemptUnder q holes).contains [] = true := by
      simp only [List.contains_iff_mem, List.mem_cons] at free ⊢
      exact fun h => free (h.resolve_left (Ne.symm ne))
    have old := (Bool.or_eq_true_iff.mp after).resolve_left no
    split at old
    · rename_i v get
      obtain ⟨suffix, hs, ty⟩ := relative (fun c h => nc c (hr.trans h)) (by rw [← hr]; exact top) ht hd under get
      obtain rfl := List.append_cancel_left (path.trans hs)
      rw [dest, below get] at value
      obtain ⟨v', read, same⟩ := Option.map_eq_some_iff.mp value
      cases same
      rw [← slot_eq (tc := tc) (rt := rt) edit, dest] at filled
      exact close _ fit get physical ((walk_owned get _ _ _).trans ty) filled read
        (Nat.lt_succ_self _) (Bool.or_eq_true_iff.mpr (.inr old))
    · contradiction
  · have apart : d.covers q ≠ true := fun h => under (by rw [safe h]; exact ov_covers_refl _)
    simpa only [holdsFitExcept, exemptUnder, List.filterMap_cons, ite_eq_right under,
      ite_eq_right apart] using after

/-- At a whole binding both typing judgments start at the declaration.
No saved result can be a strict ancestor of the binding. -/
theorem binding {w : Owned} {a : ActId} {x : String} (edit : Edit s u d)
    (nc : ∀ c, d.root ≠ .constant c) (pos : pendingPosition tc s rt e d = true)
    (value : u.get? d = some (.owned w)) (fit : fitsTy tc e w = true)
    (decl : rt (.binding a x) = some t)
    (prior : holdsFitExcept tc s t (Place.binding a x) (d :: holes) = true) :
    holdsFitExcept tc u t (Place.binding a x) holes = true := by
  refine fill edit nc pos value fit ?_ ?_ ?_ prior
  · simp [typedAt, typeUnder, Place.binding, Place.covers, decl]
  · intro _ _
    simp [RowEdit.addressTy, Place.binding, decl, RowEdit.route]
  · intro cover
    obtain ⟨same, pre⟩ := ov_covers_iff.mp cover
    have len := pre.length_le
    obtain ⟨r, l⟩ := d
    change l.length ≤ 0 at len
    have := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    subst l
    exact congrArg (fun r => (⟨r, []⟩ : Place)) same

end Kernel.CallFill
