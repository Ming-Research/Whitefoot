import Whitefoot.OwnProofs.RowEntriesTyped
import Whitefoot.OwnProofs.RowOccupied
import Whitefoot.OwnProofs.RowEntryHolder
import Whitefoot.OwnProofs.RowLastBinding

/-!
# Part L4, block D, part 6c2c (#1576): an outermost entry slot stays filled

A valid reference at the row's end selects a place `q` outside the
activation, not a constant's and under no reached entry target. Below `q`
lies an outermost entry target `e` that is a slot `p.below [slots, j]` and no
pending destination covers. `RowOuterEntryOccupied` asks that the window at
`p` still count `e` as filled in the store the row leaves.

The proof has two halves.

* Counted on entry. Each binding record of a user reference variable in the
  row selects places under a place of this activation, a constant, a reached
  entry target, the state an atomic begin of this node binds, or a target of
  a reference variable valid on entry (`Traced`): a formation's steps stay
  under the selection they start from (`fresh_under`), which a parameter's
  entry target, a binding, a constant, an earlier record of the row or, when
  the row has not rebound it, a holder valid at the node's entry gives
  (`formed_traced`). The final selection of the valid holder is its last
  record's or, with no record, the one it held on entry (`origin_last`). The
  statement's premises leave only the last kind. That holder's target fits
  with no exempt place on entry (`frameAgrees`), so the window at `p`, which
  lies under it, has the shape of [WIN-1], and `e`, present on entry as an
  entry target, is among its filled slots (`counted`).
* Kept to the end. Every write of the row at `e`'s root lies under a reached
  entry target typed on entry (`write_source`). An entry target covering `p`
  would strictly cover `e`, which is outermost; one at a descriptor word of
  `p` has no typed position (`word_untyped`). So no write replaces `p` or a
  word of its descriptor, and `e`'s root keeps its declared type
  (`EntriesTyped.rootTy_kept`): the storage and its descriptor at `p` are
  those of the store the row started from (`occupancy_kept`).

No premise is added; the pending destinations and the output fit are not
needed.
-/

namespace Kernel
namespace OuterEntry

section Places
variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty}

theorem place_below {t p : Place} {l : Path} (hr : t.root = p.root) (hp : t.path = p.path ++ l) :
    t = p.below l := by
  cases t
  cases p
  simp only [Place.below, Place.mk.injEq]
  exact ⟨hr, hp⟩

/-- Two places that cover each other are the same place. -/
theorem covers_antisymm {a b : Place} (hab : a.covers b = true) (hba : b.covers a = true) : a = b := by
  obtain ⟨r1, p1⟩ := ov_covers_iff.mp hab
  have p2 := (ov_covers_iff.mp hba).2
  have eq : a.path = b.path := p1.eq_of_length (Nat.le_antisymm p1.length_le p2.length_le)
  cases a
  cases b
  simp only at r1 eq
  subst r1
  subst eq
  rfl

/-- A place covering a child of `p` covers `p` or is that child. -/
theorem cover_one {t p : Place} {a : Nat} (h : t.covers (p.below [a]) = true) :
    t.covers p = true ∨ t = p.below [a] := by
  obtain ⟨hr, r, hl⟩ := ov_covers_iff.mp h
  have hr' : t.root = p.root := hr.symm
  change t.path ++ r = p.path ++ [a] at hl
  rcases List.append_eq_append_iff.mp hl with ⟨a', h1, _⟩ | ⟨c', h1, h2⟩
  · exact .inl (ov_covers_iff.mpr ⟨hr'.symm, a', h1.symm⟩)
  · rcases c' with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · exact .inl (ov_covers_iff.mpr ⟨hr'.symm, [], by simp [h1]⟩)
    · obtain ⟨hx, _⟩ := List.cons.inj h2
      exact .inr (place_below hr' (by rw [h1, ← hx]))
    · simp at h2

/-- A place covering a grandchild of `p` covers `p`, or is the child or the
grandchild on the way. -/
theorem cover_two {t p : Place} {a b : Nat} (h : t.covers (p.below [a, b]) = true) :
    t.covers p = true ∨ t = p.below [a] ∨ t = p.below [a, b] := by
  obtain ⟨hr, r, hl⟩ := ov_covers_iff.mp h
  have hr' : t.root = p.root := hr.symm
  change t.path ++ r = p.path ++ [a, b] at hl
  rcases List.append_eq_append_iff.mp hl with ⟨a', h1, _⟩ | ⟨c', h1, h2⟩
  · exact .inl (ov_covers_iff.mpr ⟨hr'.symm, a', h1.symm⟩)
  · rcases c' with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩
    · exact .inl (ov_covers_iff.mpr ⟨hr'.symm, [], by simp [h1]⟩)
    · obtain ⟨hx, _⟩ := List.cons.inj h2
      exact .inr (.inl (place_below hr' (by rw [h1, ← hx])))
    · obtain ⟨hx, h3⟩ := List.cons.inj h2
      obtain ⟨hy, _⟩ := List.cons.inj h3
      exact .inr (.inr (place_below hr' (by rw [h1, ← hx, ← hy])))
    · simp at h2

/-- The value below a place holding a value is read from that value. -/
theorem get_below {s : Store} {q : Place} {v : Owned} (hv : s.get? q = some (.owned v)) :
    ∀ l, s.get? (q.below l) = (v.at? l).map Held.owned
  | [] => by
    obtain ⟨r, path⟩ := q
    simpa [Place.below, Owned.at?] using hv
  | i :: l => by
    obtain ⟨r, path⟩ := q
    cases path with
    | nil =>
      have hr : s.root? r = some (.owned v) := hv
      simp [Store.get?, Place.below, hr]
    | cons k ks =>
      cases hh : s.root? r with
      | none => simp [Store.get?, hh] at hv
      | some z =>
        cases z with
        | owned z =>
          have hz : z.at? (k :: ks) = some v := by simpa [Store.get?, hh] using hv
          unfold Store.get?
          simp only [Place.below, hh]
          change (z.at? ((k :: ks) ++ i :: l)).map Held.owned = _
          rw [ov_at?_append, hz]
          rfl
        | ref _ _ => simp [Store.get?, hh] at hv
        | range _ _ _ => simp [Store.get?, hh] at hv

theorem at_of_get {s : Store} {q : Place} {v w : Owned} {l : Path} (hv : s.get? q = some (.owned v))
    (hw : s.get? (q.below l) = some (.owned w)) : v.at? l = some w := by
  rw [get_below hv l] at hw
  cases ha : v.at? l with
  | none => rw [ha] at hw; cases hw
  | some u => rw [ha] at hw; cases hw; rfl

theorem agg_get {hp : Bool} {tag : Nat} {ps : Parts} {i : Nat} {w : Owned}
    (h : (Owned.agg hp tag ps).at? [i] = some w) : ps.get? i = some (some w) := by
  cases hg : ps.get? i with
  | none => simp [Owned.at?, hg] at h
  | some o =>
    cases o with
    | none => simp [Owned.at?, hg] at h
    | some w' =>
      simp [Owned.at?, hg] at h
      rw [h]

/-- A value at a two-step path is a part of the value at the first step. -/
theorem at_split {v w : Owned} {k j : Nat} (h : v.at? [k, j] = some w) :
    ∃ u, v.at? [k] = some u ∧ u.at? [j] = some w := by
  have hs := ov_at?_append v [k] [j]
  rw [show [k] ++ [j] = [k, j] from rfl, h] at hs
  cases h1 : v.at? [k] with
  | none => rw [h1] at hs; cases hs
  | some u =>
    rw [h1] at hs
    exact ⟨u, rfl, hs.symm⟩

theorem get_lt : ∀ {ps : Parts} {j : Nat} {x : Option Owned}, ps.get? j = some x → j < ps.length
  | .nil, _, _, h => by simp [Parts.get?] at h
  | .vacant _, 0, _, _ => by simp [Parts.length]
  | .full _ _, 0, _, _ => by simp [Parts.length]
  | .vacant r, j + 1, x, h => by
    have := get_lt (ps := r) (j := j) (x := x) h
    simp only [Parts.length]
    omega
  | .full _ r, j + 1, x, h => by
    have := get_lt (ps := r) (j := j) (x := x) h
    simp only [Parts.length]
    omega

/-- A fit with no exempt place needs a value at the place, whose fit it
gives. -/
theorem fits_no_holes {s : Store} {t : Ty} {q : Place} (h : holdsFitExcept tc s t q [] = true) :
    ∃ v n, s.get? q = some (.owned v) ∧ fitsF tc n t v [] = true := by
  simp only [holdsFitExcept, exemptUnder, List.filterMap_nil,
    show ([] : List Path).contains [] = false from rfl, Bool.false_or] at h
  cases hg : s.get? q with
  | none => simp [hg] at h
  | some a =>
    cases a with
    | owned v => exact ⟨v, v.size + 1, rfl, by simpa [hg, fitsTyExcept] using h⟩
    | _ => simp [hg] at h

/-- A field or payload field of a fitting value fits its type. -/
theorem part_of_fit {n : Nat} {t u : Ty} {hp : Bool} {tag : Nat} {ps : Parts} {i : Nat} {w : Owned}
    (fit : fitsF tc (n + 1) t (.agg hp tag ps) [] = true) (he : tc.elem t = none)
    (ty : partTy tc t (.agg hp tag ps) i = some u) (hg : ps.get? i = some (some w)) :
    fitsF tc n u w [] = true := by
  simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, he] at fit
  have shape := fit.2
  simp only [partTy] at ty
  cases hv : tc.variants t with
  | nil =>
    simp only [hv] at shape ty
    split at shape
    · rename_i keySet
      rw [List.isEmpty_iff.mp keySet.2] at ty
      simp at ty
    · obtain ⟨a, ha, hfit⟩ := part_fit shape hg
      rw [ty] at ha
      cases ha
      exact hfit
  | cons f fs =>
    simp only [hv] at shape ty
    cases hh : (f :: fs)[tag]? with
    | none => simp [hh] at shape
    | some ts =>
      simp only [hh, Option.getD_some] at shape ty
      obtain ⟨a, ha, hfit⟩ := part_fit shape hg
      rw [ty] at ha
      cases ha
      exact hfit

/-- An element of a fitting storage fits the element type. -/
theorem slot_child {n : Nat} {T e : Ty} {v w : Owned} {j : Nat}
    (fit : fitsF tc (n + 1) T v [] = true) (he : tc.elem T = some e)
    (hw : v.at? [Layout.slots, j] = some w) : fitsF tc n e w [] = true := by
  obtain ⟨u, h1, h2⟩ := at_split hw
  cases v with
  | keyed _ => simp [fitsF, show ([] : List Path).contains [] = false from rfl] at fit
  | agg hp tag ps => ?_
  | _ => simp [Owned.at?] at h1
  have hk := agg_get h1
  by_cases hkT : tc.keyed T = true
  · simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, he, hkT, pathsUnder, List.filterMap_nil] at fit
    have shape := fit.2
    split at shape <;> try contradiction
    simp only [Bool.and_eq_true] at shape
    obtain ⟨v', hv', fv⟩ := Sparse.fits_get shape.1.2 _ _ j shape.2
    simp only [Layout.slots, Parts.get?, Option.some.injEq] at hk
    subst hk
    simp [Owned.at?, hv'] at h2
    subst h2
    exact fv
  have hkF : tc.keyed T = false := by simpa using hkT
  simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, he, hkF, pathsUnder, List.filterMap_nil] at fit
  obtain ⟨_, slots⟩ := fit.2
  rcases ps with _ | ps1 | ⟨a1, ps1⟩
  · simp [Parts.get?] at hk
  · simp at slots
  · rcases ps1 with _ | ps2 | ⟨a2, ps2⟩
    · simp [Parts.get?, Layout.slots] at hk
    · simp at slots
    · rcases ps2 with _ | ps3 | ⟨a3, ps3⟩
      · simp [Parts.get?, Layout.slots] at hk
      · simp at slots
      · rcases ps3 with _ | ps4 | ⟨a4, ps4⟩
        · simp [Parts.get?, Layout.slots] at hk
        · simp [Parts.get?, Layout.slots] at hk
        · simp only [Layout.slots, Parts.get?, Option.some.injEq] at hk
          rw [← hk] at h2
          cases a4 with
          | agg hp' tag' qs => exact slot_fit slots (agg_get h2)
          | _ => simp at slots

/-- A fitting value's part at a typed path fits the path's type. -/
theorem fit_project : ∀ (l : Path) {n : Nat} {T T' : Ty} {v w : Owned},
    fitsF tc n T v [] = true → typeAtPath tc T v l = some T' → v.at? l = some w →
    ∃ m, fitsF tc m T' w [] = true
  | [], n, T, T', v, w, fit, ty, hat => by
    simp only [typeAtPath, Option.some.injEq] at ty
    simp only [Owned.at?, Option.some.injEq] at hat
    subst ty
    subst hat
    exact ⟨n, fit⟩
  | [i], n, T, T', v, w, fit, ty, hat => by
    cases n with
    | zero => simp [fitsF] at fit
    | succ n =>
      cases he : tc.elem T with
      | some e => simp [typeAtPath, he] at ty
      | none =>
        simp only [typeAtPath, he] at ty
        cases v with
        | agg hp tag ps => exact ⟨n, part_of_fit fit he ty (agg_get hat)⟩
        | keyed _ => simp [fitsF, show ([] : List Path).contains [] = false from rfl] at fit
        | _ => simp [Owned.at?] at hat
  | i :: j :: rest, n, T, T', v, w, fit, ty, hat => by
    cases n with
    | zero => simp [fitsF] at fit
    | succ n =>
      have hs := ov_at?_append v [i, j] rest
      rw [show [i, j] ++ rest = i :: j :: rest from rfl, hat] at hs
      cases h1 : v.at? [i, j] with
      | none => rw [h1] at hs; cases hs
      | some w1 =>
        rw [h1] at hs
        have h2 : w1.at? rest = some w := hs.symm
        cases he : tc.elem T with
        | some e =>
          simp only [typeAtPath, he] at ty
          by_cases hi : i = Layout.slots
          · subst hi
            have f1 := slot_child fit he h1
            cases rest with
            | nil =>
              simp at ty
              simp only [Owned.at?, Option.some.injEq] at h2
              subst ty
              subst h2
              exact ⟨n, f1⟩
            | cons k ks =>
              have ty2 : typeAtPath tc e w1 (k :: ks) = some T' := by simpa [h1] using ty
              exact fit_project (k :: ks) f1 ty2 h2
          · simp [hi] at ty
        | none =>
          simp only [typeAtPath, he] at ty
          obtain ⟨ft, hft, ty'⟩ := Option.bind_eq_some_iff.mp ty
          obtain ⟨w0, hw0, ty''⟩ := Option.bind_eq_some_iff.mp ty'
          cases v with
          | agg hp tag ps =>
            have f0 := part_of_fit fit he hft (agg_get hw0)
            have h3 : w0.at? (j :: rest) = some w := by
              have h4 := ov_at?_append (Owned.agg hp tag ps) [i] (j :: rest)
              rw [show [i] ++ j :: rest = i :: j :: rest from rfl, hat, hw0] at h4
              exact h4.symm
            exact fit_project (j :: rest) f0 ty'' h3
          | keyed _ => simp [fitsF, show ([] : List Path).contains [] = false from rfl] at fit
          | _ => simp [Owned.at?] at hw0
termination_by l => l.length

/-- The slot `j` of the storage at `p` counts as filled where its offset is
among the filled offsets of the descriptor. -/
theorem slotFilled_at {s : Store} {rt : Root → Option Ty} {p : Place} {T : Ty} {n h c j : Nat}
    (base : RowEdit.storageAt tc s rt p = some T) (desc : descriptor s p = some (n, h, c))
    (mem : ((offsets 0 (filledEnd tc T n c)).map ((tc.subscript T).slot h c)).contains j = true) :
    slotFilled tc s rt (p.below [Layout.slots, j]) = true := by
  have self : (⟨p.root, p.path⟩ : Place) = p := by cases p; rfl
  simp only [slotFilled, Place.below, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.reverse_reverse,
    show (Layout.slots != Layout.slots) = false from rfl, Bool.false_eq_true, ↓reduceIte, self, base, desc]
  rw [mem, Bool.or_true]

/-- Each slot of a map counts as filled: every key names one [PRE-1]. -/
theorem slotFilled_keyed {s : Store} {rt : Root → Option Ty} {p : Place} {T : Ty} {j : Nat}
    (base : RowEdit.storageAt tc s rt p = some T) (hk : tc.keyed T = true) :
    slotFilled tc s rt (p.below [Layout.slots, j]) = true := by
  have self : (⟨p.root, p.path⟩ : Place) = p := by cases p; rfl
  simp only [slotFilled, Place.below, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.reverse_reverse,
    show (Layout.slots != Layout.slots) = false from rfl, Bool.false_eq_true, ↓reduceIte, self, base, hk,
    Bool.true_or]

theorem slotFilled_none {s : Store} {rt : Root → Option Ty} {p : Place} {j : Nat}
    (base : RowEdit.storageAt tc s rt p = none) :
    slotFilled tc s rt (p.below [Layout.slots, j]) = true := by
  have self : (⟨p.root, p.path⟩ : Place) = p := by cases p; rfl
  simp only [slotFilled, Place.below, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.reverse_reverse,
    show (Layout.slots != Layout.slots) = false from rfl, Bool.false_eq_true, ↓reduceIte, self, base]

/-- Two stores with the same storage at `p` and, where there is one, the
same descriptor count the same slots of `p` as filled. -/
theorem slotFilled_same {s u : Store} {rt rt' : Root → Option Ty} {p : Place} {j : Nat}
    (hs : RowEdit.storageAt tc u rt' p = RowEdit.storageAt tc s rt p)
    (hd : ∀ T, RowEdit.storageAt tc s rt p = some T → descriptor u p = descriptor s p) :
    slotFilled tc u rt' (p.below [Layout.slots, j]) = slotFilled tc s rt (p.below [Layout.slots, j]) := by
  have self : (⟨p.root, p.path⟩ : Place) = p := by cases p; rfl
  simp only [slotFilled, Place.below, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.reverse_reverse,
    show (Layout.slots != Layout.slots) = false from rfl, Bool.false_eq_true, ↓reduceIte, self, hs]
  cases h : RowEdit.storageAt tc s rt p with
  | none => rfl
  | some T => rw [hd T h]

/-- A place that is no slot of a storage counts as filled in every store. -/
theorem slot_cases (e : Place) :
    (∀ (s : Store) (rt : Root → Option Ty), slotFilled tc s rt e = true) ∨
      ∃ (p : Place) (j : Nat), e = p.below [Layout.slots, j] := by
  cases path : e.path.reverse with
  | nil => exact .inl fun s rt => by simp [slotFilled, path]
  | cons j rest =>
    cases rest with
    | nil => exact .inl fun s rt => by simp [slotFilled, path]
    | cons k tail =>
      by_cases eq : k = Layout.slots
      · subst eq
        refine .inr ⟨⟨e.root, tail.reverse⟩, j, place_below rfl ?_⟩
        have rev := congrArg List.reverse path
        rw [List.reverse_reverse] at rev
        rw [rev]
        simp
      · exact .inl fun s rt => by simp [slotFilled, path, eq]

/-- A fitting window counts each slot holding a value as filled [WIN-1]. -/
theorem filled_of_fit {s : Store} {rt : Root → Option Ty} {p : Place} {T el : Ty} {m j : Nat}
    {v w : Owned}
    (base : RowEdit.storageAt tc s rt p = some T) (he : tc.elem T = some el)
    (hv : s.get? p = some (.owned v))
    (fit : fitsF tc m T v [] = true)
    (hw : s.get? (p.below [Layout.slots, j]) = some (.owned w)) :
    slotFilled tc s rt (p.below [Layout.slots, j]) = true := by
  by_cases hkT : tc.keyed T = true
  · exact slotFilled_keyed base hkT
  have hkF : tc.keyed T = false := by simpa using hkT
  obtain ⟨u, h1, h2⟩ := at_split (at_of_get hv hw)
  cases v with
  | agg heap tag ps => ?_
  | keyed _ => cases m <;> simp [fitsF, show ([] : List Path).contains [] = false from rfl] at fit
  | _ => simp [Owned.at?] at h1
  have hk := agg_get h1
  cases m with
  | zero => simp [fitsF] at fit
  | succ m =>
    simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, he, hkF, pathsUnder, List.filterMap_nil] at fit
    have shape := fit.2.1
    unfold windowShapedExcept at shape
    split at shape
    · rename_i eq
      cases eq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at shape
      simp only [Layout.slots, Parts.get?, Option.some.injEq] at hk
      subst hk
      have hj := agg_get h2
      cases hd : descriptor s p with
      | none =>
        unfold descriptor wordAt at hd
        rw [ov_get_below hv, ov_get_below hv, ov_get_below hv] at hd
        simp [Owned.at?, Parts.get?, Layout.len, Layout.head, Layout.cap] at hd
      | some triple =>
        obtain ⟨n, h, c⟩ := triple
        have desc := hd
        unfold descriptor wordAt at hd
        rw [ov_get_below hv, ov_get_below hv, ov_get_below hv] at hd
        simp [Owned.at?, Parts.get?, Layout.len, Layout.head, Layout.cap] at hd
        rw [hd.1, hd.2.1, hd.2.2] at shape
        simp only [Bool.false_or] at shape
        have hlen := shape.1.1.1
        have lt : j < c := by
          have := get_lt hj
          omega
        have mem := List.all_eq_true.mp shape.2 j (List.mem_range.mpr lt)
        simp only [hj] at mem
        exact slotFilled_at base desc mem
    · cases shape

/-- The address type at a storage holding a value is the type its walk
gives. -/
theorem storage_walk {s : Store} {rt : Root → Option Ty} {p : Place} {T : Ty}
    (base : RowEdit.storageAt tc s rt p = some T) (occ : ∃ v, s.get? p = some (.owned v)) :
    ∃ u, rt p.root = some u ∧ RowKept.walk tc s ⟨p.root, []⟩ u p.path = some T ∧
      ∃ e, tc.elem T = some e := by
  obtain ⟨addr, _, e, he⟩ := RowEdit.storage_facts base
  unfold RowEdit.addressTy at addr
  cases hr : rt p.root with
  | none => simp [hr] at addr
  | some u =>
    simp only [hr, Option.bind_some] at addr
    have eq : (⟨p.root, []⟩ : Place).below p.path = p := by cases p; simp [Place.below]
    exact ⟨u, rfl, EntriesTyped.route_walk p.path ⟨p.root, []⟩ u T addr (by rw [eq]; exact occ), e, he⟩

private theorem typed_root {s : Store} {rt : Root → Option Ty} {ty : Ty} {q : Place} {r : Root}
    (ht : (match rt r with
      | some t => typeUnder tc s t ⟨r, []⟩ q == some ty
      | none => false) = true) :
    ∃ u, rt r = some u ∧ typeUnder tc s u ⟨r, []⟩ q = some ty := by
  cases hu : rt r with
  | none => simp [hu] at ht
  | some u => exact ⟨u, rfl, by simpa [hu] using ht⟩

/-- A typed position at a root that is no constant is the type its walk
from the root's declared type gives. -/
theorem typed_walk {s : Store} {rt : Root → Option Ty} {ty : Ty} {q : Place}
    (ht : typedAt tc s rt ty q = true) (nc : ∀ c, q.root ≠ .constant c) :
    ∃ u, rt q.root = some u ∧ RowKept.walk tc s ⟨q.root, []⟩ u q.path = some ty := by
  have under : ∃ u, rt q.root = some u ∧ typeUnder tc s u ⟨q.root, []⟩ q = some ty := by
    unfold typedAt at ht
    revert ht nc
    cases q.root <;> intro ht nc
    case constant c => exact absurd rfl (nc c)
    all_goals exact typed_root ht
  obtain ⟨u, hu, tu⟩ := under
  exact ⟨u, hu, (RowKept.walk_root tc s q u).symm.trans tu⟩

/-- A descriptor word of a storage holding a value has no typed position
(`lean-model-leaves-references-to-descriptor-words-out`). -/
theorem word_untyped {s : Store} {rt : Root → Option Ty} {p : Place} {T : Ty} {i : Nat} {ty : Ty}
    (base : RowEdit.storageAt tc s rt p = some T) (occ : ∃ v, s.get? p = some (.owned v))
    (nc : ∀ c, p.root ≠ .constant c) (typed : typedAt tc s rt ty (p.below [i]) = true) : False := by
  obtain ⟨u, hu, walkP, el, hel⟩ := storage_walk base occ
  obtain ⟨u', hu', walkW⟩ := typed_walk typed nc
  have same : u' = u := Option.some.inj (hu'.symm.trans hu)
  subst same
  have step := RowKept.walk_suffix [i] p.path walkP
  change RowKept.walk tc s ⟨p.root, []⟩ u' (p.path ++ [i]) = some ty at walkW
  rw [step, RowKept.walk_short hel i] at walkW
  cases walkW

theorem word_head {s t : Store} {p : Place} {i : Nat}
    (h : RowKept.SameHead (s.get? (p.below [i])) (t.get? (p.below [i]))) :
    wordAt s p i = wordAt t p i := by
  unfold wordAt
  generalize s.get? (p.below [i]) = x at h ⊢
  generalize t.get? (p.below [i]) = y at h ⊢
  cases h <;> rfl

theorem storageAt_root {s : Store} {rt rt' : Root → Option Ty} {q : Place} (h : rt' q.root = rt q.root) :
    RowEdit.storageAt tc s rt' q = RowEdit.storageAt tc s rt q := by
  unfold RowEdit.storageAt RowEdit.addressTy
  rw [h]

end Places

section Records

/-- `boundSoFar` of an append, read through `List.lookup`. -/
theorem lookup_append {β : Type} (g : String) (l2 : List (String × β)) :
    ∀ (l1 : List (String × β)), (l1 ++ l2).lookup g = (l1.lookup g).or (l2.lookup g)
  | [] => by simp [List.lookup]
  | (k, v) :: l1 => by
    cases hk : g == k <;> simp [List.lookup, hk, lookup_append g l2 l1]

theorem lookup_isSome {β : Type} {g : String} :
    ∀ {l : List (String × β)}, g ∈ l.map Prod.fst → (l.lookup g).isSome = true
  | [], h => by simp at h
  | (k, w) :: l, h => by
    cases hk : g == k
    · simp only [List.lookup, hk]
      have rest : g ∈ l.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with eq | mem
        · simp [eq] at hk
        · exact mem
      exact lookup_isSome rest
    · simp [List.lookup, hk]

/-- A name the bindings so far select from was bound by a record. -/
theorem lookup_record {act : ActId} {g : String} {o : Option Sel} :
    ∀ {prior : List RowEvent}, (boundSoFar act prior).lookup g = some o →
      ∃ ts base, RowEvent.refBind (.binding act g) ts base ∈ prior ∧ recordSel ts base.base = o
  | [], h => by simp [boundSoFar] at h
  | ev :: rest, h => by
    rw [show ev :: rest = [ev] ++ rest from rfl, boundSoFar_append, lookup_append] at h
    cases hl : (boundSoFar act rest).lookup g with
    | some v =>
      rw [hl] at h
      have hv : v = o := by simpa using h
      subst hv
      obtain ⟨ts, base, mem, eq⟩ := lookup_record hl
      exact ⟨ts, base, List.mem_cons_of_mem _ mem, eq⟩
    | none =>
      rw [hl] at h
      cases ev with
      | access _ _ => simp [boundSoFar] at h
      | refBind r ts base =>
        cases r with
        | binding a x =>
          by_cases ha : a = act
          · subst ha
            cases hgx : g == x with
            | false => simp [boundSoFar, List.lookup, hgx] at h
            | true =>
              have gx : g = x := beq_iff_eq.mp hgx
              subst gx
              simp [boundSoFar, List.lookup] at h
              exact ⟨ts, base, List.mem_cons_self, h⟩
          · simp [boundSoFar, ha] at h
        | _ => simp [boundSoFar] at h

/-- A record of a binding of the activation enters the bindings so far. -/
theorem record_mem {act : ActId} {g : String} {ts : List Place} {base : RefSupport} :
    ∀ {prior : List RowEvent}, RowEvent.refBind (.binding act g) ts base ∈ prior →
      (g, recordSel ts base.base) ∈ boundSoFar act prior
  | [], h => by cases h
  | ev :: rest, h => by
    rw [show ev :: rest = [ev] ++ rest from rfl, boundSoFar_append]
    rcases List.mem_cons.mp h with eq | mem
    · subst eq
      apply List.mem_append_right
      simp [boundSoFar]
    · exact List.mem_append_left _ (record_mem mem)

theorem recordSel_places {ts : List Place} {base : Option Place} {sel : Sel}
    (h : recordSel ts base = some sel) : sel.places = ts := by
  cases base with
  | some b =>
    simp only [recordSel, Option.some.injEq] at h
    subst h
    rfl
  | none =>
    rcases ts with _ | ⟨q, _ | ⟨q2, rest⟩⟩
    · simp [recordSel] at h
    · simp only [recordSel, Option.some.injEq] at h
      subst h
      rfl
    · simp [recordSel] at h

theorem sel_targets {held : Held} {x : Sel} (h : held.sel? = some x) : held.targets = some x.places := by
  cases held with
  | owned => simp [Held.sel?] at h
  | ref q =>
    simp only [Held.sel?, Option.some.injEq] at h
    subst h
    rfl
  | range b es =>
    simp only [Held.sel?, Option.some.injEq] at h
    subst h
    rfl

/-- The records before an access whose count does not pass the access's
are a prefix of the records before it. -/
theorem prior_prefix {events acc added tail prior tail0 rest : List RowEvent} {a : Access}
    {v : Option Held} (full : events = (acc ++ added) ++ tail) (start : added = .access a v :: rest)
    (cut : events = prior ++ tail0)
    (le : (RowEvent.accesses prior).length ≤ (RowEvent.accesses acc).length) : prior <+: acc := by
  have eq : prior ++ tail0 = acc ++ (.access a v :: (rest ++ tail)) := by
    rw [← cut, full, start]
    simp
  rcases List.append_eq_append_iff.mp eq with ⟨a', h1, _⟩ | ⟨c', h1, h2⟩
  · exact ⟨a', h1.symm⟩
  · cases c' with
    | nil => exact ⟨[], by simp [h1]⟩
    | cons y ys =>
      exfalso
      have hy : RowEvent.access a v = y := (List.cons.inj h2).1
      subst hy
      rw [h1] at le
      simp [RowEvent.accesses, List.filterMap_append] at le <;> omega

/-- The record at the end of a prefix that leaves a reference at a root:
the last binding record of the root, or the root's value at the start where
no record binds it. -/
theorem origin_last {P : Type} {reach : StrandReach} {start row : Row P} {initial s : Store}
    {prior : List RowEvent} (path : RowPrefix reach start initial row s prior)
    (claims : ∀ a value, RowEvent.access a value ∈ prior → a.claim = true →
      (value.bind Held.targets).isNone = true)
    {r : Root} {held : Held} {ts : List Place} (hr : s.root? r = some held) (ht : held.targets = some ts) :
    (initial.root? r = some held ∧ ¬ BindsRoot r prior) ∨ RowEvent.refBind r ts held.support ∈ prior := by
  induction path with
  | entry => exact .inl ⟨hr, fun ⟨_, _, h⟩ => by cases h⟩
  | @step row₁ s₁ acc₁ a₁ added₁ next₁ t₁ prev step ih =>
    have before := fun a value (h : RowEvent.access a value ∈ acc₁) =>
      claims a value (List.mem_append.mpr (.inl h))
    have here := fun a value (h : RowEvent.access a value ∈ added₁) =>
      claims a value (List.mem_append.mpr (.inr h))
    by_cases hb : BindsRoot r added₁
    · obtain ⟨ts', base', hm⟩ := hb
      obtain ⟨_, place, _⟩ := step.binding_write hm
      refine .inr (List.mem_append.mpr (.inr ?_))
      cases step with
      | write ha hd hp =>
        rw [place, Store.put_root] at hp
        rw [← Option.some.inj hp, Store.root?_setRoot_self] at hr
        obtain rfl := Option.some.inj hr
        rw [place]
        simp [RowEvent.ofWrite, ht]
      | read => simp at hm
      | consume => simp at hm
      | claim => simp at hm
    · rcases step.reference_origin here hr ht with old | new
      · rcases ih before old with ⟨init, free⟩ | rec
        · refine .inl ⟨init, ?_⟩
          rintro ⟨ts', base', hm⟩
          rcases List.mem_append.mp hm with h1 | h2
          · exact free ⟨ts', base', h1⟩
          · exact hb ⟨ts', base', h2⟩
        · exact .inr (List.mem_append.mpr (.inl rec))
      · exact .inr (List.mem_append.mpr (.inr new))

end Records

section Steps
variable {Ty : Type} [DecidableEq Ty]

/-- One step of a selection selects places under the places it starts
from, the referent step aside. -/
theorem sel_under {tc : TypeCells Ty} {val : Valuation} {st : Store} {x z : Sel} {a : StepR Ty}
    (h : selStep tc val st x a = some z) (nd : a ≠ .deref) :
    ∀ q ∈ z.places, ∃ y ∈ x.places, y.covers q = true := by
  intro q hq
  have slots (sub : Subscript) (b : Place) (hd c : Nat) (offs : List Nat)
      (mem : q ∈ slotPlaces sub b hd c offs) : b.covers q = true := by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp mem
    exact ov_covers_below _ _
  cases x with
  | one b =>
    refine ⟨b, List.mem_singleton_self b, ?_⟩
    cases a with
    | deref => exact absurd rfl nd
    | field i =>
      simp only [selStep, Option.some.injEq] at h
      subst h
      simp only [Sel.places, List.mem_singleton] at hq
      subst hq
      exact ov_covers_below _ _
    | payload _ i =>
      simp only [selStep, Option.some.injEq] at h
      subst h
      simp only [Sel.places, List.mem_singleton] at hq
      subst hq
      exact ov_covers_below _ _
    | measure i =>
      simp only [selStep, Option.some.injEq] at h
      subst h
      simp only [Sel.places, List.mem_singleton] at hq
      subst hq
      exact ov_covers_below _ _
    | index t i =>
      cases desc : descriptor st b with
      | none => simp [selStep, desc] at h
      | some triple =>
        obtain ⟨n, hh, c⟩ := triple
        simp [selStep, desc, slotPlaces] at h
        subst h
        simp only [Sel.places, List.mem_singleton] at hq
        subst hq
        exact ov_covers_below _ _
    | range t lo hi =>
      cases desc : descriptor st b with
      | none => simp [selStep, desc] at h
      | some triple =>
        obtain ⟨n, hh, c⟩ := triple
        simp [selStep, desc] at h
        subst h
        exact slots _ _ _ _ _ hq
    | page t k =>
      cases desc : descriptor st b with
      | none => simp [selStep, desc] at h
      | some triple =>
        obtain ⟨n, hh, c⟩ := triple
        simp [selStep, desc] at h
        subst h
        exact slots _ _ _ _ _ hq
    | segAll t =>
      cases desc : descriptor st b with
      | none => simp [selStep, desc] at h
      | some triple =>
        obtain ⟨n, hh, c⟩ := triple
        simp [selStep, desc] at h
        subst h
        exact slots _ _ _ _ _ hq
    | part t w =>
      cases desc : descriptor st b with
      | none => simp [selStep, desc] at h
      | some triple =>
        obtain ⟨n, hh, c⟩ := triple
        simp [selStep, desc] at h
        subst h
        exact slots _ _ _ _ _ hq
    | segment t i =>
      cases desc : descriptor st b with
      | none =>
        cases hv : st.get? b with
        | none => simp [selStep, hv, desc] at h
        | some v => cases v <;> simp [selStep, hv, desc] at h
      | some triple =>
        obtain ⟨n, hh, c⟩ := triple
        cases hv : st.get? b with
        | none => simp [selStep, hv, desc] at h
        | some v =>
          cases v with
          | owned w =>
            cases ext : tc.segmentExtent t w (val i) with
            | none => simp [selStep, hv, desc, ext] at h
            | some pr =>
              obtain ⟨lo, hi⟩ := pr
              simp [selStep, hv, desc, ext] at h
              subst h
              exact slots _ _ _ _ _ hq
          | ref _ _ => simp [selStep, hv, desc] at h
          | range _ _ _ => simp [selStep, hv, desc] at h
    | key i =>
      simp only [selStep] at h
      split at h
      all_goals first
        | (simp only [Option.some.injEq] at h
           subst h
           simp only [Sel.places, List.mem_singleton] at hq
           subst hq
           exact ov_covers_below _ _)
        | cases h
    | keys i =>
      simp only [selStep] at h
      split at h
      all_goals first
        | (unfold entriesAt at h
           cases hk : Prelude.KeySet.capturedKeys (val i) with
           | none => simp [hk] at h
           | some keys =>
             simp only [hk] at h
             by_cases nd : (keys.map b.entry).Nodup
             · simp only [nd, ↓reduceIte, Option.some.injEq] at h
               subst h
               obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
               exact ov_covers_below _ _
             · simp [nd] at h)
        | cases h
  | elems b es =>
    cases a with
    | deref => exact absurd rfl nd
    | index t i =>
      simp only [selStep] at h
      obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [Sel.places, List.mem_singleton] at hq
      subst hq
      exact ⟨q, List.mem_of_getElem? hp', ov_covers_refl q⟩
    | range t lo hi =>
      simp only [selStep, Option.some.injEq] at h
      subst h
      exact ⟨q, List.mem_of_mem_drop (List.mem_of_mem_take hq), ov_covers_refl q⟩
    | _ => simp [selStep] at h

/-- A checked formation step selects places under the places it starts
from: a referent step does not pass the parent's check. -/
theorem step_under {tc : TypeCells Ty} {val : Valuation} {s : Store} {rt : Root → Option Ty}
    {x z : Sel} {a : StepR Ty} (h : RowEdit.freshStep tc val s rt x a = some z) :
    ∀ q ∈ z.places, ∃ y ∈ x.places, y.covers q = true := by
  unfold RowEdit.freshStep formationStep at h
  split at h
  · rename_i parent
    split at h
    · refine sel_under h ?_
      rintro rfl
      cases x <;> simp [RowEdit.parentFits] at parent
    · contradiction
  · contradiction

/-- The checked steps of a formation select places under the places of the
selection they start from. -/
theorem fresh_under {tc : TypeCells Ty} {val : Valuation} {s : Store} {rt : Root → Option Ty} :
    ∀ (ss : List (StepR Ty)) (start : Option Sel) {z : Sel},
      ss.foldl (fun o a => o.bind fun y => RowEdit.freshStep tc val s rt y a) start = some z →
      ∃ x, start = some x ∧ ∀ q ∈ z.places, ∃ y ∈ x.places, y.covers q = true
  | [], start, z, h => ⟨z, h, fun q hq => ⟨q, hq, ov_covers_refl q⟩⟩
  | a :: ss, start, z, h => by
    rw [List.foldl_cons] at h
    obtain ⟨x', next, under⟩ := fresh_under ss _ h
    obtain ⟨x, init, adv⟩ := Option.bind_eq_some_iff.mp next
    refine ⟨x, init, fun q hq => ?_⟩
    obtain ⟨y, hy, c⟩ := under q hq
    obtain ⟨y0, hy0, c0⟩ := step_under adv y hy
    exact ⟨y0, hy0, ov_covers_trans c0 c⟩

end Steps

section Run
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- What a place an access may select or a record may bind lies under: a
place of this activation, a constant, a reached entry target, the state an
atomic begin of this node binds, or a target of a reference variable valid
on entry. -/
def Traced (d : RowContext C P Ty) (q : Place) : Prop :=
  outsideAct d.f.act q = false ∨
  (∃ c, q.root = .constant c) ∨
  (∃ z ∈ rowHoles d.m.store d.b d.f.act [], z.covers q = true) ∨
  ((∃ o, q.root = .state o) ∧ d.node.beginsAtomic = true) ∨
  (∃ g ∈ d.input.holders, g.invalid = none ∧ ∃ held, d.m.store.root? (.binding d.f.act g.name) = some held ∧
    ∃ t ∈ held.targets.getD [], t.covers q = true)

theorem Traced.mono {d : RowContext C P Ty} {y q : Place} (h : Traced d y) (c : y.covers q = true) :
    Traced d q := by
  have same : q.root = y.root := (ov_covers_iff.mp c).1
  rcases h with h | ⟨k, hk⟩ | ⟨z, hz, zc⟩ | ⟨⟨o, ho⟩, hb⟩ | ⟨g, gm, gv, held, hr, t, ht, tc'⟩
  · left
    unfold outsideAct at h ⊢
    rw [same]
    exact h
  · exact .inr (.inl ⟨k, same.trans hk⟩)
  · exact .inr (.inr (.inl ⟨z, hz, ov_covers_trans zc c⟩))
  · exact .inr (.inr (.inr (.inl ⟨⟨o, same.trans ho⟩, hb⟩)))
  · exact .inr (.inr (.inr (.inr ⟨g, gm, gv, held, hr, t, ht, ov_covers_trans tc' c⟩)))

/-- Every binding record of a user reference variable among `acc` selects
traced places. -/
def RecordsTraced (d : RowContext C P Ty) (acc : List RowEvent) : Prop :=
  ∀ r ts base, RowEvent.refBind (.binding d.f.act r) ts base ∈ acc → machineName r = false →
    ∀ q ∈ ts, Traced d q

/-- A place an entry target of this activation's reached parameters names. -/
theorem entry_parts (d : RowContext C P Ty) {e : Place} (he : e ∈ rowHoles d.m.store d.b d.f.act []) :
    ∃ x u v, (x, u, BindMode.ref) ∈ d.b.params ∧ d.b.inRow x = true ∧
      d.m.store.root? (.binding d.f.act (entryName x)) = some v ∧ e ∈ v.targets.getD [] := by
  simp only [rowHoles, List.nil_append, List.mem_flatMap] at he
  obtain ⟨⟨x, t, mode⟩, hp, target⟩ := he
  change e ∈ (if mode == .ref && d.b.inRow x then
    heldTargets d.m.store (.binding d.f.act (entryName x)) else []) at target
  split at target
  · rename_i reached
    obtain ⟨hm, row⟩ := Bool.and_eq_true_iff.mp reached
    have hmode : mode = .ref := by simpa using hm
    subst hmode
    cases saved : d.m.store.root? (.binding d.f.act (entryName x)) with
    | none => simp [heldTargets, saved] at target
    | some v => exact ⟨x, t, v, hp, row, saved, by simpa [heldTargets, saved] using target⟩
  · simp at target

theorem entry_typed (d : RowContext C P Ty) {e : Place} (he : e ∈ rowHoles d.m.store d.b d.f.act []) :
    ∃ ty, typedAt d.R.tc d.m.store (RowKept.startTy d) ty e = true := by
  obtain ⟨x, u, v, hp, row, saved, hz⟩ := entry_parts d he
  exact RowKept.entry_typed (EntriesTyped.inputFacts d).2.1 hp row (by simp [heldTargets, saved, hz])

/-- An entry target holds a value on entry: its fit has no exempt place. -/
theorem entry_present (d : RowContext C P Ty) {e : Place} (he : e ∈ rowHoles d.m.store d.b d.f.act []) :
    ∃ w, d.m.store.get? e = some (.owned w) := by
  obtain ⟨x, u, v, hp, row, saved, hz⟩ := entry_parts d he
  have agree := d.agrees
  simp only [frameAgrees, fitsIn, Bool.and_eq_true] at agree
  have fit : selFitsExcept d.R.tc d.m.store [] u (rootSel d.m.store d.f.act (.refParam x)) = true := by
    have h := List.all_eq_true.mp agree.1.1.1.1.2 _ hp
    simpa [row] using h
  simp only [rootSel] at fit
  rw [saved] at fit
  cases v with
  | owned _ => simp [Held.targets] at hz
  | ref q =>
    simp only [Held.targets, Option.getD_some, List.mem_singleton] at hz
    subst hz
    simp only [selFitsExcept] at fit
    exact EntriesTyped.occupied fit
  | range b es =>
    simp only [Held.targets, Option.getD_some] at hz
    simp only [selFitsExcept] at fit
    cases hre : d.R.tc.rangeElem? u with
    | none => simp [hre] at fit
    | some el =>
      simp only [hre, List.all_eq_true] at fit
      exact EntriesTyped.occupied (fit e hz)

/-- A write the row check places under a `writes` entry lies under a reached
entry target, typed on entry. -/
theorem entry_cover (d : RowContext C P Ty) {e' : RowEntry} (he' : e' ∈ d.b.row) {r a : Place}
    (hr : r ∈ heldRowPlaces e'.path (d.m.store.root? (.binding d.f.act (entryName e'.path.param))))
    (cover : r.covers a = true) :
    ∃ z ∈ rowHoles d.m.store d.b d.f.act [], z.covers a = true ∧
      ∃ ty, typedAt d.R.tc d.m.store (RowKept.startTy d) ty z = true := by
  obtain ⟨q, hq, eqr⟩ : ∃ q ∈ heldTargets d.m.store (.binding d.f.act (entryName e'.path.param)),
      r = q.below e'.path.below := by
    unfold heldTargets
    cases root : d.m.store.root? (.binding d.f.act (entryName e'.path.param)) with
    | none => simp [root] at hr
    | some v =>
      rw [root] at hr
      exact heldRowPlaces_target hr
  subst r
  have rows : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.reached.1.2.1).2).1
  have inBody := List.mem_of_getElem? d.body
  have param := List.all_eq_true.mp (List.all_eq_true.mp rows d.b inBody) e' he'
  obtain ⟨⟨name, u, m⟩, hm, eq⟩ := List.any_eq_true.mp param
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  have inRow : d.b.inRow e'.path.param = true := List.any_eq_true.mpr ⟨e', he', by simp⟩
  refine ⟨q, ?_, ov_covers_trans (ov_covers_below _ _) cover,
    RowKept.entry_typed (EntriesTyped.inputFacts d).2.1 hm inRow hq⟩
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨_, hm, by simpa [inRow] using hq⟩

/-- A write of the row at an entry target's root lies under a reached entry
target typed on entry: one of another activation under a `writes` entry
(`writesUnderRow`), one at a state reaching it through a parameter, since
no statement of this node touches an entry target's state
(`atomicSources`); the target's root is no binding of this activation and no
constant is written. -/
theorem write_source (d : RowContext C P Ty) {e : Place} (he : e ∈ rowHoles d.m.store d.b d.f.act [])
    (w : RowAccess d.toRowRun) (wr : w.access.writes = true) (nc : ∀ c, w.access.place.root ≠ .constant c)
    (same : w.access.place.root = e.root) :
    ∃ z ∈ rowHoles d.m.store d.b d.f.act [], z.covers w.access.place = true ∧
      ∃ ty, typedAt d.R.tc d.m.store (RowKept.startTy d) ty z = true := by
  obtain ⟨x, u, v, _, row, saved, hz⟩ := entry_parts d he
  obtain ⟨ty, typed⟩ := entry_typed d he
  have mem := (RowKept.covered_here w).2
  have wf := (EntriesTyped.inputFacts d).2.2
  simp only [heldWellFormed, Bool.and_eq_true] at wf
  cases hr : e.root with
  | binding a n =>
    by_cases ha : a = d.f.act
    · subst ha
      exact absurd hr (ov_entry_outside wf.1 x saved e hz n)
    · obtain ⟨e', he', _, r, hrr, cover⟩ :=
        writesUnderRow C P Ty d.R d.m d.strand d.st d.f d.fn d.j d.b d.input d.store d.events d.ctl
          d.reached d.running d.point d.body d.state d.agrees d.result w.access mem wr
          ⟨a, n, same.trans hr, ha⟩
      exact entry_cover d he' hrr cover
  | state o =>
    rcases stateWriteSource d.reached.1 d.running d.point d.body d.result mem wr (same.trans hr) with
      ⟨e', he', _, r, hrr, cover⟩ | ⟨c, st0, node, hat, sa, hsa, l, hl, y, hy⟩
    · exact entry_cover d he' hrr cover
    · rw [RowEditEvents.node_at d.toRowRun] at hat
      simp only [Option.some.injEq, Prod.mk.injEq] at hat
      obtain ⟨rfl, rfl, rfl⟩ := hat
      obtain ⟨e'', he'', hx'⟩ := List.any_eq_true.mp row
      have hx : e''.path.param = x := beq_iff_eq.mp hx'
      exact absurd hy ((atomicSources_noLocalState d.toRowRun.atomic_sources he''
        (by rw [hx]; exact saved) (.inl hz) hr).2 sa hsa l hl y)
  | constant c => exact absurd (same.trans hr) (nc c)
  | frozen o => simp [typedAt, hr, RowKept.startTy, Realized.rootTy, stackRootTy] at typed
  | word o => simp [typedAt, hr, RowKept.startTy, Realized.rootTy, stackRootTy] at typed

/-- A place covering the storage of an outermost entry slot is no entry
target. -/
theorem entry_not_above {E : List Place} {p z : Place} {j : Nat}
    (outer : ∀ z ∈ E, z.covers (p.below [Layout.slots, j]) = true → z = p.below [Layout.slots, j])
    (hz : z ∈ E) (zp : z.covers p = true) : False := by
  have ze := outer z hz (ov_covers_trans zp (ov_covers_below p _))
  subst ze
  have len := (ov_covers_iff.mp zp).2.length_le
  simp only [Place.below, List.length_append, List.length_cons, List.length_nil] at len
  omega

theorem storage_kept (d : RowContext C P Ty) {p : Place}
    (safe : ∀ w : RowAccess d.toRowRun, w.access.writes = true →
      (∀ c, w.access.place.root ≠ .constant c) → w.access.place.covers p ≠ true) :
    RowEdit.storageAt d.R.tc d.store (RowKept.startTy d) p =
      RowEdit.storageAt d.R.tc d.m.store (RowKept.startTy d) p := by
  refine execRow_induction d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store
    d.store d.events d.ctl d.result
    (fun s _ => RowEdit.storageAt d.R.tc s (RowKept.startTy d) p =
      RowEdit.storageAt d.R.tc d.m.store (RowKept.startTy d) p) rfl ?_
  intro row s acc a added next t path step rest ih
  rcases RowKept.edit_of_advance step with eq | ⟨wr, edit, nc⟩
  · rw [← eq]; exact ih
  · have notP := safe ⟨row, s, acc, a, added, next, t, path, step, rest⟩ wr nc
    rcases edit with rfl | ⟨v, put⟩
    · exact ih
    · rw [RowEdit.storageAt_put put (fun c => absurd c notP)]
      exact ih

theorem words_kept (d : RowContext C P Ty) {p : Place}
    (safe : ∀ (w : RowAccess d.toRowRun) (i : Nat), w.access.writes = true →
      (∀ c, w.access.place.root ≠ .constant c) → w.access.place.covers (p.below [i]) ≠ true) (i : Nat) :
    wordAt d.store p i = wordAt d.m.store p i := by
  refine execRow_induction d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store
    d.store d.events d.ctl d.result (fun s _ => wordAt s p i = wordAt d.m.store p i) rfl ?_
  intro row s acc a added next t path step rest ih
  rcases RowKept.edit_of_advance step with eq | ⟨wr, edit, nc⟩
  · rw [← eq]; exact ih
  · exact (word_head (edit.head (safe ⟨row, s, acc, a, added, next, t, path, step, rest⟩ i wr nc))).symm.trans ih

/-- An outermost entry slot is counted as filled after the row exactly as
on entry: no write replaces its storage or a word of the storage's
descriptor, and its root keeps its declared type. -/
theorem occupancy_kept (d : RowContext C P Ty) {p : Place} {j : Nat}
    (he : p.below [Layout.slots, j] ∈ rowHoles d.m.store d.b d.f.act [])
    (outer : ∀ z ∈ rowHoles d.m.store d.b d.f.act [], z.covers (p.below [Layout.slots, j]) = true →
      z = p.below [Layout.slots, j]) :
    slotFilled d.R.tc d.store (d.R.rootTy d.st.frames d.store) (p.below [Layout.slots, j]) =
      slotFilled d.R.tc d.m.store (RowKept.startTy d) (p.below [Layout.slots, j]) := by
  obtain ⟨x, u, v, _, row, saved, hz⟩ := entry_parts d he
  have rootEq : d.R.rootTy d.st.frames d.store p.root = RowKept.startTy d p.root :=
    EntriesTyped.rootTy_kept (z := p.below [Layout.slots, j]) d row saved hz
  have notP : ∀ z ∈ rowHoles d.m.store d.b d.f.act [], z.covers p = true → False :=
    fun z hz zp => entry_not_above outer hz zp
  have safeP : ∀ w : RowAccess d.toRowRun, w.access.writes = true →
      (∀ c, w.access.place.root ≠ .constant c) → w.access.place.covers p ≠ true := by
    intro w wr nc cov
    obtain ⟨z, hz', zc, _⟩ := write_source d he w wr nc (ov_covers_iff.mp cov).1.symm
    exact notP z hz' (ov_covers_trans zc cov)
  apply slotFilled_same
  · rw [storageAt_root rootEq]
    exact storage_kept d safeP
  · intro T hT
    obtain ⟨we, hwe⟩ := entry_present d he
    have occ := EntriesTyped.get_owned_of_below (by simp) hwe
    have safeW : ∀ (w : RowAccess d.toRowRun) (i : Nat), w.access.writes = true →
        (∀ c, w.access.place.root ≠ .constant c) → w.access.place.covers (p.below [i]) ≠ true := by
      intro w i wr nc cov
      rcases cover_one cov with cp | eqw
      · exact safeP w wr nc cp
      · have er := congrArg Place.root eqw
        obtain ⟨z, hz', zc, ty, typed⟩ := write_source d he w wr nc er
        rw [eqw] at zc
        rcases cover_one zc with zp | zeq
        · exact notP z hz' zp
        · subst zeq
          exact word_untyped hT occ (fun c h => nc c (er.trans h)) typed
    simp only [descriptor, words_kept d safeW]

/-- The target of a reference variable valid on entry is typed and fits
with no exempt place. -/
theorem held_fit_typed (d : RowContext C P Ty) {g : Holder Ty} (gm : g ∈ d.input.holders)
    (gv : g.invalid = none) {held : Held} (hr : d.m.store.root? (.binding d.f.act g.name) = some held)
    {t : Place} (ht : t ∈ held.targets.getD []) :
    ∃ U, typedAt d.R.tc d.m.store (RowKept.startTy d) U t = true ∧
      holdsFitExcept d.R.tc d.m.store U t [] = true := by
  obtain ⟨held', ts, hr', _, _, _, _, fits⟩ := holder_of_frameAgrees d.agrees gm gv
  rw [hr] at hr'
  obtain rfl := Option.some.inj hr'
  have agree := d.agrees
  simp only [frameAgrees, refsTyped, Bool.and_eq_true] at agree
  have typed := List.all_eq_true.mp agree.1.2.1.2.2 g gm
  simp only [gv, Option.isSome_none, Bool.false_or] at typed
  unfold heldFits at fits
  unfold holderTyped at typed
  split at fits
  · rename_i u decl
    replace fits := (Bool.and_eq_true_iff.mp fits).1
    simp only [decl, bindingTyped, hr] at typed
    cases held with
    | owned => simp [Held.targets] at ht
    | ref q =>
      simp only [Held.targets, Option.getD_some, List.mem_singleton] at ht
      subst ht
      exact ⟨u, typed, by simpa [Held.sel?, selFitsExcept] using fits⟩
    | range b es =>
      simp only [Held.targets, Option.getD_some] at ht
      cases hre : d.R.tc.rangeElem? u with
      | none => simp [Held.sel?, selFitsExcept, hre] at fits
      | some el =>
        have elem := EntriesTyped.elem_of_rangeElem hre
        simp only [Held.sel?, selFitsExcept, hre, elem, List.all_eq_true] at typed fits
        exact ⟨el, typed t ht, fits t ht⟩
  · contradiction

/-- An outermost entry slot under the target of a reference variable valid
on entry is counted as filled on entry: the window it is a slot of lies
under that target, whose fit gives it the shape of [WIN-1], and the slot
holds a value. -/
theorem counted (d : RowContext C P Ty) {p q : Place} {j : Nat}
    (he : p.below [Layout.slots, j] ∈ rowHoles d.m.store d.b d.f.act [])
    (src : ∃ g ∈ d.input.holders, g.invalid = none ∧ ∃ held,
      d.m.store.root? (.binding d.f.act g.name) = some held ∧ ∃ t ∈ held.targets.getD [], t.covers q = true)
    (qe : q.covers (p.below [Layout.slots, j]) = true) (ne : q ≠ p.below [Layout.slots, j])
    (nonconst : ∀ x, q.root ≠ .constant x) :
    slotFilled d.R.tc d.m.store (RowKept.startTy d) (p.below [Layout.slots, j]) = true := by
  obtain ⟨g, gm, gv, held, hr, t, ht, tq⟩ := src
  cases hT : RowEdit.storageAt d.R.tc d.m.store (RowKept.startTy d) p with
  | none => exact slotFilled_none hT
  | some T =>
    obtain ⟨we, hwe⟩ := entry_present d he
    obtain ⟨vp, hvp⟩ := EntriesTyped.get_owned_of_below (by simp) hwe
    obtain ⟨U, typedT, fitT⟩ := held_fit_typed d gm gv hr ht
    have te : t.covers (p.below [Layout.slots, j]) = true := ov_covers_trans tq qe
    have qroot : q.root = t.root := (ov_covers_iff.mp tq).1
    have proot : p.root = t.root := (ov_covers_iff.mp te).1
    have tnc : ∀ c, t.root ≠ .constant c := fun c h => nonconst c (qroot.trans h)
    have pnc : ∀ c, p.root ≠ .constant c := fun c h => tnc c (proot.symm.trans h)
    rcases cover_two te with tp | t1 | t2
    · obtain ⟨vt, nt, hvt, fitvt⟩ := fits_no_holes fitT
      obtain ⟨u0, hu0, walkT⟩ := typed_walk typedT tnc
      obtain ⟨u1, hu1, walkP, el, hel⟩ := storage_walk hT ⟨vp, hvp⟩
      rw [← proot] at hu0 walkT
      have same : u0 = u1 := Option.some.inj (hu0.symm.trans hu1)
      subst same
      obtain ⟨_, l, hl⟩ := ov_covers_iff.mp tp
      have step := RowKept.walk_suffix l t.path walkT
      have tEq : (⟨p.root, []⟩ : Place).below t.path = t :=
        (place_below (p := ⟨p.root, []⟩) (l := t.path) proot.symm (List.nil_append _).symm).symm
      rw [hl, walkP, tEq, RowKept.walk_owned hvt] at step
      have hat : vt.at? l = some vp := at_of_get hvt (by rw [← place_below proot hl.symm]; exact hvp)
      obtain ⟨m, fitP⟩ := fit_project l fitvt step.symm hat
      exact filled_of_fit hT hel hvp fitP hwe
    · exfalso
      rw [t1] at typedT
      exact word_untyped hT ⟨vp, hvp⟩ pnc typedT
    · exfalso
      rw [t2] at tq
      exact ne (covers_antisymm qe tq)

/-- The root of a formed place is a slot path's (`slotRootTyped`). -/
theorem formed_root (d : RowContext C P Ty) {e : Ev Ty} (he : e ∈ d.node.evs) {name : String}
    (bound : name ∈ e.boundRefs) {p : RPlace Ty} (place : e.formedPlace d.context name = some p) :
    ∃ p0 : RPlace Ty, slotRootTyped d.b p0 = true ∧ p0.root = p.root := by
  have typed := (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atNode) he).1
  cases e with
  | formRef x q =>
    have eq : name = x := by simpa [Ev.boundRefs] using bound
    have ep : q = p := by simpa [Ev.formedPlace, eq] using place
    subst p
    simp only [evTyped] at typed
    split at typed
    · simp only [Bool.and_eq_true] at typed
      exact ⟨q, typed.1, rfl⟩
    · contradiction
  | formRange x base lo hi =>
    have eq : name = x := by simpa [Ev.boundRefs] using bound
    cases ht : d.context.body.placeTy d.context.tc base with
    | none => simp [Ev.formedPlace, eq, ht] at place
    | some t =>
      have ep : base.extend [.range t lo hi] = p := by simpa [Ev.formedPlace, eq, ht] using place
      subst p
      simp only [evTyped] at typed
      split at typed
      · simp only [Bool.and_eq_true] at typed
        exact ⟨_, (slot_path_typed typed.1 (by simp [RPlace.extend, StepR.isSlot])).1, rfl⟩
      · contradiction
  | selectRef q tag bs =>
    obtain ⟨⟨y, i⟩, _, eqp⟩ := Option.map_eq_some_iff.mp place
    have ep : q.extend [.payload tag i] = p := eqp
    subst p
    simp only [evTyped, Bool.and_eq_true] at typed
    have checks := typed.2
    split at checks
    · simp only [Bool.and_eq_true] at checks
      exact ⟨q, checks.1, rfl⟩
    · contradiction
  | formEntries x m keys i =>
    have eq : name = x := by simpa [Ev.boundRefs] using bound
    have ep : m.extend [.keys i] = p := by simpa [Ev.formedPlace, eq] using place
    subst p
    simp only [evTyped] at typed
    split at typed
    · simp only [Bool.and_eq_true] at typed
      exact ⟨m, typed.1.1.1.1, rfl⟩
    · contradiction
  | _ => simp [Ev.boundRefs] at bound

theorem rootSel_targets {st : Store} {act : ActId} {y : String} {x : Sel}
    (h : rootSel st act (.refParam y) = some x) :
    ∀ q ∈ x.places, q ∈ heldTargets st (.binding act (entryName y)) := by
  intro q hq
  simp only [rootSel] at h
  unfold heldTargets
  cases hr : st.root? (.binding act (entryName y)) with
  | none => simp [hr] at h
  | some v =>
    rw [hr] at h
    cases v with
    | owned _ => simp at h
    | ref q' =>
      simp only [Option.some.injEq] at h
      subst h
      simpa [Held.targets, Sel.places] using hq
    | range b es =>
      simp only [Option.some.injEq] at h
      subst h
      simpa [Held.targets, Sel.places] using hq

/-- A name an earlier event of the node binds has a capture. -/
theorem captures_isSome (d : RowContext C P Ty) {pre : List (Ev Ty)} {name : String}
    (h : name ∈ pre.flatMap Ev.boundRefs) : ((d.captures pre).refs.lookup name).isSome = true := by
  have names := nodeCaptures_names d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input pre
  apply lookup_isSome
  have hm : name ∈ (nodeCaptures d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input pre).map
      RefCapture.name := by
    rw [names]
    exact h
  simpa [CaptureState.refs, nodeCaptures, RowRun.captures, List.map_map, Function.comp_def] using hm

/-- A selection a binder of the node is formed with is traced, where the
records before the event are: its steps stay under where it starts
(`fresh_under`), at a reached parameter's entry target, a binding or a
constant, or through a reference variable, which an earlier record of the
row binds or, unbound so far, holds what it held valid on entry. -/
theorem formed_traced (d : RowContext C P Ty) {acc : List RowEvent} (ih : RecordsTraced d acc)
    {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store} {prior : List RowEvent}
    (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior)
    (sub : ∀ ev ∈ prior, ev ∈ acc) {name : String} (bound : name ∈ e.boundRefs) {p : RPlace Ty} {sel : Sel}
    (place : e.formedPlace d.context name = some p)
    (fresh : RowEdit.fresh d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act
      (boundSoFar d.f.act prior) p = some sel) :
    ∀ q ∈ sel.places, Traced d q := by
  have he : e ∈ d.node.evs := by simp [split]
  obtain ⟨ready, _⟩ := RowOccupied.formed_ready (RowBinding.event_clean (d := d) split) bound place
  have nd := RowBinding.fresh_suffix fresh
  obtain ⟨p0, typed0, root0⟩ := formed_root d he bound place
  cases ref : holderOf d.context p with
  | none =>
    have plain : .deref ∉ p.steps := by simpa [writtenSteps, ref] using nd
    unfold RowEdit.fresh at fresh
    rw [RowBinding.direct_resolution plain] at fresh
    obtain ⟨x, root, under⟩ := fresh_under p.steps _ fresh
    intro q hq
    obtain ⟨y, hy, cover⟩ := under q hq
    refine Traced.mono ?_ cover
    cases hr : p.root with
    | refParam y' =>
      rw [hr] at root root0
      have start : rootSel d.m.store d.f.act (.refParam y') = some x := by
        simpa only [formationStore, rootSel, Store.root?_setRoot_self] using root
      simp only [slotRootTyped, root0, Bool.and_eq_true, beq_iff_eq] at typed0
      obtain ⟨row, mode⟩ := typed0
      obtain ⟨⟨y'', t'', m''⟩, found, meq⟩ := Option.map_eq_some_iff.mp mode
      have hname : y'' = y' := by simpa using List.find?_some found
      have hm : m'' = .ref := meq
      subst hname
      subst hm
      have hp := List.mem_of_find?_eq_some found
      refine .inr (.inr (.inl ⟨y, ?_, ov_covers_refl y⟩))
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨_, hp, by simpa [row] using rootSel_targets start y hy⟩
    | binding x0 =>
      rw [hr] at root
      simp only [rootSel, Option.some.injEq] at root
      subst x
      simp only [Sel.places, List.mem_singleton] at hy
      subst hy
      exact .inl (by simp [outsideAct, Place.binding])
    | constant c =>
      rw [hr] at root
      simp only [rootSel, Option.some.injEq] at root
      subst x
      simp only [Sel.places, List.mem_singleton] at hy
      subst hy
      exact .inr (.inl ⟨c, rfl⟩)
    | state o =>
      rw [hr] at root0
      simp [slotRootTyped, root0] at typed0
  | some name' =>
    obtain ⟨g, found, valid⟩ := ready.1 name' ref
    have named : g.name = name' := by simpa using List.find?_some found
    subst name'
    obtain ⟨ss, rfl, isRef⟩ := RowBinding.holder_shape ref
    have user : machineName g.name = false := by
      obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
      apply RowOccupied.declared_user names (List.mem_of_getElem? d.body)
      change d.b.isRef g.name = true at isRef
      cases hd : d.b.decl? g.name with
      | none => simp [Body.isRef, hd] at isRef
      | some _ => rfl
    cases lk : (boundSoFar d.f.act prior).lookup g.name with
    | some o =>
      cases o with
      | none =>
        have suffix : ss.foldl (fun o b => o.bind fun y => RowEdit.freshStep d.context.tc (d.R.val d.m d.f) s
            (d.R.rootTy d.st.frames s) y b) none = some sel := by
          simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, lk] using fresh
        obtain ⟨_, bad, _⟩ := fresh_under ss none suffix
        cases bad
      | some x =>
        have suffix : ss.foldl (fun o b => o.bind fun y => RowEdit.freshStep d.context.tc (d.R.val d.m d.f) s
            (d.R.rootTy d.st.frames s) y b) (some x) = some sel := by
          simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, lk] using fresh
        obtain ⟨ts, base, rec, pick⟩ := lookup_record lk
        have places := recordSel_places pick
        obtain ⟨x', hx', under⟩ := fresh_under ss (some x) suffix
        obtain rfl := Option.some.inj hx'
        intro q hq
        obtain ⟨y, hy, cover⟩ := under q hq
        exact Traced.mono (ih g.name ts base (sub _ rec) user y (by rw [← places]; exact hy)) cover
    | none =>
      cases hs : (s.root? (.binding d.f.act g.name)).bind Held.sel? with
      | none =>
        have suffix : ss.foldl (fun o b => o.bind fun y => RowEdit.freshStep d.context.tc (d.R.val d.m d.f) s
            (d.R.rootTy d.st.frames s) y b) none = some sel := by
          simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, lk, hs] using fresh
        obtain ⟨_, bad, _⟩ := fresh_under ss none suffix
        cases bad
      | some x =>
        have suffix : ss.foldl (fun o b => o.bind fun y => RowEdit.freshStep d.context.tc (d.R.val d.m d.f) s
            (d.R.rootTy d.st.frames s) y b) (some x) = some sel := by
          simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, lk, hs] using fresh
        obtain ⟨held, hheld, hsel⟩ := Option.bind_eq_some_iff.mp hs
        have targets := sel_targets hsel
        have init : d.m.store.root? (.binding d.f.act g.name) = some held := by
          obtain ⟨_, _, row, path, _⟩ := id cut
          rcases RowPrefix.reference_origin path (d.cut_claims cut) hheld targets with init | rec
          · exact init
          · have bound' := lookup_isSome (List.mem_map.mpr ⟨_, record_mem rec, rfl⟩)
            rw [lk] at bound'
            cases bound'
        have pos := d.position_of_boundary pre s prior cut
        have hin : (d.captures pre).input = pre.foldl (fun st e => (evStep d.context st e).1) d.input :=
          pos.2.2.1
        have gmem : g ∈ (pre.foldl (fun st e => (evStep d.context st e).1) d.input).holders := by
          rw [← hin]
          exact List.mem_of_find?_eq_some found
        have free : g.name ∉ pre.flatMap refWrites := by
          intro hw
          obtain ⟨e', he', hw'⟩ := List.mem_flatMap.mp hw
          unfold refWrites at hw'
          rcases List.mem_append.mp hw' with hb | ha
          · have inPre : g.name ∈ pre.flatMap Ev.boundRefs := List.mem_flatMap.mpr ⟨e', he', hb⟩
            have inNode : g.name ∈ d.node.evs.flatMap Ev.boundRefs := by
              rw [split, List.flatMap_append]
              exact List.mem_append_left _ inPre
            have eqLk := ((rowPrefixBindings C P Ty d).2 pre s prior cut).1 g.name inNode
            rw [lk] at eqLk
            have isSome := captures_isSome d inPre
            rw [← eqLk] at isSome
            cases isSome
          · cases e' with
            | atomicBegin y q0 g0 =>
              have whole := d.toRowRun.atomic_only
                (show Ev.atomicBegin y q0 g0 ∈ d.node.evs by rw [split]; exact List.mem_append_left _ he')
              rw [split] at whole
              have h1 := List.length_pos_of_mem he'
              have h2 := congrArg List.length whole
              simp only [List.length_append, List.length_cons, List.length_nil] at h2
              omega
            | _ => simp at ha
        have gin := EntryHolder.earlier_of_unbound (h := g) (input := d.input) d.context pre free valid gmem
        obtain ⟨x', hx', under⟩ := fresh_under ss (some x) suffix
        obtain rfl := Option.some.inj hx'
        intro q hq
        obtain ⟨y, hy, cover⟩ := under q hq
        exact .inr (.inr (.inr (.inr ⟨g, gin, valid, held, init, y, by rw [targets]; exact hy, cover⟩)))

/-- Every binding record of a user reference variable in the row selects
traced places, by induction over the row's accesses: the source records
read only the records before their event. -/
theorem records_traced (d : RowContext C P Ty) : RecordsTraced d d.events := by
  refine execRow_induction d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store
    d.store d.events d.ctl d.result (fun _ acc => RecordsTraced d acc)
    (fun _ _ _ mem => absurd mem List.not_mem_nil) ?_
  intro row u0 acc a added next t path step rest ih
  intro r ts base mem user q hq
  rcases List.mem_append.mp mem with old | new
  · exact ih r ts base old user q hq
  rcases (rowPrefixBindings C P Ty d).1.2 ⟨row, u0, acc, a, added, next, t, path, step, rest⟩ _ ts base new with
    transfer | atomic | ⟨pre, e, post, i, name, split, slot, _, source⟩
  · simp [d.source_not_transfer user ts base] at transfer
  · obtain ⟨y, q0, g0, last, _⟩ := atomicBindMatches_root atomic
    obtain ⟨o, rfl, rfl⟩ := RowOccupied.atomic_shape atomic
    rw [List.mem_singleton.mp hq]
    exact .inr (.inr (.inr (.inl ⟨⟨o, rfl⟩, List.any_eq_true.mpr ⟨_, Ev.mem_of_getLast? last, rfl⟩⟩)))
  · unfold RowAccess.sourceAt at source
    obtain ⟨lower, index, _, s', sel, reads, snap, capture, pick, _⟩ := source
    obtain ⟨s, prior, before⟩ := d.boundary_exists pre ⟨e :: post, split.symm⟩
    have pos := d.position_of_boundary pre s prior before
    have snap0 : d.snapshot (d.captures pre).accesses = some s := pos.2.2.2.1
    have eqs : s' = s := Option.some.inj (snap.symm.trans snap0)
    subst s'
    have bound : name ∈ e.boundRefs := List.mem_of_getElem? slot
    obtain ⟨p, sel', reads', place, capture', _, _, _, _, fresh⟩ :=
      (((rowPrefixBindings C P Ty d).2 pre s prior before).2 e post split) name bound
    have eqSel : sel' = sel := congrArg (fun x : Store × Sel × List (Nat × Place) => x.2.1)
      (Option.some.inj (capture'.symm.trans capture))
    subst sel'
    obtain ⟨tail, hfull⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
    obtain ⟨v, rest', hadd⟩ := step.starts
    obtain ⟨_, _, row0, path0, rest0⟩ := id before
    obtain ⟨tail0, h0⟩ := own_execRow_extends _ _ _ _ _ _ _ rest0
    have lo : (d.captures pre).accesses + e.boundRefs.length ≤ (d.captures (pre ++ [e])).accesses := lower
    have idx : (RowEvent.accesses acc).length =
        (d.captures (pre ++ [e])).accesses - e.boundRefs.length + i := index
    have cnt : (d.captures pre).accesses = (RowEvent.accesses prior).length := pos.2.1
    have pref := prior_prefix hfull hadd h0 (by omega)
    rw [← recordSel_places pick] at hq
    exact formed_traced d ih split before (fun ev h => pref.subset h) bound place fresh q hq

/-- Each place a valid output holder selects at the row's end is traced:
its binding is its last record's, or what it held on entry when the row
records none, and then it was valid on entry (`rowEntryHolder`). -/
theorem target_traced (d : RowContext C P Ty) {h : Holder Ty} {w : RowSelection Ty}
    (mem : h ∈ d.output.holders) (valid : h.invalid = none)
    (selected : RowSelected d.toRowRun h d.store d.events w) : ∀ q ∈ w.targets, Traced d q := by
  intro q hq
  obtain ⟨_, _, row, path, _⟩ := d.finalBoundary
  rcases origin_last path (d.cut_claims d.finalBoundary) selected.root selected.places with
    ⟨init, free⟩ | rec
  · exact .inr (.inr (.inr (.inr ⟨h, rowEntryHolder C P Ty d h mem valid free, valid, w.held, init, q,
      by rw [selected.places]; exact hq, ov_covers_refl q⟩)))
  · exact records_traced d h.name w.targets w.held.support rec (d.output_user mem) q hq

end Run
end OuterEntry

open OuterEntry in
/-- Part 6c2c (#1576): an outermost entry slot under a larger selection
outside the activation that no pending destination covers counts as filled
after the row. -/
theorem rowOuterEntryOccupied : RowOuterEntryOccupied := by
  intro C P Ty instCode instEq d h w mem valid selected _
  dsimp only
  intro q hq outside nonconst notUnder e he qe ne _ outer
  rcases target_traced d mem valid selected q hq with h1 | ⟨c, hc⟩ | ⟨z, hz, zc⟩ | ⟨⟨o, ho⟩, hb⟩ | src
  · rw [outside] at h1
    cases h1
  · exact absurd hc (nonconst c)
  · rw [notUnder z hz] at zc
    cases zc
  · have eroot : e.root = .state o := (ov_covers_iff.mp qe).1.trans ho
    have hb' := (d.toRowRun.entry_state he eroot).2.1
    rw [hb] at hb'
    cases hb'
  · rcases slot_cases (tc := d.R.tc) e with filled | ⟨p, j, rfl⟩
    · exact filled _ _
    · rw [occupancy_kept d he outer]
      exact counted d he src qe ne nonconst

end Kernel
