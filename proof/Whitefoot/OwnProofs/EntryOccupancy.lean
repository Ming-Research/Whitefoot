import Whitefoot.OwnProofs.RowEntriesTyped
import Whitefoot.OwnProofs.RowFormed
import Whitefoot.OwnProofs.ConstantsKept
import Whitefoot.OwnProofs.ExitBinderSet

/-!
# Part L4, block D, part 4c (#1636): a filled entry slot stays filled

At each event boundary of a row a reached entry target outside the activation
that was a filled slot when the row started is still one
(`entryOccupancyKept`). The window at `p`, whose slot `t` is an entry target,
keeps its storage type and its descriptor through every access of the row
(`occupancy_kept`):

* no write replaces `p` or a place above it, which would replace a proper
  ancestor of an entry target (`EntriesTyped.protected_write`);
* a write of a word of `p` can only be the length write of an end take whose
  window is `p` (`word_write`). The row covers the slot that take consumes,
  and a row entry's path stops before a window part (`RowStep`), so the entry
  is over the window (`underRow_part`) and its selection covers `p`. A
  `writes` entry's selection covers no proper ancestor of an entry target
  (`EntriesTyped.covered_protected`), so no such take runs (`no_take`);
* the declared type of `t`'s root is the one the row started with
  (`EntriesTyped.rootTy_step`).

If a row entry's path could end in a window part, an entry for `t` beside one
for the window's `len` could cover the take of another slot of the same
window, and the second clause would need the two slots compared.

Each reached entry target strictly under another is a filled slot when the row
starts: the target above it fits its type with no exempt place, so the window
between the two has the shape of [WIN-1] and counts the slots that hold a
value (`filled_under`). With the first result it is one at every boundary
(`entryInnerFilled`).
-/

namespace Kernel
namespace EntryOccupancy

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

/-- A descriptor word of a storage holding a value is no part a walk from its
root types (`lean-model-leaves-references-to-descriptor-words-out`). -/
theorem word_untyped {s : Store} {rt : Root → Option Ty} {p : Place} {T : Ty} {i : Nat} {u ty : Ty}
    (base : RowEdit.storageAt tc s rt p = some T) (occ : ∃ v, s.get? p = some (.owned v))
    (root : rt p.root = some u) (walk : RowKept.walk tc s ⟨p.root, []⟩ u (p.path ++ [i]) = some ty) : False := by
  obtain ⟨u', hu, walkP, el, hel⟩ := storage_walk base occ
  obtain rfl := Option.some.inj (hu.symm.trans root)
  have step := RowKept.walk_suffix [i] p.path walkP
  rw [step, RowKept.walk_short hel i] at walk
  cases walk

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

section Run
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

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

/-- A target of a reference binding that is typed and fits with no exempt
place is typed and fits at one type. -/
theorem target_fit {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {act : ActId} {u : Ty} {n : String}
    {held : Held} (saved : s.root? (.binding act n) = some held) (typed : bindingTyped tc s rt act u n = true)
    (fits : selFitsExcept tc s [] u held.sel? = true) {t : Place} (ht : t ∈ held.targets.getD []) :
    ∃ U, typedAt tc s rt U t = true ∧ holdsFitExcept tc s U t [] = true := by
  simp only [bindingTyped, saved] at typed
  cases held with
  | owned => simp [Held.targets] at ht
  | ref q =>
    simp only [Held.targets, Option.getD_some, List.mem_singleton] at ht
    subst ht
    exact ⟨u, typed, by simpa [Held.sel?, selFitsExcept] using fits⟩
  | range b es =>
    simp only [Held.targets, Option.getD_some] at ht
    cases hre : tc.rangeElem? u with
    | none => simp [Held.sel?, selFitsExcept, hre] at fits
    | some el =>
      have elem := EntriesTyped.elem_of_rangeElem hre
      simp only [Held.sel?, selFitsExcept, hre, elem, List.all_eq_true] at typed fits
      exact ⟨el, typed t ht, fits t ht⟩

/-- An entry target is typed when the row starts and fits there with no exempt
place. -/
theorem entry_fit (d : RowContext C P Ty) {e : Place} (he : e ∈ rowHoles d.m.store d.b d.f.act []) :
    ∃ U, typedAt d.R.tc d.m.store (RowKept.startTy d) U e = true ∧
      holdsFitExcept d.R.tc d.m.store U e [] = true := by
  obtain ⟨x, u, v, hp, row, saved, hz⟩ := entry_parts d he
  have agree := d.agrees
  simp only [frameAgrees, fitsIn, Bool.and_eq_true] at agree
  have fit : selFitsExcept d.R.tc d.m.store [] u (rootSel d.m.store d.f.act (.refParam x)) = true := by
    have h := List.all_eq_true.mp agree.1.1.1.1.2 _ hp
    simpa [row] using h
  have sel : rootSel d.m.store d.f.act (.refParam x) = v.sel? := by
    simp only [rootSel, saved]
    cases v <;> rfl
  rw [sel] at fit
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have ok := List.all_eq_true.mp (EntriesTyped.inputFacts d).2.1 i
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
  simp only [hi, row, Bool.not_true, Bool.false_or, Bool.and_eq_true] at ok
  exact target_fit saved ok.1 fit hz

/-- An entry target holds a value when the row starts. -/
theorem entry_present (d : RowContext C P Ty) {e : Place} (he : e ∈ rowHoles d.m.store d.b d.f.act []) :
    ∃ w, d.m.store.get? e = some (.owned w) := by
  obtain ⟨_, _, fit⟩ := entry_fit d he
  exact EntriesTyped.occupied fit

/-- A target of a parameter the row reaches is an entry target of the row. -/
theorem target_hole (d : RowContext C P Ty) {name : String} (inRow : d.b.inRow name = true) {q : Place}
    (hq : q ∈ heldTargets d.m.store (.binding d.f.act (entryName name))) :
    q ∈ rowHoles d.m.store d.b d.f.act [] := by
  have rows : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.reached.1.2.1).2).1
  obtain ⟨e, he, named⟩ := List.any_eq_true.mp inRow
  have param := List.all_eq_true.mp (List.all_eq_true.mp rows d.b (List.mem_of_getElem? d.body)) e he
  obtain ⟨⟨x, u, m⟩, hm, eq⟩ := List.any_eq_true.mp param
  simp only [Bool.and_eq_true, beq_iff_eq] at eq named
  obtain ⟨rfl, rfl⟩ := eq
  subst named
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨_, hm, by simpa [inRow] using hq⟩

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

/-! ## A window that has an entry target as a slot -/

/-- No end take of the row has a window with an entry target below it. The row
covers the consumed slot, so a `writes` entry covers the window, and what a
`writes` entry selects covers no proper ancestor of an entry target. -/
theorem no_take (d : RowContext C P Ty) {p : Place} {l : Path} (below : l ≠ [])
    (he : p.below l ∈ rowHoles d.m.store d.b d.f.act []) (nc : ∀ c, p.root ≠ .constant c)
    {pre post : List (Ev Ty)} {op : RPlace Ty} {dest : String} {s : Store} {prior : List RowEvent}
    (events : d.node.evs = pre ++ .pop op dest :: post) (boundary : d.boundary pre s prior)
    (k : d.toRowRun.TakeAccesses pre op dest s prior) (window : k.window = p) : False := by
  obtain ⟨x, _, v, _, row, saved, hz⟩ := entry_parts d he
  obtain ⟨G, entry⟩ := d.shares
  have shared := RowShares.shared_of_witnesses
    (RowShares.rowBoundaryWitnesses C P Ty d G entry pre s prior boundary)
  have roots := (d.comparisonAt boundary).2
  have facts := ((rowPrefixCorrespondence C P Ty d).2.2.1 k.len).2 _ _ _ k.lenEvent
  have fresh := (RowPop.window_typed k facts.2.2.2.1).1
  obtain ⟨loc, member, nd, holds, _⟩ :=
    RowBinding.take_location events boundary k.type roots shared fresh
  have here : concretizesB d.R.tc (d.R.val d.m d.f) s d.f.act loc p = true := by
    apply locHolds_concretizesB holds
    simp [Sel.places, window]
  obtain ⟨_, _, _, _, _, rowsCovered, _⟩ := d.reached.1
  have slot : (⟨.consume, (resolve (d.captures pre).input op).map (·.extend [.part k.windowTy .last]), false,
      some (op.extend [.part k.windowTy .last])⟩ : SAccess Ty) ∈
        nodeAccesses d.context d.input d.node.evs := by
    rw [events, (d.toRowRun.capturePositions pre).2.2.2 (.pop op dest :: post), nodeAccessesFrom]
    have type : d.context.body.placeTy d.context.tc op = some k.windowTy := k.type
    apply List.mem_append_right
    apply List.mem_append_left
    simp [evAccesses, type]
  have covered := List.all_eq_true.mp
    (nodeAccessesUnderRow (RowEditEvents.node_at d.toRowRun) rowsCovered) _ slot
  have under : underRow d.context.tc d.context.proves d.context.body.row true loc = true :=
    underRow_part (List.all_eq_true.mp covered _ (List.mem_map.mpr ⟨loc, member, rfl⟩))
  obtain ⟨r, hr, cover⟩ := rootCovers nd here
  have sameRoot : p.root = r.root := (ov_covers_iff.mp cover).1
  cases root : loc.known.root with
  | refParam y =>
    obtain ⟨e, mem, writes, _, q, hq, qp⟩ := selectedEntry under here (.inr ⟨y, root⟩)
    have start : selPlaces d.R.tc (d.R.val d.m d.f) s d.f.act e.path.place =
        selPlaces d.R.tc (d.R.val d.m d.f) d.m.store d.f.act e.path.place := by
      have same : concretize d.R.tc (d.R.val d.m d.f) s d.f.act e.path.place =
          concretize d.R.tc (d.R.val d.m d.f) d.m.store d.f.act e.path.place := by
        change (e.path.steps.map RowStep.toStepR).foldl (ovStep d.R.tc (d.R.val d.m d.f) s)
            (rootSel s d.f.act (.refParam e.path.param)) =
          (e.path.steps.map RowStep.toStepR).foldl (ovStep d.R.tc (d.R.val d.m d.f) d.m.store)
            (rootSel d.m.store d.f.act (.refParam e.path.param))
        rw [fold_rowSteps, fold_rowSteps, roots]
      rw [ov_selPlaces, ov_selPlaces, same]
    have hq' : q ∈ selPlaces d.R.tc (d.R.val d.m d.f) s d.f.act e.path.place := hq
    rw [start, selPlaces_entry] at hq'
    refine EntriesTyped.covered_protected d row saved hz mem writes hq' qp p (ov_covers_below p l) ?_
      (ov_covers_refl p)
    have pos := List.length_pos_iff.mpr below
    simp only [Place.below, List.length_append]
    omega
  | binding y =>
    rw [root] at hr
    have eq : r = Place.binding d.f.act y := ov_mem_one.mp hr
    have wf := (EntriesTyped.inputFacts d).2.2
    simp only [heldWellFormed, Bool.and_eq_true] at wf
    exact ov_entry_outside wf.1 x saved _ hz y (sameRoot.trans (congrArg Place.root eq))
  | constant c =>
    rw [root] at hr
    have eq : r = ⟨.constant c, []⟩ := ov_mem_one.mp hr
    exact nc c (sameRoot.trans (congrArg Place.root eq))
  | state y =>
    rw [root] at hr
    simp only [rootSel] at hr
    split at hr
    · rename_i o _ _
      have eq : r = ⟨.state o, []⟩ := ov_mem_one.mp hr
      have state : (p.below l).root = .state o := sameRoot.trans (congrArg Place.root eq)
      refine (d.toRowRun.entry_state he state).2.2 _ slot _ (List.mem_map.mpr ⟨loc, member, rfl⟩) y ?_
      cases loc <;> exact root
    · exact absurd hr ov_mem_none

/-- A word of a storage that is not its slots is written by nothing but the
length write of an end take whose window is the storage: every other access
that is no read is at a typed address or a whole binding. -/
theorem word_write (d : RowContext C P Ty) (x : RowAccess d.toRowRun) (nr : x.access.kind ≠ .read)
    {p : Place} {T : Ty} {i : Nat}
    (storage : RowEdit.storageAt d.R.tc x.before (d.R.rootTy d.st.frames x.before) p = some T)
    (word : i ≠ Layout.slots) (place : x.access.place = p.below [i]) :
    ∃ pre op dest post s prior, d.node.evs = pre ++ .pop op dest :: post ∧ d.boundary pre s prior ∧
      ∃ k : d.toRowRun.TakeAccesses pre op dest s prior, k.window = p := by
  have untyped : ∀ {t : Ty},
      RowEdit.addressTy d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access.place = some t → False := by
    intro t typed
    have apart := RowEditAccess.word_apart storage word typed
    rw [place, ov_covers_refl] at apart
    cases apart
  rcases RowEditAccess.access_place x nr with
    ⟨_, _, ⟨t, typed⟩ | ⟨y, whole, _⟩⟩ | ⟨pre, op, dest, post, sa, events, atEvent, nonread, written⟩
  · exact (untyped typed).elim
  · have path := congrArg Place.path (place.symm.trans whole)
    simp [Place.below, Place.binding] at path
  · obtain ⟨s, prior, boundary⟩ := d.toRowRun.boundary_exists pre ⟨_, events.symm⟩
    obtain ⟨k⟩ := d.toRowRun.take_accesses pre op dest post events s prior boundary
    refine ⟨pre, op, dest, post, s, prior, events, boundary, k, ?_⟩
    rcases k.accesses x sa atEvent nonread written with take | shorten
    · obtain ⟨before, access⟩ := RowPop.matching_access (take.trans k.takeIndex.symm)
      obtain ⟨_, _, _, _, typed⟩ := k.takeOperand (op.extend [.part k.windowTy .last]) rfl
      obtain ⟨t, _, typed⟩ := RowEditClass.typed_address typed
        (by rw [k.takeKind]; decide) (by intro write; rw [k.takeKind] at write; cases write)
      rw [← before, ← access] at typed
      exact (untyped typed).elim
    · obtain ⟨_, access⟩ := RowPop.matching_access (shorten.trans k.shortenIndex.symm)
      have eq : k.window.below [Layout.len] = p.below [i] :=
        ((congrArg Access.place access).trans k.shortenPlace).symm.trans place
      have root := congrArg Place.root eq
      have path := congrArg Place.path eq
      change k.window.root = p.root at root
      change k.window.path ++ [Layout.len] = p.path ++ [i] at path
      have path' := (List.append_inj' path rfl).1
      have same := place_below (l := []) root (by rw [path', List.append_nil])
      exact same.trans (by cases p; simp [Place.below])

/-- The storage at `p` in store `s` is the one the row started with: the
declared type of its root, its type, and where there is one the words of its
descriptor. -/
private structure WindowKept (d : RowContext C P Ty) (p : Place) (s : Store) : Prop where
  root : d.R.rootTy d.st.frames s p.root = RowKept.startTy d p.root
  storage : RowEdit.storageAt d.R.tc s (RowKept.startTy d) p =
    RowEdit.storageAt d.R.tc d.m.store (RowKept.startTy d) p
  words : ∀ T, RowEdit.storageAt d.R.tc d.m.store (RowKept.startTy d) p = some T →
    ∀ i, i ≠ Layout.slots → wordAt s p i = wordAt d.m.store p i

private theorem window_step (d : RowContext C P Ty) {p : Place} {j : Nat}
    (he : p.below [Layout.slots, j] ∈ rowHoles d.m.store d.b d.f.act [])
    (x : RowAccess d.toRowRun) (before : WindowKept d p x.before) : WindowKept d p x.after := by
  obtain ⟨rootEq, storage, words⟩ := before
  obtain ⟨name, _, v, _, row, saved, hz⟩ := entry_parts d he
  have root' : d.R.rootTy d.st.frames x.after p.root = RowKept.startTy d p.root :=
    (EntriesTyped.rootTy_step d x row saved hz).trans rootEq
  rcases RowKept.edit_of_advance x.advance with same | ⟨wr, edit, nc⟩
  · rw [← same]
    exact ⟨rootEq, storage, words⟩
  obtain ⟨ty, typed⟩ := entry_typed d he
  have notP : x.access.place.covers p ≠ true :=
    EntriesTyped.protected_write d row saved hz typed x wr nc p (ov_covers_below p _)
      (by simp [Place.below])
  refine ⟨root', ?_, ?_⟩
  · rcases edit with same | ⟨w, put⟩
    · rw [← same]
      exact storage
    · rw [RowEdit.storageAt_put put (fun c => absurd c notP)]
      exact storage
  · intro T hT i word
    have notWord : x.access.place.covers (p.below [i]) ≠ true := by
      intro cover
      rcases cover_one cover with above | place
      · exact notP above
      have nr : x.access.kind ≠ .read := by
        intro read
        simp [Access.writes, read] at wr
      obtain ⟨pre, op, dest, post, s, prior, events, boundary, k, window⟩ :=
        word_write d x nr (by rw [storageAt_root rootEq, storage]; exact hT) word place
      exact no_take d (by simp) he (fun c h => nc c (by rw [place]; exact h)) events boundary k window
    exact (word_head (edit.head notWord)).symm.trans (words T hT i word)

/-- At each event boundary a reached entry target is counted as a filled slot
exactly where it was when the row started. -/
theorem occupancy_kept (d : RowContext C P Ty) {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (cut : d.boundary pre s prior) {t : Place} (ht : t ∈ rowHoles d.m.store d.b d.f.act []) :
    slotFilled d.R.tc s (d.R.rootTy d.st.frames s) t = slotFilled d.R.tc d.m.store (RowKept.startTy d) t := by
  rcases slot_cases (tc := d.R.tc) t with filled | ⟨p, j, rfl⟩
  · rw [filled, filled]
  · obtain ⟨rootEq, storage, words⟩ := d.toRowRun.boundary_invariant (Q := WindowKept d p)
      ⟨rfl, rfl, fun _ _ _ _ => rfl⟩ (window_step d ht) cut
    apply slotFilled_same
    · rw [storageAt_root rootEq]
      exact storage
    · intro T hT
      simp only [descriptor, words T hT _ RowEditClass.len_ne_slots, words T hT _ RowEditClass.head_ne_slots,
        words T hT _ RowEditClass.cap_ne_slots]

/-! ## Entry targets under a value that fits -/

/-- An entry target that is a slot strictly under a place typed at a type it
fits with no exempt place is a filled slot when the row starts. -/
theorem filled_under (d : RowContext C P Ty) {p z : Place} {j : Nat} {u U : Ty}
    (he : p.below [Layout.slots, j] ∈ rowHoles d.m.store d.b d.f.act [])
    (root : RowKept.startTy d z.root = some u)
    (walk : RowKept.walk d.R.tc d.m.store ⟨z.root, []⟩ u z.path = some U)
    (fit : holdsFitExcept d.R.tc d.m.store U z [] = true)
    (cover : z.covers (p.below [Layout.slots, j]) = true) (ne : z ≠ p.below [Layout.slots, j]) :
    slotFilled d.R.tc d.m.store (RowKept.startTy d) (p.below [Layout.slots, j]) = true := by
  cases hT : RowEdit.storageAt d.R.tc d.m.store (RowKept.startTy d) p with
  | none => exact slotFilled_none hT
  | some T =>
    obtain ⟨we, hwe⟩ := entry_present d he
    obtain ⟨vp, hvp⟩ := EntriesTyped.get_owned_of_below (by simp) hwe
    have proot : p.root = z.root := (ov_covers_iff.mp cover).1
    rw [← proot] at root walk
    rcases cover_two cover with zp | z1 | z2
    · obtain ⟨vt, nt, hvt, fitvt⟩ := fits_no_holes fit
      obtain ⟨u1, hu1, walkP, el, hel⟩ := storage_walk hT ⟨vp, hvp⟩
      obtain rfl := Option.some.inj (root.symm.trans hu1)
      obtain ⟨_, l, hl⟩ := ov_covers_iff.mp zp
      have step := RowKept.walk_suffix l z.path walk
      have zEq : (⟨p.root, []⟩ : Place).below z.path = z :=
        (place_below (p := ⟨p.root, []⟩) (l := z.path) proot.symm (List.nil_append _).symm).symm
      rw [hl, walkP, zEq, RowKept.walk_owned hvt] at step
      have hat : vt.at? l = some vp := at_of_get hvt (by rw [← place_below proot hl.symm]; exact hvp)
      obtain ⟨m, fitP⟩ := fit_project l fitvt step.symm hat
      exact filled_of_fit hT hel hvp fitP hwe
    · exfalso
      have path : z.path = p.path ++ [Layout.slots] := congrArg Place.path z1
      rw [path] at walk
      exact word_untyped hT ⟨vp, hvp⟩ root walk
    · exact absurd z2 ne

/-- A reached entry target strictly under another is a filled slot when the
row starts. -/
theorem inner_filled (d : RowContext C P Ty) {q z : Place} (hq : q ∈ rowHoles d.m.store d.b d.f.act [])
    (hz : z ∈ rowHoles d.m.store d.b d.f.act []) (cover : z.covers q = true) (ne : z ≠ q) :
    slotFilled d.R.tc d.m.store (RowKept.startTy d) q = true := by
  rcases slot_cases (tc := d.R.tc) q with filled | ⟨p, j, rfl⟩
  · exact filled _ _
  obtain ⟨U, typed, fit⟩ := entry_fit d hz
  by_cases const : ∃ c, z.root = .constant c
  · obtain ⟨c, hc⟩ := const
    cases hT : RowEdit.storageAt d.R.tc d.m.store (RowKept.startTy d) p with
    | none => exact slotFilled_none hT
    | some T =>
      obtain ⟨we, hwe⟩ := entry_present d hq
      obtain ⟨u, hu, _⟩ := storage_walk hT (EntriesTyped.get_owned_of_below (by simp) hwe)
      have proot : p.root = .constant c := (ov_covers_iff.mp cover).1.trans hc
      rw [proot] at hu
      refine filled_under d (z := ⟨.constant c, []⟩) (U := u) hq hu (by simp [RowKept.walk])
        (constantsHeld_fit (constantsHeld_reached d.reached.2.2.2 d.reached.2.2.1) hu) ?_ ?_
      · exact ov_covers_iff.mpr ⟨proot, _, List.nil_append _⟩
      · intro eq
        have path := congrArg Place.path eq
        simp [Place.below] at path
  · obtain ⟨u, hu, walk⟩ := typed_walk typed (fun c h => const ⟨c, h⟩)
    exact filled_under d hq hu walk fit cover ne

end Run
end EntryOccupancy

open EntryOccupancy in
/-- Part 4c (#1636): at each event boundary a reached entry target outside the
activation, or the state of the statement open on entry, that was a filled
slot when the row started is still one. -/
theorem entryOccupancyKept : EntryOccupancyKept := by
  intro C P Ty _ _ d pre s prior cut t ht _ filled
  rcases List.mem_append.mp ht with hole | opened
  · rw [occupancy_kept d cut hole]
    exact filled
  · have found : d.b.openState d.j d.m.store d.f.act = some t := by simpa using opened
    obtain ⟨x, _, bound⟩ := Option.bind_eq_some_iff.mp found
    unfold boundState at bound
    split at bound
    · obtain rfl := Option.some.inj bound
      rfl
    · cases bound

open EntryOccupancy in
/-- Part 4c (#1636): at each event boundary each place of a reached
parameter's entry target that lies strictly under another reached entry target
or the open statement's state is a filled slot. -/
theorem entryInnerFilled {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowContext C P Ty)
    {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent} (cut : d.boundary pre s prior) :
    RowOccupied.EntryInnerFilled d s := by
  intro name x inRow sel q hq qualifies
  rw [(d.comparisonAt cut).2 name] at sel
  have hole := target_hole d inRow (rootSel_targets sel q hq)
  obtain ⟨n, _, v, _, _, saved, hz⟩ := entry_parts d hole
  rcases qualifies with inside | ⟨t, ht, cover, ne⟩
  · have wf := (EntriesTyped.inputFacts d).2.2
    simp only [heldWellFormed, Bool.and_eq_true] at wf
    unfold outsideAct at inside
    split at inside
    · rename_i a y root
      have same : a = d.f.act := by simpa using inside
      subst same
      exact absurd root (ov_entry_outside wf.1 n saved q hz y)
    · cases inside
  · rw [occupancy_kept d cut hole]
    rcases List.mem_append.mp ht with above | opened
    · exact inner_filled d hole above cover ne
    · exfalso
      have found : d.b.openState d.j d.m.store d.f.act = some t := by simpa using opened
      obtain ⟨y, binder, bound⟩ := Option.bind_eq_some_iff.mp found
      unfold boundState at bound
      split at bound
      · rename_i o held
        obtain rfl := Option.some.inj bound
        have apart := (d.toRowRun.entry_state hole (ov_covers_iff.mp cover).1).1.1
        have label : (d.b.opensOnEntry[d.j]?).bind id = some (some y) := by
          unfold Body.openBinder at binder
          cases h : d.b.opensOnEntry[d.j]? with
          | none => simp [h] at binder
          | some o =>
            cases o with
            | none => simp [h] at binder
            | some b => cases b <;> simp_all
        have mem := BinderSet.label_binder d.j (List.getElem?_eq_some_iff.mp d.atNode).1 y label
        have no := List.all_eq_true.mp apart y mem
        simp [held] at no
      · cases bound

end Kernel
