import Whitefoot.OwnProofs.RowEntriesTyped
import Whitefoot.OwnProofs.RowFormed
import Whitefoot.OwnProofs.ConstantsKept
import Whitefoot.OwnProofs.ExitBinderSet

/-!
# Part L4, block D, part 4c (#1636): a filled entry slot stays filled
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
        | ref _ => simp [Store.get?, hh] at hv
        | range _ _ => simp [Store.get?, hh] at hv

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

/-- A value at a two-step path lies in an aggregate's part. -/
theorem at_two {v w : Owned} {k j : Nat} (h : v.at? [k, j] = some w) :
    ∃ hp tag ps hp' tag' qs, v = .agg hp tag ps ∧ ps.get? k = some (some (.agg hp' tag' qs)) ∧
      qs.get? j = some (some w) := by
  have hs := ov_at?_append v [k] [j]
  rw [show [k] ++ [j] = [k, j] from rfl, h] at hs
  cases h1 : v.at? [k] with
  | none => rw [h1] at hs; cases hs
  | some u =>
    rw [h1] at hs
    have h2 : u.at? [j] = some w := hs.symm
    cases v with
    | agg hp tag ps =>
      cases u with
      | agg hp' tag' qs => exact ⟨hp, tag, ps, hp', tag', qs, rfl, agg_get h1, agg_get h2⟩
      | _ => simp [Owned.at?] at h2
    | _ => simp [Owned.at?] at h1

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
    obtain ⟨a, ha, hfit⟩ := part_fit shape hg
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
  obtain ⟨hp, tag, ps, hp', tag', qs, rfl, hk, hj⟩ := at_two hw
  simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, he, pathsUnder, List.filterMap_nil] at fit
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
        · simp only [Layout.slots, Parts.get?] at hk
          cases hk
          exact slot_fit slots hj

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
  exact mem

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
    {heap : Bool} {tag : Nat} {ps : Parts} {w : Owned}
    (base : RowEdit.storageAt tc s rt p = some T) (he : tc.elem T = some el)
    (hv : s.get? p = some (.owned (.agg heap tag ps)))
    (fit : fitsF tc m T (.agg heap tag ps) [] = true)
    (hw : s.get? (p.below [Layout.slots, j]) = some (.owned w)) :
    slotFilled tc s rt (p.below [Layout.slots, j]) = true := by
  obtain ⟨_, _, _, hp', tag', qs, veq, hk, hj⟩ := at_two (at_of_get hv hw)
  cases veq
  cases m with
  | zero => simp [fitsF] at fit
  | succ m =>
    simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, he, pathsUnder, List.filterMap_nil] at fit
    have shape := fit.2.1
    unfold windowShapedExcept at shape
    split at shape
    · rename_i eq
      cases eq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at shape
      simp only [Layout.slots, Parts.get?] at hk
      cases hk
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

end Run

end EntryOccupancy
end Kernel
