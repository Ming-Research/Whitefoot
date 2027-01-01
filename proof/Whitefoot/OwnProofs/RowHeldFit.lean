module

public import Whitefoot.OwnProofs.CallFill
public import Whitefoot.OwnProofs.CopiedTarget
public import Whitefoot.OwnProofs.RowEditAccess
public import Whitefoot.OwnProofs.RowKept
public import Whitefoot.OwnProofs.RowEstablished
public import Whitefoot.OwnProofs.ValidRootsLive
public import Whitefoot.OwnProofs.ConstantsKept
public import Whitefoot.OwnProofs.RowEntries
public import Whitefoot.OwnProofs.RowEntriesApart
public import Whitefoot.OwnProofs.RowEntriesTyped
public import Whitefoot.OwnProofs.RowOwners
public import Whitefoot.OwnProofs.RowEntryHolder
public import Whitefoot.OwnProofs.RowSteps
public import Whitefoot.OwnProofs.StackOrder
public import Whitefoot.OwnProofs.RowLastBinding

/-!
# The shape of what a valid reference selects at a row's end (L4, block D, part 6c2d)

`RowHeldFit` asks, of each place a valid reference variable selects when its
row ends, a value of the declared type's shape but at the places the control
writes later. Two operations on a value's fit give it from the facts the row
establishes. A projection reads the fit of a place above the selected one
down its typed address: a live own-mode binding, a reached entry target, the
state of the statement open on entry or a named constant. A restoration takes
the selected place's own fit, which leaves the entry targets below it exempt,
and puts back the fit of each outermost one together with its descriptor's
count of the slot.

`rowHeldFit_of_occupied` proves it from the two occupancy statements
(`RowSelectedOccupied`, `RowOuterEntryOccupied`), the typed positions of the
entry targets (`RowEntriesTyped`), the declared type of the open statement's
state at the row's end (`OpenStateRootTyped`) and that each key set a valid
reference depends on is still backed by live storage (`RowBoundarySelected` at
the row's last boundary). `rowEventsAgreeShared_of_open` passes it to
`rowEventsAgree_of_obligations`.

A restoration never meets a hole at a storage's slots component, where a
value's fit (`fitsF`) and a place's (`exemptUnder`) exempt different slots:
the storage's fit requires its slots component to hold an aggregate, and a
pending destination is a binding, holds nothing or is a copied update target
(`RowOwners.dest_holds`), which is at no slots component (`copied_slots`).
-/

@[expose] public section


namespace Kernel
namespace RowHeldFit

variable {Ty : Type} {tc : TypeCells Ty}

open RowLastBinding (below_below below_nil)

/-! ## Places -/

theorem covers_app (c : Place) (p r : Path) : (c.below p).covers (c.below (p ++ r)) = true := by
  rw [← below_below]
  exact ov_covers_below _ _

theorem root_path (c : Place) : (⟨c.root, []⟩ : Place).below c.path = c := by
  cases c
  simp [Place.below]

theorem prefix_snoc {l c : List Nat} {i : Nat} (h : l <+: c ++ [i]) : l <+: c ∨ l = c ++ [i] := by
  obtain ⟨t, ht⟩ := h
  rcases List.append_eq_append_iff.mp ht with ⟨a', hc, _⟩ | ⟨c', hl, hi⟩
  · exact .inl ⟨a', hc.symm⟩
  · cases c' with
    | nil => exact .inl ⟨[], by simp [hl]⟩
    | cons a c'' =>
      simp only [List.cons_append, List.cons.injEq] at hi
      obtain ⟨rfl, hnil⟩ := hi
      have : c'' = [] := (List.append_eq_nil_iff.mp hnil.symm).1
      subst this
      exact .inr hl

/-- A place that covers a child of `c` covers `c` or is that child. -/
theorem covers_snoc {l c : Place} {i : Nat} (h : l.covers (c.below [i]) = true) :
    l.covers c = true ∨ l = c.below [i] := by
  obtain ⟨hr, hp⟩ := ov_covers_iff.mp h
  have hr' : c.root = l.root := hr
  have hp' : l.path <+: c.path ++ [i] := hp
  rcases prefix_snoc hp' with h' | h'
  · exact .inl (ov_covers_iff.mpr ⟨hr', h'⟩)
  · right
    obtain ⟨lr, lp⟩ := l
    show Place.mk lr lp = Place.mk c.root (c.path ++ [i])
    simp only at hr' h'
    rw [h', hr']

theorem covers_pair {l c : Place} {i j : Nat} (h : l.covers (c.below [i, j]) = true) :
    l.covers c = true ∨ l = c.below [i] ∨ l = c.below [i, j] := by
  rw [show c.below [i, j] = (c.below [i]).below [j] by rw [below_below]; rfl] at h
  rcases covers_snoc h with h' | h'
  · rcases covers_snoc h' with h'' | h''
    · exact .inl h''
    · exact .inr (.inl h'')
  · exact .inr (.inr (by rw [h', below_below]; rfl))

/-! ## Exempt paths -/

/-- Only a hole covering a place exempts the whole place. -/
theorem covers_of_exempt {L : List Place} {x : Place} (h : (exemptUnder x L).contains [] = true) :
    ∃ l ∈ L, l.covers x = true := by
  have hm := List.contains_iff_mem.mp h
  unfold exemptUnder at hm
  obtain ⟨l, hl, hf⟩ := List.mem_filterMap.mp hm
  refine ⟨l, hl, ?_⟩
  by_cases hx : x.covers l = true
  · simp only [hx, ite_true, Option.some.injEq] at hf
    obtain ⟨hr, ⟨t, ht⟩⟩ := ov_covers_iff.mp hx
    have ht0 : t = [] := by
      rw [← ht, List.drop_left] at hf
      exact hf
    subst ht0
    exact ov_covers_iff.mpr ⟨hr.symm, ⟨[], by simp [← ht]⟩⟩
  · by_cases hl' : l.covers x = true
    · exact hl'
    · simp [hx, hl'] at hf

/-- A place covered by a hole of a list is exempt below anything above it. -/
theorem exempt_down {L : List Place} {c : Place} (p : Path) (h : (exemptUnder c L).contains [] = true) :
    (exemptUnder (c.below p) L).contains [] = true := by
  obtain ⟨l, hl, hc⟩ := covers_of_exempt h
  exact RowKept.exempt hl (ov_covers_trans hc (ov_covers_below c p))

/-- A path the holes of `c` list under part `i` is one they list for that part. -/
theorem under_sub {L : List Place} {c : Place} {i : Nat} {y : Path}
    (h : y ∈ pathsUnder (exemptUnder c L) i) : y ∈ exemptUnder (c.below [i]) L := by
  have hm := mem_pathsUnder.mp h
  unfold exemptUnder at hm ⊢
  obtain ⟨l, hl, hf⟩ := List.mem_filterMap.mp hm
  refine List.mem_filterMap.mpr ⟨l, hl, ?_⟩
  by_cases hx : c.covers l = true
  · simp only [hx, ite_true, Option.some.injEq] at hf
    obtain ⟨hr, ⟨t, ht⟩⟩ := ov_covers_iff.mp hx
    rw [← ht, List.drop_left] at hf
    subst hf
    have hc : (c.below [i]).covers l = true :=
      ov_covers_iff.mpr ⟨hr, ⟨y, by rw [← ht]; simp [Place.below]⟩⟩
    simp only [hc, ite_true, Option.some.injEq]
    show l.path.drop (c.path ++ [i]).length = y
    rw [← ht, show c.path ++ i :: y = (c.path ++ [i]) ++ y by simp, List.drop_left]
  · by_cases hl' : l.covers c = true
    · simp [hx, hl'] at hf
    · simp [hx, hl'] at hf

/-- Where no hole covers `c`, a path the holes list for part `i` of `c` is one
they list under `c`. -/
theorem under_sup {L : List Place} {c : Place} {i : Nat} {y : Path}
    (no : (exemptUnder c L).contains [] = false) (h : y ∈ exemptUnder (c.below [i]) L) :
    y ∈ pathsUnder (exemptUnder c L) i := by
  apply mem_pathsUnder.mpr
  unfold exemptUnder at h
  obtain ⟨l, hl, hf⟩ := List.mem_filterMap.mp h
  by_cases hx : (c.below [i]).covers l = true
  · simp only [hx, ite_true, Option.some.injEq] at hf
    obtain ⟨hr, ⟨t, ht⟩⟩ := ov_covers_iff.mp hx
    have hc : c.covers l = true :=
      ov_covers_iff.mpr ⟨hr, ⟨i :: t, by rw [← ht]; simp [Place.below]⟩⟩
    have hy : y = t := by
      rw [← hf, ← ht]
      show ((c.path ++ [i]) ++ t).drop (c.path ++ [i]).length = t
      rw [List.drop_left]
    subst hy
    unfold exemptUnder
    refine List.mem_filterMap.mpr ⟨l, hl, ?_⟩
    simp only [hc, ite_true, Option.some.injEq]
    rw [← ht]
    show ((c.path ++ [i]) ++ y).drop c.path.length = i :: y
    rw [List.append_assoc, List.drop_left]
    rfl
  · by_cases hl' : l.covers (c.below [i]) = true
    · rcases covers_snoc hl' with hlc | heq
      · have := RowKept.exempt hl hlc
        rw [no] at this
        contradiction
      · exact absurd (heq ▸ ov_covers_refl _) hx
    · simp [hx, hl'] at hf

/-- Two levels of `under_sub`, from a storage to one of its slots. -/
theorem under_sub2 {L : List Place} {c : Place} {i j : Nat} {y : Path}
    (h : y ∈ pathsUnder (pathsUnder (exemptUnder c L) i) j) : y ∈ exemptUnder (c.below [i, j]) L := by
  have h1 := under_sub (sub_pathsUnder (fun _ hy => under_sub hy) j y h)
  rwa [below_below] at h1

theorem under_sup2 {L : List Place} {c : Place} {i j : Nat} {y : Path}
    (no : (exemptUnder c L).contains [] = false) (no' : (exemptUnder (c.below [i]) L).contains [] = false)
    (h : y ∈ exemptUnder (c.below [i, j]) L) : y ∈ pathsUnder (pathsUnder (exemptUnder c L) i) j := by
  rw [show c.below [i, j] = (c.below [i]).below [j] by rw [below_below]; rfl] at h
  exact sub_pathsUnder (fun _ hy => under_sup no hy) j _ (under_sup no' h)

/-- A hole at exactly a child of `c` lists that child's index under `c`. -/
theorem child_hole {L : List Place} {c : Place} {i : Nat} (h : c.below [i] ∈ L) :
    [i] ∈ exemptUnder c L := by
  unfold exemptUnder
  refine List.mem_filterMap.mpr ⟨_, h, ?_⟩
  simp only [ov_covers_below, ite_true, Option.some.injEq]
  show (c.path ++ [i]).drop c.path.length = [i]
  rw [List.drop_left]

theorem child_hole2 {L : List Place} {c : Place} {i j : Nat} (h : c.below [i, j] ∈ L) :
    [i, j] ∈ exemptUnder c L := by
  unfold exemptUnder
  refine List.mem_filterMap.mpr ⟨_, h, ?_⟩
  simp only [ov_covers_below, ite_true, Option.some.injEq]
  show (c.path ++ [i, j]).drop c.path.length = [i, j]
  rw [List.drop_left]

/-! ## Values in the store -/

/-- Whether a value is one a storage's slots component holds: a window's
aggregate of slots or a map's sparse entries. -/
def slotsPart : Owned → Bool
  | .agg _ _ _ | .keyed _ => true
  | _ => false

/-- No slots component's value fits a primitive type. -/
theorem slotsPart_of_primitive {t : Ty} {v : Owned} (hp : tc.primitive t = true)
    (h : fitsTy tc t v = true) : slotsPart v = false := by
  cases v with
  | agg => simp [fitsTy, fitsF, hp] at h
  | keyed => simp [fitsTy, fitsF] at h
  | _ => rfl

/-- A part `i` that holds `w` is the value at `c`'s child. -/
theorem get_part {s : Store} {c : Place} {hp tag} {parts : Parts} {i : Nat} {w : Owned}
    (hg : s.get? c = some (.owned (.agg hp tag parts))) (hw : parts.get? i = some (some w)) :
    s.get? (c.below [i]) = some (.owned w) := by
  rw [ov_get_path hg]
  simp [Owned.at?, hw]

theorem get_vacant {s : Store} {c : Place} {hp tag} {parts : Parts} {i : Nat}
    (hg : s.get? c = some (.owned (.agg hp tag parts))) (hw : parts.get? i = some none) :
    s.get? (c.below [i]) = none := by
  rw [ov_get_path hg]
  simp [Owned.at?, hw]

section Storage
variable {s : Store} {c : Place} {hp tag : _} {a b cc : Owned} {sh : Bool} {st : Nat} {xs rest : Parts}

theorem get_slot {j : Nat} {w : Owned}
    (hg : s.get? c = some (.owned (.agg hp tag (.full a (.full b (.full cc (.full (.agg sh st xs) rest)))))))
    (hw : xs.get? j = some (some w)) : s.get? (c.below [Layout.slots, j]) = some (.owned w) := by
  rw [ov_get_path hg]
  simp [Owned.at?, Parts.get?, Layout.slots, hw]

theorem slot_of_holds {j : Nat}
    (hg : s.get? c = some (.owned (.agg hp tag (.full a (.full b (.full cc (.full (.agg sh st xs) rest)))))))
    (h : s.holds (c.below [Layout.slots, j]) = true) : ∃ w, xs.get? j = some (some w) := by
  unfold Store.holds at h
  rw [ov_get_path hg] at h
  cases hx : xs.get? j with
  | none => simp [Owned.at?, Parts.get?, Layout.slots, hx] at h
  | some o =>
    cases o with
    | none => simp [Owned.at?, Parts.get?, Layout.slots, hx] at h
    | some w => exact ⟨w, rfl⟩

end Storage

theorem size_get : ∀ (ps : Parts) (i : Nat) (w : Owned), ps.get? i = some (some w) → w.size < ps.size
  | .nil, _, _, h => by simp [Parts.get?] at h
  | .vacant _, 0, _, h => by simp [Parts.get?] at h
  | .full v r, 0, w, h => by
    simp only [Parts.get?, Option.some.injEq] at h
    subst h
    simp only [Parts.size]
    omega
  | .vacant r, i + 1, w, h => by
    have := size_get r i w (by simpa [Parts.get?] using h)
    simp only [Parts.size]
    omega
  | .full v r, i + 1, w, h => by
    have := size_get r i w (by simpa [Parts.get?] using h)
    simp only [Parts.size]
    omega

/-! ## Fits -/

/-- A fit holds with any fuel above the value's size. -/
theorem fuel {n k : Nat} {t : Ty} {v : Owned} {ps : List Path} (h : fitsF tc n t v ps = true)
    (hk : v.size < k) : fitsF tc k t v ps = true :=
  RowKept.transport tc n t ps v v (.inl rfl) h k hk

theorem holdsFit_mk {s : Store} {t : Ty} {q : Place} {L : List Place} {v : Owned} {k : Nat}
    (hg : s.get? q = some (.owned v)) (h : fitsF tc k t v (exemptUnder q L) = true) :
    holdsFitExcept tc s t q L = true := by
  unfold holdsFitExcept
  simp only [hg, fitsTyExcept]
  cases k with
  | zero => simp [fitsF] at h
  | succ k =>
    cases hc : (exemptUnder q L).contains [] with
    | true => rfl
    | false =>
      simp only [Bool.false_or]
      exact fuel h (Nat.lt_succ_self _)

/-! ## Addresses -/

theorem addressTy_below {s : Store} {rt : Root → Option Ty} {c : Place} {t u : Ty} {p : Path}
    (ht : RowEdit.addressTy tc s rt c = some t) (hr : RowEdit.route tc s c t p = some u) :
    RowEdit.addressTy tc s rt (c.below p) = some u := by
  unfold RowEdit.addressTy at ht ⊢
  cases hT : rt c.root with
  | none => simp [hT] at ht
  | some T =>
    simp only [hT, Option.bind_some] at ht
    show (rt c.root).bind (fun T => RowEdit.route tc s ⟨c.root, []⟩ T (c.path ++ p)) = some u
    simp only [hT, Option.bind_some]
    rw [RowEdit.route_append ht, root_path]
    exact hr

theorem route_field {s : Store} {c : Place} {t ft : Ty} {v : Owned} {i : Nat}
    (hg : s.get? c = some (.owned v)) (np : (tc.primitive t || tc.handle t) = false)
    (el : tc.elem t = none) (hp : partTy tc t v i = some ft) : RowEdit.route tc s c t [i] = some ft := by
  simp [RowEdit.route, np, el, hg, hp]

theorem route_slot {s : Store} {c : Place} {t e : Ty} {j : Nat}
    (np : (tc.primitive t || tc.handle t) = false) (el : tc.elem t = some e) :
    RowEdit.route tc s c t [Layout.slots, j] = some e := by
  simp [RowEdit.route, np, el]

/-- A part of a storage's layout has no address type. -/
theorem layout_untyped {s : Store} {rt : Root → Option Ty} {c : Place} {t e : Ty} (i : Nat)
    (ht : RowEdit.addressTy tc s rt c = some t) (el : tc.elem t = some e) :
    RowEdit.addressTy tc s rt (c.below [i]) = none := by
  unfold RowEdit.addressTy at ht ⊢
  cases hT : rt c.root with
  | none => simp [hT] at ht
  | some T =>
    simp only [hT, Option.bind_some] at ht
    show (rt c.root).bind (fun T => RowEdit.route tc s ⟨c.root, []⟩ T (c.path ++ [i])) = none
    simp only [hT, Option.bind_some]
    rw [RowEdit.route_append ht, root_path]
    simp [RowEdit.route, el]

/-- The slots part of a storage has no address type. -/
theorem slots_untyped {s : Store} {rt : Root → Option Ty} {c : Place} {t e : Ty}
    (ht : RowEdit.addressTy tc s rt c = some t) (el : tc.elem t = some e) :
    RowEdit.addressTy tc s rt (c.below [Layout.slots]) = none := layout_untyped _ ht el

/-- A prefix of a routed address that is typed at the value level is routed
to the same type. -/
theorem route_split {s : Store} :
    ∀ (p r : Path) (c : Place) (t a b : Ty) (v : Owned),
    s.get? c = some (.owned v) → typeAtPath tc t v p = some a →
    RowEdit.route tc s c t (p ++ r) = some b → RowEdit.route tc s c t p = some a
  | [], _, _, t, a, _, _, _, hty, _ => by
    simp only [typeAtPath, Option.some.injEq] at hty
    subst hty
    simp [RowEdit.route]
  | [i], r, c, t, a, b, v, hg, hty, hr => by
    rw [List.singleton_append, RowEdit.route] at hr
    split at hr
    · contradiction
    · rename_i np
      have np' : (tc.primitive t || tc.handle t) = false := Bool.eq_false_iff.mpr np
      cases el : tc.elem t with
      | some e => simp [typeAtPath, el] at hty
      | none =>
        simp only [typeAtPath, np', Bool.false_eq_true, ↓reduceIte, el] at hty
        exact route_field hg np' el hty
  | i :: j :: rest, r, c, t, a, b, v, hg, hty, hr => by
    rw [List.cons_append, RowEdit.route] at hr
    split at hr
    · contradiction
    · rename_i np
      have np' : (tc.primitive t || tc.handle t) = false := Bool.eq_false_iff.mpr np
      cases el : tc.elem t with
      | some e =>
        simp only [el, List.cons_append] at hr
        by_cases hi : i = Layout.slots
        · subst hi
          simp only [beq_self_eq_true, ite_true] at hr
          simp only [typeAtPath, np', Bool.false_eq_true, ↓reduceIte, el, beq_self_eq_true] at hty
          rw [RowEdit.route]
          simp only [np', Bool.false_eq_true, ↓reduceIte, el, beq_self_eq_true]
          cases rest with
          | nil =>
            simp only [List.isEmpty_nil, ite_true, Option.some.injEq] at hty
            subst hty
            simp [RowEdit.route]
          | cons k ks =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false] at hty
            cases hw : v.at? [Layout.slots, j] with
            | none => simp [hw] at hty
            | some w =>
              simp only [hw, Option.bind_some] at hty
              have hg' : s.get? (c.below [Layout.slots, j]) = some (.owned w) := by
                rw [ov_get_path hg, hw]; rfl
              exact route_split (k :: ks) r _ e a b w hg' hty hr
        · simp [hi] at hr
      | none =>
        simp only [el] at hr
        split at hr
        · rename_i v' hv
          rw [hg] at hv
          cases hv
          simp only [typeAtPath, np', Bool.false_eq_true, ↓reduceIte, el] at hty
          cases hp : partTy tc t v i with
          | none => simp [hp] at hr
          | some ft =>
            simp only [hp, Option.bind_some] at hr hty
            cases hw : v.at? [i] with
            | none => simp [hw] at hty
            | some w =>
              simp only [hw, Option.bind_some] at hty
              have hg' : s.get? (c.below [i]) = some (.owned w) := by
                rw [ov_get_path hg, hw]; rfl
              have := route_split (j :: rest) r _ ft a b w hg' hty hr
              rw [RowEdit.route]
              simp only [np', Bool.false_eq_true, ↓reduceIte, el, hg, hp, Option.bind_some]
              exact this
        · contradiction
termination_by p => p.length

/-- An address the value types reads as its address type, from a typed root. -/
theorem typed_route {s : Store} {rt : Root → Option Ty} {r : Root} {T tp b : Ty} {e : Place} {p : Path}
    (hT : rt r = some T) (he : e.root = r) (hty : typeUnder tc s T ⟨r, []⟩ e = some tp)
    (hq : RowEdit.addressTy tc s rt (e.below p) = some b) :
    RowEdit.addressTy tc s rt e = some tp := by
  unfold typeUnder at hty
  have hc : (⟨r, []⟩ : Place).covers e = true := ov_covers_iff.mpr ⟨he, ⟨e.path, by simp⟩⟩
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_nil, List.drop_zero] at hty
  unfold RowEdit.addressTy at hq ⊢
  show (rt e.root).bind (fun T => RowEdit.route tc s ⟨e.root, []⟩ T e.path) = some tp
  have hq' : (rt e.root).bind (fun T => RowEdit.route tc s ⟨e.root, []⟩ T (e.path ++ p)) = some b := hq
  rw [he, hT, Option.bind_some] at hq' ⊢
  by_cases hn : e.path.isEmpty = true
  · simp only [hn, ite_true, Option.some.injEq] at hty
    subst hty
    rw [List.isEmpty_iff.mp hn]
    simp [RowEdit.route]
  · simp only [hn, Bool.false_eq_true, ite_false] at hty
    split at hty
    · rename_i v hv
      exact route_split e.path p ⟨r, []⟩ T tp b v hv hty hq'
    · contradiction

/-! ## Map entries -/

/-- An entry of a map's sparse storage fits, or the paths exempt it. A key
outside the finite support reads as the vacant default, whose fit `d` gives. -/
theorem sparse_at {fit : Owned → List Path → Bool} {holes : List Path}
    (d : ∀ j, fit (.agg false 0 .nil) (pathsUnder holes j) = true) :
    ∀ (s : Sparse) (start j : Nat), s.fits fit holes start = true →
      (pathsUnder holes (start + j)).contains [] = true ∨
        ∃ w, s.get j = some w ∧ fit w (pathsUnder holes (start + j)) = true
  | s, start, j, h => by
    unfold Sparse.get
    rw [Sparse.fits_numbers s start h]
    cases found : s.find? j with
    | none => exact .inr ⟨_, rfl, d _⟩
    | some ps =>
      rcases RowKept.find_of_fits s start h j ps found with free | ⟨ne, fits⟩
      · exact .inl free
      · cases ps with
        | nil => exact absurd rfl ne
        | vacant _ => exact .inr ⟨_, rfl, fits⟩
        | full _ _ => exact .inr ⟨_, rfl, fits⟩

/-- A stored entry is smaller than the map's storage. -/
theorem find_size : ∀ (s : Sparse) (j : Nat) (qs : Parts), s.find? j = some qs → qs.size < s.size
  | .nil _, _, _, h => by simp [Sparse.find?] at h
  | .cell gap ps tail, j, qs, h => by
    rw [Sparse.find?] at h
    split at h
    · cases h
    split at h
    · cases h
      simp only [Sparse.size]
      omega
    · have := find_size tail _ qs h
      simp only [Sparse.size]
      omega

theorem find_cell {gap : Nat} {ps : Parts} {tail : Sparse} :
    (Sparse.cell gap ps tail).find? gap = some ps := by
  simp [Sparse.find?]

theorem find_tail {gap j : Nat} {ps : Parts} {tail : Sparse} :
    (Sparse.cell gap ps tail).find? (gap + 1 + j) = tail.find? j := by
  simp [Sparse.find?, show ¬ (gap + 1 + j < gap) by omega, show gap + 1 + j ≠ gap by omega]

/-- Map entries fit cell by cell. -/
theorem sparse_point {F G : Owned → List Path → Bool} {ps ps' : List Path} :
    ∀ (s : Sparse) (start : Nat),
    (∀ j, s.find? j = some .nil → (pathsUnder ps (start + j)).contains [] = true →
      (pathsUnder ps' (start + j)).contains [] = true) →
    (∀ j qs, s.find? j = some qs → qs ≠ .nil →
      ((pathsUnder ps (start + j)).contains [] || F (.agg false 1 qs) (pathsUnder ps (start + j))) = true →
      ((pathsUnder ps' (start + j)).contains [] || G (.agg false 1 qs) (pathsUnder ps' (start + j))) = true) →
    Sparse.fits F ps s start = true → Sparse.fits G ps' s start = true
  | .nil _, _, _, _, h => h
  | .cell gap qs tail, start, vac, ful, h => by
    simp only [Sparse.fits, Bool.and_eq_true] at h ⊢
    refine ⟨?_, sparse_point tail (start + gap + 1) (fun j hj hc => ?_) (fun j q hj hne hc => ?_) h.2⟩
    · cases qs with
      | nil =>
        have hc : (pathsUnder ps (start + gap)).contains [] = true := by simpa using h.1
        rw [vac gap find_cell hc, Bool.true_or]
      | full a b => exact ful gap _ find_cell (by simp) h.1
      | vacant b => exact ful gap _ find_cell (by simp) h.1
    · have e : start + gap + 1 + j = start + (gap + 1 + j) := by omega
      rw [e] at hc ⊢
      exact vac (gap + 1 + j) (by rw [find_tail]; exact hj) hc
    · have e : start + gap + 1 + j = start + (gap + 1 + j) := by omega
      rw [e] at hc ⊢
      exact ful (gap + 1 + j) q (by rw [find_tail]; exact hj) hne hc

theorem get_entry {s : Store} {c : Place} {hp tag cap} {s0 : Sparse} {j : Nat} {w : Owned}
    (hg : s.get? c = some (.owned (.agg hp tag (.full .unit (.full (.int 64 false cap)
      (.full .unit (.full (.keyed s0) (.full (.keyed (.nil true)) .nil))))))))
    (hw : s0.get j = some w) : s.get? (c.below [Layout.slots, j]) = some (.owned w) := by
  rw [ov_get_path hg]
  simp [Owned.at?, Parts.get?, Layout.slots, hw]

/-! ## Projection -/

/-- The fit of a place projected down a typed address to a place under it
that holds a value or is counted filled. -/
theorem project_core (law : LawfulCells tc) {s : Store} {rt : Root → Option Ty} {L : List Place} :
    ∀ (k : Nat) (p : Path) (c : Place) (t u : Ty) (v : Owned) (m : Nat), p.length < k →
    s.get? c = some (.owned v) →
    RowEdit.addressTy tc s rt c = some t →
    RowEdit.route tc s c t p = some u →
    fitsF tc m t v (exemptUnder c L) = true →
    (∀ r rest, p = r ++ rest → rest ≠ [] → s.holds (c.below r) = true) →
    (s.holds (c.below p) = true ∨ slotFilled tc s rt (c.below p) = true) →
    holdsFitExcept tc s u (c.below p) L = true
  | 0, _, _, _, _, _, _, hk, _, _, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | _ + 1, [], c, t, u, v, m, _, hg, _, hr, fit, _, _ => by
    simp only [RowEdit.route, Option.some.injEq] at hr
    subst hr
    rw [below_nil]
    exact holdsFit_mk hg fit
  | k + 1, i :: rest, c, t, u, v, m, hk, hg, ht, hr, fit, pre, occ => by
    by_cases ex : (exemptUnder (c.below (i :: rest)) L).contains [] = true
    · exact holdsFit_of_exempt ex
    have noC : (exemptUnder c L).contains [] = false := by
      cases hc : (exemptUnder c L).contains [] with
      | false => rfl
      | true => exact absurd (exempt_down (i :: rest) hc) ex
    · rw [RowEdit.route] at hr
      split at hr
      · contradiction
      rename_i np
      have np' : (tc.primitive t || tc.handle t) = false := Bool.eq_false_iff.mpr np
      cases m with
      | zero => simp [fitsF] at fit
      | succ m =>
      simp only [fitsF, noC, Bool.false_eq_true, ↓reduceIte] at fit
      cases el : tc.elem t with
      | none =>
        simp only [el] at hr
        split at hr
        · rename_i v' hv'
          rw [hg] at hv'
          cases hv'
          cases hp : partTy tc t v i with
          | none => simp [hp] at hr
          | some ft =>
          simp only [hp, Option.bind_some] at hr
          cases v with
          | int _ _ _ => simp [partTy] at hp
          | float _ _ => simp [partTy] at hp
          | unit => simp [partTy] at hp
          | handle _ => simp [partTy] at hp
          | keyed _ => simp [partTy] at hp
          | agg heap tag parts =>
          simp only [Bool.and_eq_true, el] at fit
          have body := fit.2
          have hfs : ∃ fs, partsFitF (fitsF tc m) (exemptUnder c L) 0 fs parts = true ∧ fs[i]? = some ft := by
            cases hv : tc.variants t with
            | nil =>
              simp only [hv] at body
              split at body
              · rename_i isSet
                simp [partTy, hv, List.isEmpty_iff.mp isSet.2] at hp
              · exact ⟨_, body, by simpa [partTy, hv] using hp⟩
            | cons f fs =>
              cases hh : (f :: fs)[tag]? with
              | none => simp [hv, hh] at body
              | some ts =>
                simp only [hv, hh, Bool.and_eq_true] at body
                exact ⟨ts, body.2, by simpa [partTy, hv, hh] using hp⟩
          obtain ⟨fs, hpf, hfi⟩ := hfs
          rcases partsFitF_at 0 fs parts i ft hpf hfi with e | ⟨w, hw, hf⟩
          · rw [Nat.zero_add] at e
            have := under_sub (List.contains_iff_mem.mp e)
            obtain ⟨l, hl, hcov⟩ := covers_of_exempt (List.contains_iff_mem.mpr this)
            exact absurd (RowKept.exempt hl (ov_covers_trans hcov (covers_app c [i] rest))) ex
          · rw [Nat.zero_add] at hf
            have hg' := get_part hg hw
            have ht' := addressTy_below ht (route_field hg np' el hp)
            have fit' := fitsF_mono m ft w _ _ (fun _ hy => under_sub hy) hf
            have res := project_core law k rest (c.below [i]) ft u w m
              (by simp only [List.length_cons] at hk; omega) hg' ht' hr fit'
              (fun r rest' h hne => by
                rw [below_below]
                exact pre (i :: r) rest' (by rw [h]; rfl) hne)
              (by rw [below_below]; exact occ)
            rwa [below_below] at res
        · contradiction
      | some e =>
        simp only [el] at hr
        cases rest with
        | nil => contradiction
        | cons j tail =>
        by_cases hi : i = Layout.slots
        · subst hi
          simp only [beq_self_eq_true, ite_true] at hr
          have slotHole : (pathsUnder (pathsUnder (exemptUnder c L) Layout.slots) j).contains [] = true →
              False := by
            intro h0
            have := under_sub2 (List.contains_iff_mem.mp h0)
            obtain ⟨l, hl, hcov⟩ := covers_of_exempt (List.contains_iff_mem.mpr this)
            exact absurd (RowKept.exempt hl (ov_covers_trans hcov
              (covers_app c [Layout.slots, j] tail))) ex
          cases v with
          | int _ _ _ => have f : tc.primitive t = true := (Bool.and_eq_true_iff.mp fit).1; simp [f] at np'
          | float _ _ => have f : tc.primitive t = true := (Bool.and_eq_true_iff.mp fit).1; simp [f] at np'
          | unit => have f : tc.primitive t = true := (Bool.and_eq_true_iff.mp fit).1; simp [f] at np'
          | handle _ => have f : tc.handle t = true := fit; simp [f] at np'
          | keyed _ => cases (show false = true from fit)
          | agg heap tag parts =>
          by_cases hkey : tc.keyed t = true
          · simp only [Bool.and_eq_true, el, hkey, ↓reduceIte] at fit
            obtain ⟨-, hs⟩ := fit
            split at hs
            · rename_i cap s0
              have hb := Bool.and_eq_true_iff.mp hs
              have dflt : fitsF tc m e (.agg false 0 .nil) [] = true := (Bool.and_eq_true_iff.mp hb.1).2
              rcases sparse_at (fun _ => fitsF_mono m e _ [] _ (fun _ h => nomatch h) dflt) s0 0 j hb.2 with
                h0 | ⟨w, hw, hf⟩
              · rw [Nat.zero_add] at h0
                exact absurd h0 slotHole
              · rw [Nat.zero_add] at hf
                have hg' := get_entry hg hw
                have ht' := addressTy_below ht (route_slot (s := s) (c := c) (j := j) np' el)
                have fit' := fitsF_mono m e w _ _ (fun _ hy => under_sub2 hy) hf
                have res := project_core law k tail (c.below [Layout.slots, j]) e u w m
                  (by simp only [List.length_cons] at hk; omega) hg' ht' hr fit'
                  (fun r rest' h hne => by
                    rw [below_below]
                    exact pre (Layout.slots :: j :: r) rest' (by rw [h]; rfl) hne)
                  (by rw [below_below]; exact occ)
                rwa [below_below] at res
            · contradiction
          have hkey' : tc.keyed t = false := Bool.eq_false_iff.mpr hkey
          simp only [Bool.and_eq_true, el, hkey', Bool.false_eq_true, ↓reduceIte] at fit
          obtain ⟨-, hw, hs, -⟩ := fit
          split at hs
          · rename_i a b cc sh st xs rest0
            obtain ⟨hp0, tag0, b1, s1, len, b2, s2, cap, b3, s3, head, sh0, st0, xs0, rest1, hv⟩ :=
              window_form hw
            cases hv
            have present : ∃ w, xs.get? j = some (some w) := by
              cases tail with
              | cons k ks =>
                exact slot_of_holds hg (pre [Layout.slots, j] (k :: ks) rfl (by simp))
              | nil =>
                rcases occ with h | h
                · exact slot_of_holds hg h
                · have filled : ((offsets 0 (filledEnd tc t len.toNat cap.toNat)).map
                      ((tc.subscript t).slot head.toNat cap.toNat)).contains j = true := by
                    have hs : RowEdit.storageAt tc s rt ⟨c.root, c.path⟩ = some t := by
                      show RowEdit.storageAt tc s rt c = some t
                      simp [RowEdit.storageAt, ht, el, Bool.or_eq_false_iff.mp np']
                    have hd : descriptor s ⟨c.root, c.path⟩ = some (len.toNat, head.toNat, cap.toNat) := by
                      show descriptor s c = _
                      simp [descriptor, wordAt, ov_get_path hg, Owned.at?, Parts.get?, Layout.len,
                        Layout.head, Layout.cap]
                    unfold slotFilled at h
                    simp only [Place.below, List.reverse_append, List.reverse_cons, List.reverse_nil,
                      List.nil_append, List.cons_append, List.reverse_reverse] at h
                    simpa [hs, hd, hkey'] using h
                  have mem := List.contains_iff_mem.mp filled
                  obtain ⟨k, hk, hkj⟩ := List.mem_map.mp mem
                  have kb := (mem_offsets.mp hk).2
                  rw [window_iff] at hw
                  have jb : j < cap.toNat := by
                    rw [← hkj]
                    exact law.slot_lt t (by simp [el]) _ _ k (Nat.lt_of_lt_of_le kb hw.1.2.1)
                  have hj := hw.2 j jb
                  cases hx : xs.get? j with
                  | none =>
                    simp only [hx, Bool.or_false] at hj
                    exact absurd hj slotHole
                  | some o =>
                    cases o with
                    | some w => exact ⟨w, rfl⟩
                    | none =>
                      simp only [hx, filled, Bool.not_true, Bool.or_false] at hj
                      exact absurd hj slotHole
            obtain ⟨w, hxw⟩ := present
            rcases slotsFitF_at 0 xs j w hs hxw with h0 | hf
            · rw [Nat.zero_add] at h0
              exact absurd h0 slotHole
            · rw [Nat.zero_add] at hf
              have hg' := get_slot hg hxw
              have ht' := addressTy_below ht (route_slot (s := s) (c := c) (j := j) np' el)
              have fit' := fitsF_mono m e w _ _ (fun _ hy => under_sub2 hy) hf
              have res := project_core law k tail (c.below [Layout.slots, j]) e u w m
                (by simp only [List.length_cons] at hk; omega) hg' ht' hr fit'
                (fun r rest' h hne => by
                  rw [below_below]
                  exact pre (Layout.slots :: j :: r) rest' (by rw [h]; rfl) hne)
                (by rw [below_below]; exact occ)
              rwa [below_below] at res
          · contradiction
        · simp [hi] at hr

/-- Every proper ancestor of an existing place holds a value. -/
theorem ancestors {s : Store} {q : Place} (there : s.placeExists q = true) :
    ∀ n, n < q.path.length → s.holds ⟨q.root, q.path.take n⟩ = true := by
  simp only [Store.placeExists, Bool.and_eq_true, List.all_eq_true, List.mem_range] at there
  exact there.1.2

/-- The fit of a typed place projected to a typed place under it whose proper
ancestors hold values. -/
theorem project (law : LawfulCells tc) {s : Store} {rt : Root → Option Ty} {L : List Place}
    {a q : Place} {T u : Ty}
    (fit : holdsFitExcept tc s T a L = true) (ta : RowEdit.addressTy tc s rt a = some T)
    (tq : RowEdit.addressTy tc s rt q = some u) (cov : a.covers q = true)
    (pre : ∀ n, n < q.path.length → s.holds ⟨q.root, q.path.take n⟩ = true)
    (occ : s.holds q = true ∨ slotFilled tc s rt q = true) :
    holdsFitExcept tc s u q L = true := by
  obtain ⟨hr, ⟨p, hp⟩⟩ := ov_covers_iff.mp cov
  have hq : q = a.below p := by
    obtain ⟨qr, qp⟩ := q
    simp only at hr hp
    simp [Place.below, hr, hp]
  subst hq
  cases ha : (exemptUnder a L).contains [] with
  | true => exact holdsFit_of_exempt (exempt_down p ha)
  | false =>
    obtain ⟨v, hg, hf⟩ := holdsFit_get fit ha
    have route : RowEdit.route tc s a T p = some u := by
      unfold RowEdit.addressTy at ta tq
      cases hR : rt a.root with
      | none => simp [hR] at ta
      | some R =>
        have ta' : RowEdit.route tc s ⟨a.root, []⟩ R a.path = some T := by simpa [hR] using ta
        have tq' : RowEdit.route tc s ⟨a.root, []⟩ R (a.path ++ p) = some u := by
          have : (rt (a.below p).root).bind (fun R => RowEdit.route tc s ⟨(a.below p).root, []⟩ R
            (a.below p).path) = some u := tq
          simpa [Place.below, hR] using this
        have := RowEdit.route_cut ta' tq'
        rwa [root_path] at this
    refine project_core law (p.length + 1) p a T u v (v.size + 1) (Nat.lt_succ_self _) hg ta route hf ?_ occ
    intro r rest hpr hne
    have hlen : a.path.length + r.length < (a.below p).path.length := by
      have : rest.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne
      simp only [Place.below, List.length_append, hpr]
      omega
    have := pre _ hlen
    have htake : (a.below p).path.take (a.path.length + r.length) = a.path ++ r := by
      simp only [Place.below, hpr, ← List.append_assoc]
      exact List.take_left' (by simp)
    rw [htake] at this
    exact this

/-! ## Restoration -/

section Restore

variable {s : Store} {rt : Root → Option Ty} {H X : List Place} {q : Place}

/-- The fit of a place, with the entry targets below it exempt, restored from
the fit of each outermost one, which holds a value counted filled where it is
a slot. A hole at a storage's slots component would exempt each slot from the
children's fits but no slot from the storage's own (`fitsF`), so `slotsH` asks
that no hole at the slots component of a storage under the place holds what
such a component holds (`slotsPart`). -/
theorem restore_core (law : LawfulCells tc)
    (each : ∀ x ∈ X, q.covers x = true → (∀ z ∈ X, z.covers x = true → z = x) →
      (∀ d ∈ H, d.covers x = false) → ∀ t, RowEdit.addressTy tc s rt x = some t →
        holdsFitExcept tc s t x H = true ∧ slotFilled tc s rt x = true)
    (slotsX : ∀ x ∈ X, ∀ c t, q.covers c = true → x = c.below [Layout.slots] →
      RowEdit.addressTy tc s rt c = some t → (tc.primitive t || tc.handle t) = false → tc.elem t = none)
    (slotsH : ∀ d ∈ H, ∀ c t e, q.covers c = true → d = c.below [Layout.slots] →
      RowEdit.addressTy tc s rt c = some t → tc.elem t = some e →
      ∀ w, s.get? d = some (.owned w) → slotsPart w = false) :
    ∀ (n : Nat) (c : Place) (t : Ty) (v : Owned) (m : Nat), v.size < n →
    q.covers c = true → (∀ x ∈ X, x.covers c = true → x = c) →
    s.get? c = some (.owned v) → RowEdit.addressTy tc s rt c = some t →
    fitsF tc m t v (exemptUnder c (H ++ X)) = true →
    fitsF tc n t v (exemptUnder c H) = true
  | 0, _, _, _, _, hn, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, c, t, v, m, hn, hq, top, hg, ht, fit => by
    by_cases eH : (exemptUnder c H).contains [] = true
    · exact fits_of_contains eH
    have noH : (exemptUnder c H).contains [] = false := Bool.eq_false_iff.mpr eH
    have freeH : ∀ d ∈ H, d.covers c = false := by
      intro d hd
      cases hc : d.covers c with
      | false => rfl
      | true => exact absurd (RowKept.exempt hd hc) eH
    by_cases inX : c ∈ X
    · obtain ⟨hf, _⟩ := each c inX hq (fun z hz hc => top z hz hc) freeH t ht
      obtain ⟨v', hg', hf'⟩ := holdsFit_get hf noH
      rw [hg] at hg'
      cases hg'
      exact fuel hf' hn
    have noA : (exemptUnder c (H ++ X)).contains [] = false := by
      cases hc : (exemptUnder c (H ++ X)).contains [] with
      | false => rfl
      | true =>
        obtain ⟨l, hl, hcov⟩ := covers_of_exempt hc
        rcases List.mem_append.mp hl with hl | hl
        · exact absurd (RowKept.exempt hl hcov) eH
        · exact absurd (top l hl hcov ▸ hl) inX
    -- what a child of `c` keeps of these facts
    have child : ∀ i, (∀ x ∈ X, x.covers (c.below [i]) = true → x = c.below [i]) := by
      intro i x hx hc
      rcases covers_snoc hc with h | h
      · exact absurd (top x hx h ▸ hx) inX
      · exact h
    have childH : ∀ i, (∃ d ∈ H, d.covers (c.below [i]) = true) →
        (pathsUnder (exemptUnder c H) i).contains [] = true := by
      rintro i ⟨d, hd, hc⟩
      rcases covers_snoc hc with h | h
      · rw [freeH d hd] at h; contradiction
      · subst h
        exact List.contains_iff_mem.mpr (mem_pathsUnder.mpr (child_hole hd))
    cases m with
    | zero => simp [fitsF] at fit
    | succ m =>
    simp only [fitsF, noA, noH, Bool.false_eq_true, ↓reduceIte] at fit ⊢
    cases v with
    | int _ _ _ => exact fit
    | float _ _ => exact fit
    | unit => exact fit
    | handle _ => exact fit
    | keyed _ => exact fit
    | agg heap tag parts =>
    simp only [Bool.and_eq_true] at fit ⊢
    refine ⟨fit.1, ?_⟩
    have np : (tc.primitive t || tc.handle t) = false := by
      have := fit.1
      simp only [Bool.not_eq_true'] at this
      simp [this.1]
    have body := fit.2
    cases el : tc.elem t with
    | none =>
      have pt : ∀ (fs : List Ty), (∀ i, partTy tc t (.agg heap tag parts) i = fs[i]?) →
          partsFitF (fitsF tc m) (exemptUnder c (H ++ X)) 0 fs parts = true →
          partsFitF (fitsF tc n) (exemptUnder c H) 0 fs parts = true := by
        intro fs hfs hpf
        refine parts_point 0 fs parts ?_ ?_ hpf
        · intro i ft hi hv old
          rw [Nat.zero_add] at old ⊢
          by_cases hH : ∃ d ∈ H, d.covers (c.below [i]) = true
          · exact childH i hH
          · have freeH' : ∀ d ∈ H, d.covers (c.below [i]) = false := by
              intro d hd
              cases hc : d.covers (c.below [i]) with
              | false => rfl
              | true => exact absurd ⟨d, hd, hc⟩ hH
            have ex := under_sub (List.contains_iff_mem.mp old)
            obtain ⟨l, hl, hcov⟩ := covers_of_exempt (List.contains_iff_mem.mpr ex)
            rcases List.mem_append.mp hl with hl | hl
            · rw [freeH' l hl] at hcov; contradiction
            · have hx := child i l hl hcov
              subst hx
              have ht' := addressTy_below ht (route_field hg np el (by rw [hfs i]; exact hi))
              obtain ⟨hf, _⟩ := each _ hl (ov_covers_trans hq (ov_covers_below c [i]))
                (fun z hz hc => child i z hz hc) freeH' ft ht'
              have noE : (exemptUnder (c.below [i]) H).contains [] = false := by
                cases hc : (exemptUnder (c.below [i]) H).contains [] with
                | false => rfl
                | true =>
                  obtain ⟨d, hd, hdc⟩ := covers_of_exempt hc
                  rw [freeH' d hd] at hdc; contradiction
              obtain ⟨w, hgw, _⟩ := holdsFit_get hf noE
              rw [get_vacant hg hv] at hgw
              contradiction
        · intro i ft w hi hw old
          rw [Nat.zero_add] at old ⊢
          by_cases hH : ∃ d ∈ H, d.covers (c.below [i]) = true
          · simp only [childH i hH, Bool.true_or]
          · have freeH' : ∀ d ∈ H, d.covers (c.below [i]) = false := by
              intro d hd
              cases hc : d.covers (c.below [i]) with
              | false => rfl
              | true => exact absurd ⟨d, hd, hc⟩ hH
            have noE : (exemptUnder (c.below [i]) H).contains [] = false := by
              cases hc : (exemptUnder (c.below [i]) H).contains [] with
              | false => rfl
              | true =>
                obtain ⟨d, hd, hdc⟩ := covers_of_exempt hc
                rw [freeH' d hd] at hdc; contradiction
            have ht' := addressTy_below ht (route_field hg np el (by rw [hfs i]; exact hi))
            have hg' := get_part hg hw
            have old' : ∃ m', fitsF tc m' ft w (exemptUnder (c.below [i]) (H ++ X)) = true := by
              simp only [Bool.or_eq_true] at old
              rcases old with e | f
              · exact ⟨1, fits_of_contains (List.contains_iff_mem.mpr
                  (under_sub (List.contains_iff_mem.mp e)))⟩
              · exact ⟨m, fitsF_mono m ft w _ _ (fun _ hy => under_sub hy) f⟩
            obtain ⟨m', old'⟩ := old'
            have hsz : w.size < n := by
              have := size_get parts i w hw
              simp only [Owned.size] at hn
              omega
            have new := restore_core law each slotsX slotsH n (c.below [i]) ft w m' hsz
              (ov_covers_trans hq (ov_covers_below c [i])) (child i) hg' ht' old'
            simp only [Bool.or_eq_true]
            exact .inr (fitsF_mono n ft w _ _ (fun _ hy => under_sup noH hy) new)
      cases hv : tc.variants t with
      | nil =>
        simp only [el, hv] at body ⊢
        split at body
        · rename_i isSet
          rw [ite_eq_left isSet]
          exact body
        · rename_i notSet
          rw [ite_eq_right notSet]
          exact pt _ (fun i => by simp [partTy, hv]) body
      | cons f fs =>
        cases hh : (f :: fs)[tag]? with
        | none => simp [el, hv, hh] at body
        | some ts =>
          simp only [el, hv, hh, Bool.and_eq_true] at body ⊢
          exact ⟨body.1, pt _ (fun i => by simp [partTy, hv, hh]) body.2⟩
    | some e =>
      -- the slots part itself is neither a hole nor an entry target
      have slotsHeld : ∃ w, s.get? (c.below [Layout.slots]) = some (.owned w) ∧ slotsPart w = true := by
        have b := body
        simp only [el] at b
        split at b
        · split at b
          · exact ⟨_, get_part hg rfl, rfl⟩
          · contradiction
        · have b := (Bool.and_eq_true_iff.mp b).2
          split at b
          · exact ⟨_, get_part hg rfl, rfl⟩
          · contradiction
      have noSlotsH : (exemptUnder (c.below [Layout.slots]) H).contains [] = false := by
        cases hc : (exemptUnder (c.below [Layout.slots]) H).contains [] with
        | false => rfl
        | true =>
          obtain ⟨d, hd, hdc⟩ := covers_of_exempt hc
          rcases covers_snoc hdc with h | h
          · rw [freeH d hd] at h; contradiction
          · obtain ⟨w, hsl, hw⟩ := slotsHeld
            rw [slotsH d hd c t e hq h ht el w (by rw [h]; exact hsl)] at hw; contradiction
      have slotChild : ∀ j, (∀ x ∈ X, x.covers (c.below [Layout.slots, j]) = true →
          x = c.below [Layout.slots, j]) := by
        intro j x hx hc
        rcases covers_pair hc with h | h | h
        · exact absurd (top x hx h ▸ hx) inX
        · have := slotsX x hx c t hq h ht np
          rw [el] at this; contradiction
        · exact h
      have slotH : ∀ j, (∃ d ∈ H, d.covers (c.below [Layout.slots, j]) = true) →
          (pathsUnder (pathsUnder (exemptUnder c H) Layout.slots) j).contains [] = true := by
        rintro j ⟨d, hd, hc⟩
        rcases covers_pair hc with h | h | h
        · rw [freeH d hd] at h; contradiction
        · obtain ⟨w, hsl, hw⟩ := slotsHeld
          rw [slotsH d hd c t e hq h ht el w (by rw [h]; exact hsl)] at hw; contradiction
        · subst h
          exact List.contains_iff_mem.mpr (mem_pathsUnder.mpr (mem_pathsUnder.mpr (child_hole2 hd)))
      have freeSlot : ∀ j, (pathsUnder (pathsUnder (exemptUnder c H) Layout.slots) j).contains [] = false →
          ∀ d ∈ H, d.covers (c.below [Layout.slots, j]) = false := by
        intro j hj d hd
        cases hc : d.covers (c.below [Layout.slots, j]) with
        | false => rfl
        | true => rw [slotH j ⟨d, hd, hc⟩] at hj; contradiction
      have noSlot : ∀ j, (pathsUnder (pathsUnder (exemptUnder c H) Layout.slots) j).contains [] = false →
          (exemptUnder (c.below [Layout.slots, j]) H).contains [] = false := by
        intro j hj
        cases hc : (exemptUnder (c.below [Layout.slots, j]) H).contains [] with
        | false => rfl
        | true =>
          obtain ⟨d, hd, hdc⟩ := covers_of_exempt hc
          rw [freeSlot j hj d hd] at hdc; contradiction
      have htj : ∀ j, RowEdit.addressTy tc s rt (c.below [Layout.slots, j]) = some e :=
        fun j => addressTy_below ht (route_slot (s := s) (c := c) (j := j) np el)
      by_cases hkey : tc.keyed t = true
      · simp only [el, hkey, ↓reduceIte] at body ⊢
        split at body
        · rename_i cap s0
          have hb := Bool.and_eq_true_iff.mp body
          have hb1 := Bool.and_eq_true_iff.mp hb.1
          refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hb1.1, fuel hb1.2 ?_⟩, ?_⟩
          · simp only [Owned.size, Parts.size] at hn ⊢
            omega
          refine sparse_point s0 0 (fun j hj old => ?_) (fun j qs hj hne old => ?_) hb.2
          · rw [Nat.zero_add] at old ⊢
            cases hfree : (pathsUnder (pathsUnder (exemptUnder c H) Layout.slots) j).contains [] with
            | true => rfl
            | false =>
              exfalso
              have ex := under_sub2 (List.contains_iff_mem.mp old)
              obtain ⟨l, hl, hcov⟩ := covers_of_exempt (List.contains_iff_mem.mpr ex)
              rcases List.mem_append.mp hl with hl | hl
              · rw [freeSlot j hfree l hl] at hcov; contradiction
              · have hx := slotChild j l hl hcov
                subst hx
                obtain ⟨hf, _⟩ := each _ hl (ov_covers_trans hq (ov_covers_below c _))
                  (fun z hz hc => slotChild j z hz hc) (freeSlot j hfree) e (htj j)
                obtain ⟨w, hgw, _⟩ := holdsFit_get hf (noSlot j hfree)
                rw [ov_get_path hg] at hgw
                simp [Owned.at?, Parts.get?, Layout.slots, Sparse.get, Sparse.unpack, hj] at hgw
          · rw [Nat.zero_add] at old ⊢
            cases hfree : (pathsUnder (pathsUnder (exemptUnder c H) Layout.slots) j).contains [] with
            | true => simp
            | false =>
              simp only [Bool.false_or]
              have entry : s0.get j = some (.agg false 1 qs) := by
                unfold Sparse.get
                rw [hj, Sparse.fits_numbers s0 0 hb.2]
                cases qs with
                | nil => exact absurd rfl hne
                | full a b => rfl
                | vacant b => rfl
              have hg' := get_entry hg entry
              have old' : ∃ m', fitsF tc m' e (.agg false 1 qs) (exemptUnder (c.below [Layout.slots, j]) (H ++ X)) = true := by
                simp only [Bool.or_eq_true] at old
                rcases old with o | o
                · exact ⟨1, fits_of_contains (List.contains_iff_mem.mpr
                    (under_sub2 (List.contains_iff_mem.mp o)))⟩
                · exact ⟨m, fitsF_mono m e _ _ _ (fun _ hy => under_sub2 hy) o⟩
              obtain ⟨m', old'⟩ := old'
              have hsz : (Owned.agg false 1 qs).size < n := by
                have := find_size s0 j qs hj
                simp only [Owned.size, Parts.size] at hn ⊢
                omega
              have new := restore_core law each slotsX slotsH n (c.below [Layout.slots, j]) e _ m' hsz
                (ov_covers_trans hq (ov_covers_below c _)) (slotChild j) hg' (htj j) old'
              exact fitsF_mono n e _ _ _ (fun _ hy => under_sup2 noH noSlotsH hy) new
        · contradiction
      have hkey' : tc.keyed t = false := Bool.eq_false_iff.mpr hkey
      simp only [el, hkey', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at body ⊢
      obtain ⟨hw, hs, words⟩ := body
      split at hs
      · rename_i a b cc sh st xs rest0
        obtain ⟨hp0, tag0, b1, s1, len, b2, s2, cap, b3, s3, head, sh0, st0, xs0, rest1, hv⟩ :=
          window_form hw
        cases hv
        refine ⟨?_, ?_, words⟩
        · rw [window_iff] at hw ⊢
          refine ⟨hw.1, fun j hj => ?_⟩
          have old := hw.2 j hj
          cases hfree : (pathsUnder (pathsUnder (exemptUnder c H) Layout.slots) j).contains [] with
          | true => simp
          | false =>
            simp only [Bool.false_or]
            cases hfree' : (pathsUnder (pathsUnder (exemptUnder c (H ++ X)) Layout.slots) j).contains [] with
            | false =>
              simp only [hfree', Bool.false_or] at old
              exact old
            | true =>
              have ex := under_sub2 (List.contains_iff_mem.mp hfree')
              obtain ⟨l, hl, hcov⟩ := covers_of_exempt (List.contains_iff_mem.mpr ex)
              rcases List.mem_append.mp hl with hl | hl
              · rw [freeSlot j hfree l hl] at hcov; contradiction
              · have hx := slotChild j l hl hcov
                subst hx
                obtain ⟨hf, hfill⟩ := each _ hl (ov_covers_trans hq (ov_covers_below c _))
                  (fun z hz hc => slotChild j z hz hc) (freeSlot j hfree) e (htj j)
                obtain ⟨w, hgw, _⟩ := holdsFit_get hf (noSlot j hfree)
                have filled : ((offsets 0 (filledEnd tc t len.toNat cap.toNat)).map
                    ((tc.subscript t).slot head.toNat cap.toNat)).contains j = true := by
                  have hst : RowEdit.storageAt tc s rt ⟨c.root, c.path⟩ = some t := by
                    show RowEdit.storageAt tc s rt c = some t
                    simp [RowEdit.storageAt, ht, el, Bool.or_eq_false_iff.mp np]
                  have hd : descriptor s ⟨c.root, c.path⟩ = some (len.toNat, head.toNat, cap.toNat) := by
                    show descriptor s c = _
                    simp [descriptor, wordAt, ov_get_path hg, Owned.at?, Parts.get?, Layout.len,
                      Layout.head, Layout.cap]
                  unfold slotFilled at hfill
                  simp only [Place.below, List.reverse_append, List.reverse_cons, List.reverse_nil,
                    List.nil_append, List.cons_append, List.reverse_reverse] at hfill
                  simpa [hst, hd, hkey'] using hfill
                obtain ⟨w', hxw⟩ := slot_of_holds (j := j) hg (by simp [Store.holds, hgw])
                simp only [hxw]
                exact filled
        · refine slots_point 0 xs ?_ hs
          intro j w hxw old
          rw [Nat.zero_add] at old ⊢
          cases hfree : (pathsUnder (pathsUnder (exemptUnder c H) Layout.slots) j).contains [] with
          | true => simp
          | false =>
            simp only [Bool.false_or]
            have hg' := get_slot hg hxw
            have old' : ∃ m', fitsF tc m' e w (exemptUnder (c.below [Layout.slots, j]) (H ++ X)) = true := by
              simp only [Bool.or_eq_true] at old
              rcases old with o | o
              · exact ⟨1, fits_of_contains (List.contains_iff_mem.mpr
                  (under_sub2 (List.contains_iff_mem.mp o)))⟩
              · exact ⟨m, fitsF_mono m e w _ _ (fun _ hy => under_sub2 hy) o⟩
            obtain ⟨m', old'⟩ := old'
            have hsz : w.size < n := by
              have := size_get xs j w hxw
              simp only [Owned.size, Parts.size] at hn
              omega
            have new := restore_core law each slotsX slotsH n (c.below [Layout.slots, j]) e w m' hsz
              (ov_covers_trans hq (ov_covers_below c _)) (slotChild j) hg' (htj j) old'
            exact fitsF_mono n e w _ _ (fun _ hy => under_sup2 noH noSlotsH hy) new
      · contradiction

/-- `restore_core` at the selected place itself. -/
theorem restore (law : LawfulCells tc) {u : Ty} {K : List Place}
    (each : ∀ x ∈ X, q.covers x = true → (∀ z ∈ X, z.covers x = true → z = x) →
      (∀ d ∈ H, d.covers x = false) → ∀ t, RowEdit.addressTy tc s rt x = some t →
        holdsFitExcept tc s t x H = true ∧ slotFilled tc s rt x = true)
    (slotsX : ∀ x ∈ X, ∀ c t, q.covers c = true → x = c.below [Layout.slots] →
      RowEdit.addressTy tc s rt c = some t → (tc.primitive t || tc.handle t) = false → tc.elem t = none)
    (slotsH : ∀ d ∈ H, ∀ c t e, q.covers c = true → d = c.below [Layout.slots] →
      RowEdit.addressTy tc s rt c = some t → tc.elem t = some e →
      ∀ w, s.get? d = some (.owned w) → slotsPart w = false)
    (hK : ∀ d ∈ K, d ∈ H ++ X) (above : ∀ x ∈ X, x.covers q = false)
    (fit : holdsFitExcept tc s u q K = true) (tq : RowEdit.addressTy tc s rt q = some u) :
    holdsFitExcept tc s u q H = true := by
  cases eH : (exemptUnder q H).contains [] with
  | true => exact holdsFit_of_exempt eH
  | false =>
    have noK : (exemptUnder q K).contains [] = false := by
      cases hc : (exemptUnder q K).contains [] with
      | false => rfl
      | true =>
        obtain ⟨l, hl, hcov⟩ := covers_of_exempt hc
        rcases List.mem_append.mp (hK l hl) with h | h
        · rw [RowKept.exempt h hcov] at eH; contradiction
        · rw [above l h] at hcov; contradiction
    obtain ⟨v, hg, hf⟩ := holdsFit_get fit noK
    have old := fitsF_mono _ u v _ _ (exempt_sub hK q) hf
    have new := restore_core law each slotsX slotsH (v.size + 1) q u v (v.size + 1) (Nat.lt_succ_self _)
      (ov_covers_refl q) (fun x hx hc => by rw [above x hx] at hc; contradiction) hg tq old
    exact holdsFit_mk hg new

end Restore

theorem mem_ite_nil {c : Prop} [Decidable c] {z d : Place} (h : z ∈ (if c then [d] else [])) : z = d := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h
    exact List.mem_singleton.mp h
  · rw [ite_eq_right hc] at h
    cases h

theorem holds_of_fit {s : Store} {t : Ty} {q : Place} {L : List Place}
    (h : holdsFitExcept tc s t q L = true) (no : (exemptUnder q L).contains [] = false) :
    s.holds q = true := by
  obtain ⟨v, hg, _⟩ := holdsFit_get h no
  simp [Store.holds, hg]

theorem root_typed {s : Store} {rt : Root → Option Ty} {q : Place} {u : Ty}
    (tq : RowEdit.addressTy tc s rt q = some u) : ∃ T, rt q.root = some T := by
  unfold RowEdit.addressTy at tq
  cases h : rt q.root with
  | none => simp [h] at tq
  | some T => exact ⟨T, rfl⟩

/-- A typed position at a root other than a constant reads the root's
declared type. -/
theorem typed_parts [DecidableEq Ty] {s : Store} {rt : Root → Option Ty} {t : Ty} {x : Place}
    (nc : ∀ c, x.root ≠ .constant c) (h : typedAt tc s rt t x = true) :
    ∃ T, rt x.root = some T ∧ typeUnder tc s T ⟨x.root, []⟩ x = some t := by
  unfold typedAt at h
  cases hr : x.root
  case constant c => exact absurd hr (nc c)
  all_goals
    simp only [hr] at h
    split at h
    · rename_i T hT
      exact ⟨T, hT, by simpa using h⟩
    · cases h

/-- A descriptor word that is a part of its root is a word position. -/
theorem wordPos_of_typed [DecidableEq Ty] {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {ty : Ty} {q : Place}
    (nc : ∀ c, q.root ≠ .constant c) (word : wordTyped tc s rt ty q = true) : RowEdit.wordPos tc s rt q = true := by
  obtain ⟨z, ws, t, rfl, path, _, typed, _⟩ := wordTyped_storage word
  exact wordPos_iff.mpr ⟨z, ws, t, rfl, path, CallFill.address_of_typed (q := z) nc typed⟩

/-- No address lies at or below a word position. -/
theorem word_covers_none {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {t : Ty} {q w : Place}
    (word : RowEdit.wordPos tc s rt q = true) (address : RowEdit.addressTy tc s rt w = some t) :
    q.covers w = false := by
  obtain ⟨z, ws, _, rfl, path, base⟩ := wordPos_iff.mp word
  exact RowEditAccess.path_apart path base address

/-- A placed position outside a constant is one a reference may select. -/
theorem placed_position [DecidableEq Ty] {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {t : Ty} {q : Place}
    (nc : ∀ c, q.root ≠ .constant c) (here : placeTyped tc s rt t q = true) : RowEdit.Placed tc s rt q := by
  rcases Bool.or_eq_true_iff.mp here with typed | word
  · exact .inl ⟨t, CallFill.address_of_typed nc typed⟩
  · exact .inr (wordPos_of_typed nc word)

/-- A placed position above an address has one itself. -/
theorem address_of_placed [DecidableEq Ty] {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {t u : Ty} {q w : Place}
    (nc : ∀ c, q.root ≠ .constant c) (here : placeTyped tc s rt t q = true)
    (address : RowEdit.addressTy tc s rt w = some u) (cover : q.covers w = true) :
    RowEdit.addressTy tc s rt q = some t := by
  rcases Bool.or_eq_true_iff.mp here with typed | word
  · exact CallFill.address_of_typed nc typed
  · rw [word_covers_none (wordPos_of_typed nc word) address] at cover
    cases cover

/-- The slots part of a storage is no descriptor word. -/
theorem word_slots [DecidableEq Ty] {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {c x : Place}
    {u t e : Ty} (nc : ∀ k, x.root ≠ .constant k) (eq : x = c.below [Layout.slots])
    (address : RowEdit.addressTy tc s rt c = some t) (el : tc.elem t = some e)
    (word : wordTyped tc s rt u x = true) : False := by
  obtain ⟨z, ws, t', same, path, base⟩ := wordPos_iff.mp (wordPos_of_typed nc word)
  obtain ⟨_, ⟨i, rfl, step⟩ | ⟨n, _, rfl, _⟩⟩ := wordPath_shape path
  rotate_left
  · obtain ⟨rfl, _⟩ := below_one_inj (eq.symm.trans (same.trans (below_two z Layout.lengths n)))
    have untyped := RowEdit.word_route path base (l := [Layout.lengths]) ⟨[n], rfl⟩ (by simp) []
    rw [List.append_nil, address] at untyped
    cases untyped
  obtain ⟨rfl, rfl⟩ := below_one_inj (eq.symm.trans same)
  obtain rfl := Option.some.inj (address.symm.trans base)
  rcases step with ⟨_, lt⟩ | ⟨none, _⟩
  · exact Nat.lt_irrefl _ lt
  · rw [el] at none
    cases none

/-- The value of a key set. -/
theorem keySet_form {v : Owned} (h : (Prelude.KeySet.ofOwned v).isSome = true) :
    ∃ count bytes cap data, v = .agg true 0 (.full (.int 64 false count) (.full (.int 64 false bytes)
      (.full (.int 64 false cap) data))) := by
  unfold Prelude.KeySet.ofOwned at h
  split at h
  · exact ⟨_, _, _, _, rfl⟩
  · cases h

/-- What a value that fits holds at each descriptor word of its type, which no
hole below it can empty: a value of the word's type. -/
theorem word_at (law : LawfulCells tc) {t : Ty} {ws : Path} (word : wordPath tc t ws = true) {n : Nat}
    {v : Owned} {holes : List Path} (fits : fitsF tc n t v holes = true) (no : holes.contains [] = false) :
    ∃ w, v.at? ws = some w ∧ ∀ holes, fitsF tc 1 tc.word w holes = true := by
  obtain ⟨plain, path⟩ := wordPath_shape word
  obtain ⟨np, nh⟩ := Bool.or_eq_false_iff.mp plain
  have prim : tc.primitive tc.word = true := law.word_primitive
  have int : ∀ {b sg x}, tc.scalar tc.word (.int b sg x) = true →
      ∀ holes, fitsF tc 1 tc.word (.int b sg x) holes = true := by
    intro b sg x scalar holes
    simp [fitsF, prim, scalar]
  cases n with
  | zero => simp [fitsF] at fits
  | succ n =>
  simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte] at fits
  cases v with
  | int _ _ _ => have f : tc.primitive t = true := (Bool.and_eq_true_iff.mp fits).1; simp [f] at np
  | float _ _ => have f : tc.primitive t = true := (Bool.and_eq_true_iff.mp fits).1; simp [f] at np
  | unit => have f : tc.primitive t = true := (Bool.and_eq_true_iff.mp fits).1; simp [f] at np
  | handle _ => have f : tc.handle t = true := fits; simp [f] at nh
  | keyed _ => cases (show false = true from fits)
  | agg heap tag parts =>
    rcases path with ⟨i, rfl, ⟨⟨e, el, dense⟩, lt⟩ | ⟨el, keys, fields, variants, lt⟩⟩ | ⟨j, e, rfl, el, keyed, bound⟩
    · have three : i = 0 ∨ i = 1 ∨ i = 2 := by
        have : i < 3 := lt
        omega
      simp only [Bool.and_eq_true, el, dense, Bool.false_eq_true, ↓reduceIte] at fits
      obtain ⟨_, shaped, _, words⟩ := fits
      obtain ⟨hp0, tag0, b1, s1, len, b2, s2, cap, b3, s3, head, sh, st, xs, rest, eq⟩ := window_form shaped
      cases eq
      simp only [wordsFit, Bool.and_eq_true] at words
      rcases three with rfl | rfl | rfl
      · exact ⟨_, rfl, int words.1.1⟩
      · exact ⟨_, rfl, int words.1.2⟩
      · exact ⟨_, rfl, int words.2⟩
    · simp only [Bool.and_eq_true, el, keys, fields, variants, List.isEmpty_nil, Bool.and_self,
        ↓reduceIte] at fits
      obtain ⟨_, _, keySet, words⟩ := fits
      obtain ⟨_, _, _, _, eq⟩ := keySet_form keySet
      cases eq
      simp only [wordsFit, Bool.and_eq_true] at words
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact ⟨_, rfl, int words.1.1⟩
      · exact ⟨_, rfl, int words.1.2⟩
    · simp only [Bool.and_eq_true, el, keyed, ↓reduceIte] at fits
      obtain ⟨_, body⟩ := fits
      split at body
      · exact ⟨.int 64 false j, rfl, number_fits law bound⟩
      · cases body

/-- `word_at` at a place. -/
theorem word_value (law : LawfulCells tc) {s : Store} {z : Place} {t : Ty} {L : List Place} {ws : Path}
    (word : wordPath tc t ws = true) (fit : holdsFitExcept tc s t z L = true)
    (no : (exemptUnder z L).contains [] = false) :
    ∃ w, s.get? (z.below ws) = some (.owned w) ∧ ∀ holes, fitsF tc 1 tc.word w holes = true := by
  obtain ⟨v, value, fits⟩ := holdsFit_get fit no
  obtain ⟨w, found, good⟩ := word_at law word fits no
  exact ⟨w, by rw [ov_get_path value, found]; rfl, good⟩

/-- What fits a word's type is a number a word holds. -/
theorem word_int (law : LawfulCells tc) {w : Owned} (fit : fitsF tc 1 tc.word w [] = true) :
    ∃ n : Int, w = .int 64 false n ∧ n.toNat < 2 ^ 64 := by
  have prim : tc.primitive tc.word = true := law.word_primitive
  have plain : tc.handle tc.word = false := (law.2.2.2.2.2.1 _ prim).1
  have scalar : tc.scalar tc.word w = true := by
    simp only [fitsF, List.contains_nil, Bool.false_eq_true, ↓reduceIte] at fit
    cases w with
    | int _ _ _ | float _ _ | unit => exact (Bool.and_eq_true_iff.mp fit).2
    | handle _ => exact absurd (show tc.handle tc.word = true from fit) (by simp [plain])
    | keyed _ => cases (show false = true from fit)
    | agg _ _ _ => simp [prim] at fit
  rw [law.word_scalar] at scalar
  obtain ⟨n, rfl, range⟩ := Owned.isInt_iff.mp scalar
  refine ⟨n, rfl, ?_⟩
  simp only [inRange, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at range
  omega

/-- The length and the capacity of a storage that fits are words. -/
theorem storage_words (law : LawfulCells tc) {s : Store} {q : Place} {t e : Ty} {L : List Place}
    (np : (tc.primitive t || tc.handle t) = false) (el : tc.elem t = some e)
    (fit : holdsFitExcept tc s t q L = true) (no : (exemptUnder q L).contains [] = false) {n h c : Nat}
    (desc : descriptor s q = some (n, h, c)) : n < 2 ^ 64 ∧ c < 2 ^ 64 := by
  obtain ⟨len, cap⟩ := ov_desc_words desc
  cases keyed : tc.keyed t with
  | true =>
    exfalso
    obtain ⟨v, hg, hf⟩ := holdsFit_get fit no
    simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte] at hf
    cases v with
    | int _ _ _ => have f : tc.primitive t = true := (Bool.and_eq_true_iff.mp hf).1; simp [f] at np
    | float _ _ => have f : tc.primitive t = true := (Bool.and_eq_true_iff.mp hf).1; simp [f] at np
    | unit => have f : tc.primitive t = true := (Bool.and_eq_true_iff.mp hf).1; simp [f] at np
    | handle _ => have f : tc.handle t = true := hf; simp [f] at np
    | keyed _ => cases (show false = true from hf)
    | agg heap tag parts =>
      simp only [Bool.and_eq_true, el, keyed, ↓reduceIte] at hf
      obtain ⟨_, body⟩ := hf
      split at body
      · simp [wordAt, ov_get_path hg, Owned.at?, Parts.get?, Layout.len] at len
      · contradiction
  | false =>
    have word : ∀ {i m : Nat}, i < Layout.slots → wordAt s q i = some m → m < 2 ^ 64 := by
      intro i m lt at_
      obtain ⟨w, get, fits⟩ := word_value law (ws := [i]) (by simp [wordPath, np, keyed, el, lt]) fit no
      obtain ⟨k, rfl, small⟩ := word_int law (fits [])
      simp only [wordAt, get, Option.some.injEq] at at_
      omega
    exact ⟨word (by decide) len, word (by decide) cap⟩

/-- A word of a place that fits but at the holes `L` fits but at `L`. -/
theorem word_fit (law : LawfulCells tc) {s : Store} {z : Place} {t : Ty} {L : List Place} {ws : Path}
    (word : wordPath tc t ws = true) (fit : holdsFitExcept tc s t z L = true) :
    holdsFitExcept tc s tc.word (z.below ws) L = true := by
  cases no : (exemptUnder z L).contains [] with
  | true =>
    obtain ⟨l, hl, cover⟩ := covers_of_exempt no
    exact holdsFit_of_exempt (RowKept.exempt hl (ov_covers_trans cover (ov_covers_below z ws)))
  | false =>
    obtain ⟨w, value, fits⟩ := word_value law word fit no
    exact holdsFit_mk value (fits _)

/-- A place below one that exists exists where it holds a value. -/
theorem below_there {s : Store} {z : Place} {l : Path} {w : Owned} (there : s.placeExists z = true)
    (value : s.get? (z.below l) = some (.owned w)) : s.placeExists (z.below l) = true := by
  unfold Store.placeExists at there
  simp only [Bool.and_eq_true] at there
  exact (rel_placeExists_of_root (p := z.below l) there.1.1 value).1

/-- A value of the word's type has no parts: a store that has a value of the
same head there has the same one. -/
theorem word_head_same (law : LawfulCells tc) {s : Store} {q : Place} {K : List Place}
    (fit : holdsFitExcept tc s tc.word q K = true) (no : (exemptUnder q K).contains [] = false) :
    ∃ v, s.get? q = some (.owned v) ∧ ∀ b, RowKept.SameHead (some (.owned v)) b → b = some (.owned v) := by
  have prim : tc.primitive tc.word = true := law.word_primitive
  obtain ⟨v, value, fits⟩ := holdsFit_get fit no
  simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte] at fits
  cases v with
  | agg | keyed => simp [prim] at fits
  | _ => exact ⟨_, value, fun b h => by cases h; rfl⟩

/-- A value of a primitive type fits it whatever the holes are. -/
theorem primitive_fit_any (law : LawfulCells tc) {s : Store} {t : Ty} {q : Place} {K : List Place} (L : List Place)
    (prim : tc.primitive t = true) (fit : holdsFitExcept tc s t q K = true)
    (no : (exemptUnder q K).contains [] = false) : holdsFitExcept tc s t q L = true := by
  obtain ⟨v, value, fits⟩ := holdsFit_get fit no
  refine holdsFit_mk (k := v.size + 1) value ?_
  simp only [fitsF, no, Bool.false_eq_true, ↓reduceIte] at fits
  cases v with
  | agg | keyed => simp [prim] at fits
  | handle => simp [law.primitive_not_handle _ prim] at fits
  | _ => simp [fitsF, prim, (Bool.and_eq_true_iff.mp fits).2]

/-- `primitive_fit_any` of the word's type. -/
theorem word_fit_any (law : LawfulCells tc) {s : Store} {q : Place} {K : List Place} (L : List Place)
    (fit : holdsFitExcept tc s tc.word q K = true) (no : (exemptUnder q K).contains [] = false) :
    holdsFitExcept tc s tc.word q L = true :=
  primitive_fit_any law L law.word_primitive fit no

/-- A place of a valid reference's selection that lies in its activation is
under a location rooted at the binding it lies in: a reference parameter's
root selects places outside the activation. -/
theorem local_root [DecidableEq Ty] {act : ActId} {s : Store} {val : Valuation} {l : Loc Ty} {ts : List Place}
    {base : Option RunBase} {q : Place} {x : String} (outside : passedRefsOutside s act = true)
    (resolved : Joins.Resolved l) (holds : locHolds tc val s act l ts base = true) (hq : q ∈ ts)
    (hr : q.root = .binding act x) : l.root = .binding x := by
  have encl := Joins.encloses_of_selects (Bool.and_eq_true_iff.mp holds).1
  rw [ov_conc_fold] at encl
  have atRoot := Joins.enclose_prefix _ _ resolved encl
  obtain ⟨p, hp, cover⟩ := (atRoot.1 q hq).reach
  have ok := ov_root_ok outside l.known.root p hp
  have e : q.root = p.root := (ov_covers_iff.mp cover).1
  rw [← e, hr, Joins.known_root] at ok
  cases hl : l.root with
  | binding y =>
    rw [hl] at ok
    have ok' : Root.binding act x = Root.binding act y := ok
    rw [(Root.binding.inj ok').2]
  | refParam n =>
    rw [hl] at ok
    exact ((ok : ∀ n', Root.binding act x ≠ Root.binding act n') x rfl).elim
  | constant c =>
    rw [hl] at ok
    have ok' : Root.binding act x = Root.constant c := ok
    cases ok'
  | state n =>
    rw [hl] at ok
    obtain ⟨o, h⟩ := (ok : ∃ o, Root.binding act x = Root.state o)
    cases h

/-! ## The row's end -/

section Row

variable {C P : Type} [Code C P] [DecidableEq Ty]

/-- The places the shape at a row's end leaves alone: the control's pending
destinations, and the state a new begin binder waits for. -/
abbrev endHoles (d : RowContext C P Ty) (name : String) : List Place :=
  referentHoles (d.ctl.waitingBinder d.node) name d.ctl.pendingDest

theorem dest_hole (d : RowContext C P Ty) (name : String) {z : Place} (hz : z ∈ d.ctl.pendingDest) :
    z ∈ endHoles d name :=
  List.mem_append_right _ hz

theorem end_hole (d : RowContext C P Ty) (name : String) {z : Place} (hz : z ∈ endHoles d name) :
    z ∈ d.ctl.pendingDest ∨ ∃ o, z = ⟨.state o, []⟩ := by
  rcases List.mem_append.mp hz with waits | pending
  · obtain ⟨⟨x, q⟩, mem, here⟩ := List.mem_filterMap.mp waits
    dsimp only at here
    split at here
    · obtain rfl := Option.some.inj here
      right
      unfold Control.waitingBinder at mem
      split at mem
      · split at mem
        · rcases List.mem_cons.mp mem with eq | mem
          · exact ⟨_, (Prod.mk.inj eq).2⟩
          · obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
            exact ⟨_, (Prod.mk.inj eq).2.symm⟩
        · cases mem
      · cases mem
    · cases here
  · exact .inl pending

/-- The holes a selection carries through the row are the holes at its end
and the entry targets. -/
theorem selection_holes (d : RowContext C P Ty) (name : String) {z : Place}
    (hz : z ∈ selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl name) :
    z ∈ endHoles d name ++ rowEntryTargets d.m.store d.b d.f.act d.j := by
  unfold selectionHoles at hz
  unfold rowEntryTargets
  have hE : ∀ y, y ∈ rowHoles d.m.store d.b d.f.act d.ctl.pendingDest →
      y ∈ d.ctl.pendingDest ∨ y ∈ rowHoles d.m.store d.b d.f.act [] := by
    intro y hy
    unfold rowHoles at hy ⊢
    rcases List.mem_append.mp hy with h | h
    · exact .inl h
    · exact .inr (List.mem_append_right _ h)
  have hR : ∀ y, y ∈ referentHoles (d.ctl.waitingBinder d.node) name
      (d.b.openState d.j d.m.store d.f.act) →
      y ∈ endHoles d name ∨ y ∈ d.b.openState d.j d.m.store d.f.act := by
    exact fun y hy => (List.mem_append.mp hy).imp (List.mem_append_left _) id
  rcases List.mem_append.mp hz with h | h
  · rcases hE z h with h' | h'
    · exact List.mem_append_left _ (dest_hole d name h')
    · exact List.mem_append_right _ (List.mem_append_left _ h')
  · rcases hR z h with h' | h'
    · exact List.mem_append_left _ h'
    · exact List.mem_append_right _ (List.mem_append_right _ h')

/-- The entry targets, and the open statement's state, lie outside the
activation. -/
theorem entry_outside (d : RowInput C P Ty) {z : Place}
    (hz : z ∈ rowEntryTargets d.m.store d.b d.f.act d.j) : outsideAct d.f.act z = true := by
  unfold rowEntryTargets rowHoles at hz
  simp only [List.nil_append, List.mem_append] at hz
  rcases hz with hz | hz
  · obtain ⟨⟨x, t, m⟩, _, hin⟩ := List.mem_flatMap.mp hz
    split at hin
    · have pass := StackOrder.passedOutsideAt d.reached d.f.act
      unfold heldTargets at hin
      cases hr : d.m.store.root? (.binding d.f.act (entryName x)) with
      | none => simp [hr] at hin
      | some v =>
        have h := List.all_eq_true.mp pass _ (ov_root?_mem hr)
        have hne : (d.f.act != d.f.act) = false := by simp
        simp only [passedOutside, ov_isEntryName, Bool.not_true, hne,
          Bool.false_or, Bool.and_eq_true] at h
        rw [hr] at hin
        simp only [Option.bind_some] at hin
        exact List.all_eq_true.mp h.1 z hin
    · simp at hin
  · obtain ⟨_, _, _, _, rfl, _⟩ := Body.mem_openState hz
    rfl

theorem rootSel_param {s : Store} {act : ActId} {p : String} {sel : Sel}
    (h : rootSel s act (.refParam p) = some sel) :
    ∃ ks, s.root? (.binding act (entryName p)) =
      some (match sel with
        | .one q => .ref q ks
        | .elems b es => .range b es ks) := by
  cases hr : s.root? (.binding act (entryName p)) with
  | none => simp [rootSel, hr] at h
  | some v =>
    cases v with
    | owned o => simp [rootSel, hr] at h
    | ref q ks =>
      simp only [rootSel, hr, Option.some.injEq] at h
      subst h
      exact ⟨ks, rfl⟩
    | range b es ks =>
      simp only [rootSel, hr, Option.some.injEq] at h
      subst h
      exact ⟨ks, rfl⟩

/-- A reached entry target, read in the store the row started from, holds
at the row's end a value of its parameter's referent or element type, but
at the pending destinations, and is a part of that type or a
descriptor word. -/
theorem entry_target (d : RowDone C P Ty) (typed : RowEntriesTyped) {x : Place}
    (hx : x ∈ rowHoles d.m.store d.b d.f.act []) :
    ∃ tx, holdsFitExcept d.R.tc d.store tx x d.ctl.pendingDest = true ∧
      placeTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) tx x = true := by
  unfold rowHoles at hx
  simp only [List.nil_append] at hx
  obtain ⟨⟨p, tp, m⟩, hmem, hin⟩ := List.mem_flatMap.mp hx
  split at hin
  case isFalse => simp at hin
  case isTrue hc =>
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨rfl, row⟩ := hc
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  have fitAll := List.all_eq_true.mp (rowEntryTargetsFit C P Ty d) _ hmem
  have fit : selFitsExcept d.R.tc d.store d.ctl.pendingDest tp (rootSel d.store d.f.act (.refParam p)) = true := by
    simpa [row] using fitAll
  have typAll := typed C P Ty d
  unfold entriesTyped at typAll
  have tk := List.all_eq_true.mp typAll k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hk).1)
  simp only [hk, row, Bool.not_true, Bool.false_or] at tk
  have bt := tk
  have same := (rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).2.1 p
  unfold heldTargets at hin
  cases hr : d.m.store.root? (.binding d.f.act (entryName p)) with
  | none => simp [hr] at hin
  | some v =>
    rw [hr] at hin
    cases v with
    | owned o => simp [Held.targets] at hin
    | ref z =>
      simp only [Option.bind_some, Held.targets, Option.getD_some, List.mem_singleton] at hin
      subst hin
      have s1 : rootSel d.store d.f.act (.refParam p) = some (.one x) := by
        rw [same]; simp [rootSel, hr]
      obtain ⟨_, hr'⟩ := rootSel_param s1
      refine ⟨tp, ?_, ?_⟩
      · rw [s1] at fit
        exact fit
      · rcases Bool.or_eq_true_iff.mp bt with bt | word
        · exact placeTyped_of_typed (by simpa only [bindingTyped, hr'] using bt)
        · obtain ⟨_, _, held, word⟩ := bindingWord_iff.mp (Bool.and_eq_true_iff.mp word).2
          rw [hr'] at held
          cases held
          exact placeTyped_of_word word
    | range b es =>
      simp only [Option.bind_some, Held.targets, Option.getD_some] at hin
      have s1 : rootSel d.store d.f.act (.refParam p) = some (.elems b es) := by
        rw [same]; simp [rootSel, hr]
      obtain ⟨_, hr'⟩ := rootSel_param s1
      rw [s1] at fit
      cases he : d.R.tc.rangeElem? tp with
      | none => simp [selFitsExcept, he] at fit
      | some e =>
        have el : d.R.tc.elem tp = some e := by
          unfold TypeCells.rangeElem? at he
          split at he
          · cases he
          · exact he
        refine ⟨e, ?_, ?_⟩
        · simp only [selFitsExcept, he, List.all_eq_true] at fit
          exact fit x hin
        · rcases Bool.or_eq_true_iff.mp bt with bt | word
          · simp only [bindingTyped, hr', el, List.all_eq_true] at bt
            exact placeTyped_of_typed (bt x hin)
          · obtain ⟨_, _, held, _⟩ := bindingWord_iff.mp (Bool.and_eq_true_iff.mp word).2
            rw [hr'] at held
            cases held

omit [Code C P] [DecidableEq Ty] in
/-- Each binding of the statement open on entry is a reference variable that
references a whole state, which fits at the row's end the type the binding
declares, but at the control's pending destinations (`openStateFit`). -/
theorem open_fit {c : Ctx Ty} {entry after : Store} {act : ActId} {node : Node Ty} {ctl : Control P}
    (fit : openStateFit c entry after act node ctl = true) {y : String} (hy : y ∈ c.body.openBinders c.node) :
    ∃ t q, c.body.decl? y = some (t, .ref) ∧ boundState entry act y = some q ∧
      holdsFitExcept c.tc after t q ctl.pendingDest = true := by
  unfold Body.openBinders at hy
  unfold openStateFit at fit
  cases opens : c.body.openBinder c.node with
  | none =>
    rw [opens] at hy
    cases hy
  | some x =>
    rw [opens] at hy
    simp only [opens] at fit
    have here := List.all_eq_true.mp fit y hy
    split at here
    case h_2 => cases here
    rename_i t q decl bound
    refine ⟨t, q, decl, bound, holdsFit_mono ?_ here⟩
    intro z hz
    revert hz
    split
    · rename_i heq
      intro hz
      rw [mem_ite_nil hz]
      exact List.mem_singleton_self _
    · rename_i heq
      intro hz
      rw [mem_ite_nil hz]
      exact List.mem_singleton_self _
    · intro hz
      simp at hz

/-- Each state the statement open on entry holds fits, at the row's end, the
type its binding declares, which the stack gives its object. -/
theorem open_target (d : RowDone C P Ty) (openTyped : OpenStateRootTyped) {x : Place}
    (hx : x ∈ d.b.openState d.j d.m.store d.f.act) :
    ∃ tx o, x = ⟨.state o, []⟩ ∧ d.R.rootTy d.st.frames d.store x.root = some tx ∧
      holdsFitExcept d.R.tc d.store tx x d.ctl.pendingDest = true := by
  obtain ⟨y, hy, bound, o, rfl, _⟩ := Body.mem_openState hx
  obtain ⟨t, q, decl, bound', fit⟩ := open_fit (d.open_state d.reached) hy
  obtain rfl := Option.some.inj (bound.symm.trans bound')
  exact ⟨t, o, rfl, openTyped C P Ty d y t _ hy decl bound, fit⟩

/-- A named constant holds a value of its declared type's shape in a store
with the constants of the one the row starts from: it did when the run
started, and no step writes one. -/
theorem constant_fit_of (d : RowInput C P Ty) {s : Store} (same : ConstantsKept.ConstsSame d.m.store s) {c : String} {T : Ty}
    (hT : d.R.rootTy d.st.frames s (.constant c) = some T) :
    holdsFitExcept d.R.tc s T ⟨.constant c, []⟩ [] = true :=
  constantsHeld_fit (constantsHeld_same same (d.reached.2.2.1.constantsHeld d.reached.2.2.2.1)) hT

/-- A named constant holds a value of its declared type's shape at a row's
end. -/
theorem constant_fit (d : RowDone C P Ty) {c : String} {T : Ty}
    (hT : d.R.rootTy d.st.frames d.store (.constant c) = some T) :
    holdsFitExcept d.R.tc d.store T ⟨.constant c, []⟩ [] = true :=
  constant_fit_of d.toRowContext.toInput (ConstantsKept.execRow_consts d.st.reach _ d.result) hT

/-- A binding of the running activation the stack's declarations give a type is
an own-mode binding of the body, declared with that type. -/
theorem own_of_typed (d : RowInput C P Ty) {s : Store} {x : String} {T : Ty}
    (hT : d.R.rootTy d.st.frames s (.binding d.f.act x) = some T) : d.b.decl? x = some (T, .own) := by
  simp only [SeqRun.rootTy, stackRootTy] at hT
  cases hf : d.st.frames.find? (·.act == d.f.act) with
  | none =>
    obtain ⟨_, _, _, _, _, callers, stack⟩ := d.running
    have away := List.find?_eq_none.mp hf d.f (by rw [stack]; exact List.mem_cons_self)
    simp at away
  | some g =>
    have hg : g ∈ d.st.frames := List.mem_of_find?_eq_some hf
    have ha : g.act = d.f.act := by simpa using List.find?_some hf
    have eq := framesDistinct C P Ty d.R d.m d.strand d.st d.f d.reached d.running g hg ha
    subst eq
    simp only [hf, d.point, d.body, Option.bind_some] at hT
    cases hdx : d.b.decl? x with
    | none => simp [hdx] at hT
    | some dm =>
      obtain ⟨T', m'⟩ := dm
      cases m' with
      | own =>
        simp only [hdx, Option.some.injEq] at hT
        rw [hT]
      | ref => simp [hdx] at hT

/-- A copied update target is no storage's slots component: such a component
has no address, and what the target holds is at one or fits a primitive type
(`RowOwners.Copied.placed`). -/
theorem copied_slots {d : RowDone C P Ty} {q c : Place} {p : RPlace Ty} {t u e : Ty}
    (copied : RowOwners.Copied d q p t) (eq : q = c.below [Layout.slots])
    (address : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) c = some u)
    (el : d.R.tc.elem u = some e) {w : Owned} (value : d.store.get? q = some (.owned w)) : slotsPart w = false := by
  rcases copied.placed with primitive | typed
  · exact slotsPart_of_primitive primitive (copied.value w value).1
  · rw [eq, slots_untyped address el] at typed
    cases typed

/-- One place a valid reference selects at a row's end fits the type its
typed address gives, but at the holes of the row's end. -/
theorem place_fit (selected : RowSelectedOccupied) (outer : RowOuterEntryOccupied)
    (typed : RowEntriesTyped) (openTyped : OpenStateRootTyped)
    (d : RowDone C P Ty) {h : Holder Ty} {w : RowSelection Ty} (hm : h ∈ d.output.holders)
    (hv : h.invalid = none) (hs : RowSelected d.toRowRun h d.store d.events w)
    (hfit : fitsIn d.R.tc d.store d.b d.f.act d.ctl.pendingDest d.output = true)
    {q : Place} {u : Ty} (hq : q ∈ w.targets)
    (tq : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) q = some u)
    (old : outsideAct d.f.act q = true →
      holdsFitExcept d.R.tc d.store u q (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name) = true) :
    holdsFitExcept d.R.tc d.store u q (endHoles d.toRowContext h.name) = true := by
  have law : LawfulCells d.R.tc := by
    have all := d.reached.1
    unfold SeqRun.RealizesOn at all
    exact all.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  by_cases ex : (exemptUnder q (endHoles d.toRowContext h.name)).contains [] = true
  · exact holdsFit_of_exempt ex
  have freeD : ∀ p ∈ d.ctl.pendingDest, p.covers q = false := by
    intro p hp
    cases hc : p.covers q with
    | false => rfl
    | true => exact absurd (RowKept.exempt (dest_hole d.toRowContext h.name hp) hc) ex
  have noD : (exemptUnder q d.ctl.pendingDest).contains [] = false := by
    cases hc : (exemptUnder q d.ctl.pendingDest).contains [] with
    | false => rfl
    | true =>
      obtain ⟨p, hp, hcov⟩ := covers_of_exempt hc
      rw [freeD p hp] at hcov
      contradiction
  have toH : ∀ {t : Ty} {z : Place}, holdsFitExcept d.R.tc d.store t z d.ctl.pendingDest = true →
      holdsFitExcept d.R.tc d.store t z (endHoles d.toRowContext h.name) = true :=
    fun f => holdsFit_mono (fun _ hz => dest_hole d.toRowContext h.name hz) f
  have pre : ∀ n, n < q.path.length → d.store.holds ⟨q.root, q.path.take n⟩ = true :=
    ancestors (List.all_eq_true.mp hs.existsAt q hq)
  cases hout : outsideAct d.f.act q with
  | false =>
    -- a place of this activation: a part of a live own-mode binding
    obtain ⟨x, hroot⟩ : ∃ x, q.root = .binding d.f.act x := by
      unfold outsideAct at hout
      cases hr : q.root with
      | binding a x =>
        simp only [hr, bne_eq_false_iff_eq] at hout
        exact ⟨x, by rw [hout]⟩
      | _ => simp [hr] at hout
    obtain ⟨T, hT⟩ := root_typed tq
    rw [hroot] at hT
    have declT := own_of_typed d.toRowContext.toInput hT
    have hown : d.b.isOwn x = true := by simp [Body.isOwn, declT]
    have hloc := hs.member
    obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
    have lt := (List.getElem?_eq_some_iff.mp d.atNode).1
    have ho : ((analyzeBody d.R.tc (d.R.pr d.fn) d.b).pass.outs[d.j]?).bind id = some d.output := by
      have := d.out
      simpa only [Realized.outAt, Realized.analysis, d.body, Option.map_some, Option.bind_some] using this
    have good := pass.outGood lt ho
    have resolved := (good.holders.paths h hm w.loc hloc).known
    have outside : passedRefsOutside d.store d.f.act = true :=
      (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).1
    have lroot := local_root outside resolved hs.selection hq hroot
    have live := validRootsLive C P Ty d.R d.fn d.j d.b d.output d.reached.1.1 d.reached.1.2.1 d.body
      (.inr (.inl d.out)) h hm hv w.loc hloc x lroot hown
    have lf := rowLiveFit C P Ty d
    unfold liveFit at lf
    have bf := List.all_eq_true.mp lf x live
    simp only [declT] at bf
    have ta : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) (Place.binding d.f.act x) =
        some T := by
      simp [RowEdit.addressTy, Place.binding, hT, RowEdit.route]
    have cov : (Place.binding d.f.act x).covers q = true := ov_covers_iff.mpr ⟨hroot, List.nil_prefix⟩
    have occ := selected C P Ty d h w hm hv hs hfit q hq (.inl hout)
      (fun hmem => by rw [entry_outside d.toRowContext.toInput hmem] at hout; contradiction) freeD
    exact toH (project law bf ta tq cov pre occ)
  | true =>
    -- outside the activation: the store holds a value at `q` or counts it filled
    have occ : d.store.holds q = true ∨
        slotFilled d.R.tc d.store (d.R.rootTy d.st.frames d.store) q = true := by
      by_cases inE : q ∈ rowHoles d.m.store d.b d.f.act []
      · obtain ⟨tx, fx, _⟩ := entry_target d typed inE
        exact .inl (holds_of_fit fx noD)
      by_cases inO : q ∈ d.b.openState d.j d.m.store d.f.act
      · obtain ⟨tx, o, _, _, fx⟩ := open_target d openTyped inO
        exact .inl (holds_of_fit fx noD)
      have notIn : q ∉ rowEntryTargets d.m.store d.b d.f.act d.j := by
        intro hmem
        unfold rowEntryTargets at hmem
        rcases List.mem_append.mp hmem with h' | h'
        · exact inE h'
        · exact inO h'
      by_cases under : ∃ e ∈ rowEntryTargets d.m.store d.b d.f.act d.j, e.covers q = true
      · obtain ⟨e, he, hc⟩ := under
        have ne : e ≠ q := fun eq => notIn (eq ▸ he)
        exact selected C P Ty d h w hm hv hs hfit q hq (.inr ⟨e, he, hc, ne⟩) notIn freeD
      · have noK : (exemptUnder q (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name)).contains [] =
            false := by
          cases hc : (exemptUnder q (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name)).contains [] with
          | false => rfl
          | true =>
            obtain ⟨l, hl, hcov⟩ := covers_of_exempt hc
            rcases List.mem_append.mp (selection_holes d.toRowContext h.name hl) with h' | h'
            · exact absurd (RowKept.exempt h' hcov) ex
            · exact absurd ⟨l, h', hcov⟩ under
        exact .inl (holds_of_fit (old hout) noK)
    by_cases hc : ∃ c, q.root = .constant c
    · -- a constant: its whole value fits, and no step writes it
      obtain ⟨c, hcq⟩ := hc
      obtain ⟨T, hT⟩ := root_typed tq
      rw [hcq] at hT
      have cf := constant_fit d hT
      have ta : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) ⟨.constant c, []⟩ =
          some T := by
        simp [RowEdit.addressTy, hT, RowEdit.route]
      have cov : (⟨.constant c, []⟩ : Place).covers q = true := ov_covers_iff.mpr ⟨hcq, List.nil_prefix⟩
      exact holdsFit_mono (fun _ hz => by simp at hz) (project law cf ta tq cov pre occ)
    have nc : ∀ c, q.root ≠ .constant c := fun c e => hc ⟨c, e⟩
    by_cases inE : q ∈ rowHoles d.m.store d.b d.f.act []
    · -- an entry target itself
      obtain ⟨tx, fx, tyx⟩ := entry_target d typed inE
      have tax := address_of_placed nc tyx tq (ov_covers_refl q)
      have eq : u = tx := Option.some.inj (tq.symm.trans tax)
      rw [eq]
      exact toH fx
    by_cases inO : q ∈ d.b.openState d.j d.m.store d.f.act
    · -- the open statement's whole state
      obtain ⟨tx, o, hqo, hT, fx⟩ := open_target d openTyped inO
      subst hqo
      have tax : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) ⟨.state o, []⟩ =
          some tx := by
        simp [RowEdit.addressTy, hT, RowEdit.route]
      have eq : u = tx := Option.some.inj (tq.symm.trans tax)
      rw [eq]
      exact toH fx
    by_cases under : ∃ e ∈ rowEntryTargets d.m.store d.b d.f.act d.j, e.covers q = true
    · -- strictly under an entry target or the open state: project its fit
      obtain ⟨e, he, hcov⟩ := under
      rcases List.mem_append.mp he with heE | heO
      · obtain ⟨tx, fx, tyx⟩ := entry_target d typed heE
        have ncE : ∀ c, e.root ≠ .constant c := fun c eq => nc c ((ov_covers_iff.mp hcov).1.trans eq)
        have tax := address_of_placed ncE tyx tq hcov
        exact toH (project law fx tax tq hcov pre occ)
      · obtain ⟨tx, o, heo, hT, fx⟩ := open_target d openTyped heO
        subst heo
        have tax : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) ⟨.state o, []⟩ =
            some tx := by
          simp [RowEdit.addressTy, hT, RowEdit.route]
        exact toH (project law fx tax tq hcov pre occ)
    · -- above every entry target it holds: restore the outermost ones
      have above : ∀ x ∈ rowEntryTargets d.m.store d.b d.f.act d.j, x.covers q = false := by
        intro x hx
        cases hc' : x.covers q with
        | false => rfl
        | true => exact absurd ⟨x, hx, hc'⟩ under
      refine restore (X := rowEntryTargets d.m.store d.b d.f.act d.j)
        (K := selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name) law ?_ ?_ ?_
        (fun z hz => selection_holes d.toRowContext h.name hz) above (old hout) tq
      · intro x hx qx top freeHx t tx
        rcases List.mem_append.mp hx with hxE | hxO
        · obtain ⟨tx', fx, tyx⟩ := entry_target d typed hxE
          have ncx : ∀ c, x.root ≠ .constant c := fun c eq => nc c ((ov_covers_iff.mp qx).1.symm.trans eq)
          have tax := address_of_placed ncx tyx tx (ov_covers_refl x)
          have eq : t = tx' := Option.some.inj (tx.symm.trans tax)
          rw [eq]
          refine ⟨toH fx, ?_⟩
          have ne : q ≠ x := by
            intro eq
            have := above x hx
            rw [← eq, ov_covers_refl] at this
            contradiction
          exact outer C P Ty d h w hm hv hs hfit q hq hout nc
            (fun z hz => above z (List.mem_append_left _ hz)) x hxE qx ne
            (fun p hp => freeHx p (dest_hole d.toRowContext h.name hp))
            (fun z hz hzc => top z (List.mem_append_left _ hz) hzc)
        · obtain ⟨_, o, hxo, _, _⟩ := open_target d openTyped hxO
          exfalso
          have hcq : x.covers q = true :=
            ov_covers_iff.mpr ⟨(ov_covers_iff.mp qx).1.symm, by rw [hxo]; exact List.nil_prefix⟩
          rw [above x hx] at hcq
          contradiction
      · intro x hx c t qc hxc tc' np
        cases el : d.R.tc.elem t with
        | none => rfl
        | some e =>
          exfalso
          rcases List.mem_append.mp hx with hxE | hxO
          · obtain ⟨tx', _, tyx⟩ := entry_target d typed hxE
            have ncx : ∀ k, x.root ≠ .constant k := by
              intro k eq
              apply nc k
              rw [← (ov_covers_iff.mp qc).1]
              rw [hxc] at eq
              exact eq
            have sub : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) (x.below [0]) =
                some e := by
              rw [hxc, below_below]
              exact addressTy_below tc' (route_slot np el)
            have tax := address_of_placed ncx tyx sub (ov_covers_below x [0])
            have untyped := slots_untyped (s := d.store) tc' el
            rw [← hxc, tax] at untyped
            cases untyped
          · obtain ⟨_, o, hxo, _, _⟩ := open_target d openTyped hxO
            rw [hxo] at hxc
            have := congrArg (fun z : Place => z.path.length) hxc
            simp [Place.below] at this
      · -- a hole is a binding, holds nothing, or is a copied target
        -- (`RowOwners.dest_holds`), which holds no slots component's value
        intro z hz c _ _ qc hzc address el w hget
        rcases end_hole d.toRowContext h.name hz with hD | ⟨o, ho⟩
        · rcases RowOwners.dest_holds d hD with ⟨y, hy⟩ | hnone | ⟨_, _, copied⟩
          · rw [hy] at hzc
            have := congrArg (fun z : Place => z.path.length) hzc
            simp [Place.binding, Place.below] at this
          · rw [hnone] at hget
            cases hget
          · exact copied_slots copied hzc address el hget
        · rw [ho] at hzc
          have := congrArg (fun z : Place => z.path.length) hzc
          simp [Place.below] at this

/-- A descriptor word a valid reference selects at a row's end fits the word's
type, but at the holes of the row's end. -/
theorem word_place_fit (typed : RowEntriesTyped) (openTyped : OpenStateRootTyped)
    (d : RowDone C P Ty) {h : Holder Ty} {w : RowSelection Ty} (hm : h ∈ d.output.holders)
    (hv : h.invalid = none) (hs : RowSelected d.toRowRun h d.store d.events w)
    {q : Place} (hq : q ∈ w.targets)
    (word : RowEdit.wordPos d.R.tc d.store (d.R.rootTy d.st.frames d.store) q = true)
    (old : outsideAct d.f.act q = true →
      holdsFitExcept d.R.tc d.store d.R.tc.word q
        (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name) = true) :
    holdsFitExcept d.R.tc d.store d.R.tc.word q (endHoles d.toRowContext h.name) = true := by
  have law : LawfulCells d.R.tc := by
    have all := d.reached.1
    unfold SeqRun.RealizesOn at all
    exact all.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  by_cases ex : (exemptUnder q (endHoles d.toRowContext h.name)).contains [] = true
  · exact holdsFit_of_exempt ex
  have toH : ∀ {t : Ty} {z : Place}, holdsFitExcept d.R.tc d.store t z d.ctl.pendingDest = true →
      holdsFitExcept d.R.tc d.store t z (endHoles d.toRowContext h.name) = true :=
    fun f => holdsFit_mono (fun _ hz => dest_hole d.toRowContext h.name hz) f
  have pre : ∀ n, n < q.path.length → d.store.holds ⟨q.root, q.path.take n⟩ = true :=
    ancestors (List.all_eq_true.mp hs.existsAt q hq)
  obtain ⟨z, ws, t, rfl, path, tz⟩ := wordPos_iff.mp word
  have above : ∀ n, n ≤ z.path.length → d.store.holds ⟨z.root, z.path.take n⟩ = true := by
    intro n le
    have pos := List.length_pos_iff.mpr (wordPath_ne path)
    have h := pre n (by simp only [Place.below, List.length_append]; omega)
    rwa [show (z.below ws).path.take n = z.path.take n from List.take_append_of_le_length le] at h
  have hz : d.store.holds z = true := by
    have h := above z.path.length (Nat.le_refl _)
    rwa [List.take_length] at h
  -- a word of what is below a place that fits
  have down : ∀ {a : Place} {T : Ty} {L : List Place}, holdsFitExcept d.R.tc d.store T a L = true →
      RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) a = some T → a.covers z = true →
      holdsFitExcept d.R.tc d.store d.R.tc.word (z.below ws) L = true := fun fit ta cover =>
    word_fit law path (project law fit ta tz cover (fun n h => above n (Nat.le_of_lt h)) (.inl hz))
  cases hout : outsideAct d.f.act (z.below ws) with
  | false =>
    obtain ⟨x, hroot⟩ : ∃ x, z.root = .binding d.f.act x := by
      have hout : outsideAct d.f.act ⟨z.root, []⟩ = false := hout
      unfold outsideAct at hout
      cases hr : z.root with
      | binding a x =>
        simp only [hr, bne_eq_false_iff_eq] at hout
        exact ⟨x, by rw [hout]⟩
      | _ => simp [hr] at hout
    obtain ⟨T, hT⟩ := root_typed tz
    rw [hroot] at hT
    have declT := own_of_typed d.toRowContext.toInput hT
    have hown : d.b.isOwn x = true := by simp [Body.isOwn, declT]
    have hloc := hs.member
    obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
    have ltj := (List.getElem?_eq_some_iff.mp d.atNode).1
    have ho : ((analyzeBody d.R.tc (d.R.pr d.fn) d.b).pass.outs[d.j]?).bind id = some d.output := by
      have := d.out
      simpa only [Realized.outAt, Realized.analysis, d.body, Option.map_some, Option.bind_some] using this
    have good := pass.outGood ltj ho
    have resolved := (good.holders.paths h hm w.loc hloc).known
    have outside : passedRefsOutside d.store d.f.act = true :=
      (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d)).1
    have lroot := local_root outside resolved hs.selection hq hroot
    have live := validRootsLive C P Ty d.R d.fn d.j d.b d.output d.reached.1.1 d.reached.1.2.1 d.body
      (.inr (.inl d.out)) h hm hv w.loc hloc x lroot hown
    have lf := rowLiveFit C P Ty d
    unfold liveFit at lf
    have bf := List.all_eq_true.mp lf x live
    simp only [declT] at bf
    exact toH (down bf (by simp [RowEdit.addressTy, Place.binding, hT, RowEdit.route])
      (ov_covers_iff.mpr ⟨hroot, List.nil_prefix⟩))
  | true =>
    by_cases hc : ∃ c, z.root = .constant c
    · obtain ⟨c, hcq⟩ := hc
      obtain ⟨T, hT⟩ := root_typed tz
      rw [hcq] at hT
      exact holdsFit_mono (fun _ hz => by simp at hz) (down (constant_fit d hT)
        (by simp [RowEdit.addressTy, hT, RowEdit.route]) (ov_covers_iff.mpr ⟨hcq, List.nil_prefix⟩))
    have nc : ∀ c, z.root ≠ .constant c := fun c e => hc ⟨c, e⟩
    by_cases under : ∃ e ∈ rowEntryTargets d.m.store d.b d.f.act d.j, e.covers (z.below ws) = true
    · obtain ⟨e, he, hcov⟩ := under
      have rootE : z.root = e.root := (ov_covers_iff.mp hcov).1
      rcases List.mem_append.mp he with heE | heO
      · obtain ⟨tx, fx, tyx⟩ := entry_target d typed heE
        have ncE : ∀ c, e.root ≠ .constant c := fun c eq => nc c (rootE.trans eq)
        rcases RowEdit.word_over path tz (placed_position ncE tyx) hcov with over | same
        · exact toH (down fx (address_of_placed ncE tyx tz over) over)
        · subst same
          rcases Bool.or_eq_true_iff.mp tyx with part | isWord
          · have none := word_covers_none word (CallFill.address_of_typed (q := z.below ws) nc part)
            rw [ov_covers_refl] at none
            cases none
          · rw [wordTyped_ty isWord] at fx
            exact toH fx
      · obtain ⟨tx, o, rfl, hT, fx⟩ := open_target d openTyped heO
        exact toH (down fx (by simp [RowEdit.addressTy, hT, RowEdit.route])
          (ov_covers_iff.mpr ⟨rootE, List.nil_prefix⟩))
    · refine word_fit_any law _ (old hout) ?_
      cases hc : (exemptUnder (z.below ws)
          (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name)).contains [] with
      | false => rfl
      | true =>
        obtain ⟨l, hl, hcov⟩ := covers_of_exempt hc
        rcases List.mem_append.mp (selection_holes d.toRowContext h.name hl) with h' | h'
        · exact absurd (RowKept.exempt h' hcov) ex
        · exact absurd ⟨l, h', hcov⟩ under

end Row

/-- At a row's end, every key set a valid holder's reference depends on is
still backed by live storage [PRE-1]: `RowBoundarySelected` at the row's last
boundary. -/
theorem selectorRoots_live {C P Ty : Type} [Code C P] [DecidableEq Ty] (boundary : RowBoundarySelected)
    (d : RowDone C P Ty) {h : Holder Ty}
    {w : RowSelection Ty} (mem : h ∈ d.output.holders) (valid : h.invalid = none)
    (selected : RowSelected d.toRowRun h d.store d.events w) : selectorRootsLive d.store w.held = true := by
  have final : h ∈ (d.captures d.node.evs).input.holders := by
    rw [(d.toRowRun.capturePositions d.node.evs).2.2.1, ← d.output_after]
    exact mem
  obtain ⟨w', selected', _, _, live⟩ := (boundary C P Ty d _ _ _ d.finalBoundary).2 h final valid
  rw [Option.some.inj (selected.root.symm.trans selected'.root)]
  exact live

/-- `RowHeldFit` from the two occupancy statements, the typing of entry
targets, the type of the open statement's state and the key sets backed at the
row's last boundary. A pending destination
holds no storage's slots component (`RowOwners.dest_holds`). -/
theorem rowHeldFit_of_occupied (selected : RowSelectedOccupied) (outer : RowOuterEntryOccupied)
    (typed : RowEntriesTyped) (openTyped : OpenStateRootTyped) (boundary : RowBoundarySelected) :
    RowHeldFit := by
  intro C P Ty _ _ d h w hm hv hs hfit
  obtain ⟨t, sel, hd, hsel, qual⟩ := qualified_placed hs.2.1
  · have targets := hs.places
    unfold heldFits
    rw [hd, hsel]
    show (selFitsExcept d.R.tc d.store _ t (some sel) && selectorRootsLive d.store w.held) = true
    rw [selectorRoots_live boundary d hm hv hs, Bool.and_true]
    have oldFit : (w.targets.all (outsideAct d.f.act) && w.held.base.all (fun b => outsideAct d.f.act b.toPlace)) = true →
        selFitsExcept d.R.tc d.store (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name) t
          (some sel) = true := by
      intro ho
      have f := hs.fits ho
      unfold heldFits at f
      rw [hd, hsel] at f
      simp only [Bool.and_eq_true] at f
      exact f.1
    cases sel with
    | one q =>
      obtain ⟨ks, held⟩ : ∃ ks, w.held = .ref q ks := by
        cases hw : w.held <;> simp [Held.sel?, hw] at hsel
        exact ⟨_, by rw [hsel]⟩
      rw [held] at targets
      have hq : q ∈ w.targets := by
        simp only [Held.targets, Option.some.injEq] at targets
        rw [← targets]
        exact List.mem_singleton_self q
      simp only [selFitsExcept]
      have start : outsideAct d.f.act q = true → holdsFitExcept d.R.tc d.store t q
          (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name) = true := by
       intro out
       have f := oldFit (by
        simp only [Bool.and_eq_true, List.all_eq_true]
        refine ⟨fun z hz => ?_, by simp [held, Held.base]⟩
        simp only [Held.targets, Option.some.injEq] at targets
        rw [← targets, List.mem_singleton] at hz
        rw [hz]
        exact out)
       simpa only [selFitsExcept] using f
      rcases selectionPlaced_one.mp qual with address | ⟨eq, word⟩
      · exact place_fit selected outer typed openTyped d hm hv hs hfit hq address start
      · rw [eq] at start ⊢
        exact word_place_fit typed openTyped d hm hv hs hq word start
    | elems base es =>
      obtain ⟨ks, held⟩ : ∃ ks, w.held = .range base es ks := by
        cases hw : w.held <;> simp [Held.sel?, hw] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨_, rfl⟩
      rw [held] at targets
      have tes : w.targets = es := by
        simp only [Held.targets, Option.some.injEq] at targets
        exact targets.symm
      simp only [selectionPlaced_elems, RowEdit.selectionTyped, Bool.and_eq_true] at qual
      obtain ⟨store, ok⟩ := qual
      cases hst : RowEdit.storageAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) base with
      | none => simp [hst] at store
      | some ut =>
      have hel' : d.R.tc.elem ut = d.R.tc.rangeElem? t := by
        simp [hst] at store
        exact store.1
      have hut := hst
      unfold RowEdit.storageAt at hut
      cases hbase : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) base with
      | none => simp [hbase] at hut
      | some bt =>
        simp only [hbase, Option.bind_some] at hut
        split at hut
        · cases hut
        · rename_i np'
          have np : (d.R.tc.primitive bt || d.R.tc.handle bt) = false := Bool.eq_false_iff.mpr np'
          obtain ⟨e, he, hbu⟩ := Option.map_eq_some_iff.mp hut
          subst hbu
          rw [he] at hel'
          simp only [selFitsExcept, ← hel', List.all_eq_true]
          intro z hz
          simp only [rangeHeldOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ok
          have hzb := ok.1 z hz
          have tz : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) z = some e := by
            rw [hzb]
            exact addressTy_below hbase (route_slot np he)
          have sameRoot : ∀ y ∈ es, y.root = base.root := by
            intro y hy
            rw [ok.1 y hy]
            rfl
          refine place_fit selected outer typed openTyped d hm hv hs hfit (by rw [tes]; exact hz) tz ?_
          intro out
          have outBase : outsideAct d.f.act base = true := by
            unfold outsideAct at out ⊢
            rw [← sameRoot z hz]
            exact out
          have f := oldFit (by
            simp only [Bool.and_eq_true, List.all_eq_true]
            refine ⟨fun y hy => ?_, by simp [held, Held.base, outBase]⟩
            rw [tes] at hy
            unfold outsideAct at outBase ⊢
            rw [sameRoot y hy]
            exact outBase)
          simp only [selFitsExcept, ← hel', List.all_eq_true] at f
          exact f z hz

/-- The obligations of `RowEventsAgreeShared` with the merged proofs and
`rowHeldFit_of_occupied` in place of `RowHeldFit`. -/
theorem rowEventsAgreeShared_of_open (bound : RowLastBinding) (sound : RowInvalidationSound)
    (keysApart : RowSelectorsApart) (kept : RowSelectionKept) (selected : RowSelectedOccupied)
    (outer : RowOuterEntryOccupied) (openTyped : OpenStateRootTyped) (boundary : RowBoundarySelected) :
    RowEventsAgreeShared :=
  rowEventsAgree_of_obligations rowLiveFit rowEntryTargetsFit rowOwnersLive rowEntriesApart
    rowEntriesTyped rowHeldWellFormed rowEntryHolder bound sound keysApart kept
    (rowHeldFit_of_occupied selected outer rowEntriesTyped openTyped boundary)

/-- `rowHeldFit_of_occupied` takes exactly these five statements. -/
example : RowSelectedOccupied → RowOuterEntryOccupied → RowEntriesTyped → OpenStateRootTyped →
    RowBoundarySelected → RowHeldFit :=
  rowHeldFit_of_occupied

end RowHeldFit
end Kernel
