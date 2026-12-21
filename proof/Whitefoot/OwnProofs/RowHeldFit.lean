import Whitefoot.OwnProofs.RowKept
import Whitefoot.OwnProofs.RowEstablished
import Whitefoot.OwnProofs.ValidRootsLive
import Whitefoot.OwnProofs.ConstantsKept
import Whitefoot.OwnProofs.RowEntries
import Whitefoot.OwnProofs.RowOwners
import Whitefoot.OwnProofs.RowEntryHolder
import Whitefoot.OwnProofs.RowSteps
import Whitefoot.OwnProofs.StackOrder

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
state at the row's end (`OpenStateRootTyped`) and that no pending
destination is a storage's slots component (`RowDestsNoSlots`).
`rowEventsAgreeShared_of_open` passes it to `rowEventsAgree_of_obligations`.
-/

namespace Kernel
namespace RowHeldFit

variable {Ty : Type} {tc : TypeCells Ty}

/-! ## Places -/

theorem below_nil (c : Place) : c.below [] = c := by
  cases c
  simp [Place.below]

theorem below_below (c : Place) (p r : Path) : (c.below p).below r = c.below (p ++ r) := by
  simp [Place.below, List.append_assoc]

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

theorem mem_pathsUnder {ps : List Path} {i : Nat} {y : Path} : y ∈ pathsUnder ps i ↔ i :: y ∈ ps := by
  unfold pathsUnder
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, h⟩
    cases p with
    | nil => simp at h
    | cons j rest =>
      by_cases hj : j = i
      · subst hj
        simp only [beq_self_eq_true, ite_true, Option.some.injEq] at h
        subst h
        exact hp
      · simp [hj] at h
  · intro h
    exact ⟨i :: y, h, by simp⟩

theorem sub_pathsUnder {ps ps' : List Path} (h : ∀ y ∈ ps, y ∈ ps') (i : Nat) :
    ∀ y ∈ pathsUnder ps i, y ∈ pathsUnder ps' i :=
  fun _ hy => mem_pathsUnder.mpr (h _ (mem_pathsUnder.mp hy))

theorem sub_contains {ps ps' : List Path} (h : ∀ y ∈ ps, y ∈ ps') (hc : ps.contains [] = true) :
    ps'.contains [] = true :=
  List.contains_iff_mem.mpr (h _ (List.contains_iff_mem.mp hc))

/-- A hole covering a place exempts the whole place. -/
theorem exempt_of_covers {L : List Place} {l x : Place} (hl : l ∈ L) (h : l.covers x = true) :
    (exemptUnder x L).contains [] = true := by
  apply List.contains_iff_mem.mpr
  unfold exemptUnder
  apply List.mem_filterMap.mpr
  refine ⟨l, hl, ?_⟩
  by_cases hx : x.covers l = true
  · obtain ⟨_, ⟨t, ht⟩⟩ := ov_covers_iff.mp h
    obtain ⟨_, ⟨t', ht'⟩⟩ := ov_covers_iff.mp hx
    have h1 := congrArg List.length ht
    have h2 := congrArg List.length ht'
    simp only [List.length_append] at h1 h2
    have hd : l.path.drop x.path.length = [] := List.drop_eq_nil_of_le (by omega)
    simp [hx, hd]
  · simp [hx, h]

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

theorem exempt_iff {L : List Place} {x : Place} :
    (exemptUnder x L).contains [] = true ↔ ∃ l ∈ L, l.covers x = true :=
  ⟨covers_of_exempt, fun ⟨_, hl, h⟩ => exempt_of_covers hl h⟩

/-- A place covered by a hole of a list is exempt below anything above it. -/
theorem exempt_down {L : List Place} {c : Place} (p : Path) (h : (exemptUnder c L).contains [] = true) :
    (exemptUnder (c.below p) L).contains [] = true := by
  obtain ⟨l, hl, hc⟩ := covers_of_exempt h
  exact exempt_of_covers hl (ov_covers_trans hc (ov_covers_below c p))

theorem exempt_sub {L L' : List Place} (h : ∀ d ∈ L, d ∈ L') (x : Place) :
    ∀ y ∈ exemptUnder x L, y ∈ exemptUnder x L' := by
  intro y hy
  unfold exemptUnder at hy ⊢
  obtain ⟨l, hl, hf⟩ := List.mem_filterMap.mp hy
  exact List.mem_filterMap.mpr ⟨l, h l hl, hf⟩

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
      · have := exempt_of_covers hl hlc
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

theorem get_below {s : Store} {c : Place} {v : Owned} (hg : s.get? c = some (.owned v)) (p : Path) :
    s.get? (c.below p) = (v.at? p).map Held.owned := by
  obtain ⟨r, cp⟩ := c
  cases cp with
  | nil =>
    have hr : s.root? r = some (.owned v) := hg
    cases p with
    | nil => simpa [Place.below, Store.get?, Owned.at?] using hr
    | cons i rest => simp [Place.below, Store.get?, hr]
  | cons x xs =>
    cases hr : s.root? r with
    | none => simp [Store.get?, hr] at hg
    | some hd =>
      cases hd with
      | ref _ => simp [Store.get?, hr] at hg
      | range _ _ => simp [Store.get?, hr] at hg
      | owned v0 =>
        have h0 : v0.at? (x :: xs) = some v := by
          simp only [Store.get?, hr] at hg
          cases hv : v0.at? (x :: xs) with
          | none => simp [hv] at hg
          | some w =>
            simp [hv] at hg
            simp [hg]
        show s.get? ⟨r, (x :: xs) ++ p⟩ = _
        simp only [List.cons_append, Store.get?, hr]
        rw [← List.cons_append, ov_at?_append, h0]
        rfl

theorem holds_of_below {s : Store} {x : Place} {r : Path} (h : s.holds (x.below r) = true) :
    s.holds x = true := by
  cases r with
  | nil => simpa [below_nil] using h
  | cons i rest =>
    obtain ⟨xr, xp⟩ := x
    unfold Store.holds at h ⊢
    cases hr : s.root? xr with
    | none => cases xp <;> simp [Place.below, Store.get?, hr] at h
    | some hd =>
      cases hd with
      | ref _ => cases xp <;> simp [Place.below, Store.get?, hr] at h
      | range _ _ => cases xp <;> simp [Place.below, Store.get?, hr] at h
      | owned v0 =>
        cases xp with
        | nil => simp [Store.get?, hr]
        | cons y ys =>
          simp only [Place.below, List.cons_append, Store.get?, hr] at h ⊢
          rw [← List.cons_append, ov_at?_append] at h
          cases hv : v0.at? (y :: ys) with
          | none => simp [hv] at h
          | some _ => simp

/-- A part `i` that holds `w` is the value at `c`'s child. -/
theorem get_part {s : Store} {c : Place} {hp tag} {parts : Parts} {i : Nat} {w : Owned}
    (hg : s.get? c = some (.owned (.agg hp tag parts))) (hw : parts.get? i = some (some w)) :
    s.get? (c.below [i]) = some (.owned w) := by
  rw [get_below hg]
  simp [Owned.at?, hw]

theorem get_vacant {s : Store} {c : Place} {hp tag} {parts : Parts} {i : Nat}
    (hg : s.get? c = some (.owned (.agg hp tag parts))) (hw : parts.get? i = some none) :
    s.get? (c.below [i]) = none := by
  rw [get_below hg]
  simp [Owned.at?, hw]

section Storage
variable {s : Store} {c : Place} {hp tag : _} {a b cc : Owned} {sh : Bool} {st : Nat} {xs rest : Parts}

theorem get_slot {j : Nat} {w : Owned}
    (hg : s.get? c = some (.owned (.agg hp tag (.full a (.full b (.full cc (.full (.agg sh st xs) rest)))))))
    (hw : xs.get? j = some (some w)) : s.get? (c.below [Layout.slots, j]) = some (.owned w) := by
  rw [get_below hg]
  simp [Owned.at?, Parts.get?, Layout.slots, hw]

theorem slot_of_holds {j : Nat}
    (hg : s.get? c = some (.owned (.agg hp tag (.full a (.full b (.full cc (.full (.agg sh st xs) rest)))))))
    (h : s.holds (c.below [Layout.slots, j]) = true) : ∃ w, xs.get? j = some (some w) := by
  unfold Store.holds at h
  rw [get_below hg] at h
  cases hx : xs.get? j with
  | none => simp [Owned.at?, Parts.get?, Layout.slots, hx] at h
  | some o =>
    cases o with
    | none => simp [Owned.at?, Parts.get?, Layout.slots, hx] at h
    | some w => exact ⟨w, rfl⟩

theorem slot_vacant {j : Nat}
    (hg : s.get? c = some (.owned (.agg hp tag (.full a (.full b (.full cc (.full (.agg sh st xs) rest)))))))
    (hw : xs.get? j = some none) : s.get? (c.below [Layout.slots, j]) = none := by
  rw [get_below hg]
  simp [Owned.at?, Parts.get?, Layout.slots, hw]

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

theorem fits_of_contains {n : Nat} {t : Ty} {v : Owned} {ps : List Path} (h : ps.contains [] = true) :
    fitsF tc (n + 1) t v ps = true := by
  simp only [fitsF, h, ↓reduceIte]

theorem part_at {F : Ty → Owned → List Path → Bool} {ps : List Path} :
    ∀ (k : Nat) (fs : List Ty) (parts : Parts) (i : Nat) (ft : Ty),
    partsFitF F ps k fs parts = true → fs[i]? = some ft →
    (pathsUnder ps (k + i)).contains [] = true ∨
      ∃ w, parts.get? i = some (some w) ∧ F ft w (pathsUnder ps (k + i)) = true
  | _, [], _, _, _, _, hi => by simp at hi
  | _, _ :: _, .nil, _, _, h, _ => by simp [partsFitF] at h
  | k, t :: ts, .full w rest, 0, ft, h, hi => by
    simp only [partsFitF, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    rcases h.1 with e | f
    · exact .inl (by simpa using e)
    · exact .inr ⟨w, rfl, by simpa using f⟩
  | k, t :: ts, .vacant rest, 0, ft, h, _ => by
    simp only [partsFitF, Bool.and_eq_true] at h
    exact .inl (by simpa using h.1)
  | k, t :: ts, .full w rest, i + 1, ft, h, hi => by
    simp only [partsFitF, Bool.and_eq_true] at h
    have := part_at (k + 1) ts rest i ft h.2 (by simpa using hi)
    rw [show k + 1 + i = k + (i + 1) by omega] at this
    simpa [Parts.get?] using this
  | k, t :: ts, .vacant rest, i + 1, ft, h, hi => by
    simp only [partsFitF, Bool.and_eq_true] at h
    have := part_at (k + 1) ts rest i ft h.2 (by simpa using hi)
    rw [show k + 1 + i = k + (i + 1) by omega] at this
    simpa [Parts.get?] using this

theorem slot_at {F : Owned → List Path → Bool} {ps : List Path} :
    ∀ (k : Nat) (parts : Parts) (i : Nat) (w : Owned),
    slotsFitF F ps k parts = true → parts.get? i = some (some w) →
    (pathsUnder ps (k + i)).contains [] = true ∨ F w (pathsUnder ps (k + i)) = true
  | _, .nil, _, _, _, hw => by simp [Parts.get?] at hw
  | _, .vacant _, 0, _, _, hw => by simp [Parts.get?] at hw
  | k, .full w' rest, 0, w, h, hw => by
    simp only [Parts.get?, Option.some.injEq] at hw
    subst hw
    simp only [slotsFitF, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1 with e | f
    · exact .inl (by simpa using e)
    · exact .inr (by simpa using f)
  | k, .vacant rest, i + 1, w, h, hw => by
    simp only [slotsFitF] at h
    have := slot_at (k + 1) rest i w h (by simpa [Parts.get?] using hw)
    rwa [show k + 1 + i = k + (i + 1) by omega] at this
  | k, .full _ rest, i + 1, w, h, hw => by
    simp only [slotsFitF, Bool.and_eq_true] at h
    have := slot_at (k + 1) rest i w h.2 (by simpa [Parts.get?] using hw)
    rwa [show k + 1 + i = k + (i + 1) by omega] at this

/-- Parts fit part by part: what one test asks of each part the other gives. -/
theorem parts_point {F G : Ty → Owned → List Path → Bool} {ps ps' : List Path} :
    ∀ (k : Nat) (fs : List Ty) (parts : Parts),
    (∀ i ft, fs[i]? = some ft → parts.get? i = some none →
      (pathsUnder ps (k + i)).contains [] = true → (pathsUnder ps' (k + i)).contains [] = true) →
    (∀ i ft w, fs[i]? = some ft → parts.get? i = some (some w) →
      ((pathsUnder ps (k + i)).contains [] || F ft w (pathsUnder ps (k + i))) = true →
      ((pathsUnder ps' (k + i)).contains [] || G ft w (pathsUnder ps' (k + i))) = true) →
    partsFitF F ps k fs parts = true → partsFitF G ps' k fs parts = true
  | _, [], .nil, _, _, _ => rfl
  | _, [], .full _ _, _, _, h => by simp [partsFitF] at h
  | _, [], .vacant _, _, _, h => by simp [partsFitF] at h
  | _, _ :: _, .nil, _, _, h => by simp [partsFitF] at h
  | k, t :: ts, .full w rest, vac, ful, h => by
    simp only [partsFitF, Bool.and_eq_true] at h ⊢
    refine ⟨by simpa using ful 0 t w rfl rfl (by simpa using h.1), ?_⟩
    refine parts_point (k + 1) ts rest (fun i ft hi hv => ?_) (fun i ft w' hi hw => ?_) h.2
    · have := vac (i + 1) ft (by simpa using hi) (by simpa [Parts.get?] using hv)
      rwa [show k + (i + 1) = k + 1 + i by omega] at this
    · have := ful (i + 1) ft w' (by simpa using hi) (by simpa [Parts.get?] using hw)
      rwa [show k + (i + 1) = k + 1 + i by omega] at this
  | k, t :: ts, .vacant rest, vac, ful, h => by
    simp only [partsFitF, Bool.and_eq_true] at h ⊢
    refine ⟨by simpa using vac 0 t rfl rfl (by simpa using h.1), ?_⟩
    refine parts_point (k + 1) ts rest (fun i ft hi hv => ?_) (fun i ft w' hi hw => ?_) h.2
    · have := vac (i + 1) ft (by simpa using hi) (by simpa [Parts.get?] using hv)
      rwa [show k + (i + 1) = k + 1 + i by omega] at this
    · have := ful (i + 1) ft w' (by simpa using hi) (by simpa [Parts.get?] using hw)
      rwa [show k + (i + 1) = k + 1 + i by omega] at this

/-- Slots fit slot by slot. -/
theorem slots_point {F G : Owned → List Path → Bool} {ps ps' : List Path} :
    ∀ (k : Nat) (parts : Parts),
    (∀ i w, parts.get? i = some (some w) →
      ((pathsUnder ps (k + i)).contains [] || F w (pathsUnder ps (k + i))) = true →
      ((pathsUnder ps' (k + i)).contains [] || G w (pathsUnder ps' (k + i))) = true) →
    slotsFitF F ps k parts = true → slotsFitF G ps' k parts = true
  | _, .nil, _, _ => rfl
  | k, .vacant rest, ful, h => by
    simp only [slotsFitF] at h ⊢
    refine slots_point (k + 1) rest (fun i w hw => ?_) h
    have := ful (i + 1) w (by simpa [Parts.get?] using hw)
    rwa [show k + (i + 1) = k + 1 + i by omega] at this
  | k, .full w rest, ful, h => by
    simp only [slotsFitF, Bool.and_eq_true] at h ⊢
    refine ⟨by simpa using ful 0 w rfl (by simpa using h.1), ?_⟩
    refine slots_point (k + 1) rest (fun i w' hw => ?_) h.2
    have := ful (i + 1) w' (by simpa [Parts.get?] using hw)
    rwa [show k + (i + 1) = k + 1 + i by omega] at this

/-- The shape of a storage whose window test passes. -/
theorem window_form {t : Ty} {v : Owned} {f : Nat → Bool} (h : windowShapedExcept tc t v f = true) :
    ∃ hp tag b1 s1 len b2 s2 cap b3 s3 head sh st xs rest,
      v = .agg hp tag (.full (.int b1 s1 len) (.full (.int b2 s2 cap) (.full (.int b3 s3 head)
        (.full (.agg sh st xs) rest)))) := by
  unfold windowShapedExcept at h
  split at h
  · first
    | exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    | (rename_i heq; exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩)
  · contradiction

/-- The window test of a storage value, unfolded. -/
theorem window_iff {t : Ty} {hp tag b1 s1 len b2 s2 cap b3 s3 head sh st} {xs rest : Parts}
    {f : Nat → Bool} :
    windowShapedExcept tc t (.agg hp tag (.full (.int b1 s1 len) (.full (.int b2 s2 cap)
      (.full (.int b3 s3 head) (.full (.agg sh st xs) rest))))) f = true ↔
    (xs.length = cap.toNat ∧ filledEnd tc t len.toNat cap.toNat ≤ cap.toNat ∧
      afterSlots tc t len cap rest = true) ∧
    ∀ j, j < cap.toNat → (f j ||
      match xs.get? j with
      | some (some _) =>
        ((offsets 0 (filledEnd tc t len.toNat cap.toNat)).map
          ((tc.subscript t).slot head.toNat cap.toNat)).contains j
      | some none =>
        !((offsets 0 (filledEnd tc t len.toNat cap.toNat)).map
          ((tc.subscript t).slot head.toNat cap.toNat)).contains j
      | none => false) = true := by
  unfold windowShapedExcept
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, and_assoc]
  exact Iff.rfl

theorem window_mono {t : Ty} {v : Owned} {f f' : Nat → Bool} (hf : ∀ j, f j = true → f' j = true)
    (h : windowShapedExcept tc t v f = true) : windowShapedExcept tc t v f' = true := by
  obtain ⟨hp, tag, b1, s1, len, b2, s2, cap, b3, s3, head, sh, st, xs, rest, rfl⟩ := window_form h
  rw [window_iff] at h ⊢
  refine ⟨h.1, fun j hj => ?_⟩
  have hj' := h.2 j hj
  simp only [Bool.or_eq_true] at hj' ⊢
  rcases hj' with e | m
  · exact .inl (hf j e)
  · exact .inr m

theorem fitsF_mono : ∀ (n : Nat) (t : Ty) (v : Owned) (ps ps' : List Path),
    (∀ y ∈ ps, y ∈ ps') → fitsF tc n t v ps = true → fitsF tc n t v ps' = true
  | 0, _, _, _, _, _, h => by simp [fitsF] at h
  | n + 1, t, v, ps, ps', hps, h => by
    by_cases e' : ps'.contains [] = true
    · exact fits_of_contains e'
    have e : ps.contains [] = false := by
      cases hc : ps.contains [] with
      | false => rfl
      | true => exact absurd (sub_contains hps hc) e'
    have e'' : ps'.contains [] = false := Bool.eq_false_iff.mpr e'
    simp only [fitsF, e, e'', Bool.false_eq_true, ↓reduceIte] at h ⊢
    have mono : ∀ (t : Ty) (w : Owned) (qs qs' : List Path), (∀ y ∈ qs, y ∈ qs') →
        fitsF tc n t w qs = true → fitsF tc n t w qs' = true :=
      fun t w qs qs' hq f => fitsF_mono n t w qs qs' hq f
    cases v with
    | int _ _ _ => exact h
    | float _ _ => exact h
    | unit => exact h
    | handle _ => exact h
    | agg heap tag parts =>
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      have body := h.2
      have pm : ∀ (fs : List Ty), partsFitF (fitsF tc n) ps 0 fs parts = true →
          partsFitF (fitsF tc n) ps' 0 fs parts = true := fun fs hf =>
        parts_point 0 fs parts
          (fun i _ _ _ hc => sub_contains (sub_pathsUnder hps _) hc)
          (fun i ft w _ _ hc => by
            simp only [Bool.or_eq_true] at hc ⊢
            rcases hc with hc | hc
            · exact .inl (sub_contains (sub_pathsUnder hps _) hc)
            · exact .inr (mono _ _ _ _ (sub_pathsUnder hps _) hc)) hf
      cases he : tc.elem t with
      | none =>
        cases hv : tc.variants t with
        | nil =>
          simp only [he, hv] at body ⊢
          exact pm _ body
        | cons f fs =>
          cases hh : (f :: fs)[tag]? with
          | none => simp [he, hv, hh] at body
          | some ts =>
            simp only [he, hv, hh] at body ⊢
            exact pm _ body
      | some e =>
        simp only [he, Bool.and_eq_true] at body ⊢
        have sl := sub_pathsUnder hps Layout.slots
        refine ⟨window_mono (fun j hj => sub_contains (sub_pathsUnder sl j) hj) body.1, ?_⟩
        have slots := body.2
        split at slots
        · exact slots_point 0 _ (fun i w _ hc => by
            simp only [Bool.or_eq_true] at hc ⊢
            rcases hc with hc | hc
            · exact .inl (sub_contains (sub_pathsUnder sl _) hc)
            · exact .inr (mono _ _ _ _ (sub_pathsUnder sl _) hc)) slots
        · contradiction

theorem holdsFit_of_exempt {s : Store} {t : Ty} {q : Place} {L : List Place}
    (h : (exemptUnder q L).contains [] = true) : holdsFitExcept tc s t q L = true := by
  simp only [holdsFitExcept, h, Bool.true_or]

theorem holdsFit_get {s : Store} {t : Ty} {q : Place} {L : List Place}
    (h : holdsFitExcept tc s t q L = true) (no : (exemptUnder q L).contains [] = false) :
    ∃ v, s.get? q = some (.owned v) ∧ fitsF tc (v.size + 1) t v (exemptUnder q L) = true := by
  unfold holdsFitExcept at h
  simp only [no, Bool.false_or] at h
  split at h
  · rename_i v hv
    exact ⟨v, hv, h⟩
  · contradiction

theorem holdsFit_mk {s : Store} {t : Ty} {q : Place} {L : List Place} {v : Owned} {k : Nat}
    (hg : s.get? q = some (.owned v)) (h : fitsF tc k t v (exemptUnder q L) = true) :
    holdsFitExcept tc s t q L = true := by
  unfold holdsFitExcept
  simp only [hg, fitsTyExcept]
  have := fitsF_mono k t v _ _ (fun _ hy => hy) h
  cases k with
  | zero => simp [fitsF] at h
  | succ k =>
    cases hc : (exemptUnder q L).contains [] with
    | true => rfl
    | false =>
      simp only [Bool.false_or]
      by_cases hk : v.size < k + 1
      · exact fuel h (Nat.lt_succ_self _)
      · exact fuel h (Nat.lt_succ_self _)

theorem holdsFit_mono {s : Store} {t : Ty} {q : Place} {L L' : List Place} (hL : ∀ d ∈ L, d ∈ L')
    (h : holdsFitExcept tc s t q L = true) : holdsFitExcept tc s t q L' = true := by
  cases hc : (exemptUnder q L').contains [] with
  | true => exact holdsFit_of_exempt hc
  | false =>
    have no : (exemptUnder q L).contains [] = false := by
      cases h' : (exemptUnder q L).contains [] with
      | false => rfl
      | true => rw [sub_contains (exempt_sub hL q) h'] at hc; contradiction
    obtain ⟨v, hg, hf⟩ := holdsFit_get h no
    exact holdsFit_mk hg (fitsF_mono _ t v _ _ (exempt_sub hL q) hf)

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

/-- The slots part of a storage has no address type. -/
theorem slots_untyped {s : Store} {rt : Root → Option Ty} {c : Place} {t e : Ty}
    (ht : RowEdit.addressTy tc s rt c = some t) (el : tc.elem t = some e) :
    RowEdit.addressTy tc s rt (c.below [Layout.slots]) = none := by
  unfold RowEdit.addressTy at ht ⊢
  cases hT : rt c.root with
  | none => simp [hT] at ht
  | some T =>
    simp only [hT, Option.bind_some] at ht
    show (rt c.root).bind (fun T => RowEdit.route tc s ⟨c.root, []⟩ T (c.path ++ [Layout.slots])) = none
    simp only [hT, Option.bind_some]
    rw [RowEdit.route_append ht, root_path]
    simp [RowEdit.route, el]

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
        simp only [typeAtPath, el] at hty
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
          simp only [typeAtPath, el, beq_self_eq_true, ite_true] at hty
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
                rw [get_below hg, hw]; rfl
              exact route_split (k :: ks) r _ e a b w hg' hty hr
        · simp [hi] at hr
      | none =>
        simp only [el] at hr
        split at hr
        · rename_i v' hv
          rw [hg] at hv
          cases hv
          simp only [typeAtPath, el] at hty
          cases hp : partTy tc t v i with
          | none => simp [hp] at hr
          | some ft =>
            simp only [hp, Option.bind_some] at hr hty
            cases hw : v.at? [i] with
            | none => simp [hw] at hty
            | some w =>
              simp only [hw, Option.bind_some] at hty
              have hg' : s.get? (c.below [i]) = some (.owned w) := by
                rw [get_below hg, hw]; rfl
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
          | agg heap tag parts =>
          simp only [Bool.and_eq_true, el] at fit
          have body := fit.2
          have hfs : ∃ fs, partsFitF (fitsF tc m) (exemptUnder c L) 0 fs parts = true ∧ fs[i]? = some ft := by
            cases hv : tc.variants t with
            | nil =>
              simp only [hv] at body
              exact ⟨_, body, by simpa [partTy, hv] using hp⟩
            | cons f fs =>
              cases hh : (f :: fs)[tag]? with
              | none => simp [hv, hh] at body
              | some ts =>
                simp only [hv, hh] at body
                exact ⟨ts, body, by simpa [partTy, hv, hh] using hp⟩
          obtain ⟨fs, hpf, hfi⟩ := hfs
          rcases part_at 0 fs parts i ft hpf hfi with e | ⟨w, hw, hf⟩
          · rw [Nat.zero_add] at e
            have := under_sub (List.contains_iff_mem.mp e)
            obtain ⟨l, hl, hcov⟩ := covers_of_exempt (List.contains_iff_mem.mpr this)
            exact absurd (exempt_of_covers hl (ov_covers_trans hcov (covers_app c [i] rest))) ex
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
          cases v with
          | int _ _ _ => have f : tc.primitive t = true := fit; simp [f] at np'
          | float _ _ => have f : tc.primitive t = true := fit; simp [f] at np'
          | unit => have f : tc.primitive t = true := fit; simp [f] at np'
          | handle _ => have f : tc.handle t = true := fit; simp [f] at np'
          | agg heap tag parts =>
          simp only [Bool.and_eq_true, el] at fit
          obtain ⟨_, hw, hs⟩ := fit
          split at hs
          · rename_i a b cc sh st xs rest0
            obtain ⟨hp0, tag0, b1, s1, len, b2, s2, cap, b3, s3, head, sh0, st0, xs0, rest1, hv⟩ :=
              window_form hw
            cases hv
            have slotHole : (pathsUnder (pathsUnder (exemptUnder c L) Layout.slots) j).contains [] = true →
                False := by
              intro h0
              have := under_sub2 (List.contains_iff_mem.mp h0)
              obtain ⟨l, hl, hcov⟩ := covers_of_exempt (List.contains_iff_mem.mpr this)
              exact absurd (exempt_of_covers hl (ov_covers_trans hcov
                (covers_app c [Layout.slots, j] tail))) ex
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
                      simp [descriptor, wordAt, get_below hg, Owned.at?, Parts.get?, Layout.len,
                        Layout.head, Layout.cap]
                    unfold slotFilled at h
                    simp only [Place.below, List.reverse_append, List.reverse_cons, List.reverse_nil,
                      List.nil_append, List.cons_append, List.singleton_append, List.reverse_reverse] at h
                    simpa [hs, hd] using h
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
            rcases slot_at 0 xs j w hs hxw with h0 | hf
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

/-- The fit of a typed place projected to a typed place under it. -/
theorem project (law : LawfulCells tc) {s : Store} {rt : Root → Option Ty} {L : List Place}
    {a q : Place} {T u : Ty}
    (fit : holdsFitExcept tc s T a L = true) (ta : RowEdit.addressTy tc s rt a = some T)
    (tq : RowEdit.addressTy tc s rt q = some u) (cov : a.covers q = true)
    (pre : s.placeExists q = true)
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
    unfold Store.placeExists at pre
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at pre
    have hlen : a.path.length + r.length < (a.below p).path.length := by
      have : rest.length ≠ 0 := by simpa [List.length_eq_zero_iff] using hne
      simp only [Place.below, List.length_append, hpr]
      omega
    have := pre.1.2 _ hlen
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
a slot. -/
theorem restore_core (law : LawfulCells tc)
    (each : ∀ x ∈ X, q.covers x = true → (∀ z ∈ X, z.covers x = true → z = x) →
      (∀ d ∈ H, d.covers x = false) → ∀ t, RowEdit.addressTy tc s rt x = some t →
        holdsFitExcept tc s t x H = true ∧ slotFilled tc s rt x = true)
    (slotsX : ∀ x ∈ X, ∀ c t, q.covers c = true → x = c.below [Layout.slots] →
      RowEdit.addressTy tc s rt c = some t → (tc.primitive t || tc.handle t) = false → tc.elem t = none)
    (slotsH : ∀ d ∈ H, ∀ c t, q.covers c = true → d = c.below [Layout.slots] →
      RowEdit.addressTy tc s rt c = some t → (tc.primitive t || tc.handle t) = false → tc.elem t = none) :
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
      | true => exact absurd (exempt_of_covers hd hc) eH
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
        · exact absurd (exempt_of_covers hl hcov) eH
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
    | agg heap tag parts =>
    simp only [Bool.and_eq_true] at fit ⊢
    refine ⟨fit.1, ?_⟩
    have np : (tc.primitive t || tc.handle t) = false := by
      have := fit.1
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      simp [this.1, this.2]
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
        exact pt _ (fun i => by simp [partTy, hv]) body
      | cons f fs =>
        cases hh : (f :: fs)[tag]? with
        | none => simp [el, hv, hh] at body
        | some ts =>
          simp only [el, hv, hh] at body ⊢
          exact pt _ (fun i => by simp [partTy, hv, hh]) body
    | some e =>
      simp only [el, Bool.and_eq_true] at body ⊢
      obtain ⟨hw, hs⟩ := body
      split at hs
      · rename_i a b cc sh st xs rest0
        obtain ⟨hp0, tag0, b1, s1, len, b2, s2, cap, b3, s3, head, sh0, st0, xs0, rest1, hv⟩ :=
          window_form hw
        cases hv
        -- the slots part itself is neither a hole nor an entry target
        have noSlotsH : (exemptUnder (c.below [Layout.slots]) H).contains [] = false := by
          cases hc : (exemptUnder (c.below [Layout.slots]) H).contains [] with
          | false => rfl
          | true =>
            obtain ⟨d, hd, hdc⟩ := covers_of_exempt hc
            rcases covers_snoc hdc with h | h
            · rw [freeH d hd] at h; contradiction
            · have := slotsH d hd c t hq h ht np
              rw [el] at this; contradiction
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
          · have := slotsH d hd c t hq h ht np
            rw [el] at this; contradiction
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
        refine ⟨?_, ?_⟩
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
                    simp [descriptor, wordAt, get_below hg, Owned.at?, Parts.get?, Layout.len,
                      Layout.head, Layout.cap]
                  unfold slotFilled at hfill
                  simp only [Place.below, List.reverse_append, List.reverse_cons, List.reverse_nil,
                    List.nil_append, List.cons_append, List.singleton_append, List.reverse_reverse] at hfill
                  simpa [hst, hd] using hfill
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
    (slotsH : ∀ d ∈ H, ∀ c t, q.covers c = true → d = c.below [Layout.slots] →
      RowEdit.addressTy tc s rt c = some t → (tc.primitive t || tc.handle t) = false → tc.elem t = none)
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
        · rw [exempt_of_covers h hcov] at eH; contradiction
        · rw [above l h] at hcov; contradiction
    obtain ⟨v, hg, hf⟩ := holdsFit_get fit noK
    have old := fitsF_mono _ u v _ _ (exempt_sub hK q) hf
    have new := restore_core law each slotsX slotsH (v.size + 1) q u v (v.size + 1) (Nat.lt_succ_self _)
      (ov_covers_refl q) (fun x hx hc => by rw [above x hx] at hc; contradiction) hg tq old
    exact holdsFit_mk hg new

end Restore

theorem mem_ite_nil {c : Prop} [Decidable c] {z d : Place} (h : z ∈ (if c then [d] else [])) : z = d := by
  by_cases hc : c
  · rw [if_pos hc] at h
    exact List.mem_singleton.mp h
  · rw [if_neg hc] at h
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

/-- A place of a valid reference's selection that lies in its activation is
under a location rooted at the binding it lies in: a reference parameter's
root selects places outside the activation. -/
theorem local_root [DecidableEq Ty] {act : ActId} {s : Store} {val : Valuation} {l : Loc Ty} {ts : List Place}
    {base : Option Place} {q : Place} {x : String} (outside : passedRefsOutside s act = true)
    (resolved : Joins.Resolved l) (holds : locHolds tc val s act l ts base = true) (hq : q ∈ ts)
    (hr : q.root = .binding act x) : l.root = .binding x := by
  have encl := Joins.encloses_of_selects (Bool.and_eq_true_iff.mp holds).1
  rw [ov_conc_fold] at encl
  have atRoot := Joins.enclose_prefix _ _ resolved encl
  obtain ⟨p, hp, cover⟩ := atRoot.1 q hq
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
destinations, and the state the new begin binder waits for. -/
abbrev endHoles (d : RowContext C P Ty) (name : String) : List Place :=
  referentHoles (d.ctl.waitingBinder d.node) name d.ctl.pendingDest

theorem dest_hole (d : RowContext C P Ty) (name : String) {z : Place} (hz : z ∈ d.ctl.pendingDest) :
    z ∈ endHoles d name := by
  unfold endHoles
  cases hw : d.ctl.waitingBinder d.node with
  | none => simpa only [referentHoles, hw] using hz
  | some xq =>
    obtain ⟨x, q⟩ := xq
    simp only [referentHoles, hw]
    split
    · exact List.mem_cons_of_mem _ hz
    · exact hz

theorem end_hole (d : RowContext C P Ty) (name : String) {z : Place} (hz : z ∈ endHoles d name) :
    z ∈ d.ctl.pendingDest ∨ ∃ o, z = ⟨.state o, []⟩ := by
  unfold endHoles at hz
  cases hw : d.ctl.waitingBinder d.node with
  | none => simp only [referentHoles, hw] at hz; exact .inl hz
  | some xq =>
    obtain ⟨x, q⟩ := xq
    have shape : ∃ o, q = ⟨.state o, []⟩ := by
      unfold Control.waitingBinder at hw
      split at hw
      · split at hw
        · simp only [Option.some.injEq, Prod.mk.injEq] at hw
          exact ⟨_, hw.2.symm⟩
        · cases hw
      · cases hw
    simp only [referentHoles, hw] at hz
    split at hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact .inr shape
      · exact .inl hz
    · exact .inl hz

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
      (d.b.openState d.j d.m.store d.f.act).toList →
      y ∈ endHoles d name ∨ y ∈ (d.b.openState d.j d.m.store d.f.act).toList := by
    intro y hy
    unfold endHoles
    cases hw : d.ctl.waitingBinder d.node with
    | none =>
      simp only [referentHoles, hw] at hy
      exact .inr hy
    | some xq =>
      obtain ⟨x, q⟩ := xq
      simp only [referentHoles, hw] at hy ⊢
      split at hy
      · rename_i hx
        rw [if_pos hx]
        rcases List.mem_cons.mp hy with h | h
        · exact .inl (List.mem_cons.mpr (.inl h))
        · exact .inr h
      · exact .inr hy
  rcases List.mem_append.mp hz with h | h
  · rcases hE z h with h' | h'
    · exact List.mem_append_left _ (dest_hole d name h')
    · exact List.mem_append_right _ (List.mem_append_left _ h')
  · rcases hR z h with h' | h'
    · exact List.mem_append_left _ h'
    · exact List.mem_append_right _ (List.mem_append_right _ h')

/-- The entry targets, and the open statement's state, lie outside the
activation. -/
theorem entry_outside (d : RowContext C P Ty) {z : Place}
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
        simp only [passedOutside, ov_isEntryName, Bool.true_or, Bool.not_true, hne,
          Bool.false_or, Bool.and_eq_true] at h
        rw [hr] at hin
        simp only [Option.bind_some] at hin
        exact List.all_eq_true.mp h.1 z hin
    · simp at hin
  · unfold Body.openState at hz
    cases hb : d.b.openBinder d.j with
    | none => simp [hb] at hz
    | some y =>
      simp only [hb, Option.bind_some] at hz
      unfold boundState at hz
      split at hz
      · simp only [Option.toList_some, List.mem_singleton] at hz
        subst hz
        rfl
      · simp at hz

theorem rootSel_param {s : Store} {act : ActId} {p : String} {sel : Sel}
    (h : rootSel s act (.refParam p) = some sel) :
    s.root? (.binding act (entryName p)) =
      some (match sel with
        | .one q => .ref q
        | .elems b es => .range b es) := by
  cases hr : s.root? (.binding act (entryName p)) with
  | none => simp [rootSel, hr] at h
  | some v =>
    cases v with
    | owned o => simp [rootSel, hr] at h
    | ref q =>
      simp only [rootSel, hr, Option.some.injEq] at h
      subst h
      rfl
    | range b es =>
      simp only [rootSel, hr, Option.some.injEq] at h
      subst h
      rfl

/-- A reached entry target, read in the store the row started from, holds
at the row's end a value of its parameter's referent or element type, but
at the pending destinations, and has that type's typed position. -/
theorem entry_target (d : RowContext C P Ty) (typed : RowEntriesTyped) {x : Place}
    (hx : x ∈ rowHoles d.m.store d.b d.f.act []) :
    ∃ tx, holdsFitExcept d.R.tc d.store tx x d.ctl.pendingDest = true ∧
      typedAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) tx x = true := by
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
  simp only [hk, row, Bool.not_true, Bool.false_or, Bool.and_eq_true] at tk
  have bt := tk.1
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
      have hr' := rootSel_param s1
      refine ⟨tp, ?_, ?_⟩
      · rw [s1] at fit
        exact fit
      · simpa only [bindingTyped, hr'] using bt
    | range b es =>
      simp only [Option.bind_some, Held.targets, Option.getD_some] at hin
      have s1 : rootSel d.store d.f.act (.refParam p) = some (.elems b es) := by
        rw [same]; simp [rootSel, hr]
      have hr' := rootSel_param s1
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
        · simp only [bindingTyped, hr', el, List.all_eq_true] at bt
          exact bt x hin

/-- The state the statement open on entry holds fits, at the row's end, the
statement binding's declared type, which the stack gives its object. -/
theorem open_target (d : RowContext C P Ty) (openTyped : OpenStateRootTyped) {x : Place}
    (hx : x ∈ (d.b.openState d.j d.m.store d.f.act).toList) :
    ∃ tx o, x = ⟨.state o, []⟩ ∧ d.R.rootTy d.st.frames d.store x.root = some tx ∧
      holdsFitExcept d.R.tc d.store tx x d.ctl.pendingDest = true := by
  unfold Body.openState at hx
  cases hb : d.b.openBinder d.j with
  | none => simp [hb] at hx
  | some y =>
    cases hs : boundState d.m.store d.f.act y with
    | none => simp [hb, hs] at hx
    | some z =>
      simp only [hb, hs, Option.bind_some, Option.toList_some, List.mem_singleton] at hx
      subst hx
      have shape : ∃ o, x = ⟨.state o, []⟩ := by
        unfold boundState at hs
        split at hs
        · simp only [Option.some.injEq] at hs
          exact ⟨_, hs.symm⟩
        · cases hs
      obtain ⟨o, rfl⟩ := shape
      have ofit : openStateFit d.context d.m.store d.store d.f.act d.node d.ctl = true := by
        have h := d.stepChecks.2
        simp only [stepLeaves, Bool.and_eq_true] at h
        exact h.1.1.1.1.1.1.1.1.1.1.1
      unfold openStateFit at ofit
      simp only [RowRun.context, ctxAt, hb, hs] at ofit
      cases hd : d.b.decl? y with
      | none => simp [hd] at ofit
      | some dm =>
        obtain ⟨t, m⟩ := dm
        cases m with
        | own => simp [hd] at ofit
        | ref =>
          simp only [hd] at ofit
          refine ⟨t, o, rfl, openTyped C P Ty d y t _ hb hd hs, holdsFit_mono ?_ ofit⟩
          intro z hz
          revert hz
          split
          · rename_i heq
            intro hz
            rw [mem_ite_nil hz, heq]
            exact List.mem_singleton_self _
          · intro hz
            simp at hz

/-- A named constant holds a value of its declared type's shape at a row's
end: it did when the run started, and no step writes one. -/
theorem constant_fit (d : RowContext C P Ty) {c : String} {T : Ty}
    (hT : d.R.rootTy d.st.frames d.store (.constant c) = some T) :
    holdsFitExcept d.R.tc d.store T ⟨.constant c, []⟩ [] = true := by
  have start := constantsHeld_reached d.reached.2.2.2 d.reached.2.2.1
  have run : execRow d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store [] =
      .ok d.store d.events d.ctl := d.result
  have same := ConstantsKept.execRow_consts d.st.reach _ run
  simp only [Realized.rootTy, stackRootTy] at hT
  obtain ⟨b, hb, hfind⟩ := List.exists_of_findSome?_eq_some hT
  obtain ⟨ct, hct, hT'⟩ := Option.map_eq_some_iff.mp hfind
  have mem := List.mem_of_find?_eq_some hct
  have name : ct.1 = c := by simpa using List.find?_some hct
  unfold constantsHeld at start
  have each := List.all_eq_true.mp (List.all_eq_true.mp start b hb) ct mem
  obtain ⟨cn, t⟩ := ct
  simp only at name hT' each
  subst name
  subst hT'
  have get : d.store.get? ⟨.constant cn, []⟩ = d.m.store.get? ⟨.constant cn, []⟩ := same cn
  cases hg : d.m.store.get? ⟨.constant cn, []⟩ with
  | none => simp [hg] at each
  | some v =>
    cases v with
    | owned v =>
      simp only [hg] at each
      have hg' : d.store.get? ⟨.constant cn, []⟩ = some (.owned v) := by rw [get, hg]
      apply holdsFit_mk (k := v.size + 1) hg'
      simpa [exemptUnder, fitsTy] using each
    | ref _ => simp [hg] at each
    | range _ _ => simp [hg] at each

/-- One place a valid reference selects at a row's end fits the type its
typed address gives, but at the holes of the row's end. -/
theorem place_fit (selected : RowSelectedOccupied) (outer : RowOuterEntryOccupied)
    (typed : RowEntriesTyped) (openTyped : OpenStateRootTyped) (dests : RowDestsNoSlots)
    (d : RowContext C P Ty) {h : Holder Ty} {w : RowSelection Ty} (hm : h ∈ d.output.holders)
    (hv : h.invalid = none) (hs : RowSelected d.toRowRun h d.store d.events w)
    (hfit : fitsIn d.R.tc d.store d.b d.f.act d.ctl.pendingDest d.output = true)
    {q : Place} {u : Ty} (hq : q ∈ w.targets)
    (tq : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) q = some u)
    (old : outsideAct d.f.act q = true →
      holdsFitExcept d.R.tc d.store u q (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name) = true) :
    holdsFitExcept d.R.tc d.store u q (endHoles d h.name) = true := by
  have law : LawfulCells d.R.tc := by
    have all := d.reached.1
    unfold RealizesProgram at all
    exact all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  by_cases ex : (exemptUnder q (endHoles d h.name)).contains [] = true
  · exact holdsFit_of_exempt ex
  have freeD : ∀ p ∈ d.ctl.pendingDest, p.covers q = false := by
    intro p hp
    cases hc : p.covers q with
    | false => rfl
    | true => exact absurd (exempt_of_covers (dest_hole d h.name hp) hc) ex
  have noD : (exemptUnder q d.ctl.pendingDest).contains [] = false := by
    cases hc : (exemptUnder q d.ctl.pendingDest).contains [] with
    | false => rfl
    | true =>
      obtain ⟨p, hp, hcov⟩ := covers_of_exempt hc
      rw [freeD p hp] at hcov
      contradiction
  have toH : ∀ {t : Ty} {z : Place}, holdsFitExcept d.R.tc d.store t z d.ctl.pendingDest = true →
      holdsFitExcept d.R.tc d.store t z (endHoles d h.name) = true :=
    fun f => holdsFit_mono (fun _ hz => dest_hole d h.name hz) f
  have pre : d.store.placeExists q = true := List.all_eq_true.mp hs.existsAt q hq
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
    have declT : d.b.decl? x = some (T, .own) := by
      simp only [Realized.rootTy, stackRootTy] at hT
      cases hf : d.st.frames.find? (·.act == d.f.act) with
      | none => simp [hf] at hT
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
      (.inr d.out) h hm hv w.loc hloc x lroot hown
    have lf := rowLiveFit C P Ty d
    unfold liveFit at lf
    have bf := List.all_eq_true.mp lf x live
    simp only [declT] at bf
    have ta : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) (Place.binding d.f.act x) =
        some T := by
      simp [RowEdit.addressTy, Place.binding, hT, RowEdit.route]
    have cov : (Place.binding d.f.act x).covers q = true := ov_covers_iff.mpr ⟨hroot, List.nil_prefix⟩
    have occ := selected C P Ty d h w hm hv hs hfit q hq (.inl hout)
      (fun hmem => by rw [entry_outside d hmem] at hout; contradiction) freeD
    exact toH (project law bf ta tq cov pre occ)
  | true =>
    -- outside the activation: the store holds a value at `q` or counts it filled
    have occ : d.store.holds q = true ∨
        slotFilled d.R.tc d.store (d.R.rootTy d.st.frames d.store) q = true := by
      by_cases inE : q ∈ rowHoles d.m.store d.b d.f.act []
      · obtain ⟨tx, fx, _⟩ := entry_target d typed inE
        exact .inl (holds_of_fit fx noD)
      by_cases inO : q ∈ (d.b.openState d.j d.m.store d.f.act).toList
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
            rcases List.mem_append.mp (selection_holes d h.name hl) with h' | h'
            · exact absurd (exempt_of_covers h' hcov) ex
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
      obtain ⟨T, hT, hty⟩ := typed_parts nc tyx
      have tax := typed_route (p := []) hT rfl hty (by rw [below_nil]; exact tq)
      have eq : u = tx := Option.some.inj (tq.symm.trans tax)
      rw [eq]
      exact toH fx
    by_cases inO : q ∈ (d.b.openState d.j d.m.store d.f.act).toList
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
        obtain ⟨T, hT, hty⟩ := typed_parts ncE tyx
        obtain ⟨hr, ⟨p, hp⟩⟩ := ov_covers_iff.mp hcov
        have hqe : q = e.below p := by
          obtain ⟨qr, qp⟩ := q
          simp only at hr hp
          simp [Place.below, hr, hp]
        have tax := typed_route (p := p) hT rfl hty (by rw [← hqe]; exact tq)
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
        (fun z hz => selection_holes d h.name hz) above (old hout) tq
      · intro x hx qx top freeHx t tx
        rcases List.mem_append.mp hx with hxE | hxO
        · obtain ⟨tx', fx, tyx⟩ := entry_target d typed hxE
          have ncx : ∀ c, x.root ≠ .constant c := fun c eq => nc c ((ov_covers_iff.mp qx).1.symm.trans eq)
          obtain ⟨T, hT, hty⟩ := typed_parts ncx tyx
          have tax := typed_route (p := []) hT rfl hty (by rw [below_nil]; exact tx)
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
            (fun p hp => freeHx p (dest_hole d h.name hp))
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
            obtain ⟨T, hT, hty⟩ := typed_parts ncx tyx
            have sub : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) (x.below [0]) =
                some e := by
              rw [hxc, below_below]
              exact addressTy_below tc' (route_slot np el)
            have tax := typed_route hT rfl hty sub
            have untyped := slots_untyped (s := d.store) tc' el
            rw [← hxc, tax] at untyped
            cases untyped
          · obtain ⟨_, o, hxo, _, _⟩ := open_target d openTyped hxO
            rw [hxo] at hxc
            have := congrArg (fun z : Place => z.path.length) hxc
            simp [Place.below] at this
      · intro z hz c t qc hzc tc' np
        rcases end_hole d h.name hz with hD | ⟨o, ho⟩
        · have noSt := dests C P Ty d z hD c hzc
          cases el : d.R.tc.elem t with
          | none => rfl
          | some e => simp [RowEdit.storageAt, tc', el, Bool.or_eq_false_iff.mp np] at noSt
        · rw [ho] at hzc
          have := congrArg (fun z : Place => z.path.length) hzc
          simp [Place.below] at this

end Row

/-- `RowHeldFit` from the two occupancy statements, the typing of entry
targets, the type of the open statement's state and the shape of pending
destinations. -/
theorem rowHeldFit_of_occupied (selected : RowSelectedOccupied) (outer : RowOuterEntryOccupied)
    (typed : RowEntriesTyped) (openTyped : OpenStateRootTyped) (dests : RowDestsNoSlots) :
    RowHeldFit := by
  intro C P Ty _ _ d h w hm hv hs hfit
  have qual := hs.2.1
  unfold Held.qualified at qual
  cases hd : d.b.decl? h.name with
  | none => simp [hd] at qual
  | some dm =>
    obtain ⟨t, mode⟩ := dm
    cases mode with
    | own => simp [hd] at qual
    | ref =>
    cases hsel : w.held.sel? with
    | none => simp [hd, hsel] at qual
    | some sel =>
    simp only [hd, hsel] at qual
    have targets := hs.places
    unfold heldFits
    rw [hd, hsel]
    have oldFit : (w.targets.all (outsideAct d.f.act) && w.held.base.all (outsideAct d.f.act)) = true →
        selFitsExcept d.R.tc d.store (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl h.name) t
          (some sel) = true := by
      intro ho
      have f := hs.fits ho
      unfold heldFits at f
      rw [hd, hsel] at f
      exact f
    cases sel with
    | one q =>
      have held : w.held = .ref q := by
        cases hw : w.held <;> simp [Held.sel?, hw] at hsel
        rw [hsel]
      rw [held] at targets
      have hq : q ∈ w.targets := by
        simp only [Held.targets, Option.some.injEq] at targets
        rw [← targets]
        exact List.mem_singleton_self q
      simp only [RowEdit.selectionTyped, beq_iff_eq] at qual
      simp only [selFitsExcept]
      refine place_fit selected outer typed openTyped dests d hm hv hs hfit hq qual ?_
      intro out
      have f := oldFit (by
        simp only [Bool.and_eq_true, List.all_eq_true]
        refine ⟨fun z hz => ?_, by simp [held, Held.base]⟩
        simp only [Held.targets, Option.some.injEq] at targets
        rw [← targets, List.mem_singleton] at hz
        rw [hz]
        exact out)
      simpa only [selFitsExcept] using f
    | elems base es =>
      have held : w.held = .range base es := by
        cases hw : w.held <;> simp [Held.sel?, hw] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        rfl
      rw [held] at targets
      have tes : w.targets = es := by
        simp only [Held.targets, Option.some.injEq] at targets
        exact targets.symm
      simp only [RowEdit.selectionTyped, Bool.and_eq_true] at qual
      obtain ⟨store, ok⟩ := qual
      cases hst : RowEdit.storageAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) base with
      | none => simp [hst] at store
      | some ut =>
      have hel' : d.R.tc.elem ut = d.R.tc.rangeElem? t := by simpa [hst] using store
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
          refine place_fit selected outer typed openTyped dests d hm hv hs hfit (by rw [tes]; exact hz) tz ?_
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
theorem rowEventsAgreeShared_of_open (apart : RowEntriesApart) (typed : RowEntriesTyped)
    (bound : RowLastBinding) (sound : RowInvalidationSound) (kept : RowSelectionKept)
    (selected : RowSelectedOccupied) (outer : RowOuterEntryOccupied) (openTyped : OpenStateRootTyped)
    (dests : RowDestsNoSlots) : RowEventsAgreeShared :=
  rowEventsAgree_of_obligations rowLiveFit rowEntryTargetsFit rowTemporariesFit rowOwnersLive apart typed
    rowHeldWellFormed rowEntryHolder bound sound kept
    (rowHeldFit_of_occupied selected outer typed openTyped dests)

end RowHeldFit
end Kernel
