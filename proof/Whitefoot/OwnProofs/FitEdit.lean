module

public import Whitefoot.StateProof.Basics
public import Whitefoot.OwnProofs.EntryOccupancy
public import Whitefoot.OwnProofs.RowHeldFit

/-!
# Fits across an edit, a take and a source (part L4, block D, part 4c)

What a write leaves above its place still fits, without a hole, where the
value it writes fits the type of its place. The place held a value before, so
in a storage its slot is one that must hold a value, and the write leaves the
descriptor, which lies apart from every typed place under it. A take of a
window's last element is two writes under the window, the consumption of the
slot and the length one less: the window has the shape of [WIN-1] again after
both, and the places above it follow (`take_fit`). `RowHeldFit.restore` puts a
place's fit back together from a hole's own fit.

A source gives a value of its destination's shape where it is typed at that
destination and each of its operands' values fits its own type (`source_fit`)
[TYPE-5, SET-1], and an arm's binder holds a part of a fitting operand
(`arm_fit`) [OWN-13].
-/

@[expose] public section


namespace Kernel.FitEdit

open RowHeldFit

variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {s u : Store} {rt : Root → Option Ty}

/-! ## Typed paths between two places -/

omit [DecidableEq Ty] in
/-- The address type of a place under another one continues the walk from it. -/
theorem route_between {A q : Place} {T U : Ty} (ta : RowEdit.addressTy tc s rt A = some T)
    (tq : RowEdit.addressTy tc s rt q = some U) (cov : A.covers q = true) :
    ∃ l, q = A.below l ∧ RowEdit.route tc s A T l = some U := by
  obtain ⟨hr, ⟨l, hl⟩⟩ := ov_covers_iff.mp cov
  have hq : q = A.below l := by
    obtain ⟨qr, qp⟩ := q
    simp only at hr hl
    simp [Place.below, hr, hl]
  refine ⟨l, hq, ?_⟩
  subst hq
  unfold RowEdit.addressTy at ta tq
  cases hR : rt A.root with
  | none => simp [hR] at ta
  | some R =>
    have ta' : RowEdit.route tc s ⟨A.root, []⟩ R A.path = some T := by simpa [hR] using ta
    have tq' : RowEdit.route tc s ⟨A.root, []⟩ R (A.path ++ l) = some U := by
      have : (rt (A.below l).root).bind (fun R => RowEdit.route tc s ⟨(A.below l).root, []⟩ R
        (A.below l).path) = some U := tq
      simpa [Place.below, hR] using this
    have := RowEdit.route_cut ta' tq'
    rwa [root_path] at this

omit [DecidableEq Ty] in
/-- Where the lower place holds a value, its type is read along the path from
the value above. -/
theorem typed_between {A q : Place} {T U : Ty} {v : Owned} (ta : RowEdit.addressTy tc s rt A = some T)
    (tq : RowEdit.addressTy tc s rt q = some U) (cov : A.covers q = true) (hv : s.get? A = some (.owned v))
    (occ : ∃ w, s.get? q = some (.owned w)) : ∃ l, q = A.below l ∧ typeAtPath tc T v l = some U := by
  obtain ⟨l, rfl, route⟩ := route_between ta tq cov
  have walk := EntriesTyped.route_walk l A T U route occ
  rw [RowKept.walk_owned hv] at walk
  exact ⟨l, rfl, walk⟩

omit [DecidableEq Ty] in
/-- A value under a fitting place fits its address type. -/
theorem fit_down (law : LawfulCells tc) {A q : Place} {T U : Ty} {w : Owned}
    (fit : holdsFitExcept tc s T A [] = true)
    (ta : RowEdit.addressTy tc s rt A = some T) (tq : RowEdit.addressTy tc s rt q = some U)
    (cov : A.covers q = true) (hw : s.get? q = some (.owned w)) : ∃ m, fitsF tc m U w [] = true := by
  have above : ∀ n, n < q.path.length → s.holds ⟨q.root, q.path.take n⟩ = true := by
    intro n lt
    have eq : (⟨q.root, q.path.take n⟩ : Place).below (q.path.drop n) = q := by
      simp [Place.below, List.take_append_drop]
    have rest : q.path.drop n ≠ [] := fun nil => by
      have len := congrArg List.length nil
      simp only [List.length_drop, List.length_nil] at len
      omega
    obtain ⟨v, hv⟩ := EntriesTyped.get_owned_of_below rest (by rw [eq]; exact hw)
    simp [Store.holds, hv]
  obtain ⟨v, hv, hf⟩ := holdsFit_get (project law fit ta tq cov above (.inl (by simp [Store.holds, hw])))
    (by simp [exemptUnder])
  obtain rfl : w = v := by
    rw [hw] at hv
    simpa using hv
  exact ⟨_, hf⟩

omit [DecidableEq Ty] in
theorem fit_of_get {q : Place} {T : Ty} {v : Owned} {m : Nat} (hv : s.get? q = some (.owned v))
    (h : fitsF tc m T v [] = true) : holdsFitExcept tc s T q [] = true :=
  holdsFit_mk (L := []) hv h

omit [DecidableEq Ty] in
theorem fit_of_same {q : Place} {T : Ty} {L : List Place} (same : u.get? q = s.get? q)
    (h : holdsFitExcept tc s T q L = true) : holdsFitExcept tc u T q L = true := by
  unfold holdsFitExcept at h ⊢
  rw [same]
  exact h

omit [DecidableEq Ty] in
/-- A fitting aggregate's type is no entries view's. -/
theorem no_view {m : Nat} {t : Ty} {hp : Bool} {tag : Nat} {ps : Parts}
    (fit : fitsF tc m t (.agg hp tag ps) [] = true) : (tc.entryView t).isNone = true := by
  cases m with
  | zero => simp [fitsF] at fit
  | succ m =>
    simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true] at fit
    exact fit.1.2.1

omit [DecidableEq Ty] in
/-- A fitting storage value whose first part is an integer is no map's. -/
theorem no_map {m : Nat} {S e : Ty} {hp : Bool} {tag b : Nat} {sg : Bool} {n : Int} {ps : Parts}
    (he : tc.elem S = some e) (fit : fitsF tc m S (.agg hp tag (.full (.int b sg n) ps)) [] = true) :
    tc.keyed S = false := by
  cases hk : tc.keyed S with
  | false => rfl
  | true =>
    cases m with
    | zero => simp [fitsF] at fit
    | succ m => simp [fitsF, he, hk] at fit

/-! ## Slots that hold a value -/

omit [DecidableEq Ty] in
/-- A place strictly under a fitting one that holds a value counts as filled
where it is a slot. -/
theorem filled_under {A q : Place} {T : Ty} (fit : holdsFitExcept tc s T A [] = true)
    (ta : RowEdit.addressTy tc s rt A = some T) (cov : A.covers q = true) (ne : q ≠ A)
    (occ : ∃ w, s.get? q = some (.owned w)) : slotFilled tc s rt q = true :=
  EntryOccupancy.filled_of_fit ta fit (fun _ h => by cases h) cov ne.symm occ

/-- A place at or under a slot lies apart from the storage's words. -/
theorem word_apart {p W : Place} {i j : Nat} (inside : (p.below [Layout.slots, j]).covers W = true)
    (hi : i ≠ Layout.slots) : W.overlaps (p.below [i]) = false := by
  obtain ⟨_, rest, hp⟩ := ov_covers_iff.mp inside
  simp only [Place.below] at hp
  have h1 : W.covers (p.below [i]) = false := by
    cases h : W.covers (p.below [i]) with
    | false => rfl
    | true =>
      have len := (ov_covers_iff.mp h).2.length_le
      rw [← hp] at len
      simp only [Place.below, List.length_append, List.length_cons, List.length_nil] at len
      omega
  have h2 : (p.below [i]).covers W = false := by
    cases h : (p.below [i]).covers W with
    | false => rfl
    | true =>
      obtain ⟨_, r, hr⟩ := ov_covers_iff.mp h
      simp only [Place.below] at hr
      rw [← hp, List.append_assoc, List.append_assoc] at hr
      have eq := List.append_cancel_left hr
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at eq
      exact absurd eq.1 hi
  simp [Place.overlaps, h1, h2]

omit [DecidableEq Ty] in
/-- A write at or under a place leaves it as filled as it was. -/
theorem filled_kept {W q : Place} {w : Option Held} (put : s.put W w = some u) (inside : q.covers W = true) :
    slotFilled tc u rt q = slotFilled tc s rt q := by
  rcases EntryOccupancy.slot_cases (tc := tc) q with all | ⟨p, j, rfl⟩
  · rw [all, all]
  have len := (ov_covers_iff.mp inside).2.length_le
  have lq : (p.below [Layout.slots, j]).path.length = p.path.length + 2 := by simp [Place.below]
  have safe : W.covers p = true → p.path.length ≤ W.path.length := fun _ => by omega
  refine EntryOccupancy.slotFilled_same (RowEdit.storageAt_put put safe) fun _ _ => ?_
  have word : ∀ i, i ≠ Layout.slots → wordAt u p i = wordAt s p i := by
    intro i hi
    unfold wordAt
    rw [StateProof.get?_put_apart put (word_apart inside hi)]
  simp only [descriptor, word Layout.len (by decide), word Layout.head (by decide), word Layout.cap (by decide)]

/-! ## An edit under a hole, and the hole closed -/

omit [DecidableEq Ty] in
/-- An edit at or under one of the places `K` keeps the fit above them with
those places exempt. -/
theorem fit_edit {A q p : Place} {T U : Ty} {K : List Place} (edit : RowKept.Edit s u p) (inside : q.covers p = true)
    (below : A.covers q = true) (hole : q ∈ K) (off : ∀ g ∈ K, g.covers A = false)
    (ta : RowEdit.addressTy tc s rt A = some T) (tq : RowEdit.addressTy tc s rt q = some U)
    (occ : ∃ w, s.get? q = some (.owned w)) (fit : holdsFitExcept tc s T A K = true) :
    holdsFitExcept tc u T A K = true := by
  have above : q.covers A = false := off q hole
  have free : (exemptUnder A K).contains [] = false := by
    cases h : (exemptUnder A K).contains [] with
    | false => rfl
    | true =>
      obtain ⟨z, hz, c⟩ := covers_of_exempt h
      rw [off z hz] at c
      cases c
  have notAbove : p.covers A ≠ true := fun h => by
    have := ov_covers_trans inside h
    rw [above] at this
    cases this
  rcases edit.at_place notAbove with same | ⟨v, v', l, x, hv, hv', addr, set⟩
  · exact fit_of_same same.symm fit
  obtain ⟨path, eq, ty⟩ := typed_between ta tq below hv occ
  obtain ⟨v1, hv1, hf⟩ := holdsFit_get fit free
  obtain rfl : v = v1 := by
    rw [hv] at hv1
    simpa using hv1
  obtain ⟨_, rest, hrest⟩ := ov_covers_iff.mp inside
  have split : l = path ++ rest := by
    have h : (A.below path).path ++ rest = (A.below l).path := by rw [← eq, ← addr]; exact hrest
    simp only [Place.below, List.append_assoc] at h
    exact (List.append_cancel_left h).symm
  have mem : path ∈ exemptUnder A K :=
    RowKept.exemption hole (by rw [eq]; rfl) (by rw [eq]; rfl)
  have rel : RowKept.Under tc T (exemptUnder A K) v v' :=
    .inr ⟨path, mem, rest, x, U, ty, by rw [← split]; exact set⟩
  exact holdsFit_mk hv' (RowKept.transport tc _ _ _ _ _ rel hf (v'.size + 1) (Nat.lt_succ_self _))

omit [DecidableEq Ty] in
/-- The same of one place. -/
theorem fit_edit_one {A q p : Place} {T U : Ty} (edit : RowKept.Edit s u p) (inside : q.covers p = true)
    (below : A.covers q = true) (above : q.covers A = false)
    (ta : RowEdit.addressTy tc s rt A = some T) (tq : RowEdit.addressTy tc s rt q = some U)
    (occ : ∃ w, s.get? q = some (.owned w)) (fit : holdsFitExcept tc s T A [q] = true) :
    holdsFitExcept tc u T A [q] = true :=
  fit_edit edit inside below (List.mem_singleton_self q) (fun g hg => by rw [List.mem_singleton.mp hg]; exact above)
    ta tq occ fit

omit [DecidableEq Ty] in
/-- The fit above a place with that place exempt, closed by the place's own
fit where it counts as filled. -/
theorem fit_close (law : LawfulCells tc) {A q : Place} {T U : Ty} (above : q.covers A = false)
    (ta : RowEdit.addressTy tc u rt A = some T) (tq : RowEdit.addressTy tc u rt q = some U)
    (filled : slotFilled tc u rt q = true) (sub : holdsFitExcept tc u U q [] = true)
    (fit : holdsFitExcept tc u T A [q] = true) : holdsFitExcept tc u T A [] = true := by
  refine restore (H := []) (X := [q]) (K := [q]) law ?_ ?_ ?_ ?_ ?_ fit ta
  · intro x hx _ _ _ t ht
    rw [List.mem_singleton.mp hx] at ht ⊢
    obtain rfl : t = U := Option.some.inj (ht.symm.trans tq)
    exact ⟨sub, filled⟩
  · intro x hx c t _ eq tc' _
    cases he : tc.elem t with
    | none => rfl
    | some e =>
      have none := slots_untyped tc' he
      rw [← eq, List.mem_singleton.mp hx, tq] at none
      cases none
  · intro d hd
    cases hd
  · intro d hd
    simpa using hd
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact above

/-- Where a write covers a place no longer than itself, the two are one. -/
theorem same_of_cover {A W : Place} (h : W.covers A = true) (le : A.path.length ≤ W.path.length) : W = A := by
  obtain ⟨hr, pre⟩ := ov_covers_iff.mp h
  have eq := pre.eq_of_length (Nat.le_antisymm pre.length_le le)
  cases A
  cases W
  simp only at hr eq
  rw [hr, eq]

omit [DecidableEq Ty] in
/-- A write of a value of its place's type, over a value, keeps the fit and
the address type of a place it is not strictly above. -/
theorem put_fit (law : LawfulCells tc) {A W : Place} {T U : Ty} {x : Owned} {m : Nat}
    (put : s.put W (some (.owned x)) = some u) (fit : holdsFitExcept tc s T A [] = true)
    (ta : RowEdit.addressTy tc s rt A = some T) (tw : RowEdit.addressTy tc s rt W = some U)
    (occ : ∃ w, s.get? W = some (.owned w)) (new : fitsF tc m U x [] = true)
    (safe : W.covers A = true → A.path.length ≤ W.path.length) :
    holdsFitExcept tc u T A [] = true ∧ RowEdit.addressTy tc u rt A = some T := by
  have ta' : RowEdit.addressTy tc u rt A = some T := by rw [RowEdit.addressTy_put put safe]; exact ta
  refine ⟨?_, ta'⟩
  have self : u.get? W = some (.owned x) := StateProof.get?_put_self put
  by_cases r : W.covers A = true
  · obtain rfl := same_of_cover r (safe r)
    obtain rfl : U = T := Option.some.inj (tw.symm.trans ta)
    exact fit_of_get self new
  have r' := Bool.eq_false_iff.mpr r
  by_cases c : A.covers W = true
  · have ne : W ≠ A := fun e => r (by rw [e]; exact ov_covers_refl A)
    have open' := fit_edit_one (.inr ⟨_, put⟩) (ov_covers_refl W) c r' ta tw occ
      (holdsFit_mono (L := []) (L' := [W]) (fun _ h => by cases h) fit)
    have tw' : RowEdit.addressTy tc u rt W = some U := by
      rw [RowEdit.addressTy_put put fun _ => Nat.le_refl _]
      exact tw
    refine fit_close law r' ta' tw' ?_ (fit_of_get self new) open'
    rw [filled_kept put (ov_covers_refl W)]
    exact filled_under fit ta c ne occ
  · refine fit_of_same (StateProof.get?_put_apart put ?_) fit
    simp [Place.overlaps, r', Bool.eq_false_iff.mpr c]

/-! ## The take of a window's last element -/

omit [DecidableEq Ty] in
/-- Emptying a slot keeps the fits of the others. -/
theorem slots_vacate {F : Owned → List Path → Bool} {ps : List Path} :
    ∀ (k i : Nat) (xs ys : Parts), xs.set? i none = some ys → slotsFitF F ps k xs = true →
      slotsFitF F ps k ys = true
  | _, _, .nil, _, h, _ => by simp [Parts.set?] at h
  | k, 0, .vacant r, ys, h, fit => by
    simp only [Parts.set?, Option.some.injEq] at h
    rw [← h]
    exact fit
  | k, 0, .full v r, ys, h, fit => by
    simp only [Parts.set?, Option.some.injEq] at h
    rw [← h]
    simp only [slotsFitF, Bool.and_eq_true] at fit ⊢
    exact fit.2
  | k, i + 1, .vacant r, ys, h, fit => by
    simp only [Parts.set?, Option.map_eq_some_iff] at h
    obtain ⟨zs, hz, rfl⟩ := h
    simp only [slotsFitF] at fit ⊢
    exact slots_vacate (k + 1) i r zs hz fit
  | k, i + 1, .full v r, ys, h, fit => by
    simp only [Parts.set?, Option.map_eq_some_iff] at h
    obtain ⟨zs, hz, rfl⟩ := h
    simp only [slotsFitF, Bool.and_eq_true] at fit ⊢
    exact ⟨fit.1, slots_vacate (k + 1) i r zs hz fit.2⟩

/-- The filled slots of `n` offsets. -/
theorem filled_iff {f : Nat → Nat} {n j : Nat} :
    ((offsets 0 n).map f).contains j = true ↔ ∃ t, t < n ∧ f t = j := by
  rw [List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨t, ht, e⟩
    exact ⟨t, (mem_offsets.mp ht).2, e⟩
  · rintro ⟨t, ht, e⟩
    exact ⟨t, mem_offsets.mpr ⟨Nat.zero_le _, ht⟩, e⟩

omit [DecidableEq Ty] in
/-- A window's fit, its last slot emptied and its length one less, again has
the shape of [WIN-1]: the slot map is injective, so the emptied slot holds no
offset below the new length, and every other slot is as filled as before. -/
theorem window_take (law : LawfulCells tc) {S e : Ty} (he : tc.elem S = some e) (hw : tc.window S = true)
    {hp : Bool} {tag b1 b2 b3 st m : Nat} {s1 s2 s3 sh : Bool} {len cap head : Int} {xs ys rest : Parts}
    (fit : fitsF tc m S (.agg hp tag (.full (.int b1 s1 len) (.full (.int b2 s2 cap) (.full (.int b3 s3 head)
      (.full (.agg sh st xs) rest))))) [] = true)
    (pos : 0 < len.toNat)
    (set : xs.set? ((tc.subscript S).slot head.toNat cap.toNat (len.toNat - 1)) none = some ys) :
    fitsF tc m S (.agg hp tag (.full (.int b1 s1 (len - 1)) (.full (.int b2 s2 cap) (.full (.int b3 s3 head)
      (.full (.agg sh st ys) rest))))) [] = true := by
  obtain ⟨inj, seg⟩ := law.window_slots S hw
  have hk := no_map he fit
  cases m with
  | zero => simp [fitsF] at fit
  | succ m =>
    simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, he, hk, pathsUnder, List.filterMap_nil] at fit ⊢
    obtain ⟨np, shape, slots, words⟩ := fit
    obtain ⟨⟨size, bound, after⟩, each⟩ := window_iff.mp shape
    have filledLen : ∀ n c, filledEnd tc S n c = n := fun n c => by simp [filledEnd, seg]
    have less : (len - 1).toNat = len.toNat - 1 := by omega
    rw [filledLen] at bound
    have none_ : rest = .nil := by
      cases rest with
      | nil => rfl
      | vacant r => simp [afterSlots] at after
      | full a r =>
        cases a with
        | agg x y z => cases r <;> simp [afterSlots, seg] at after
        | _ => simp [afterSlots] at after
    subst none_
    -- the length is read beside boundaries alone, and a window has none
    refine ⟨⟨np.1, np.2.1, np.2.2⟩, window_iff.mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩, slots_vacate 0 _ xs ys set slots, ?_⟩
    · rw [RowKept.length_set set]
      exact size
    · rw [filledLen]
      omega
    · simp [afterSlots, seg, hw]
    · intro j hj
      have old := each j hj
      simp only [filledLen, Bool.false_or, less] at old ⊢
      by_cases hs : j = (tc.subscript S).slot head.toNat cap.toNat (len.toNat - 1)
      · rw [hs, WinFacts.get?_set?_self _ _ _ _ set]
        simp only [Bool.not_eq_true']
        cases hc : ((offsets 0 (len.toNat - 1)).map ((tc.subscript S).slot head.toNat cap.toNat)).contains
            ((tc.subscript S).slot head.toNat cap.toNat (len.toNat - 1)) with
        | false => rfl
        | true =>
          obtain ⟨t, ht, e⟩ := filled_iff.mp hc
          have := law.1 S inj head.toNat cap.toNat len.toNat bound t (len.toNat - 1) (by omega) (by omega) e
          omega
      · rw [WinFacts.get?_set?_ne _ _ _ _ j set hs]
        have eq : ((offsets 0 (len.toNat - 1)).map ((tc.subscript S).slot head.toNat cap.toNat)).contains j =
            ((offsets 0 len.toNat).map ((tc.subscript S).slot head.toNat cap.toNat)).contains j := by
          rw [Bool.eq_iff_iff, filled_iff, filled_iff]
          constructor
          · rintro ⟨t, ht, e⟩
            exact ⟨t, by omega, e⟩
          · rintro ⟨t, ht, e⟩
            refine ⟨t, ?_, e⟩
            by_cases h : t = len.toNat - 1
            · rw [h] at e
              exact absurd e.symm hs
            · omega
        rw [eq]
        exact old
    · simp only [wordsFit, law.word_scalar, Bool.and_eq_true] at words ⊢
      exact ⟨⟨Owned.isInt_pred pos words.1.1, words.1.2⟩, words.2⟩

/-- The values at a place around a write strictly under it. -/
theorem put_below {q : Place} {l : Path} {w : Option Held} (hl : l ≠ [])
    (put : s.put (q.below l) w = some u) :
    ∃ v v' x, s.get? q = some (.owned v) ∧ u.get? q = some (.owned v') ∧ v.setAt l x = some v' := by
  cases ep : (q.below l).path with
  | nil =>
    simp only [Place.below, List.append_eq_nil_iff] at ep
    exact absurd ep.2 hl
  | cons i rest =>
    obtain ⟨v, v', x, hv, he, eq⟩ := FrameStep.put_cons ep put
    rw [← ep] at he
    obtain ⟨cv, cv', before, after, edit⟩ := RowEdit.setAt_inside (p := q.path) hl he
    have hv : s.root? q.root = some (.owned v) := hv
    have eq : u = s.setRoot q.root (some (.owned v')) := eq
    refine ⟨cv, cv', x, ?_, ?_, edit⟩
    · cases hq : q.path <;> simpa [Store.get?, hq, hv, Owned.at?] using congrArg (Option.map Held.owned) before
    · cases hq : q.path <;>
        simpa [Store.get?, hq, eq, Store.root?_setRoot_self, Owned.at?] using
          congrArg (Option.map Held.owned) after

omit [DecidableEq Ty] in
/-- The consumption of a window's last slot and the write of its length one
less keep the fit of the window and of every place above it or apart from
it [OP-10, WIN-1]. -/
theorem take_fit (law : LawfulCells tc) {s1 s2 : Store} {A q : Place} {T S : Ty} {n h c b : Nat} {sg : Bool} {x : Int}
    (take : s.put (q.below [Layout.slots, (tc.subscript S).slot h c (n - 1)]) none = some s1)
    (shorten : s1.put (q.below [Layout.len]) (some (.owned (.int b sg (x - 1)))) = some s2)
    (word : s.get? (q.below [Layout.len]) = some (.owned (.int b sg x)))
    (desc : descriptor s q = some (n, h, c)) (pos : 0 < n)
    (tq : RowEdit.storageAt tc s rt q = some S) (window : tc.window S = true)
    (own : ∃ m v, s.get? q = some (.owned v) ∧ fitsF tc m S v [] = true)
    (fit : holdsFitExcept tc s T A [] = true) (ta : RowEdit.addressTy tc s rt A = some T)
    (outer : q.covers A = true → A = q) :
    holdsFitExcept tc s2 T A [] = true ∧ RowEdit.addressTy tc s2 rt A = some T := by
  obtain ⟨tq', _, e, he⟩ := RowEdit.storage_facts tq
  have len1 : (q.below [Layout.slots, (tc.subscript S).slot h c (n - 1)]).path.length = q.path.length + 2 := by
    simp [Place.below]
  have len2 : (q.below [Layout.len]).path.length = q.path.length + 1 := by simp [Place.below]
  -- neither write is above a place that is not strictly under the window
  have safe : ∀ l, l ≠ [] → ∀ z : Place, (q.covers z = true → z = q) →
      (q.below l).covers z = true → z.path.length ≤ (q.below l).path.length := by
    intro l _ z out cov
    rw [out (ov_covers_trans (ov_covers_below q l) cov)]
    simp [Place.below]
  have ta1 : RowEdit.addressTy tc s1 rt A = some T := by
    rw [RowEdit.addressTy_put take (safe _ (by simp) A outer)]
    exact ta
  have ta2 : RowEdit.addressTy tc s2 rt A = some T := by
    rw [RowEdit.addressTy_put shorten (safe _ (by simp) A outer)]
    exact ta1
  have tq1 : RowEdit.addressTy tc s1 rt q = some S := by
    rw [RowEdit.addressTy_put take (safe _ (by simp) q fun _ => rfl)]
    exact tq'
  have tq2 : RowEdit.addressTy tc s2 rt q = some S := by
    rw [RowEdit.addressTy_put shorten (safe _ (by simp) q fun _ => rfl)]
    exact tq1
  refine ⟨?_, ta2⟩
  obtain ⟨m, v, hv, hf⟩ := own
  obtain ⟨v0, v1, x1, h0, h1, e1⟩ := put_below (by simp) take
  obtain ⟨v1', v2, x2, h1', h2, e2⟩ := put_below (by simp) shorten
  obtain rfl : v = v0 := by simpa [hv] using h0
  obtain rfl : v1 = v1' := by simpa [h1] using h1'
  -- the window's own fit
  have self : holdsFitExcept tc s2 S q [] = true := by
    have shape : windowShapedExcept tc S v (fun _ => false) = true := by
      cases m with
      | zero => simp [fitsF] at hf
      | succ m =>
        have form : ∃ hp tag ps, v = .agg hp tag ps := by
          obtain ⟨_, _, _, _, _, rfl, _⟩ := RowKept.edit_part e1 fun s h => by
            rw [h] at hf
            simp [fitsF] at hf
          exact ⟨_, _, _, rfl⟩
        obtain ⟨hp, tag, ps, rfl⟩ := form
        have hk : tc.keyed S = false := by
          have first := word
          rw [ov_get_below hv] at first
          cases ps with
          | full a r =>
            obtain rfl : a = .int b sg x := by simpa [Owned.at?, Parts.get?, Layout.len] using first
            exact no_map he hf
          | _ => simp [Owned.at?, Parts.get?, Layout.len] at first
        simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, he, hk, pathsUnder, List.filterMap_nil] at hf
        exact hf.2.1
    obtain ⟨hp, tag, b1, s1', len, b2, s2', cap, b3, s3, head, sh, st, xs, rest, rfl⟩ := window_form shape
    have hword : x = len ∧ b = b1 ∧ sg = s1' := by
      rw [ov_get_path hv] at word
      simp [Owned.at?, Parts.get?, Layout.len] at word
      exact ⟨word.2.2.symm, word.1.symm, word.2.1.symm⟩
    obtain ⟨rfl, rfl, rfl⟩ := hword
    have hdesc : x.toNat = n ∧ head.toNat = h ∧ cap.toNat = c := by
      unfold descriptor wordAt at desc
      rw [ov_get_path hv, ov_get_path hv, ov_get_path hv] at desc
      simpa [Owned.at?, Parts.get?, Layout.len, Layout.head, Layout.cap] using desc
    obtain ⟨rfl, rfl, rfl⟩ := hdesc
    have gone : v1.at? [Layout.slots, (tc.subscript S).slot head.toNat cap.toNat (x.toNat - 1)] = none := by
      have := StateProof.get?_put_self take
      rw [ov_get_path h1] at this
      simpa using this
    simp only [Owned.setAt, Layout.slots, Parts.get?, Parts.set?, List.isEmpty_cons, List.isEmpty_nil,
      Bool.false_eq_true, ↓reduceIte] at e1
    cases hset : xs.set? ((tc.subscript S).slot head.toNat cap.toNat (x.toNat - 1)) x1 with
    | none => simp [hset] at e1
    | some ys =>
      simp only [hset, Option.map_some, Option.some.injEq] at e1
      subst e1
      obtain rfl : x1 = none := by
        have at' := WinFacts.get?_set?_self _ _ _ _ hset
        cases x1 with
        | none => rfl
        | some w => simp [Owned.at?, Layout.slots, Parts.get?, at'] at gone
      have there := StateProof.get?_put_self shorten
      rw [ov_get_path h2] at there
      simp only [Owned.setAt, Layout.len, List.isEmpty_nil, ↓reduceIte] at e2
      cases x2 with
      | none =>
        simp only [Parts.set?, Option.map_some, Option.some.injEq] at e2
        subst e2
        simp [Owned.at?, Layout.len, Parts.get?] at there
      | some w =>
        simp only [Parts.set?, Option.map_some, Option.some.injEq] at e2
        subst e2
        simp only [Owned.at?, Layout.len, Parts.get?, Option.map_some, Option.some.injEq, Held.owned.injEq] at there
        subst there
        exact fit_of_get h2 (window_take law he window hf pos hset)
  by_cases eq : A = q
  · subst eq
    obtain rfl : S = T := Option.some.inj (tq'.symm.trans ta)
    exact self
  have above : q.covers A = false := Bool.eq_false_iff.mpr fun h => eq (outer h)
  by_cases c' : A.covers q = true
  · have open1 := fit_edit_one (.inr ⟨_, take⟩) (ov_covers_below q _) c' above ta tq' ⟨v, hv⟩
      (holdsFit_mono (L := []) (L' := [q]) (fun _ h => by cases h) fit)
    have open2 := fit_edit_one (.inr ⟨_, shorten⟩) (ov_covers_below q _) c' above ta1 tq1 ⟨v1, h1⟩ open1
    refine fit_close law above ta2 tq2 ?_ self open2
    rw [filled_kept shorten (ov_covers_below q _), filled_kept take (ov_covers_below q _)]
    exact filled_under fit ta c' (fun e => eq e.symm) ⟨v, hv⟩
  · have apart : ∀ l, (q.below l).overlaps A = false := by
      intro l
      have a1 : (q.below l).covers A = false := Bool.eq_false_iff.mpr fun h => by
        have := ov_covers_trans (ov_covers_below q l) h
        rw [above] at this
        cases this
      have a2 : A.covers (q.below l) = false := Bool.eq_false_iff.mpr fun h => by
        obtain ⟨r1, p1⟩ := ov_covers_iff.mp h
        obtain ⟨r2, p2⟩ := ov_covers_iff.mp (ov_covers_below q l)
        rcases ov_prefix_total _ _ _ p1 p2 with p | p
        · exact c' (ov_covers_iff.mpr ⟨r1, p⟩)
        · have over : q.covers A = true := ov_covers_iff.mpr ⟨r1.symm, p⟩
          rw [over] at above
          cases above
      simp [Place.overlaps, a1, a2]
    exact fit_of_same ((StateProof.get?_put_apart shorten (apart _)).trans
      (StateProof.get?_put_apart take (apart _))) fit

/-! ## The value a source gives -/

omit [DecidableEq Ty] in
/-- Parts that are one fitting value for each field fit the fields. -/
theorem parts_build {F : Ty → Owned → List Path → Bool} :
    ∀ (fs : List Ty) (os : List Owned) (k : Nat), os.length = fs.length →
      (∀ (i : Nat) (f : Ty) (o : Owned), fs[i]? = some f → os[i]? = some o → F f o [] = true) →
      partsFitF F [] k fs (Parts.ofList (os.map some)) = true
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | f :: fs, o :: os, k, h, each => by
    simp only [List.map_cons, Parts.ofList, partsFitF, pathsUnder, List.filterMap_nil, Bool.and_eq_true]
    refine ⟨?_, parts_build fs os (k + 1) (by simpa using h) fun i f' o' hf ho => each (i + 1) f' o' hf ho⟩
    simp [each 0 f o rfl rfl]

omit [DecidableEq Ty] in
/-- A struct of `n` fields of one type is a run of `n` slots that each hold a
value of that type. -/
theorem parts_to_slots {F : Ty → Owned → List Path → Bool} {e : Ty} :
    ∀ (n k : Nat) (xs : Parts), partsFitF F [] k (List.replicate n e) xs = true →
      xs.length = n ∧ slotsFitF (F e) [] k xs = true ∧ ∀ j, j < n → ∃ w, xs.get? j = some (some w)
  | 0, _, .nil, _ => ⟨rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | 0, _, .vacant _, h => by simp [partsFitF] at h
  | 0, _, .full _ _, h => by simp [partsFitF] at h
  | n + 1, _, .nil, h => by simp [List.replicate_succ, partsFitF] at h
  | n + 1, _, .vacant _, h => by simp [List.replicate_succ, partsFitF, pathsUnder] at h
  | n + 1, k, .full v r, h => by
    simp only [List.replicate_succ, partsFitF, Bool.and_eq_true] at h
    obtain ⟨len, slots, each⟩ := parts_to_slots n (k + 1) r h.2
    refine ⟨by simp [Parts.length, len], by simp only [slotsFitF, Bool.and_eq_true]; exact ⟨h.1, slots⟩, ?_⟩
    intro j hj
    cases j with
    | zero => exact ⟨v, rfl⟩
    | succ j => exact each j (by omega)

/-- The values the operands of an aggregate gave, one for each. -/
theorem gathered {f : Option Held → Option Owned} (hf : ∀ h o, f h = some o → h = some (.owned o)) :
    ∀ (vs : List (Option Held)) (os : List Owned), vs.mapM f = some os →
      os.length = vs.length ∧ ∀ (i : Nat) (o : Owned), os[i]? = some o → vs[i]? = some (some (Held.owned o))
  | [], os, h => by
    obtain rfl : os = [] := by simpa using h.symm
    exact ⟨rfl, fun i o ho => by simp at ho⟩
  | v :: vs, os, h => by
    rw [List.mapM_cons] at h
    cases hv : f v with
    | none => simp [hv] at h
    | some a =>
      cases hr : vs.mapM f with
      | none => simp [hv, hr] at h
      | some r =>
        obtain rfl : a :: r = os := by simpa [hv, hr] using h
        obtain ⟨len, each⟩ := gathered hf vs r hr
        refine ⟨by simp [len], fun i o ho => ?_⟩
        cases i with
        | zero =>
          obtain rfl : a = o := by simpa using ho
          simp [hf v a hv]
        | succ i => simpa using each i o (by simpa using ho)

omit [DecidableEq Ty] in
/-- Operands that are all literals give their literals. -/
theorem literals : ∀ (ls : List (Leaf Ty)) (os : List Owned), os.length = ls.length →
    (ls.filterMap Leaf.lit?).length = ls.length →
    (∀ (i : Nat) v o, ls[i]? = some (.lit v) → os[i]? = some o → o = v) → os = ls.filterMap Leaf.lit?
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | .use p m :: ls, _ :: _, _, all, _ => by
    have := List.length_filterMap_le Leaf.lit? ls
    rw [List.filterMap_cons_none (by rfl), List.length_cons] at all
    omega
  | .lit v :: ls, o :: os, h, all, each => by
    simp only [List.filterMap_cons, Leaf.lit?, List.length_cons, Nat.succ.injEq] at all ⊢
    rw [each 0 v o rfl rfl, ← literals ls os (by simpa using h) all fun i v o hl ho => each (i + 1) v o hl ho]

omit [DecidableEq Ty] in
theorem fits_fuel {t : Ty} {v : Owned} (h : ∃ m, fitsF tc m t v [] = true) {k : Nat} (hk : v.size < k) :
    fitsF tc k t v [] = true := by
  obtain ⟨m, h⟩ := h
  exact fuel h hk

omit [DecidableEq Ty] in
/-- The parts of a value whose type is neither primitive nor a handle. -/
theorem agg_of_fit {m : Nat} {t : Ty} {v : Owned} (np : tc.primitive t = false) (nh : tc.handle t = false)
    (h : fitsF tc m t v [] = true) : ∃ hp tag ps, v = .agg hp tag ps := by
  cases m with
  | zero => simp [fitsF] at h
  | succ m => cases v <;> first | exact ⟨_, _, _, rfl⟩ | simp [fitsF, np, nh] at h

omit [DecidableEq Ty] in
/-- A storage of slots is no allocation, so its flag is that of a node that is
part of another. -/
theorem node_inline {t e : Ty} {hp : Bool} {tag : Nat} {ps : Parts} (flags : flagsFit tc t hp tag = true)
    (he : tc.elem t = some e) (nk : tc.keyed t = false) : nodeFits tc t hp tag ps = nodeFits tc t false 0 ps := by
  have plain : flagsFit tc t false 0 = true := by
    unfold flagsFit at flags ⊢
    rw [he, nk] at flags ⊢
    rw [(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp flags).1).1]
    rfl
  simp only [nodeFits, flags, plain]

omit [DecidableEq Ty] in
/-- An inline struct used as a storage's slots has no flag and no tag. -/
theorem struct_flags {u : Ty} {sh : Bool} {st : Nat} (flags : flagsFit tc u sh st = true)
    (el : tc.elem u = none) (cell : tc.cell u = false) (ks : tc.keySet u = false)
    (vars : tc.variants u = []) : sh = false ∧ st = 0 := by
  unfold flagsFit at flags
  rw [el, cell, ks, vars] at flags
  have both := Bool.and_eq_true_iff.mp flags
  exact ⟨by simpa using (Bool.and_eq_true_iff.mp both.1).2, by simpa using both.2⟩

/-- The value an aggregate's operands give at a storage type is of that
type's shape [WIN-1]: its literal words are the descriptor, and its slots
are one literal or the fields of a struct. -/
theorem storage_fit {b : Body Ty} {t e : Ty} {parts : List (Leaf Ty)} {os : List Owned} {hp : Bool} {tag : Nat}
    (he : tc.elem t = some e) (typed : storagePartsTyped tc b t e parts = true) (len : os.length = parts.length)
    (lits : ∀ (i : Nat) v o, parts[i]? = some (.lit v) → os[i]? = some o → o = v)
    (uses : ∀ (i : Nat) l o u, parts[i]? = some l → os[i]? = some o → leafTyped tc b u l = true →
      ∃ m, fitsF tc m u o [] = true)
    (np : tc.primitive t = false) (nh : tc.handle t = false) (nv : (tc.entryView t).isNone = true)
    (nk : tc.keyed t = false) (flags : flagsFit tc t hp tag = true) :
    ∃ m, fitsF tc m t (.agg hp tag (Parts.ofList (os.map some))) [] = true := by
  unfold storagePartsTyped at typed
  split at typed
  · rename_i w1 s1 n w2 s2 c w3 s3 h sl rest
    match os, len with
    | o1 :: o2 :: o3 :: o4 :: os, len =>
      obtain rfl := lits 0 _ _ rfl rfl
      obtain rfl := lits 1 _ _ rfl rfl
      obtain rfl := lits 2 _ _ rfl rfl
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at typed
      obtain ⟨⟨⟨⟨all, words, header⟩, after⟩, bound⟩, slots⟩ := typed
      obtain rfl := literals rest os (by simpa using len) all fun i v o hl ho => lits (i + 4) v o hl ho
      cases sl with
      | lit v =>
        obtain rfl := lits 3 _ _ rfl rfl
        refine ⟨(Owned.agg false 0 (Parts.ofList ((.int w1 s1 n :: .int w2 s2 c :: .int w3 s3 h :: o4 ::
          rest.filterMap Leaf.lit?).map some))).size + 1, ?_⟩
        have slots : fitsTy tc t (.agg false 0 (Parts.ofList ((.int w1 s1 n :: .int w2 s2 c :: .int w3 s3 h :: o4 ::
          rest.filterMap Leaf.lit?).map some))) = true := slots
        unfold fitsTy at slots
        cases o4 with
        | agg h4 t4 xs =>
          simp only [fitsF, he, windowShapedExcept, List.map_cons, Parts.ofList] at slots ⊢
          rw [node_inline flags he nk]
          exact slots
        | _ => simp [fitsF, he, nk, windowShapedExcept, Parts.ofList] at slots
      | use p m =>
        simp only at slots
        cases hu : b.placeTy tc p with
        | none => simp [hu] at slots
        | some u =>
          simp only [hu, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Option.isNone_iff_eq_none,
            Bool.not_eq_true', List.all_eq_true, List.mem_range] at slots
          obtain ⟨⟨⟨⟨⟨⟨vu, eu⟩, pu⟩, hu', _, cu⟩, su⟩, fu⟩, full⟩ := slots
          obtain ⟨k, fit⟩ := uses 3 (.use p m) o4 u rfl rfl (by simp [leafTyped, hu])
          obtain ⟨sh, st, xs, rfl⟩ := agg_of_fit pu hu' fit
          have eu' := no_view fit
          cases k with
          | zero => simp [fitsF] at fit
          | succ k =>
            simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
              pu, hu', eu', eu, vu, su, fu, Bool.not_false, Bool.true_and, Bool.false_and] at fit
            obtain ⟨node, made⟩ := Bool.and_eq_true_iff.mp fit
            obtain ⟨rfl, rfl⟩ := struct_flags (Bool.and_eq_true_iff.mp node).1 eu cu su vu
            obtain ⟨size, each, there⟩ := parts_to_slots _ _ _ made
            refine ⟨k + 1, ?_⟩
            simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
              np, nh, nv, nk, he, Bool.not_false, Bool.true_and, List.map_cons, Parts.ofList, pathsUnder,
              List.filterMap_nil, Bool.and_eq_true]
            refine ⟨Bool.and_eq_true_iff.mpr ⟨flags, Bool.or_eq_true_iff.mpr (.inr header)⟩,
              window_iff.mpr ⟨⟨size, bound, after⟩, ?_⟩, each, words⟩
            intro j hj
            obtain ⟨w, hw⟩ := there j hj
            rw [hw]
            simp only [Bool.false_or]
            exact full j hj
    | [], len => simp at len
    | [_], len => simp at len
    | [_, _], len => simp at len
    | [_, _, _], len => simp at len
  · cases typed

/-- The value a source gives fits its destination's type, where the source is
typed at it and each operand's value fits every type the operand is typed at
[TYPE-5, SET-1]. -/
theorem source_fit {b : Body Ty} {t : Ty} {src : Src Ty} {vs : List (Option Held)} {w : Held}
    (typed : srcTyped tc b t src = true) (gives : srcGives tc src vs w = true) (len : vs.length = src.leaves.length)
    (lits : ∀ (i : Nat) v h, src.leaves[i]? = some (.lit v) → vs[i]? = some h → h = some (.owned v))
    (uses : ∀ (i : Nat) l h u, src.leaves[i]? = some l → vs[i]? = some (some h) → leafTyped tc b u l = true →
      ∃ v m, h = .owned v ∧ fitsF tc m u v [] = true) :
    ∃ v m, w = .owned v ∧ fitsF tc m t v [] = true := by
  cases src with
  | leaf l =>
    simp only [srcGives, beq_iff_eq] at gives
    subst gives
    exact uses 0 l w t rfl rfl typed
  | op u ls =>
    simp only [srcTyped, beq_iff_eq] at typed
    subst typed
    simp only [srcGives] at gives
    cases w with
    | owned v => exact ⟨v, _, rfl, gives⟩
    | _ => cases gives
  | agg heap tag parts =>
    simp only [srcGives] at gives
    split at gives
    · rename_i os hos
      simp only [beq_iff_eq] at gives
      obtain ⟨len', each⟩ := gathered (by
        intro h o
        cases h with
        | none => simp
        | some h => cases h <;> simp) vs os hos
      refine ⟨.agg heap tag (Parts.ofList (os.map some)), ?_⟩
      have olen : os.length = parts.length := len'.trans len
      have uses' : ∀ (i : Nat) l o u, parts[i]? = some l → os[i]? = some o → leafTyped tc b u l = true →
          ∃ m, fitsF tc m u o [] = true := by
        intro i l o u hl ho ty
        obtain ⟨v, m, eq, fit⟩ := uses i l _ u hl (each i o ho) ty
        cases eq
        exact ⟨m, fit⟩
      simp only [srcTyped, Bool.and_eq_true, Bool.not_eq_true'] at typed
      obtain ⟨⟨⟨⟨⟨pt, ht⟩, nv⟩, nk⟩, ns, flags⟩, typed⟩ := typed
      cases he : tc.elem t with
      | some e =>
        simp only [he] at typed
        obtain ⟨m, fit⟩ := storage_fit (hp := heap) (tag := tag) he typed olen
          (fun i v o hl ho => by
            have := lits i v _ hl (each i o ho)
            simpa using this) uses' pt ht nv nk flags
        exact ⟨m, gives, fit⟩
      | none =>
        simp only [he] at typed
        have build : ∀ fs : List Ty, (parts.length == fs.length && (parts.zip fs).all fun (l, f) =>
            leafTyped tc b f l) = true →
            partsFitF (fitsF tc (Parts.ofList (os.map some)).size) [] 0 fs (Parts.ofList (os.map some)) = true := by
          intro fs h
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
          refine parts_build fs os 0 (olen.trans h.1) fun i f o hf ho => ?_
          have hi : i < parts.length := by
            rw [← olen]
            exact (List.getElem?_eq_some_iff.mp ho).1
          have hl := List.getElem?_eq_getElem hi
          have mem : (parts[i], f) ∈ parts.zip fs :=
            List.mem_of_getElem? (i := i) (by simp [List.getElem?_zip_eq_some, hl, hf])
          refine fits_fuel (uses' i _ o f hl ho (h.2 _ mem)) (size_get _ i o ?_)
          rw [StateProof.get?_ofList]
          simp [ho]
        have node : nodeFits tc t heap tag (Parts.ofList (os.map some)) = true := by
          rw [nodeFits, flags, he]
          rfl
        refine ⟨(Parts.ofList (os.map some)).size + 1, gives, ?_⟩
        simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
          pt, ht, nv, node, he, Bool.not_false, Bool.true_and]
        cases hv : tc.variants t with
        | nil =>
          simp only [hv, ns, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at typed ⊢
          exact build _ typed
        | cons a l =>
          simp only [hv] at typed ⊢
          cases heap with
          | true => simp at typed
          | false =>
            cases hs : (a :: l)[tag]? with
            | none => simp [hs] at typed
            | some fs =>
              simp only [hs, Bool.false_eq_true, ↓reduceIte] at typed ⊢
              exact build _ typed
    · cases gives

/-- A fitting operand of an arm is an aggregate that is no storage, and an
arm's binder is declared with the type of the part it takes [OWN-13]. -/
theorem arm_shape {b : Body Ty} {q : RPlace Ty} {um : Spell} {v : Option Nat} {bs : List (String × Nat)}
    {cov : List Nat} {T : Ty} {o : Owned} (typed : armFieldsTyped tc b (.use q um) v bs cov = true)
    (tT : b.placeTy tc q = some T) (fit : ∃ m, fitsF tc m T o [] = true)
    (held : ∀ n, v = some n → ∃ hp ps, o = .agg hp n ps) {x : String} {i : Nat} (mem : (x, i) ∈ bs) :
    tc.elem T = none ∧ (∃ hp tag ps, o = .agg hp tag ps) ∧
      ∃ t, b.decl? x = some (t, .own) ∧ partTy tc T o i = some t := by
  obtain ⟨m, fit⟩ := fit
  cases m with
  | zero => simp [fitsF] at fit
  | succ m =>
    have shape : ∃ (fs : List Ty) (hp : Bool) (tag : Nat) (ps : Parts), o = .agg hp tag ps ∧ tc.elem T = none ∧
        (∀ j : Nat, partTy tc T (.agg hp tag ps) j = fs[j]?) ∧
        bs.all (fun (x, i) =>
          match b.decl? x with
          | some (t, .own) => fs[i]? == some t
          | _ => false) = true := by
      unfold armFieldsTyped at typed
      simp only [tT, Option.bind_some] at typed
      cases v with
      | none =>
        simp only at typed
        split at typed
        · cases typed
        · rename_i fs hfs
          split at hfs
          · rename_i c
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff, Bool.not_eq_true'] at c
            obtain ⟨⟨⟨⟨el, va⟩, _⟩, ha⟩, pr⟩ := c
            obtain ⟨hp, tag, ps, rfl⟩ := agg_of_fit pr ha fit
            obtain rfl := Option.some.inj hfs
            simp only [Bool.and_eq_true] at typed
            exact ⟨_, hp, tag, ps, rfl, el, fun j => by simp [partTy, va], typed.1.1.2⟩
          · cases hfs
      | some n =>
        simp only at typed
        split at typed
        · cases typed
        · rename_i fs hfs
          split at hfs
          · rename_i c
            obtain ⟨hp, ps, rfl⟩ := held n rfl
            simp only [Bool.and_eq_true] at typed
            refine ⟨fs, hp, n, ps, rfl, by simpa using c, fun j => ?_, typed.1.1.2⟩
            unfold partTy
            cases hv : tc.variants T with
            | nil => simp [hv] at hfs
            | cons a l =>
              rw [hv] at hfs
              simp [hfs]
          · cases hfs
    obtain ⟨fs, hp, tag, ps, rfl, el, part, all⟩ := shape
    have here := List.all_eq_true.mp all _ mem
    simp only at here
    split at here
    · rename_i t ht
      exact ⟨el, ⟨hp, tag, ps, rfl⟩, t, ht, (part i).trans (by simpa using here)⟩
    · cases here

/-- What an arm's binder takes from a fitting operand fits the binder's
declared type [OWN-13]. -/
theorem arm_fit {b : Body Ty} {q : RPlace Ty} {um : Spell} {v : Option Nat} {bs : List (String × Nat)} {cov : List Nat}
    {T : Ty} {o : Owned} (typed : armFieldsTyped tc b (.use q um) v bs cov = true)
    (tT : b.placeTy tc q = some T) (fit : ∃ m, fitsF tc m T o [] = true)
    (held : ∀ n, v = some n → ∃ hp ps, o = .agg hp n ps) {x : String} {i : Nat} (mem : (x, i) ∈ bs) :
    ∃ t, b.decl? x = some (t, .own) ∧ ∀ w, o.at? [i] = some w → ∃ m, fitsF tc m t w [] = true := by
  obtain ⟨el, ⟨hp, tag, ps, rfl⟩, t, ht, part⟩ := arm_shape typed tT fit held mem
  refine ⟨t, ht, fun w hw => ?_⟩
  obtain ⟨m, fit⟩ := fit
  cases m with
  | zero => simp [fitsF] at fit
  | succ m =>
    obtain ⟨w', hw', hf⟩ := part_fit_except (u := t) fit rfl el part rfl
    obtain rfl : w' = w := Option.some.inj (hw'.symm.trans hw)
    exact ⟨m, hf⟩

end Kernel.FitEdit
