module

public import Whitefoot.ChapterSettingProof.WindowSpare
public import Whitefoot.ChapterSettingProof.WindowOperands

/-! # Preservation at each window operand of the operation table -/

@[expose] public section


namespace Kernel.ChapterInput
open WindowRecords WinFacts StateProof.WindowChanges

variable {I : ChapterInput}

/-- A complete typed input and the two descriptor readings establish a
successful append without assuming an answer from the symbolic row. -/
theorem stored_placeBack_of_room {t e : Ty} {w x : Owned} {n c : Nat}
    (adm : (winPlaceBack.admits [t, e]).isSome = true)
    (el : (I.element (.owned t)).isSome = true)
    (typed : I.typed w (.owned t) = true) (value : I.typed x (.owned e) = true)
    (len : w.numberAt Layout.len = some n) (cap : w.numberAt Layout.cap = some c)
    (room : n < c) :
    ∃ after, I.rowStored WinOp.placeBack.spelling [(.owned t, w), (.owned e, x)] =
      some ([after], .unit) := by
  obtain ⟨_, _, s, eq, shape⟩ := placeBack_admits adm
  rw [← (List.cons.inj eq).1] at shape
  obtain ⟨⟨v, read⟩, write⟩ := typed_window_view (window_cells shape el) typed
  obtain ⟨hl, hc, _⟩ := machine_view read
  have lt : v.len < v.cap := by
    rw [Option.some.inj (hl.symm.trans len), Option.some.inj (hc.symm.trans cap)]
    exact room
  obtain ⟨after, store⟩ := write { v with elems := v.elems ++ [x] }
  have select : I.selectableWindows winPlaceBack [t, e] = true := by
    simp [selectableWindows, winPlaceBack, windowRefs, el]
  refine ⟨after, ?_⟩
  rw [stored_eval (row := winPlaceBack) (ts := [t, e]) rfl (by simp [typed, value]) rfl adm select]
  simp [winPlaceBack, viewOf, Layouts.machine, shape, read, lt, store]

/-- The last element exists by the input length. Its position is logical
even when the ring's occupied slots wrap through physical slot zero. -/
theorem stored_takeBack_of_nonempty {t : Ty} {w : Owned} {n : Nat}
    (adm : (winTakeBack.admits [t]).isSome = true)
    (el : (I.element (.owned t)).isSome = true)
    (typed : I.typed w (.owned t) = true)
    (len : w.numberAt Layout.len = some n) (positive : 0 < n) :
    ∃ after result, I.rowStored WinOp.takeBack.spelling [(.owned t, w)] =
      some ([after], result) := by
  obtain ⟨_, s, eq, shape⟩ := takeBack_admits adm
  rw [← (List.cons.inj eq).1] at shape
  obtain ⟨⟨v, read⟩, write⟩ := typed_window_view (window_cells shape el) typed
  have size : v.elems.length = n := Option.some.inj ((machine_view read).1.symm.trans len)
  have ne : v.elems ≠ [] := by
    intro empty
    rw [empty, List.length_nil] at size
    omega
  obtain ⟨after, store⟩ := write { v with elems := v.elems.dropLast }
  have select : I.selectableWindows winTakeBack [t] = true := by
    simp [selectableWindows, winTakeBack, windowRefs, el]
  refine ⟨after, v.elems.getLast ne, ?_⟩
  rw [stored_eval (row := winTakeBack) (ts := [t]) rfl (by simp [typed]) rfl adm select]
  simp [winTakeBack, viewOf, Layouts.machine, shape, read, List.getLast?_eq_some_getLast ne, store]

/-- A front placement succeeds under the same bound; its head moves back by one slot. -/
theorem stored_placeFront_of_room {t e : Ty} {w x : Owned} {n c : Nat}
    (adm : (winPlaceFront.admits [t, e]).isSome = true)
    (el : (I.element (.owned t)).isSome = true)
    (typed : I.typed w (.owned t) = true) (value : I.typed x (.owned e) = true)
    (len : w.numberAt Layout.len = some n) (cap : w.numberAt Layout.cap = some c)
    (room : n < c) :
    ∃ after, I.rowStored WinOp.placeFront.spelling [(.owned t, w), (.owned e, x)] =
      some ([after], .unit) := by
  obtain ⟨_, _, s, eq, shape, _⟩ := placeFront_admits adm
  rw [← (List.cons.inj eq).1] at shape
  obtain ⟨⟨v, read⟩, write⟩ := typed_window_view (window_cells shape el) typed
  obtain ⟨hl, hc, _⟩ := machine_view read
  have lt : v.len < v.cap := by
    rw [Option.some.inj (hl.symm.trans len), Option.some.inj (hc.symm.trans cap)]
    exact room
  obtain ⟨after, store⟩ := write { v with elems := x :: v.elems, head := (v.head + v.cap - 1) % v.cap }
  have select : I.selectableWindows winPlaceFront [t, e] = true := by
    simp [selectableWindows, winPlaceFront, windowRefs, el]
  refine ⟨after, ?_⟩
  rw [stored_eval (row := winPlaceFront) (ts := [t, e]) rfl (by simp [typed, value]) rfl adm select]
  simp [winPlaceFront, viewOf, Layouts.machine, shape, read, lt, store]

theorem stored_takeFront_of_nonempty {t : Ty} {w : Owned} {n : Nat}
    (adm : (winTakeFront.admits [t]).isSome = true)
    (el : (I.element (.owned t)).isSome = true)
    (typed : I.typed w (.owned t) = true)
    (len : w.numberAt Layout.len = some n) (positive : 0 < n) :
    ∃ after result, I.rowStored WinOp.takeFront.spelling [(.owned t, w)] =
      some ([after], result) := by
  obtain ⟨_, s, eq, shape, _⟩ := takeFront_admits adm
  rw [← (List.cons.inj eq).1] at shape
  obtain ⟨⟨v, read⟩, write⟩ := typed_window_view (window_cells shape el) typed
  have size : v.elems.length = n := Option.some.inj ((machine_view read).1.symm.trans len)
  obtain ⟨x, rest, elems⟩ : ∃ x rest, v.elems = x :: rest := by
    cases list : v.elems with
    | nil => rw [list, List.length_nil] at size; omega
    | cons x rest => exact ⟨x, rest, rfl⟩
  obtain ⟨after, store⟩ := write { v with elems := v.elems.tail, head := (v.head + 1) % v.cap }
  have first : v.elems.head? = some x := by rw [elems]; rfl
  have select : I.selectableWindows winTakeFront [t] = true := by
    simp [selectableWindows, winTakeFront, windowRefs, el]
  refine ⟨after, x, ?_⟩
  rw [stored_eval (row := winTakeFront) (ts := [t]) rfl (by simp [typed]) rfl adm select]
  simp [winTakeFront, viewOf, Layouts.machine, shape, read, first, store]

/-- The elements a stored placement leaves are the window's and the placed one at its end. -/
theorem stored_place_elems (front : Bool) {t e : Ty} {before placed after none_ : Owned}
    (put : I.rowStored (endRow front true) [(.owned t, before), (.owned e, placed)] = some ([after], none_)) :
    ElementsRead I.chapterSetting (.owned t) (viewElems Layouts.machine t) ∧
      viewElems Layouts.machine t after =
        if front then placed :: viewElems Layouts.machine t before
        else viewElems Layouts.machine t before ++ [placed] := by
  cases front with
  | false =>
    obtain ⟨_, ts, out, types, adm, sel, write, stored, _⟩ := stored_some (row := winPlaceBack) rfl put
    have pair : [t, e] = ts := Option.some.inj types
    subst ts
    obtain ⟨_, _, s, eq, shape⟩ := placeBack_admits adm
    rw [← (List.cons.inj eq).1] at shape
    exact ⟨window_elements shape (Bool.and_eq_true_iff.mp sel).1,
      placeBack_elems machine_headsFollowShapes machine_readsBack write stored⟩
  | true =>
    obtain ⟨_, ts, out, types, adm, sel, write, stored, _⟩ := stored_some (row := winPlaceFront) rfl put
    have pair : [t, e] = ts := Option.some.inj types
    subst ts
    obtain ⟨_, _, s, eq, shape, ring⟩ := placeFront_admits adm
    rw [← (List.cons.inj eq).1] at shape
    exact ⟨window_elements shape (Bool.and_eq_true_iff.mp sel).1,
      placeFront_elems machine_headsFollowShapes machine_readsBack (isRingTy_of shape ring) write stored⟩

/-- A stored take hands over the element at its end and leaves the others. -/
theorem stored_take_elems (front : Bool) {t : Ty} {before after result : Owned}
    (take : I.rowStored (endRow front false) [(.owned t, before)] = some ([after], result)) :
    ElementsRead I.chapterSetting (.owned t) (viewElems Layouts.machine t) ∧
      viewElems Layouts.machine t before =
        if front then result :: viewElems Layouts.machine t after
        else viewElems Layouts.machine t after ++ [result] := by
  cases front with
  | false =>
    obtain ⟨_, ts, out, types, adm, sel, read, stored, returned⟩ := stored_some (row := winTakeBack) rfl take
    have single : [t] = ts := Option.some.inj types
    subst ts
    obtain ⟨_, s, eq, shape⟩ := takeBack_admits adm
    rw [← (List.cons.inj eq).1] at shape
    refine ⟨window_elements shape (Bool.and_eq_true_iff.mp sel).1, ?_⟩
    rw [← returned]
    exact takeBack_elems machine_headsFollowShapes machine_readsBack read stored
  | true =>
    obtain ⟨_, ts, out, types, adm, sel, read, stored, returned⟩ := stored_some (row := winTakeFront) rfl take
    have single : [t] = ts := Option.some.inj types
    subst ts
    obtain ⟨_, s, eq, shape, ring⟩ := takeFront_admits adm
    rw [← (List.cons.inj eq).1] at shape
    refine ⟨window_elements shape (Bool.and_eq_true_iff.mp sel).1, ?_⟩
    rw [← returned]
    exact takeFront_elems machine_headsFollowShapes machine_readsBack (isRingTy_of shape ring) read stored

/-- Discharge the state's laws of the rows at the ends of a window from the chapter
layouts and the operation table, including existence of the result at a true domain. -/
theorem end_rows (I : ChapterInput) : EndRows I.chapterSetting where
  layout := by
    intro ty e admitted
    change I.endAdmits false ty (some e) = true at admitted
    cases ty with
    | ref _ | unread _ => cases admitted
    | owned t =>
      cases e with
      | ref _ | unread _ => cases admitted
      | owned elem =>
        obtain ⟨adm, el⟩ := Bool.and_eq_true_iff.mp admitted
        obtain ⟨_, _, s, eq, shape⟩ := placeBack_admits adm
        rw [← (List.cons.inj eq).1] at shape
        exact (window_cells shape el).layout
  take := by
    intro front ty a b admitted typed final domain
    change I.endAdmits front ty none = true at admitted
    cases ty with
    | ref _ | unread _ => cases front <;> cases admitted
    | owned t =>
      obtain ⟨adm, el⟩ := Bool.and_eq_true_iff.mp admitted
      obtain ⟨s, shape⟩ : ∃ s, shapeOf t = some s := by
        cases front with
        | false =>
          obtain ⟨_, s, eq, shape⟩ := takeBack_admits adm
          exact ⟨s, by rw [(List.cons.inj eq).1]; exact shape⟩
        | true =>
          obtain ⟨_, s, eq, shape, _⟩ := takeFront_admits adm
          exact ⟨s, by rw [(List.cons.inj eq).1]; exact shape⟩
      have cells := window_cells shape el
      obtain ⟨n, _, len, _, _, before⟩ := window_length_words cells (a := a) typed
      obtain ⟨m, _, _, _, _, after⟩ := window_length_words cells (a := b) final
      cases front with
      | false =>
        obtain ⟨w, r, answer⟩ := stored_takeBack_of_nonempty adm el typed len (domain n m before after)
        exact ⟨_, w, r, after, answer⟩
      | true =>
        obtain ⟨w, r, answer⟩ := stored_takeFront_of_nonempty adm el typed len (domain n m before after)
        exact ⟨_, w, r, after, answer⟩
  place := by
    intro front ty e a x b admitted typed value final kept domain
    change I.endAdmits front ty (some e) = true at admitted
    cases ty with
    | ref _ | unread _ => cases front <;> cases admitted
    | owned t =>
      cases e with
      | ref _ | unread _ => cases front <;> cases admitted
      | owned elem =>
        obtain ⟨adm, el⟩ := Bool.and_eq_true_iff.mp admitted
        obtain ⟨s, shape⟩ : ∃ s, shapeOf t = some s := by
          cases front with
          | false =>
            obtain ⟨_, _, s, eq, shape⟩ := placeBack_admits adm
            exact ⟨s, by rw [(List.cons.inj eq).1]; exact shape⟩
          | true =>
            obtain ⟨_, _, s, eq, shape, _⟩ := placeFront_admits adm
            exact ⟨s, by rw [(List.cons.inj eq).1]; exact shape⟩
        have cells := window_cells shape el
        obtain ⟨n, c, len, cap, _, before⟩ := window_length_words cells (a := a) typed
        obtain ⟨m, k, _, cap', bound, after⟩ := window_length_words cells (a := b) final
        have equal : c = k := by
          rcases kept with word | measured
          · have same : a.numberAt Layout.cap = b.numberAt Layout.cap := by
              unfold Owned.numberAt
              rw [word]
            exact Option.some.inj (cap.symm.trans (same.trans cap'))
          · rw [window_capacity cells typed cap, window_capacity cells final cap'] at measured
            exact Int.ofNat.inj (Option.some.inj measured)
        have room := domain n m before after c (by rw [equal]; exact bound)
        cases front with
        | false =>
          obtain ⟨w, answer⟩ := stored_placeBack_of_room adm el typed value len cap room
          exact ⟨_, w, after, answer⟩
        | true =>
          obtain ⟨w, answer⟩ := stored_placeFront_of_room adm el typed value len cap room
          exact ⟨_, w, after, answer⟩
  elements := by
    refine ⟨fun ty w => match ty with
      | .owned t => viewElems Layouts.machine t w
      | _ => [], ?_, ?_⟩
    · intro front ty e a x b u put
      change I.rowStored (endRow front true) [(ty, a), (e, x)] = some ([b], u) at put
      have typed : I.typed a ty = true ∧ I.typed x e = true := by
        cases front
        · simpa using (stored_some (row := winPlaceBack) rfl put).1
        · simpa using (stored_some (row := winPlaceFront) rfl put).1
      cases ty with
      | ref _ | unread _ => cases typed.1
      | owned t =>
        cases e with
        | ref _ | unread _ => cases typed.2
        | owned elem => exact stored_place_elems (I := I) (t := t) (e := elem) front put
    · intro front ty a b r take
      change I.rowStored (endRow front false) [(ty, a)] = some ([b], r) at take
      have typed : I.typed a ty = true := by
        cases front
        · simpa using (stored_some (row := winTakeBack) rfl take).1
        · simpa using (stored_some (row := winTakeFront) rfl take).1
      cases ty with
      | ref _ | unread _ => cases typed
      | owned t => exact stored_take_elems (I := I) (t := t) front take

/-- Fix the operation before reading the record's operands. -/
def Leaves (I : ChapterInput) (op : WinOp) : Prop :=
  ∀ (x : String) (os : List (MT × Owned)) (ws : List Owned) (r a b : Owned) (k i : Nat) (ty : MT),
    I.rowStored op.spelling os = some (ws, r) → (windowRefs op)[k]? = some (x, i) →
    os[i]? = some (ty, a) → ws[k]? = some b → LeavesAt I.chapterSetting op x a b ty

private theorem append_kept (v : View) (xs : List Owned) (i : Nat) (low : i < v.len)
    (_ : i < (v.elems ++ xs).length) : v.elems[i]? = (v.elems ++ xs)[i]? :=
  (List.getElem?_append_left low).symm

private theorem placeBack_leaves : Leaves I .placeBack := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winPlaceBack) rfl stored
  obtain ⟨t, e, s, rfl, shape⟩ := placeBack_admits adm
  obtain ⟨w, y, L, v, w', vs, view, room, store, result⟩ := placeBack_eval ev
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  rw [vs] at atW
  rw [result] at output
  cases atW
  cases output
  refine partial_window (op := .placeBack) (x := "window") shape (Bool.and_eq_true_iff.mp sel).1 fit
    view store ?_ (by decide +kernel) (.inr (append_kept v [y])) (.inl rfl)
  simpa [View.len] using Nat.succ_le_of_lt room

private theorem takeBack_leaves : Leaves I .takeBack := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winTakeBack) rfl stored
  obtain ⟨t, s, rfl, shape⟩ := takeBack_admits adm
  obtain ⟨w, L, v, _, w', vs, view, _, store, result⟩ := takeBack_eval ev
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  rw [vs] at atW
  rw [result] at output
  cases atW
  cases output
  refine partial_window (op := .takeBack) (x := "window") shape (Bool.and_eq_true_iff.mp sel).1 fit
    view store ?_ (by decide +kernel) (.inr ?_) (.inr (.inl rfl))
  · have le := (view_wf (viewOf_some view).2).1
    simp only [View.len] at le
    rw [List.length_dropLast]
    omega
  · intro j _ high
    rw [List.length_dropLast] at high
    rw [List.dropLast_eq_take, List.getElem?_take_of_lt high]

private theorem insertAt_leaves : Leaves I .insertAt := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winInsertAt) rfl stored
  obtain ⟨t, u, e, s, rfl, shape⟩ := insertAt_admits adm
  obtain ⟨w, _, _, L, v, j, w', vs, view, _, _, room, store, result⟩ := insertAt_eval ev
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  rw [vs] at atW
  rw [result] at output
  cases atW
  cases output
  refine partial_window (op := .insertAt) (x := "window") shape (Bool.and_eq_true_iff.mp sel).1 fit
    view store ?_ (by decide +kernel) (.inl (by decide +kernel)) (.inr (.inr rfl))
  simp only [View.len] at room
  simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil]
  omega

private theorem removeAt_leaves : Leaves I .removeAt := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winRemoveAt) rfl stored
  obtain ⟨t, u, s, rfl, shape⟩ := removeAt_admits adm
  obtain ⟨w, _, L, v, j, _, w', vs, view, _, _, store, result⟩ := removeAt_eval ev
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  rw [vs] at atW
  rw [result] at output
  cases atW
  cases output
  refine partial_window (op := .removeAt) (x := "window") shape (Bool.and_eq_true_iff.mp sel).1 fit
    view store ?_ (by decide +kernel) (.inl (by decide +kernel)) (.inr (.inl rfl))
  have le := (view_wf (viewOf_some view).2).1
  simp only [View.len] at le
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

private theorem clear_leaves : Leaves I .clear := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winClear) rfl stored
  obtain ⟨t, s, rfl, shape⟩ := clear_admits adm
  obtain ⟨w, L, v, w', vs, view, store, result⟩ := clear_eval ev
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  rw [vs] at atW
  rw [result] at output
  cases atW
  cases output
  exact partial_window (op := .clear) (x := "window") shape (Bool.and_eq_true_iff.mp sel).1 fit
    view store (Nat.zero_le _) (by decide +kernel) (.inl (by decide +kernel)) (.inr (.inl rfl))


private theorem append_leaves : Leaves I .append := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winAppend) rfl stored
  obtain ⟨td, ts, sd, ss, rfl, dest, src⟩ := append_admits adm
  obtain ⟨d, w, _, vd, _, v, d', w', vs, hd, hw, room, dst, st, result⟩ := append_eval ev
  rw [result] at output
  rcases k with _ | _ | k <;> cases ref
  · obtain ⟨rfl, fit, atW⟩ := operand_at (t := td) typed types input rfl
    rw [vs] at atW
    cases atW
    cases output
    refine partial_window (op := .append) (x := "destination") dest (Bool.and_eq_true_iff.mp sel).1 fit
      hd dst ?_ (by decide +kernel) (.inr (append_kept vd v.elems)) (.inr (.inl rfl))
    rw [List.length_append, Nat.add_comm]
    exact room
  · obtain ⟨rfl, fit, atW⟩ := operand_at (t := ts) typed types input rfl
    rw [vs] at atW
    cases atW
    cases output
    have elem := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sel).2).1
    exact partial_window (op := .append) (x := "source") src elem fit
      hw st (Nat.zero_le _) (by decide +kernel) (.inl (by decide +kernel)) (.inr (.inl rfl))

private theorem splitOff_leaves : Leaves I .splitOff := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winSplitOff) rfl stored
  obtain ⟨ts, td, ss, sd, rfl, src, dest⟩ := splitOff_admits adm
  obtain ⟨w, _, d, _, v, j, _, vd, w', d', vs, hw, _, hd, _, room, st, dst, result⟩ := splitOff_eval ev
  rw [result] at output
  rcases k with _ | _ | k <;> cases ref
  · obtain ⟨rfl, fit, atW⟩ := operand_at (t := ts) typed types input rfl
    rw [vs] at atW
    cases atW
    cases output
    refine partial_window (op := .splitOff) (x := "source") src (Bool.and_eq_true_iff.mp sel).1 fit
      hw st ?_ (by decide +kernel) (.inl (by decide +kernel)) (.inr (.inl rfl))
    rw [List.length_take]
    exact Nat.le_trans (Nat.min_le_right _ _) (view_wf (viewOf_some hw).2).1
  · obtain ⟨rfl, fit, atW⟩ := operand_at (t := td) typed types input rfl
    rw [vs] at atW
    cases atW
    cases output
    have elem := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sel).2).1
    refine partial_window (op := .splitOff) (x := "destination") dest elem fit
      hd dst ?_ (by decide +kernel) (.inr (append_kept vd (v.elems.drop j))) (.inr (.inl rfl))
    rw [List.length_append, List.length_drop, Nat.add_comm]
    exact room

private theorem whole_leaves {op : WinOp} {x : String} {a b : Owned} {ty : MT}
    (whole : { path := [], selection := .whole : RowRegion } ∈ writes op x)
    (eq : changes op x = argumentChanges op.spelling)
    (overlay : headerOverlay I.chapterSetting false a b ty (argumentChanges op.spelling) = b) :
    LeavesAt I.chapterSetting op x a b ty :=
  ⟨eq.symm ▸ overlay, fun no => absurd rfl (no _ whole)⟩

private theorem first_value {os : List (MT × Owned)} {w : Owned}
    (h : (os.map (·.2))[0]? = some w) : (os.map (·.2)).head? = some w := by
  cases os <;> exact h

private theorem placeFront_leaves : Leaves I .placeFront := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winPlaceFront) rfl stored
  obtain ⟨t, _, s, rfl, shape, ring⟩ := placeFront_admits adm
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  have cells := window_cells (I := I) shape (Bool.and_eq_true_iff.mp sel).1
  obtain ⟨w, w', before, after, overlay⟩ := placeFront_changes cells.layout (cells.head ring) adm ev
    (fun w h => by cases h.symm.trans (first_value atW); exact (window_words cells fit).stored)
  cases before.symm.trans (first_value atW)
  rw [after] at output
  cases output
  exact whole_leaves (I := I) (op := .placeFront) (x := "window") (by decide +kernel) rfl overlay

private theorem takeFront_leaves : Leaves I .takeFront := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winTakeFront) rfl stored
  obtain ⟨t, s, rfl, shape, ring⟩ := takeFront_admits adm
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  have cells := window_cells (I := I) shape (Bool.and_eq_true_iff.mp sel).1
  obtain ⟨w, w', before, after, overlay⟩ := takeFront_changes cells.layout (cells.head ring) adm ev
    (fun w h => by cases h.symm.trans (first_value atW); exact (window_words cells fit).stored)
  cases before.symm.trans (first_value atW)
  rw [after] at output
  cases output
  exact whole_leaves (I := I) (op := .takeFront) (x := "window") (by decide +kernel) rfl overlay

private theorem grow_leaves (program : L3.ProgramInventory I.inv) : Leaves I .grow := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winGrow) rfl stored
  obtain ⟨t, c, _, _, _, rfl, _, _, grown⟩ := grow_eval ev
  obtain ⟨u, _, _, _, _, box, _⟩ := growTo_some grown
  have shape : shapeOf u = some .slots := by
    simp only [winGrow, box] at adm
    split at adm
    · rename_i h
      rw [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1
    · cases adm
  have elem : (I.element (.owned u)).isSome = true := by
    have ok : (boxContent t).any (fun v => (I.element (.owned v)).isSome) = true :=
      (Bool.and_eq_true_iff.mp sel).1
    rw [box] at ok
    exact ok
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  have cells := window_cells shape elem
  obtain ⟨w, w', before, after, overlay⟩ := grow_changes cells.layout (box_inner program box shape) adm ev
    (fun w inner h un => by
      cases h.symm.trans (first_value atW)
      exact (window_words cells (box_typed box fit un)).stored)
  cases before.symm.trans (first_value atW)
  rw [after] at output
  cases output
  exact whole_leaves (I := I) (op := .grow) (x := "cell") (by decide +kernel) rfl overlay

private theorem growPaged_leaves (program : L3.ProgramInventory I.inv) : Leaves I .growPaged := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winGrowPaged) rfl stored
  obtain ⟨t, c, _, _, _, rfl, _, _, grown⟩ := grow_eval (lay := Layouts.machine) (tys := ts)
    (vs := os.map (fun x : MT × Owned => x.2)) (res := out) ev
  obtain ⟨u, _, _, _, _, box, _⟩ := growTo_some grown
  have shape : shapeOf u = some .paged := by
    simp only [winGrowPaged, box] at adm
    split at adm
    · rename_i h
      rw [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1
    · cases adm
  have elem : (I.element (.owned u)).isSome = true := by
    have ok : (boxContent t).any (fun v => (I.element (.owned v)).isSome) = true :=
      (Bool.and_eq_true_iff.mp sel).1
    rw [box] at ok
    exact ok
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  have cells := window_cells shape elem
  obtain ⟨w, w', before, after, overlay⟩ := growPaged_changes cells.layout (box_inner program box shape) adm ev
    (fun w inner h un => by
      cases h.symm.trans (first_value atW)
      exact (window_words cells (box_typed box fit un)).stored)
  cases before.symm.trans (first_value atW)
  rw [after] at output
  cases output
  exact whole_leaves (I := I) (op := .grow) (x := "cell") (by decide +kernel) rfl overlay

/-- The window part of the input laws, before the program supplies the
names of the records that invoke the operations. -/
theorem stored_leaves (program : L3.ProgramInventory I.inv) : StoredLeaves I.chapterSetting := by
  intro op
  change Leaves I op
  cases op with
  | placeBack => exact placeBack_leaves
  | takeBack => exact takeBack_leaves
  | insertAt => exact insertAt_leaves
  | removeAt => exact removeAt_leaves
  | append => exact append_leaves
  | splitOff => exact splitOff_leaves
  | grow => exact grow_leaves program
  | growPaged => exact growPaged_leaves program
  | placeFront => exact placeFront_leaves
  | takeFront => exact takeFront_leaves
  | clear => exact clear_leaves
  | freeEmpty =>
    intro _ _ _ _ _ _ k _ _ _ ref
    simp [windowRefs] at ref

theorem row_keeps (program : L3.ProgramInventory I.inv) (records : RecordRows I.chapterSetting) :
    RowKeeps I.chapterSetting := rowKeeps_of records (stored_leaves program)

theorem row_changes (program : L3.ProgramInventory I.inv) (records : RecordRows I.chapterSetting) :
    RowChanges I.chapterSetting := rowChanges_of records (stored_leaves program)

end Kernel.ChapterInput
