import Whitefoot.OwnProofs.EventSelections

/-!
# The accesses of an exchange go on (part L4)

An exchange reads the places of both operands and then writes each with what
it read of the other. The first write comes after reads alone. The second is
judged in the store the first one left (`second_goes`). There the first
place holds a value of its type, and the judgment keeps the two places equal
or apart [OP-11], so the first write was above nothing the second place is
resolved from (`not_above`).
-/

namespace Kernel
namespace EventCut

open PlaceReads FirstAccess

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
variable {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} {left right : List (SAccess Ty)} {sa : SAccess Ty}
  {acc : Access} {value : Option Held}

/-- An access the row has made of the event, with the cut before it. -/
theorem located_at (I : Inside d pre post e) {n : Nat}
    (lt : (nodeAccesses d.widths d.context d.input pre).length + n < d.made) (at_ : (accs d pre e)[n]? = some sa) :
    ∃ (row : Row P) (s : Store) (acc : List RowEvent)
      (_ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc) (a : Access),
      (RowEvent.accesses acc).length = (nodeAccesses d.widths d.context d.input pre).length + n ∧
      accessMatches d.R.tc (d.R.val d.m d.f) d.m.store s d.f.act [a.place] a sa = true ∧
      accessHeld d.context (d.R.val d.m d.f) d.m.store s (d.R.rootTy d.st.frames s) d.f.act acc a sa = true := by
  obtain ⟨row, s, acc, a, added, next, t, rest, path, move, size, _⟩ := CutRow.cut_at d.path lt
  obtain ⟨_, sb, index, matched, held, _⟩ := CutRow.access_at d path move
  rw [size, node_at I.split (List.getElem?_eq_some_iff.mp at_).1, at_] at index
  obtain rfl := Option.some.inj index
  exact ⟨row, s, acc, path, a, size, matched, held⟩

omit [DecidableEq Ty] in
/-- What a write of a value stored is that value. -/
theorem stored_value {o : Option Held} {v : Held} {tc : TypeCells Ty}
    (stores : (Written.value o : Written Ty).stores tc v = true) : o = some v :=
  (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (show (o.isSome && (some v == o)) = true from stores)).2).symm

/-- What a read of a place found, after reads alone, is an owned value that
fits the place's type. -/
theorem read_found (I : Inside d pre post e) {p : RPlace Ty} (kept : RowEditEvents.Kept d.context (d.after pre) p)
    (ready : FirstEvent.Ready d.context (d.after pre) p) (parts : namesPart p = false)
    (named : Named d.context (d.after pre) p)
    (eq : accs d pre e = left ++ ⟨.read, resolve (d.after pre) p, false, some p, none⟩ :: right)
    (reads : ∀ s ∈ left, s.kind = .read)
    (lt : (nodeAccesses d.widths d.context d.input pre).length + left.length < d.made) {t : Ty}
    (ty : d.b.placeTy d.R.tc p = some t) {v : Held}
    (found : foundAt (CutRow.snap d) (RowEvent.accesses d.events)
      ((nodeAccesses d.widths d.context d.input pre).length + left.length) = some v) :
    ∃ w, v = .owned w ∧ fitsTy d.R.tc t w = true := by
  have at_ : (accs d pre e)[left.length]? = some ⟨.read, resolve (d.after pre) p, false, some p, none⟩ := by
    rw [eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  obtain ⟨w, rfl, fit⟩ := found_fit I lt found at_ fun path size =>
    ⟨_, _, _, bare_usable (I.recut path) eq size reads ready parts named⟩
  obtain ⟨_, _, _, _, _, _, matched, _⟩ := located_at I lt at_
  obtain ⟨_, l, hl, _⟩ := RowOwners.match_loc matched
  exact ⟨w, rfl, fit (RowEditEvents.nonmeasure_of_kept kept hl) t ty⟩

/-- A place the row writes is in no constant. -/
theorem write_fixed (I : Inside d pre post e) {l : Loc Ty}
    (under : underRow d.R.tc (d.R.pr d.fn d.j) d.b.row true l = true) {W : Place}
    (stores : l.stored d.R.tc (d.R.val d.m d.f) (formationStore d.m.store d.store d.f.act l.known.root) d.f.act
      W = true) (c : String) : W.root ≠ .constant c := by
  intro at_
  rcases WriteSource.location_source I.S.row.toRowRun (st := formationStore d.m.store d.store d.f.act l.known.root)
    under stores (fun name eq => by rw [eq]; exact RowOperands.rootSel_formationStore _ _ _ _) with
    ⟨e, mem, writes, z, hz, cover⟩ | ⟨y, _, root⟩ | ⟨y, o, _, root, _⟩
  · exact not_constant d (WriteSource.entry_place mem writes hz) c ((ov_covers_iff.mp cover).1.symm.trans at_)
  · cases at_.symm.trans root
  · cases at_.symm.trans root

/-! ## An exchange -/

section Exchange
variable {p q : RPlace Ty}

/-- What the judgment gives of an exchange's operands. -/
theorem exchange_ready (I : Inside d pre post (.swap p q)) :
    (FirstEvent.Ready d.context (d.after pre) p ∧ namesPart p = false ∧ Named d.context (d.after pre) p ∧
      RowEditEvents.Kept d.context (d.after pre) p) ∧
    (FirstEvent.Ready d.context (d.after pre) q ∧ namesPart q = false ∧ Named d.context (d.after pre) q ∧
      RowEditEvents.Kept d.context (d.after pre) q) ∧
    ∃ t, d.b.placeTy d.R.tc p = some t ∧ d.b.placeTy d.R.tc q = some t := by
  have clean := d.clean I.split
  have okp := RowShares.swap_checked clean
  have okq := RowShares.swap_second_checked clean
  have no := I.unmeasured
  simp only [writesMeasure, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at no
  refine ⟨⟨FirstEvent.access okp, no_part okp, I.typed.2 p (by simp [Ev.places]), no.1⟩,
    ⟨FirstEvent.access okq, no_part okq, I.typed.2 q (by simp [Ev.places]), no.2⟩, ?_⟩
  have typed := I.typed.1
  simp only [evTyped] at typed
  split at typed
  · rename_i t u hp hq
    obtain rfl := beq_iff_eq.mp typed
    exact ⟨t, hp, hq⟩
  · cases typed

/-- The accesses of an exchange before its two reads of the operands. -/
abbrev lead (d : RowPart C P Ty) (pre : List (Ev Ty)) (p q : RPlace Ty) : List (SAccess Ty) :=
  resolveAccesses d.widths d.context (d.after pre) p ++ resolveAccesses d.widths d.context (d.after pre) q

theorem lead_reads : ∀ s ∈ lead d pre p q, s.kind = .read := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs <;> exact resolveAccesses_read hs

theorem exchange_shape : accs d pre (.swap p q) = lead d pre p q ++
    [itsAccess (d.after pre) .read p, itsAccess (d.after pre) .read q, itsAccess (d.after pre) .write p, itsAccess (d.after pre) .write q] := rfl

/-- What each write of an exchange stores is the value read of the other
place. -/
theorem exchange_value (I : Inside d pre post (.swap p q)) {k : Nat} (small : k < 2)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + ((lead d pre p q).length + 2 + k))
    (T : Tries d acc value (itsAccess (d.after pre) .write (if k = 0 then p else q))) {t : Ty}
    (typ : d.b.placeTy d.R.tc p = some t) (tyq : d.b.placeTy d.R.tc q = some t) {v : Held} (hv : value = some v) :
    ∃ w, v = .owned w ∧ fitsTy d.R.tc t w = true := by
  obtain ⟨⟨readyp, partsp, namedp, keptp⟩, ⟨readyq, partsq, namedq, keptq⟩, _⟩ := exchange_ready I
  have quiet : RowOwners.NoWrites (lead d pre p q ++ [itsAccess (d.after pre) .read p, itsAccess (d.after pre) .read q]) := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · rw [lead_reads s hs]
      simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> simp
  have shape : accs d pre (.swap p q) = (lead d pre p q ++ [itsAccess (d.after pre) .read p, itsAccess (d.after pre) .read q]) ++
      [itsAccess (d.after pre) .write p, itsAccess (d.after pre) .write q] := by
    rw [List.append_assoc]
    rfl
  have size : (lead d pre p q ++ [itsAccess (d.after pre) .read p, itsAccess (d.after pre) .read q]).length =
      (lead d pre p q).length + 2 := by rw [List.length_append]; rfl
  have whole : (accs d pre (.swap p q)).length = (lead d pre p q).length + 4 := by
    rw [exchange_shape, List.length_append]
    rfl
  have writes : ∀ s ∈ [itsAccess (d.after pre) .write p, itsAccess (d.after pre) .write q], s.kind = .write := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> rfl
  -- what each write is to store
  have entry : ∀ {left right : List (SAccess Ty)} {sa : SAccess Ty}, accs d pre (.swap p q) = left ++ sa :: right →
      left.length = (lead d pre p q).length + 2 + k → Tries d acc value sa →
      ∃ w, (evWrites d.widths d.context (d.after pre) (CutRow.snap d) (RowEvent.accesses d.events) pre.length
        (nodeAccesses d.widths d.context d.input pre).length (.swap p q))[k]? = some w ∧ w.stores d.R.tc v = true := by
    intro left right sa eq len T
    obtain ⟨w, at_, stores⟩ := T.wrote I eq (by rw [len]; exact count) hv
    refine ⟨w, AttemptsRealized.entry_index writes _ _ quiet ?_, stores⟩
    rw [← shape, size, ← len]
    exact at_
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · obtain ⟨w, at_, stores⟩ := entry (left := lead d pre p q ++ [itsAccess (d.after pre) .read p, itsAccess (d.after pre) .read q])
      (right := [itsAccess (d.after pre) .write q]) shape (by rw [size]) T
    obtain rfl := Option.some.inj (show some (Written.value (foundAt (CutRow.snap d) (RowEvent.accesses d.events)
      ((nodeAccesses d.widths d.context d.input pre).length + (accs d pre (.swap p q)).length - 3))) = some w from at_)
    have found := stored_value stores
    refine read_found I keptq readyq partsq namedq (left := lead d pre p q ++ [itsAccess (d.after pre) .read p])
      (right := [itsAccess (d.after pre) .write p, itsAccess (d.after pre) .write q]) (by rw [List.append_assoc]; rfl) ?_ ?_ tyq ?_
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact lead_reads s hs
      · rw [List.mem_singleton.mp hs]
    · rw [List.length_append, List.length_singleton]
      omega
    · rw [whole] at found
      rw [← found, List.length_append, List.length_singleton]
      congr 1
  · obtain ⟨w, at_, stores⟩ := entry
      (left := lead d pre p q ++ [itsAccess (d.after pre) .read p, itsAccess (d.after pre) .read q, itsAccess (d.after pre) .write p])
      (right := []) (by rw [List.append_assoc]; rfl) (by rw [List.length_append]; rfl) T
    obtain rfl := Option.some.inj (show some (Written.value (foundAt (CutRow.snap d) (RowEvent.accesses d.events)
      ((nodeAccesses d.widths d.context d.input pre).length + (accs d pre (.swap p q)).length - 4))) = some w from at_)
    have found := stored_value stores
    refine read_found I keptp readyp partsp namedp (left := lead d pre p q)
      (right := [itsAccess (d.after pre) .read q, itsAccess (d.after pre) .write p, itsAccess (d.after pre) .write q]) rfl lead_reads ?_ typ ?_
    · omega
    · rw [whole] at found
      rw [← found]
      congr 1

/-- The second write of an exchange goes on. -/
theorem second_goes (I : Inside d pre post (.swap p q))
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + ((lead d pre p q).length + 3))
    (T : Tries d acc value (itsAccess (d.after pre) .write q)) : GoesOn d acc := by
  obtain ⟨⟨readyp, partsp, namedp, keptp⟩, ⟨readyq, partsq, namedq, keptq⟩, t, typ, tyq⟩ := exchange_ready I
  obtain ⟨G, entry⟩ : ∃ G, targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store) d.b d.f.act
    G d.input = true := I.S.row.shares
  have validp : ∀ x, holderOf d.context p = some x → FirstEvent.Valid (d.after pre).holders x := readyp.1
  have validq : ∀ x, holderOf d.context q = some x → FirstEvent.Valid (d.after pre).holders x := readyq.1
  have reads : ∀ s ∈ lead d pre p q ++ [itsAccess (d.after pre) .read p, itsAccess (d.after pre) .read q], s.kind = .read := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact lead_reads s hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> rfl
  have shape : accs d pre (.swap p q) = (lead d pre p q ++ [itsAccess (d.after pre) .read p, itsAccess (d.after pre) .read q]) ++
      itsAccess (d.after pre) .write p :: [itsAccess (d.after pre) .write q] := by
    rw [List.append_assoc]
    rfl
  have at_ : ∀ {i : Nat} {s : SAccess Ty}, [itsAccess (d.after pre) .read p, itsAccess (d.after pre) .read q, itsAccess (d.after pre) .write p,
      itsAccess (d.after pre) .write q][i]? = some s → (accs d pre (.swap p q))[(lead d pre p q).length + i]? = some s := by
    intro i s h
    rw [exchange_shape, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact h
  -- the read of the second place
  obtain ⟨Y, Q, hY, hQ⟩ : ∃ Y Q, Chosen I G q Y ∧ Q ∈ Y.places := by
    obtain ⟨row, s, acc, path, a, size, _, held⟩ := located_at I (n := (lead d pre p q).length + 1)
      (by omega) (at_ (i := 1) rfl)
    have same := reads_roots (I.recut path) (left := lead d pre p q ++ [itsAccess (d.after pre) .read p])
      (right := [itsAccess (d.after pre) .write p, itsAccess (d.after pre) .write q]) (sa := itsAccess (d.after pre) .read q)
      (by rw [List.append_assoc]; rfl) (by rw [List.length_append]; exact size) (fun s hs => by
        rcases List.mem_append.mp hs with hs | hs
        · exact lead_reads s hs
        · rw [List.mem_singleton.mp hs])
    obtain ⟨Y, hY, hQ⟩ := access_chosen (I.recut path) entry same namedq validq held
    exact ⟨Y, _, hY, hQ⟩
  -- the first write
  obtain ⟨row₂, s₂, acc₂, a, added, next, u, _, path₂, move, size, _⟩ :=
    CutRow.cut_at d.path (i := (nodeAccesses d.widths d.context d.input pre).length + ((lead d pre p q).length + 2))
      (by show _ < d.made; omega)
  obtain ⟨value₂, starts, wrote⟩ := move.attempted
  obtain ⟨plain₂, sb, index, matched, held, stores⟩ := (d.cut path₂).next starts
  have here := at_ (i := 2) rfl
  have index : (nodeAccesses d.widths d.context d.input d.node.evs)[(nodeAccesses d.widths d.context d.input pre).length +
      ((lead d pre p q).length + 2)]? = some sb := by
    rw [← size]
    exact index
  rw [node_at I.split (List.getElem?_eq_some_iff.mp here).1, here] at index
  obtain rfl := Option.some.inj index
  have T₂ : Tries (d.cut path₂) a value₂ (itsAccess (d.after pre) .write p) := ⟨starts, plain₂, matched, held, stores⟩
  have count₂ : (d.cut path₂).made = (nodeAccesses d.widths d.context d.input pre).length +
      (lead d pre p q ++ [itsAccess (d.after pre) .read p, itsAccess (d.after pre) .read q]).length := by
    rw [List.length_append]
    exact size
  have same₂ : ∀ R, s₂.root? R = I.s₁.root? R := reads_roots (I.recut path₂) shape count₂ reads
  have U₂ := bare_usable (I.recut path₂) shape count₂ reads readyp partsp namedp
  have mem₂ : itsAccess (d.after pre) .write p ∈ accs d pre (.swap p q) := by rw [shape]; simp
  obtain ⟨⟨_, there₂, _⟩, occ₂, _⟩ := U₂.itself (I.under mem₂) T₂.matched T₂.held (by simp)
  obtain ⟨kind₂, l₂, hl₂, _⟩ := RowOwners.match_loc T₂.matched
  have nmp := RowEditEvents.nonmeasure_of_kept keptp hl₂
  have nf₂ : a.place.root.isFrozen = false := (I.recut path₂).unfrozen T₂.matched (by simp) (I.under mem₂)
  have address₂ : RowEdit.addressTy d.R.tc s₂ (d.R.rootTy d.st.frames s₂) a.place = some t :=
    access_address (d := d.cut path₂) (fun r => by rw [kind₂] at r; cases r) nf₂ nmp typ T₂.held
  obtain ⟨X, hX, hP⟩ := access_chosen (I.recut path₂) entry same₂ namedp validp nf₂ nmp typ T₂.held
  have hX : Chosen I G p X := hX
  obtain ⟨v₂, some₂, put⟩ := wrote kind₂ plain₂
  obtain ⟨w₂, rfl, fit₂⟩ := exchange_value (I.recut path₂) (k := 0) (by omega) size T₂ typ tyq some₂
  have last : d.store = u := (RowPrefix.same_cut d.f.point d.path (.step path₂ move) (by
    rw [AttemptsRealized.count_step acc₂ move, size]
    exact count)).1
  rw [← last] at put
  have there₂ : s₂.placeExists a.place = true := there₂
  have occ₂ : ∃ w, s₂.get? a.place = some (.owned w) := occ₂
  -- what the store holds after it
  have types₁ : d.R.rootTy d.st.frames s₂ = d.R.rootTy d.st.frames I.s₁ :=
    types_since (d := d) (gone := []) (by simp) fun R _ => same₂ R
  have types₂ : d.R.rootTy d.st.frames d.store = d.R.rootTy d.st.frames s₂ :=
    RowShares.stackRootTy_put put (RowShares.typed_apart I.S.row.toRowRun address₂)
  have kept₂ : Carries d I.s₁ s₂ [] [] :=
    .of_roots (by simp) ((d.cut path₂).acts.trans (d.cut I.path₁).acts.symm) fun R _ => same₂ R
  have off : ∀ R, Off d [] R := fun _ _ h => by cases h
  have refs : ∀ x, d.b.isRef x = true →
      d.store.root? (.binding d.f.act x) = I.s₁.root? (.binding d.f.act x) := by
    intro x ref
    rw [last]
    refine (RowOperands.advance_root move _ fun _ root => ?_).trans (same₂ _)
    obtain ⟨T, top, _⟩ := Option.bind_eq_some_iff.mp address₂
    rw [root] at top
    have decl := CutRow.own_of_type (d := d) top
    simp [Body.isRef, decl] at ref
  have sound : ∀ z, Sound d.R.tc I.s₁ (d.R.rootTy d.st.frames I.s₁) [] z →
      (a.place.covers z = true → z.path.length ≤ a.place.path.length) →
      Sound d.R.tc d.store (d.R.rootTy d.st.frames d.store) [] z := by
    intro z good safe
    rw [types₂]
    exact (kept₂.sound z (off _) good).put (law d) put address₂ occ₂ fit₂ safe
  have way : ∀ {W z : Place}, z.covers W = true → OnWay d.R.tc I.s₁ (d.R.rootTy d.st.frames I.s₁) [] W z →
      (a.place.covers z = true → z.path.length ≤ a.place.path.length) →
      OnWay d.R.tc d.store (d.R.rootTy d.st.frames d.store) [] W z := by
    intro W z above way safe
    rw [types₂]
    exact (kept₂.on_way (off _) (by simp) above way).put (law d) put address₂ occ₂ there₂ fit₂ safe
  -- the read of the second place, which starts and steps as the write does
  have nf : acc.place.root.isFrozen = false :=
    I.unfrozen T.matched (by simp) (I.under (by rw [exchange_shape]; simp))
  obtain ⟨Y, Q, hY, hQ, outside⟩ : ∃ Y Q, Chosen I G q Y ∧ Q ∈ Y.places ∧ Q.root.isFrozen = false := by
    obtain ⟨row, s, acc', path, a', size, matched, held⟩ := located_at I (n := (lead d pre p q).length + 1)
      (by omega) (at_ (i := 1) rfl)
    obtain ⟨_, l, hl, _⟩ := RowOwners.match_loc matched
    have same := reads_roots (I.recut path) (left := lead d pre p q ++ [itsAccess d pre .read p])
      (right := [itsAccess d pre .write p, itsAccess d pre .write q]) (sa := itsAccess d pre .read q)
      (by rw [List.append_assoc]; rfl) (by rw [List.length_append]; exact size) (fun s hs => by
        rcases List.mem_append.mp hs with hs | hs
        · exact lead_reads s hs
        · rw [List.mem_singleton.mp hs])
    obtain ⟨z₁, begins₁, side₁⟩ := access_side (I.recut path) namedq.root validq (fun x _ => same _) held
    obtain ⟨z₂, begins₂, side₂⟩ := access_side I namedq.root validq refs T.held
    obtain rfl : z₁ = z₂ := (show Begins I q z₁ from begins₁).same begins₂
    have outside : a'.place.root.isFrozen = false := Bool.eq_false_iff.mpr fun inside => by
      rw [side₂.mpr (side₁.mp inside)] at nf
      cases nf
    obtain ⟨Y, hY, hQ⟩ := access_chosen (I.recut path) entry same namedq validq outside
      (RowEditEvents.nonmeasure_of_kept keptq hl) tyq held
    exact ⟨Y, _, hY, hQ, outside⟩
  -- the second write
  have mem : itsAccess (d.after pre) .write q ∈ accs d pre (.swap p q) := by rw [exchange_shape]; simp
  have kind : acc.kind = .write := (RowOwners.match_loc T.matched).1
  obtain ⟨l, hl, stores⟩ := match_stored T.matched (by simp [kind])
  have under : underRow d.R.tc (d.R.pr d.fn d.j) d.b.row true l = true := I.under mem l hl
  have plainq := Usable.plain T.held
  have O := Operands.start (c := d.context) I.inv I.good.liveNodup
  have noState : ∀ z, q.root ≠ .state z := by
    intro z hz
    rcases namedq.root with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rw [hx] at hz <;> cases hz
  have placed : Placed d.context [] l := O.placed I.good (by simp) readyq noState plainq rfl rfl hl
  have ground := ground_of I.path₁ I.S I.B O (left := []) (K := []) (by simp) refs
    (fun z nil _ good => sound z good fun _ => by simp [nil]) readyq (by
      rintro x ⟨s, hs, i, hi, y, found, rfl⟩
      exact ⟨namedq.syms s hs i hi y found, by simp, by simp⟩)
    (fun x held ts through root targets z hz above _ onway => by
      obtain ⟨held', z₀, root', sel, sibs, below⟩ := hY.2 x through
      obtain rfl := Option.some.inj (root'.symm.trans root)
      have parts := (RowFormedStep.held_parts sel).1
      rw [targets] at parts
      have mem : z ∈ z₀.places := Option.some.inj parts ▸ hz
      refine way above onway (not_above sibs below (exchange_chosen I hX hY) hP hQ mem
        (Realized.unfrozen_of_address address₂) outside fun b es eq bad => ?_)
      -- the row of slots of a storage has no type, and the first place has one
      rcases held_storage I (validq x through) root' (eq ▸ sel) with inside | ⟨_, storage⟩
      · rw [bad] at nf₂
        rw [show b.root.isFrozen = false from nf₂] at inside
        cases inside
      have none_ := RowEdit.part_untyped Layout.slots
        ((RowOperands.storageAt_congr (same₂ _) (congrFun types₁ _)).trans storage)
      rw [← bad, address₂] at none_
      cases none_) (.inr (.inr ⟨l, placed, _, under, stores⟩))
  obtain ⟨⟨origin, there, _⟩, ⟨w', get⟩, _⟩ := place_itself (c := d.context) (rt := d.R.rootTy d.st.frames d.store)
    (gone := []) (law d) ground (roots_exist d) (by simp) partsq namedq.root T.held
  have address := access_address (fun r => by rw [kind] at r; cases r) nf (RowEditEvents.nonmeasure_of_kept keptq hl) tyq T.held
  refine advance T.starts T.plain there (fun no => absurd kind no) (fun rd => ?_) (fun _ => ?_) fun _ v hv => ?_
  · rw [kind] at rd
    cases rd
  · exact write_admitted I.path₁ I.S I.B refs I.states I.headers validq origin (I.writable mem (by simp))
      placed.2 under stores
  obtain ⟨w, rfl, fit⟩ := exchange_value I (k := 1) (by omega) count T typ tyq hv
  refine ReturnWrites.put_part (Bool.and_eq_true_iff.mp there).2 fun m parent deep => ?_
  suffices entry : m.numbers = false ∧ ReturnWrites.Entry d.R.tc t by
    obtain ⟨numbers, type, n, absent⟩ := entry
    exact ⟨numbers, fun _ => ReturnWrites.pack_of_fits type absent fit⟩
  have edit : RowKept.Edit s₂ d.store a.place := .inr ⟨_, put⟩
  by_cases strict : a.place.covers acc.place = true ∧ a.place.path.length < acc.place.path.length
  · -- the entry is a part of what the first write stored
    have now : d.store.get? a.place = some (.owned w₂) := StateProof.get?_put_self put
    have address₃ : RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) a.place = some t := by
      rw [types₂, RowEdit.addressTy_put put fun _ => Nat.le_refl _]
      exact address₂
    refine below_entry (write_fixed I under stores) (RowEdit.address_some rfl address) (EntriesTyped.typed_of_address address₃ ⟨w₂, now⟩)
      (FitEdit.fit_of_get now fit₂) (EntriesTyped.typed_of_address address ⟨w', get⟩) strict.1 (fun eq => ?_) parent
    rw [eq] at strict
    exact Nat.lt_irrefl _ strict.2
  -- the entry was there at the boundary
  have safe : a.place.covers acc.place = true → acc.place.path.length ≤ a.place.path.length :=
    fun c => Nat.le_of_not_lt fun lt => strict ⟨c, lt⟩
  obtain ⟨m', parent₂, num⟩ : ∃ m', s₂.get? ⟨acc.place.root, acc.place.path.dropLast⟩ = some (.owned (.keyed m')) ∧
      m'.numbers = m.numbers := by
    have free : ¬ a.place.covers ⟨acc.place.root, acc.place.path.dropLast⟩ = true := by
      intro c
      have up : (⟨acc.place.root, acc.place.path.dropLast⟩ : Place).covers acc.place = true :=
        ov_covers_iff.mpr ⟨rfl, List.dropLast_prefix _⟩
      have far := safe (ov_covers_trans c up)
      have near := (ov_covers_iff.mp c).2.length_le
      have pos := List.length_pos_iff.mpr deep
      simp only [List.length_dropLast] at near
      omega
    have head := edit.head free
    rw [parent] at head
    generalize s₂.get? ⟨acc.place.root, acc.place.path.dropLast⟩ = held at head ⊢
    cases head with
    | same => exact ⟨_, rfl, rfl⟩
    | keyed kept => exact ⟨_, rfl, kept.symm⟩
  have full₂ : ∃ w, s₂.get? acc.place = some (.owned w) := by
    by_cases c : a.place.covers acc.place = true
    · rw [← FitEdit.same_of_cover c (safe c)]
      exact occ₂
    · have head := edit.head c
      rw [get] at head
      generalize s₂.get? acc.place = held at head ⊢
      cases head <;> exact ⟨_, rfl⟩
  have address₁ := address
  rw [types₂, RowEdit.addressTy_put put safe] at address₁
  refine And.imp_left num.symm.trans (part_entry (m := m') I refs validq (fun y own => readyq.2 y own) hl placed.2 plainq
    under stores origin ?_ ?_ deep ?_)
  · rw [← address₁]
    exact RowOperands.addressTy_congr (same₂ _).symm (congrFun types₁.symm _)
  · obtain ⟨w, get⟩ := full₂
    exact ⟨w, (RowOperands.get_congr (same₂ _).symm).trans get⟩
  · exact (RowOperands.get_congr (p := ⟨acc.place.root, acc.place.path.dropLast⟩) (same₂ _).symm).trans parent₂

/-- Each access of an exchange goes on. -/
theorem swap_goes (I : Inside d pre post (.swap p q)) (eq : accs d pre (.swap p q) = left ++ sa :: right)
    (count : d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length) (T : Tries d acc value sa) :
    GoesOn d acc := by
  obtain ⟨⟨readyp, partsp, namedp, keptp⟩, ⟨readyq, partsq, namedq, _⟩, t, typ, tyq⟩ := exchange_ready I
  have mem : sa ∈ accs d pre (.swap p q) := by rw [eq]; simp
  have whole : resolveAccesses d.widths d.context (d.after pre) p ++ (resolveAccesses d.widths d.context (d.after pre) q ++
      [itsAccess (d.after pre) .read p, itsAccess (d.after pre) .read q, itsAccess (d.after pre) .write p, itsAccess (d.after pre) .write q]) =
      left ++ sa :: right := (List.append_assoc _ _ _).symm.trans eq
  have H := T.handles I eq count
  rcases resolve_split readyp partsp namedp (l₀ := []) rfl (by simp) whole H with go | ⟨l, before, second⟩
  · exact go
  rcases resolve_split readyq partsq namedq before (fun s hs => resolveAccesses_read hs) second H with
    go | ⟨l', rfl, rest⟩
  · exact go
  clear second
  have quiet : (∀ s ∈ l', s.kind = .read) → ∀ s ∈ left, s.kind = .read := by
    intro all s hs
    rw [before] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact resolveAccesses_read hs
    rcases List.mem_append.mp hs with hs | hs
    · exact resolveAccesses_read hs
    · exact all s hs
  have size : left.length = (lead d pre p q).length + l'.length := by
    rw [before]
    simp only [List.length_append, Nat.add_assoc]
  rcases l' with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, l'⟩⟩⟩⟩
  · simp only [List.nil_append, List.cons.injEq] at rest
    obtain ⟨rfl, _⟩ := rest
    exact (bare_usable I eq count (quiet (by simp)) readyp partsp namedp).takes (by simp) mem T (by simp)
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at rest
    obtain ⟨rfl, rfl, _⟩ := rest
    exact (bare_usable I eq count (quiet (by simp)) readyq partsq namedq).takes (by simp) mem T (by simp)
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at rest
    obtain ⟨rfl, rfl, rfl, _⟩ := rest
    have quiet := quiet (by simp)
    refine (bare_usable I eq count quiet readyp partsp namedp).place_goes (by simp)
      (fun R _ => reads_roots I eq count quiet R) keptp mem T fun t' ty v hv => ?_
    obtain rfl := Option.some.inj (typ.symm.trans ty)
    obtain ⟨w, rfl, fit⟩ := exchange_value I (k := 0) (by omega) (by rw [count, size]; rfl) T typ tyq hv
    refine ⟨w, rfl, fun entry _ => ?_⟩
    obtain ⟨n, absent⟩ := entry.2
    exact ReturnWrites.pack_of_fits entry.1 absent fit
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at rest
    obtain ⟨rfl, rfl, rfl, rfl, _⟩ := rest
    exact second_goes I (by rw [count, size]; rfl) T
  · simp at rest

end Exchange

end EventCut
end Kernel
