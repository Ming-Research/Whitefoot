module

public import Whitefoot.OwnProofs.RowEdits
public import Whitefoot.OwnProofs.RowHeldFit

/-!
# A place a row's edits keep fits its type when the row ends

A place the edits of a row keep (`RowEdits.row_chain`) held, when the row
started, a value of its type's shape but at some holes. The row leaves it such
a value but at those holes and the places its control writes later
(`kept_fit`). Under an entry target of the row the fit is that of the target,
which the row's end check gives. Elsewhere the chain keeps the fit but at the
entry targets, and the end check fills those in again.
-/

@[expose] public section


namespace Kernel
namespace RowEdits

open RowKept StoreEdits RowHeldFit

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowDone C P Ty} {k : Limits} {z x : Place}
  {U : Ty} {L : List Place}

theorem lawful (d : RowWhole C P Ty) : LawfulCells d.R.tc := by
  have all := d.reached.1
  unfold SeqRun.RealizesOn at all
  exact all.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- A named constant's value is the one it had. -/
theorem constant_value (d : RowWhole C P Ty) {c : String} (root : z.root = .constant c) :
    d.store.get? z = d.m.store.get? z := by
  have same := ConstantsKept.execRow_consts d.st.reach _ d.result c
  obtain ⟨r, path⟩ := z
  have root : r = .constant c := root
  subst root
  simp only [Store.get?, same]

/-- The entry target `x` has when the row ends the type it had when it
started, and a value of it but at the pending destinations. -/
theorem entry_end (d : RowDone C P Ty) (hx : x ∈ rowHoles d.m.store d.b d.f.act []) :
    ∃ t, holdsFitExcept d.R.tc d.store t x d.ctl.pendingDest = true ∧
      placeTyped d.R.tc d.store (startTy d.toRowContext.toInput) t x = true := by
  obtain ⟨t, fit, typed⟩ := entry_target d rowEntriesTyped hx
  obtain ⟨_, _, v, _, row, saved, hz⟩ := EntryOccupancy.entry_parts d.toRowContext.toInput hx
  refine ⟨t, fit, ?_⟩
  rw [EntriesTyped.placeTyped_root (EntriesTyped.rootTy_kept d.toRowContext.toInput d.finalBoundary row saved hz)] at typed
  exact typed

/-- A row changes no frozen value. -/
theorem frozen_value (d : RowWhole C P Ty) {z : Place} (frozen : z.root.isFrozen = true) :
    d.store.get? z = d.m.store.get? z := by
  have same := RowEdit.frozen_root (execRow_frozen d.result)
  refine RowOperands.get_congr ?_
  cases root : z.root with
  | frozen o => exact same o
  | _ => rw [root] at frozen; cases frozen

/-- An entry target counted as a filled slot when the row starts is one when
it ends. -/
theorem entry_filled (d : RowDone C P Ty) (hx : x ∈ rowHoles d.m.store d.b d.f.act []) :
    slotFilled d.R.tc d.store (startTy d.toRowContext.toInput) x = slotFilled d.R.tc d.m.store (startTy d.toRowContext.toInput) x := by
  rw [← EntryOccupancy.occupancy_kept d.toRowContext.toInput d.finalBoundary hx]
  obtain ⟨_, _, v, _, row, saved, hz⟩ := EntryOccupancy.entry_parts d.toRowContext.toInput hx
  have root := EntriesTyped.rootTy_kept d.toRowContext.toInput d.finalBoundary row saved hz
  rcases EntryOccupancy.slot_cases (tc := d.R.tc) x with always | ⟨p, j, rfl⟩
  · rw [always, always]
  · exact EntryOccupancy.slotFilled_same (EntryOccupancy.storageAt_root (q := p) root.symm) fun _ _ => rfl

omit [DecidableEq Ty] in
private theorem no_slots {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {c : Place} {t e u : Ty}
    (eq : x = c.below [Layout.slots]) (address : RowEdit.addressTy tc s rt c = some t) (el : tc.elem t = some e)
    (typed : RowEdit.addressTy tc s rt x = some u) : False := by
  rw [eq, slots_untyped address el] at typed
  cases typed

/-- A kept place that held a value of its type's shape but at the holes `L`,
each of which has a typed position when the row ends, holds one then but at
`L` and the places the row's control writes. -/
theorem kept_fit (respects : Respects d k) (under : ∀ a ∈ k.under, a ∈ rowHoles d.m.store d.b d.f.act [])
    (kept : k.kept z) (typed : typedAt d.R.tc d.m.store (startTy d.toRowContext.toInput) U z = true)
    (fit : holdsFitExcept d.R.tc d.m.store U z L = true)
    (holes : ∀ q ∈ L, ∃ t, typedAt d.R.tc d.store (startTy d.toRowContext.toInput) t q = true) :
    holdsFitExcept d.R.tc d.store U z (d.ctl.pendingDest ++ L) = true := by
  have law := lawful d.toRowWhole
  by_cases exempt : (exemptUnder z (d.ctl.pendingDest ++ L)).contains [] = true
  · exact holdsFit_of_exempt exempt
  have free : ∀ h ∈ d.ctl.pendingDest ++ L, h.covers z = false := fun h mem =>
    Bool.eq_false_iff.mpr fun cover => exempt (RowKept.exempt mem cover)
  have open' : (exemptUnder z L).contains [] = false := by
    refine Bool.eq_false_iff.mpr fun bad => ?_
    obtain ⟨l, mem, cover⟩ := covers_of_exempt bad
    rw [free l (List.mem_append_right _ mem)] at cover
    cases cover
  obtain ⟨v, value, _⟩ := holdsFit_get fit open'
  by_cases const : ∃ c, z.root = .constant c
  · obtain ⟨c, root⟩ := const
    refine holdsFit_mono (L := L) (fun h mem => List.mem_append_right _ mem) ?_
    unfold holdsFitExcept at fit ⊢
    rw [constant_value d.toRowWhole root]
    exact fit
  have nc : ∀ c, z.root ≠ .constant c := fun c root => const ⟨c, root⟩
  have chain := final_chain respects
  cases frozen : z.root.isFrozen with
  | true =>
    refine holdsFit_mono (L := L) (fun h mem => List.mem_append_right _ mem) ?_
    unfold holdsFitExcept at fit ⊢
    rw [frozen_value d.toRowWhole frozen]
    exact fit
  | false =>
  have top := RowEdit.typedAt_some nc frozen typed
  have startTyped := CallFill.address_of_typed nc top typed
  have endTyped := (chain.address kept).trans startTyped
  have toEnd : ∀ {t : Ty} {q : Place}, holdsFitExcept d.R.tc d.store t q d.ctl.pendingDest = true →
      holdsFitExcept d.R.tc d.store t q (d.ctl.pendingDest ++ L) = true := fun f =>
    holdsFit_mono (fun h mem => List.mem_append_left _ mem) f
  by_cases above : ∃ e ∈ rowHoles d.m.store d.b d.f.act [], e.covers z = true
  · obtain ⟨e, mem, cover⟩ := above
    obtain ⟨t, fitE, typedE⟩ := entry_end d mem
    have ncE : ∀ c, e.root ≠ .constant c := fun c root => nc c ((ov_covers_iff.mp cover).1.trans root)
    have addressE := address_of_placed ncE typedE endTyped cover
    by_cases same : e = z
    · subst same
      obtain rfl := Option.some.inj (endTyped.symm.trans addressE)
      exact toEnd fitE
    · obtain ⟨T, typedS, fitS⟩ := EntryOccupancy.entry_above d.toRowContext.toInput mem cover same ⟨v, value⟩
      have filled := EntryOccupancy.filled_of_fit (CallFill.address_of_typed ncE (RowEdit.address_some (ov_covers_iff.mp cover).1.symm startTyped) typedS) fitS (by simp) cover same
        ⟨v, value⟩
      refine toEnd (project law fitE addressE endTyped cover (fun n lt => ?_)
        (.inr ((chain.filled kept).trans filled)))
      have up : (⟨z.root, z.path.take n⟩ : Place).covers z = true :=
        ov_covers_iff.mpr ⟨rfl, List.take_prefix _ _⟩
      rw [chain.above kept up (by simp; omega)]
      apply holds_of_below (r := z.path.drop n)
      have whole : (⟨z.root, z.path.take n⟩ : Place).below (z.path.drop n) = z := by
        obtain ⟨r, path⟩ := z
        simp [Place.below]
      rw [whole]
      simp [Store.holds, value]
  · have none_ : ∀ e ∈ rowHoles d.m.store d.b d.f.act [], e.covers z = false := fun e mem =>
      Bool.eq_false_iff.mpr fun cover => above ⟨e, mem, cover⟩
    have old := chain.fit kept typed (holes := rowHoles d.m.store d.b d.f.act [] ++ L)
      (fun a mem => List.mem_append_left _ (under a mem)) (holdsFit_mono (fun h mem => List.mem_append_right _ mem) fit)
    have sameRoot : ∀ {q : Place}, z.covers q = true → ∀ c, q.root ≠ .constant c := fun cover c root =>
      nc c ((ov_covers_iff.mp cover).1.symm.trans root)
    refine restore (X := rowHoles d.m.store d.b d.f.act []) (K := rowHoles d.m.store d.b d.f.act [] ++ L) law
      ?_ ?_ ?_ ?_ none_ old endTyped
    · intro x hx cover _ freeX t address
      obtain ⟨t', fitX, typedX⟩ := entry_end d hx
      obtain rfl := Option.some.inj
        (address.symm.trans
          (address_of_placed (sameRoot cover) typedX address (ov_covers_refl x)))
      refine ⟨toEnd fitX, ?_⟩
      rw [entry_filled d hx]
      refine EntryOccupancy.filled_of_fit startTyped fit (fun h mem => freeX h (List.mem_append_right _ mem)) cover ?_
        (EntryOccupancy.entry_present d.toRowContext.toInput hx)
      rintro rfl
      have no := none_ _ hx
      rw [ov_covers_refl] at no
      cases no
    · intro x hx c t cover eq address _
      cases el : d.R.tc.elem t with
      | none => rfl
      | some e =>
        obtain ⟨_, _, typedX⟩ := entry_end d hx
        have fixed : ∀ k, x.root ≠ .constant k := by
          rw [eq]
          exact sameRoot (q := c) cover
        rcases Bool.or_eq_true_iff.mp typedX with typedX | word
        · exact (no_slots eq address el (CallFill.address_of_typed fixed (RowEdit.address_some (q := c) (by simp only [eq, Place.below]) address) typedX)).elim
        · exact (word_slots fixed eq address el word).elim
    · intro h mem c t e cover eq address el w held
      rcases List.mem_append.mp mem with pending | old
      · rcases RowOwners.dest_holds d pending with ⟨y, own⟩ | empty | ⟨_, _, copied⟩
        · have len := congrArg (fun q : Place => q.path.length) (own.symm.trans eq)
          simp [Place.binding, Place.below] at len
        · rw [empty] at held
          cases held
        · exact copied_slots copied eq (by rw [copied.roots]; exact address) el held
      · obtain ⟨_, typedH⟩ := holes h old
        have fixed : ∀ k, h.root ≠ .constant k := by
          rw [eq]
          exact sameRoot (q := c) cover
        exact (no_slots eq address el (CallFill.address_of_typed fixed (RowEdit.address_some (q := c) (by simp only [eq, Place.below]) address) typedH)).elim
    · intro h mem
      rcases List.mem_append.mp mem with entry | old
      · exact List.mem_append_right _ entry
      · exact List.mem_append_left _ (List.mem_append_right _ old)

/-- A kept descriptor word that held an integer but at the holes `L` holds one
when the row ends but at `L` and the places the row's control writes. -/
theorem kept_word (respects : Respects d k) (under : ∀ a ∈ k.under, a ∈ rowHoles d.m.store d.b d.f.act [])
    (kept : k.kept z) (word : wordTyped d.R.tc d.m.store (startTy d.toRowContext.toInput) U z = true)
    (fit : holdsFitExcept d.R.tc d.m.store U z L = true) :
    holdsFitExcept d.R.tc d.store U z (d.ctl.pendingDest ++ L) = true := by
  have law := lawful d.toRowWhole
  cases ended : (exemptUnder z (d.ctl.pendingDest ++ L)).contains [] with
  | true => exact holdsFit_of_exempt ended
  | false =>
  have open' : (exemptUnder z L).contains [] = false := by
    refine Bool.eq_false_iff.mpr fun bad => ?_
    obtain ⟨l, mem, cover⟩ := covers_of_exempt bad
    rw [RowKept.exempt (List.mem_append_right _ mem) cover] at ended
    cases ended
  by_cases const : ∃ c, z.root = .constant c
  · obtain ⟨c, root⟩ := const
    refine holdsFit_mono (L := L) (fun h mem => List.mem_append_right _ mem) ?_
    unfold holdsFitExcept at fit ⊢
    rw [constant_value d.toRowWhole root]
    exact fit
  have nc : ∀ c, z.root ≠ .constant c := fun c root => const ⟨c, root⟩
  obtain rfl := wordTyped_ty word
  obtain ⟨v, value, leaf⟩ := word_head_same law fit open'
  have chain := final_chain respects
  by_cases above : ∃ e ∈ rowHoles d.m.store d.b d.f.act [], e.covers z = true
  · obtain ⟨e, mem, cover⟩ := above
    obtain ⟨t, fitE, typedE⟩ := entry_end d mem
    have ncE : ∀ c, e.root ≠ .constant c := fun c root => nc c ((ov_covers_iff.mp cover).1.trans root)
    obtain ⟨c, ws, T, rfl, path, start⟩ := wordPos_iff.mp (wordPos_of_typed nc word)
    obtain ⟨i, rest, eq, _⟩ := wordPath_head path
    have shorter : c.path.length < (c.below ws).path.length := by
      rw [eq]
      exact below_lt
    have addressC : RowEdit.addressTy d.R.tc d.store (startTy d.toRowContext.toInput) c = some T :=
      (chain.part (i := i) (l := rest) (by rw [← eq]; exact kept)).trans start
    refine holdsFit_mono (L := d.ctl.pendingDest) (fun h mem => List.mem_append_left _ mem) ?_
    rcases RowEdit.word_over path addressC (placed_position ncE (RowEdit.address_some (q := c) (ov_covers_iff.mp cover).1.symm addressC) typedE) cover with over | rfl
    · have holds : ∀ q : Place, q.covers c = true → d.store.holds q = true := by
        intro q up
        have upper := ov_covers_trans up (ov_covers_below c ws)
        rw [chain.above kept upper (Nat.lt_of_le_of_lt (ov_covers_iff.mp up).2.length_le shorter)]
        obtain ⟨root, l, path⟩ := ov_covers_iff.mp upper
        apply holds_of_below (r := l)
        rw [← EntryOccupancy.place_below root path.symm]
        simp [Store.holds, value]
      exact word_fit law path (project law fitE (address_of_placed ncE typedE addressC over) addressC over
        (fun n _ => holds _ (ov_covers_iff.mpr ⟨rfl, List.take_prefix _ _⟩)) (.inl (holds c (ov_covers_refl c))))
    · rcases Bool.or_eq_true_iff.mp typedE with typed | wordE
      · have address := CallFill.address_of_typed ncE (RowEdit.address_some (q := c) rfl addressC) typed
        rw [RowEdit.word_untyped path addressC] at address
        cases address
      · obtain rfl := wordTyped_ty wordE
        exact fitE
  · have value' := chain.leaf kept (fun a mem => Bool.eq_false_iff.mpr fun cover => above ⟨a, under a mem, cover⟩)
      value leaf
    have moved := word_fit_any law (d.ctl.pendingDest ++ L) fit open'
    unfold holdsFitExcept at moved ⊢
    rw [value] at moved
    rw [value']
    exact moved

end RowEdits
end Kernel
