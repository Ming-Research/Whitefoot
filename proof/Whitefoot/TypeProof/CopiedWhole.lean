import Whitefoot.OwnProofs.Overlap
import Whitefoot.OwnProofs.RowSteps
import Whitefoot.TypeProof.CopiedValues
import Whitefoot.WholeValues

/-! # A copied value has every part

Only a window keeps empty slots, and each type of the type property table with
a window is one of a prelude struct declared `nocopy`. A value of a type with
copy is therefore a tree with each part present (`CopiedWhole`). -/

namespace Kernel
namespace CopiedWholeProof

/-! ## The parts of a value -/

private theorem words_complete : ∀ (ps : Parts), ps.wordsOnly = true → ps.complete = true
  | .nil, _ => rfl
  | .vacant _, h => by simp [Parts.wordsOnly] at h
  | .full v rest, h => by
    cases v with
    | int b s z =>
      have below := words_complete rest (by simpa [Parts.wordsOnly] using h)
      simp [Parts.complete, Owned.complete, below]
    | _ => simp [Parts.wordsOnly] at h

private theorem filled_complete : ∀ (ps : Parts),
    (∀ i, i < ps.length → ∃ w, ps.get? i = some (some w) ∧ w.complete = true) → ps.complete = true
  | .nil, _ => rfl
  | .vacant rest, h => by
    obtain ⟨w, there, _⟩ := h 0 (by simp [Parts.length])
    simp [Parts.get?] at there
  | .full v rest, h => by
    have first : v.complete = true := by
      obtain ⟨w, there, whole⟩ := h 0 (by simp [Parts.length])
      simp only [Parts.get?, Option.some.injEq] at there
      rw [there]
      exact whole
    have others := filled_complete rest fun i lt => by
      obtain ⟨w, there, whole⟩ := h (i + 1) (by simp only [Parts.length]; omega)
      exact ⟨w, by simpa [Parts.get?] using there, whole⟩
    simp [Parts.complete, first, others]

section
variable {Ty : Type} {tc : TypeCells Ty} {n : Nat}

private theorem fields_complete : ∀ (k : Nat) (ts : List Ty) (ps : Parts),
    partsFitF (fitsF tc n) [] k ts ps = true →
    (∀ t ∈ ts, ∀ w, fitsF tc n t w [] = true → w.complete = true) → ps.complete = true
  | _, [], .nil, _, _ => rfl
  | _, [], .vacant _, h, _ => by simp [partsFitF] at h
  | _, [], .full _ _, h, _ => by simp [partsFitF] at h
  | _, _ :: _, .nil, h, _ => by simp [partsFitF] at h
  | _, _ :: _, .vacant _, h, _ => by simp [partsFitF, pathsUnder] at h
  | k, t :: ts, .full w rest, h, whole => by
    simp only [partsFitF, pathsUnder, List.filterMap_nil, show ([] : List Path).contains [] = false from rfl,
      Bool.false_or, Bool.and_eq_true] at h
    have first := whole t (by simp) w h.1
    have others := fields_complete (k + 1) ts rest h.2 fun u mem => whole u (by simp [mem])
    simp [Parts.complete, first, others]

/-- A value that fits a type has every part, where those of its part types do
and the type is no window. -/
theorem parts_complete {t : Ty} {heap : Bool} {tag : Nat} {parts : Parts}
    (below : ∀ u ∈ tc.fields t ++ (tc.variants t).flatten ++ (tc.elem t).toList,
      ∀ w, fitsF tc n u w [] = true → w.complete = true)
    (plain : ∀ e, tc.elem t = some e → tc.keyed t = false ∧ tc.window t = false ∧ tc.segmented t = false ∧
      ∀ h c j, (tc.subscript t).slot h c j = j)
    (fits : fitsF tc (n + 1) t (.agg heap tag parts) [] = true) : (Owned.agg heap tag parts).complete = true := by
  simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true] at fits
  have body := fits.2
  cases elem : tc.elem t with
  | none =>
    cases variants : tc.variants t with
    | nil =>
      simp only [elem, variants] at body
      split at body
      · exact words_complete parts (Bool.and_eq_true_iff.mp body).1
      · exact fields_complete 0 _ parts body fun u mem => below u (by simp [mem])
    | cons f fs =>
      cases at_ : (f :: fs)[tag]? with
      | none => simp [elem, variants, at_] at body
      | some ts =>
        simp only [elem, variants, at_, Bool.and_eq_true] at body
        refine fields_complete 0 ts parts body.2 fun u mem => below u ?_
        rw [variants]
        exact List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatten.mpr ⟨ts, List.mem_of_getElem? at_, mem⟩))
  | some e =>
    obtain ⟨keyed, window, segmented, slot⟩ := plain e elem
    simp only [elem, keyed, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at body
    obtain ⟨shaped, slots⟩ := body
    obtain ⟨hp, tag', b1, s1, len, b2, s2, cap, b3, s3, head, sh, st, xs, rest, eq⟩ := window_form shaped
    cases eq
    rw [window_iff] at shaped
    obtain ⟨⟨size, _, after⟩, each⟩ := shaped
    have ended : rest = .nil ∧ len = cap := by
      unfold afterSlots at after
      split at after
      · exact ⟨rfl, by simpa [segmented, window] using after⟩
      · simp [segmented] at after
      · cases after
    obtain ⟨rfl, rfl⟩ := ended
    have full : xs.complete = true := by
      refine filled_complete xs fun i lt => ?_
      rw [size] at lt
      have here := each i lt
      have among : ((offsets 0 (filledEnd tc t len.toNat len.toNat)).map
          ((tc.subscript t).slot head.toNat len.toNat)).contains i = true := by
        refine List.contains_iff_mem.mpr (List.mem_map.mpr ⟨i, mem_offsets.mpr ⟨Nat.zero_le i, ?_⟩, slot _ _ _⟩)
        simpa [filledEnd, segmented] using lt
      rw [among] at here
      cases at_ : xs.get? i with
      | none => simp [at_, pathsUnder] at here
      | some held =>
        cases held with
        | none => simp [at_, pathsUnder] at here
        | some w =>
          rcases slotsFitF_at 0 xs i w slots at_ with exempt | fit
          · simp [pathsUnder] at exempt
          · refine ⟨w, rfl, below e (by simp [elem]) w ?_⟩
            simpa [pathsUnder] using fit
    simp [Owned.complete, Parts.complete, full]

end

/-! ## The rows of the table -/

variable {inv : Inventory} {lengths : Owned → Option (List Nat)}

/-- What a row says of the elements of a copied type: the one storage it may
be is the inline array, which has no window. -/
private def Inline (r : TypeRow) : Prop :=
  r.parts ≠ .entriesOwned ∧ r.parts ≠ .entriesReached ∧ (r.parts = .elementsOwned → r = Rows.arrayConst)

/-- The prelude structs whose rows are other storages. -/
private def storing : List DeclId :=
  [.prelude "Slots", .prelude "Ring", .prelude "Segments", .prelude "Paged", .prelude "ConcurrentHashMap",
    .prelude "Entries"]

private theorem named_inline {id : DeclId} {cs : List CArg} {r : TypeRow} (h : namedRow id cs = some r) :
    Inline r ∨ r = Rows.arrayRuntime ∨ id ∈ storing := by
  unfold namedRow at h
  split at h <;> (try split at h) <;> cases h <;>
    first
      | exact .inr (.inl rfl)
      | exact .inr (.inr (by simp [storing]))
      | exact .inl ⟨by decide, by decide, fun _ => rfl⟩
      | exact .inl ⟨by decide, by decide, fun e => absurd e (by decide)⟩

private theorem class_inline (d : Decl) : Inline (classRow d) := by
  unfold classRow
  split
  · exact ⟨by decide, by decide, fun e => absurd e (by decide)⟩
  · split
    · exact ⟨by decide, by decide, fun e => absurd e (by decide)⟩
    · split <;> exact ⟨by decide, by decide, fun e => absurd e (by decide)⟩

private theorem copied_inline (program : L3.ProgramInventory inv) {id : DeclId} {ts : List Ty} {cs : List CArg}
    {fs : List FnTy} (copy : copyLocal inv [] (.named id ts cs fs) = true) :
    Inline (rowOf inv (.named id ts cs fs)) := by
  cases named : namedRow id cs with
  | none =>
    cases found : inv.find? id with
    | none =>
      have row : rowOf inv (.named id ts cs fs) = Rows.struct_ := by simp only [rowOf, named, found]
      rw [row]
      exact ⟨by decide, by decide, fun e => absurd e (by decide)⟩
    | some d =>
      have row : rowOf inv (.named id ts cs fs) = classRow d := by simp only [rowOf, named, found]
      rw [row]
      exact class_inline d
  | some r =>
    have row : rowOf inv (.named id ts cs fs) = r := by simp only [rowOf, named]
    rcases named_inline named with inline | runtime | stored
    · rw [row]
      exact inline
    · unfold copyLocal at copy
      rw [row, runtime] at copy
      exact absurd (show false = true from copy) Bool.false_ne_true
    · obtain ⟨_, decls⟩ := program
      simp only [storing, List.mem_cons, List.not_mem_nil, or_false] at stored
      rcases stored with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        cases cs <;>
          · change (inv.modifierOf _ == Modifier.none) = true at copy
            unfold Inventory.modifierOf at copy
            rw [Inventory.declOf, Inventory.find?, decls] at copy
            exact absurd (show false = true from copy) Bool.false_ne_true

private theorem slot_plain {t e : Ty} (inline : Inline (rowOf inv t))
    (stored : ∀ paged u, t ≠ .run paged u) (elem : (L3.actualCells inv lengths).elem t = some e) :
    rowOf inv t = Rows.arrayConst := by
  obtain ⟨notOwned, notReached, inlined⟩ := inline
  refine inlined ?_
  change L3.slotType inv t = some e at elem
  unfold L3.slotType at elem
  split at elem
  · rename_i eq
    exact absurd eq notOwned
  · rename_i eq
    exact absurd eq notReached
  · unfold elementType at elem
    split at elem
    · assumption
    · exact absurd rfl (stored _ _)
    · cases elem

private theorem fitted_complete (program : L3.ProgramInventory inv) : ∀ (n : Nat) (t : Ty) (v : Owned),
    HasCopy inv [] t → fitsF (L3.actualCells inv lengths) n t v [] = true → v.complete = true
  | 0, _, _, _, fits => by simp [fitsF] at fits
  | n + 1, t, v, copied, fits => by
    cases v with
    | int _ _ _ | float _ _ | unit | handle _ => rfl
    | keyed _ => simp [fitsF] at fits
    | agg heap tag parts =>
      have stored : ∀ paged u, t ≠ .run paged u := by
        intro paged u eq
        subst eq
        have copy := copied _ (.refl _)
        cases paged <;> exact absurd (show false = true from copy) Bool.false_ne_true
      have shape := fits
      simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, Bool.not_eq_true'] at shape
      obtain ⟨⟨⟨scalar, handle⟩, view⟩, _⟩ := shape
      have parted : (L3.actualCells inv lengths).fields t ++ ((L3.actualCells inv lengths).variants t).flatten ++
          ((L3.actualCells inv lengths).elem t).toList = ownedStepTys inv t := by
        rw [← L3.ActualCells.owned_parts (lengths := lengths) program stored, ownedPartTypes, handle,
          Option.isNone_iff_eq_none.mp view]
        rfl
      refine parts_complete (n := n) ?_ ?_ fits
      · intro u mem w fit
        rw [parted] at mem
        exact fitted_complete program n u w (fun x path => copied x (.step t u x mem path)) fit
      · intro e elem
        have row : rowOf inv t = Rows.arrayConst := by
          cases t with
          | named id ts cs fs => exact slot_plain (copied_inline program (copied _ (.refl _))) stored elem
          | run paged u => exact absurd rfl (stored paged u)
          | int _ _ | float _ | unit => cases (show true = false from scalar)
          | param k => cases (show (none : Option Ty) = some e from elem)
        refine ⟨?_, ?_, ?_, ?_⟩
        · show ((rowOf inv t).parts == .entriesOwned) = false
          rw [row]
          rfl
        · show L3.rowWindow (rowOf inv t) = false
          rw [row]
          rfl
        · show (rowOf inv t).subscript.contains .segmentOffset = false
          rw [row]
          rfl
        · intro h c j
          show (L3.slotCell (rowOf inv t)).slot h c j = j
          rw [row]
          rfl

end CopiedWholeProof

/-- A value of a type with copy has every part, by the cells the machine is
given. -/
theorem copiedValuesWhole {inv : Inventory} {lengths : Owned → Option (List Nat)} {nc : Nat} {t : Ty}
    (decls : L3.Declarations inv) (applied : L3.ArgumentType inv [] nc t) :
    CopiedWhole (L3.actualCells inv lengths) t := by
  intro copy v fits
  exact CopiedWholeProof.fitted_complete decls.1 _ t v
    (((copyDecides inv decls).2 [] nc t applied).mp copy) fits

/-- The premise `OwnershipPremises.copied` at the draft's type table, for
bodies whose places have applied types. -/
theorem copiedPlacesWhole {inv : Inventory} {lengths : Owned → Option (List Nat)} {prog : List (Body Ty)}
    (decls : L3.Declarations inv)
    (applied : ∀ b ∈ prog, ∀ p t, b.placeTy (L3.actualCells inv lengths) p = some t →
      ∃ nc, L3.ArgumentType inv [] nc t) :
    CopiedPlacesWhole (L3.actualCells inv lengths) prog := by
  intro b mem p t typed
  obtain ⟨_, is_⟩ := applied b mem p t typed
  exact copiedValuesWhole decls is_

end Kernel
