module

public import Whitefoot.OwnProofs.RowKeyEdits
public import Whitefoot.OwnProofs.StoreEdits

/-!
# Part L4, block D. A chain of edits keeps a key set [REF-2, PRE-1]

A location that selects a key set selects it after edits that cover no place
at or above the key set, and that write no binding the location's root reads
(`chain_reads`). A frame that waits compares its store so with the store
after a row above it (`StoreEdits`).
-/

@[expose] public section


namespace Kernel
namespace KeySets

open RowShares RowKeyEdits

variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {v : Valuation} {s t : Store}
  {rt : Root → Option Ty} {act : ActId} {G : TargetMap} {q p : Place} {l : Loc Ty} {k : StoreEdits.Limits}

/-- A location starts alike in two stores that agree at the binding its root
reads. -/
theorem start_same {r : SRoot}
    (same : ∀ n, (r = .refParam n → t.root? (.binding act (entryName n)) = s.root? (.binding act (entryName n))) ∧
      (r = .state n → t.root? (.binding act n) = s.root? (.binding act n))) :
    rootSel t act r = rootSel s act r := by
  cases r with
  | binding x => rfl
  | constant c => rfl
  | refParam x => simp only [rootSel, (same x).1 rfl]
  | state x => simp only [rootSel, (same x).2 rfl]

/-- One edit within limits that keep a key set's slots keeps what selects the
key set. -/
theorem step_reads (law : LawfulCells tc) (st : StoreEdits.Step k tc rt s p t)
    (kept : k.kept (q.below [Layout.slots])) (root : rootSel t act l.known.root = rootSel s act l.known.root)
    (reads : Reads tc v s rt act G q l) : Reads tc v t rt act G q l := by
  have clear {z : Place} (away : RowKept.Protected z (q.below [Layout.slots])) : z.covers q = false :=
    StoreEdits.not_covers away (ov_covers_below q _) StoreEdits.below_lt
  have out := reads_outside reads st.closed
  have misses : p.covers q = false := clear (st.protect _ kept)
  have none (z : Place) : ∀ b ∈ (keySelection q l).held.base, z.covers b = false := by
    intro b hb
    simp [Held.base] at hb
  have classified : RowEdit.classified tc s rt { kind := .write, place := p }
      (l.storageStep tc v s act (G.atKey q)) := by
    rcases st.form with whole | typed | ⟨q', T, len, storage, away⟩
    · exact .inr (.inl whole)
    · exact .inr (.inr (.inl typed))
    · refine .inr (.inr (.inr ⟨q', T, rfl, len, storage, ?_⟩))
      refine RowPop.storage_excluded (w := keySelection q l) rfl out reads.selects
        (Bool.and_eq_true_iff.mp reads.below).1 (deref_free reads.known) (suffix_resolved reads)
        ⟨fun z hz => .inl ?_, none q'⟩
      rw [List.mem_singleton.mp hz]
      exact RowEditClass.proper_of_covers (clear (away _ kept))
  obtain ⟨holds, typed, below⟩ := RowEdit.selection_edit (a := { kind := .write, place := p })
    (strand := ([] : StrandId)) (origin := ([] : StrandId)) (w := keySelection q l) (G := G.atKey q)
    law st.wf st.effect (deref_free reads.known) (suffix_resolved reads) rfl out
    (by rw [RowEditAccess.loc_root_known]; exact root.symm)
    (RowEditAccess.keeps_write (.inl rfl) _ _ _ (fun z hz => by
      rw [List.mem_singleton.mp hz]
      exact RowEditClass.proper_of_covers misses) (none p))
    reads.selects reads.typed reads.below classified
  refine ⟨reads.known, reads.suffix, holds, typed, below, ?_⟩
  rcases st.effect with rfl | ⟨w, put, _⟩
  · exact reads.key
  · rw [RowEdit.addressTy_put put (fun c => by rw [misses] at c; cases c)]
    exact reads.key

/-- A chain of such edits, none of them in the binding the location's root
reads, keeps what selects the key set. -/
theorem chain_reads (law : LawfulCells tc) (chain : StoreEdits.Chain k tc rt s t)
    (kept : k.kept (q.below [Layout.slots]))
    (still : ∀ n, (l.known.root = .refParam n → k.still (.binding act (entryName n))) ∧
      (l.known.root = .state n → k.still (.binding act n)))
    (reads : Reads tc v s rt act G q l) : Reads tc v t rt act G q l := by
  induction chain with
  | refl => exact reads
  | step _ st ih =>
    refine step_reads law st kept (start_same fun n => ⟨fun eq => ?_, fun eq => ?_⟩) ih
    · exact StoreEdits.edit_root st.edit (st.root ((still n).1 eq))
    · exact StoreEdits.edit_root st.edit (st.root ((still n).2 eq))

/-- One edit within limits that keep the slots of a handle's place keeps the
handle. -/
theorem step_handle (st : StoreEdits.Step k tc rt s p t) (kept : k.kept (q.below [Layout.slots]))
    (handle : (RowEdit.addressTy tc s rt q).any tc.handle = true) :
    (RowEdit.addressTy tc t rt q).any tc.handle = true ∧ t.get? q = s.get? q := by
  refine ⟨by rw [st.part kept]; exact handle, ?_⟩
  obtain ⟨T, typed, is⟩ := (Option.any_eq_true _ _).mp handle
  rcases st.edit with rfl | ⟨w, put⟩
  · rfl
  refine RowEdit.handle_put put typed is
    (StoreEdits.not_covers (st.protect _ kept) (ov_covers_below q _) StoreEdits.below_lt) ?_
  rcases st.form with whole | typed | ⟨b, T', len, storage, _⟩
  · exact .inl whole
  · exact .inr (.inl typed)
  · exact .inr (.inr ⟨b, _, len, T', storage⟩)

/-- A chain of such edits keeps the handle. -/
theorem chain_handle (chain : StoreEdits.Chain k tc rt s t) (kept : k.kept (q.below [Layout.slots]))
    (handle : (RowEdit.addressTy tc s rt q).any tc.handle = true) :
    (RowEdit.addressTy tc t rt q).any tc.handle = true ∧ t.get? q = s.get? q := by
  induction chain with
  | refl => exact ⟨handle, rfl⟩
  | step _ st ih =>
    have now := step_handle st kept ih.1
    exact ⟨now.1, now.2.trans ih.2⟩

/-- No edit of a chain writes a frozen value. -/
theorem chain_frozen (chain : StoreEdits.Chain k tc rt s t) : t.frozenRoots = s.frozenRoots := by
  induction chain with
  | refl => rfl
  | step _ st ih =>
    rcases st.edit with rfl | ⟨w, put⟩
    · exact ih
    · exact (RowEdit.frozen_put st.unfrozen put).trans ih

end KeySets
end Kernel
