import Whitefoot.OwnProofs.RowKeyEdits
import Whitefoot.OwnProofs.StoreEdits

/-!
# Part L4, block D. A chain of edits keeps a key set [REF-2, PRE-1]

A location that selects a key set selects it after edits that cover no place
at or above the key set, and that write no binding the location's root reads
(`chain_reads`). A frame that waits compares its store so with the store
after a row above it (`StoreEdits`).
-/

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

end KeySets
end Kernel
