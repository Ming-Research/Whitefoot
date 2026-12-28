import Whitefoot.DescribeProof.Returns.Restore
import Whitefoot.OwnProofs.WrittenFits

/-!
# A root's type after a call [TYPE-2]

The arrival after a call differs from the one before it by edits under the
places the call writes. Each of those lies under an argument, which holds a
value of its type at the call and at the callee's end (`written_held`). A whole
root is above every write, so its value is put together from its old value and
those of the arguments in it (`WritesUnder.fits_after`).
-/

namespace Kernel.DescribeProof.Returns

open FrameStep (Edits)
open WritesUnder (Under Spared Holes)

variable {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {rt : Root → Option Ty} {ty : Ty} {s t : Store} {q : Place}

/-- A part of a type reads only the values above it. -/
private theorem edit_typedAt {p : Place} (h : RowKept.Edit s t p) (safe : RowKept.Protected p q) :
    typedAt tc t rt ty q = typedAt tc s rt ty q := by
  have eq (u : Ty) : typeUnder tc t u ⟨q.root, []⟩ q = typeUnder tc s u ⟨q.root, []⟩ q := (h.under safe tc u).symm
  unfold typedAt
  generalize q.root = x at eq ⊢
  cases x <;> first | rfl | simp only [eq]

/-- Emptying places that are not strictly above a place leaves its type. -/
theorem typedAt_emptied : ∀ (ps : List Place) (a : Store), (∀ d ∈ ps, RowKept.Protected d q) →
    typedAt tc (a.emptied ps) rt ty q = typedAt tc a rt ty q
  | [], _, _ => rfl
  | p :: ps, a, safe => by
    refine (typedAt_emptied ps ((a.put p none).getD a) fun d hd => safe d (List.mem_cons_of_mem _ hd)).trans ?_
    cases put : a.put p none with
    | none => rfl
    | some t => exact edit_typedAt (.inr ⟨none, put⟩) (safe p List.mem_cons_self)

/-- A root holds a value of its type after edits under places whose holes do. -/
theorem root_fits (law : LawfulCells tc) {D : Place → Prop} {r : Root} {holes : List Place}
    (fixed : ∀ c, r ≠ .constant c) (ed : Edits (Under D) r s t) (h : Holes tc rt D r holes s t) (declared : rt r = some ty)
    (old : holdsFitExcept tc s ty ⟨r, []⟩ [] = true) : holdsFitExcept tc t ty ⟨r, []⟩ [] = true := by
  have spared : Spared D ⟨r, []⟩ := fun _ _ => RowKept.protect fun _ => Nat.zero_le _
  have typed : typedAt tc s rt ty ⟨r, []⟩ = true := by
    unfold typedAt typeUnder
    cases r with
    | constant c => exact absurd rfl (fixed c)
    | _ => simp [declared, ov_covers_refl]
  have there : t.holds ⟨r, []⟩ = true := by
    by_cases hit : ∃ c, D c ∧ c.covers ⟨r, []⟩ = true
    · obtain ⟨c, hc, over⟩ := hit
      obtain ⟨z, hz, above⟩ := h.over c hc (ov_covers_iff.mp over).1.symm
      obtain rfl : z = ⟨r, []⟩ := FitEdit.same_of_cover (ov_covers_trans above over) (Nat.zero_le _)
      obtain ⟨_, _, _, last⟩ := h.typed _ hz
      obtain ⟨v, value⟩ := EntriesTyped.occupied last
      simp [Store.holds, value]
    · refine WritesUnder.holds_after ed rfl (fun p w under cover => ?_) ?_
      · obtain ⟨c, hc, over⟩ := under
        exact absurd ⟨c, hc, ov_covers_trans over cover⟩ hit
      · obtain ⟨v, value⟩ := EntriesTyped.occupied old
        simp [Store.holds, value]
  exact WritesUnder.fits_after law fixed ed h rfl spared typed old there

end Kernel.DescribeProof.Returns
