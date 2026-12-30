import Whitefoot.Safety
import Whitefoot.OwnProofs.RowOperands

/-! # Transport of the entry's checks across installation of constants -/

namespace Kernel.EntryBindings

variable {C P T : Type} [Code C P] {c : C}

theorem root_eq {r : Root} (nc : ∀ x, r ≠ .constant x) :
    ({ roots := (Code.entryStart (P := P) c).roots } : Store).root? r =
      (Machine.start c : Machine P).store.root? r := by
  cases get : (Machine.start c : Machine P).store.root? r with
  | some h =>
    rcases Machine.start_root?_some get with held | ⟨x, _, _, eq, _⟩
    · exact EntryStart.lookup_of_mem (Code.entryStart_formed c).nodup_roots (EntryStart.mem_of_holds held)
    · exact (nc x eq).elim
  | none =>
    cases lookup : ({ roots := (Code.entryStart (P := P) c).roots } : Store).root? r with
    | none => rfl
    | some h =>
      have held : (Code.entryStart (P := P) c).Holds r h :=
        EntryStart.holds_of_mem (EntryStart.mem_of_lookup lookup)
      rw [Machine.start_root?_of_holds held] at get
      cases get

/-- Preserve both the exact typing and the read-only placement branch.
For a range the anchor is the base even when it contains no elements. -/
theorem placed [DecidableEq T] {tc : TypeCells T} {b : Body T} {ct : String → T} {ot : Nat → T}
    {x : String} {t : T} {h : Held} {z : Sel}
    (typed : StartTyped tc (some b) (Code.entryStart (P := P) c) ct ot)
    (param : (x, t, BindMode.ref) ∈ b.params) (arg : (x, h) ∈ (Code.entryStart c).args)
    (sel : h.sel? = some z) (nc : ∀ y, (RowOperands.anchor z).root ≠ .constant y) :
    argPlaced tc (Machine.start c : Machine P).store (startRootTy ct ot) b x t z = true := by
  have check := (Bool.and_eq_true_iff.mp (typed.refs b rfl x t param h arg)).1
  have eq := root_eq (c := c) nc
  unfold argPlaced
  rw [← RowOperands.typed_congr (x := z) eq, ← RowOperands.placed_congr (x := z) eq]
  cases z with
  | one q =>
    cases root : q.root <;> first | exact (nc _ root).elim | simpa [sel, root, argPlaced] using check
  | elems q es =>
    cases root : q.root <;> first | exact (nc _ root).elim | simpa [sel, root, argPlaced] using check

end Kernel.EntryBindings
