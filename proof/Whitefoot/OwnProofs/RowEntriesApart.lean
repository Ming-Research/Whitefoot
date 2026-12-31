module

public import Whitefoot.OwnProofs.RowEntries
public import Whitefoot.OwnProofs.CallProjection
public import Whitefoot.OwnProofs.RowOwners
public import Whitefoot.OwnProofs.RowShares
public import Whitefoot.OwnProofs.RowOperands

/-!
# Part L4, block D, part 4d (#1574): reference parameters stay apart after a row

`rowsApartHeld` compares each `writes` entry of a reference parameter with
every entry of another one, below what the two were passed: the entry copies.
They are those the row started with (`RowPrefixReferences`), so the frame's
agreement on entry decides them.
-/

@[expose] public section


namespace Kernel

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

private theorem rootSel_refParam (st : Store) (act : ActId) (x : String) :
    rootSel st act (.refParam x) = (st.root? (.binding act (entryName x))).bind Held.sel? := by
  simp only [rootSel]
  cases st.root? (.binding act (entryName x)) with
  | none => rfl
  | some h => cases h <;> rfl

/-- The comparison reads a held value only through its selection. -/
private theorem heldRowPlaces_of_sel {a b : Option Held} (h : a.bind Held.sel? = b.bind Held.sel?)
    (path : RowPath) : heldRowPlaces path a = heldRowPlaces path b := by
  unfold heldRowPlaces
  rw [h]

private theorem rowApartFrom_of_sel {a b : Option Held} (h : a.bind Held.sel? = b.bind Held.sel?)
    (w : Place) (path : RowPath) : rowApartFrom w a path = rowApartFrom w b path := by
  obtain ⟨name, steps⟩ := path
  rcases a with _ | (_ | qa | ⟨ba, ea⟩) <;> rcases b with _ | (_ | qb | ⟨bb, eb⟩) <;>
    cases steps <;> simp_all [rowApartFrom, heldRowPlaces, Held.sel?]

/-- Part 4d (#1574): `RowEntriesApart`. After a row, different reference
parameters' entries stay apart where one writes, the entry copies as on entry
[EFF-5]. -/
theorem rowEntriesApart : RowEntriesApart := by
  intro C P Ty _ _ d
  have before := d.agrees
  simp only [frameAgrees, Bool.and_eq_true] at before
  have old : rowsApartHeld d.m.store d.b d.f.act = true := before.1.2.1.1
  have ends := (rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).2.1
  have entrySel (z : String) : (d.store.root? (.binding d.f.act (entryName z))).bind Held.sel? =
      (d.m.store.root? (.binding d.f.act (entryName z))).bind Held.sel? := by
    rw [← rootSel_refParam, ← rootSel_refParam]
    exact ends z
  unfold rowsApartHeld at old ⊢
  simp only [heldRowPlaces_of_sel (entrySel _), rowApartFrom_of_sel (entrySel _)]
  exact old

end

end Kernel
