module

public import Whitefoot.DescribeProof.HeldReferences.Parameters
public import Whitefoot.DescribeProof.SavedPlaces.Continuation
public import Whitefoot.DescribeProof.SavedPlaces.Opened
public import Whitefoot.DescribeProof.SavedPlaces.Ranges
public import Whitefoot.DescribeProof.SavedPlaces.TakenPart
public import Whitefoot.DescribeProof.SavedPlaces.Written

/-!
# Every act of a program keeps the places named

The type of a parameter's capture comes from the entry roots, which every state
of the code extends (`HasEntry`).
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Extend HeldReferences

variable {σ : StateSetting} {S : State σ} {R : Reader} {src : SourceProgram}

theorem act_names (laws : StateLaws σ) (entries : HasEntry S) (act : Act σ) (plain : act.selectsEntries = false) :
    NamesAct S act := by
  intro made wf formed coded kept a b v w cover lasts was taken output after caps typed
  have params : FormalTypes S := entries.params laws cover
  refine (?_ : NamesAct S act) made wf formed coded kept a b v w cover lasts was taken output after caps typed
  cases act with
  | constant => exact False.elim coded
  | entries => cases plain
  | read => exact read_names laws _ _ _
  | form => exact form_names laws params _ _ _ _ _
  | formRange => exact formRange_names laws params _ _ _ _ _ _ _
  | refPart => exact refPart_names laws _ _ _ _
  | slice => exact slice_names laws _ _ _ _ _ _ _ _
  | declare => exact declare_names laws _ _ _ _
  | write => exact write_names laws _ _ _ _
  | through => exact through_names laws _ _ _ _
  | atomic => exact atomic_names laws _ _ _ _
  | leave => exact leave_names laws _
  | _ => exact quiet_names laws rfl rfl

theorem names_step (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src) (plain : R.NoEntrySelections src) :
    NamesStep R src := by
  intro p S pre act post mem
  exact act_names know.laws (transfer_entry know accepts (pre := pre) mem) act
    (plain p S _ mem act (List.mem_append_right _ List.mem_cons_self))

end Kernel.DescribeProof.SavedPlaces
