import Whitefoot.DescribeProof.HeldReferences.Parameters
import Whitefoot.DescribeProof.SavedPlaces.Continuation
import Whitefoot.DescribeProof.SavedPlaces.Opened
import Whitefoot.DescribeProof.SavedPlaces.Ranges
import Whitefoot.DescribeProof.SavedPlaces.TakenPart
import Whitefoot.DescribeProof.SavedPlaces.Written

/-!
# Every act of a program keeps the places named

The type of a parameter's capture comes from the entry roots, which every state
of the code extends (`HasEntry`).
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Extend HeldReferences

variable {σ : StateSetting} {S : State σ} {R : Reader} {src : SourceProgram}

theorem act_names (laws : StateLaws σ) (entries : HasEntry S) (act : Act σ) : NamesAct S act := by
  intro made wf formed coded kept a b v w cover lasts was taken output after caps typed
  have params : FormalTypes S := entries.params laws cover
  refine (?_ : NamesAct S act) made wf formed coded kept a b v w cover lasts was taken output after caps typed
  cases act with
  | constant => exact False.elim coded
  | read => exact read_names laws ..
  | form => exact form_names laws params ..
  | formRange => exact formRange_names laws params ..
  | refPart => exact refPart_names laws ..
  | slice => exact slice_names laws ..
  | declare => exact declare_names laws ..
  | write => exact write_names laws ..
  | through => exact through_names laws ..
  | atomic => exact atomic_names laws ..
  | leave => exact leave_names laws ..
  | _ => exact quiet_names laws rfl rfl

theorem names_step (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src) : NamesStep R src := by
  intro p S pre act post mem
  exact act_names know.laws (transfer_entry know accepts (pre := pre) mem) act

end Kernel.DescribeProof.SavedPlaces
