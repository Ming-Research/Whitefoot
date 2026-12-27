import Whitefoot.SafetyPremises
import Whitefoot.SafetyMachine
import Whitefoot.RaceByEvents
import Whitefoot.TypingProof
import Whitefoot.OwnProofs.CountedRuns
import Whitefoot.OwnProofs.ReadsTyped
import Whitefoot.StateProof.Described
import Whitefoot.ReadyArrivalsProof
import Whitefoot.SourceRowsProof
import Whitefoot.SourceLaunches
import Whitefoot.LaunchPlacesProof
import Whitefoot.ViewsProof.Realized
import Whitefoot.ConcurrencyProof.SourceJoins
import Whitefoot.ConcurrencyProof.StatementStops

namespace Kernel

open ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The caller of a typed start keeps no binding under a name the machine
gives, so none under that of a member's copy of a cell. -/
theorem StartTyped.callerPlain {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {entry : Option (Body Ty)}
    {constants : List (String × Ty × Owned)} {start : EntryStart} {callerTy : String → Ty} {objectTy : Nat → Ty}
    (typed : StartTyped tc entry constants start callerTy objectTy) : start.CallerPlain := by
  intro x mem
  obtain ⟨⟨y, v⟩, held, rfl⟩ := List.mem_map.mp mem
  have name := (typed.caller y v held).2
  refine plainName_of fun copy => ?_
  have first : "%".toList <+: copyPrefix.toList := by decide +kernel
  have reserved : machineName y = true :=
    Bool.or_eq_true_iff.mpr (.inr (String.startsWith_string_iff.2 (first.trans copy)))
  exact Bool.false_ne_true (name.symm.trans reserved)

end Kernel
