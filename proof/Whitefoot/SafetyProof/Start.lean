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

end Kernel
