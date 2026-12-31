module

public import Whitefoot.SafetyPremises
public import Whitefoot.SafetyMachine
public import Whitefoot.RaceByEvents
public import Whitefoot.TypingProof
public import Whitefoot.OwnProofs.CountedRuns
public import Whitefoot.OwnProofs.ReadsTyped
public import Whitefoot.StateProof.Described
public import Whitefoot.ReadyArrivalsProof
public import Whitefoot.SourceRowsProof
public import Whitefoot.SourceLaunches
public import Whitefoot.LaunchPlacesProof
public import Whitefoot.ViewsProof.Realized
public import Whitefoot.ConcurrencyProof.SourceJoins
public import Whitefoot.ConcurrencyProof.StatementStops

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

end Kernel
