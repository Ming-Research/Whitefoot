module

public import Whitefoot.SafetyProof.Start

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- The trusted base's condition on the supplied definitions, stated over the
reader's layout, is chapter 9's over the witness's realization, which takes
its points from that layout. -/
theorem suppliedCodeConfined (w : Witness R)
    (h : SuppliedConfined (R.started src start received) (R.functions src) (R.layout src)) :
    SuppliedCodeConfined (R.started src start received) (R.functions src) (w.realization src) := h

end Kernel
