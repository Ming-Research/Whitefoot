module

public import Whitefoot.SafetyProof.PrefixInduction

/-! # Race freedom and handle order for one machine step -/

@[expose] public section


namespace Kernel.JointInduction
open PrefixInduction ReadyArrivalsProof

variable {C P : Type} [Code C P]

/-- What the order of the uses of each object and the absence of a race at `m`
rest on, beside the machine before it and the handle counts. The judges, the
views and what the views denote may be those of this machine. -/
structure RaceInputs {Q : Type} (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (m : Machine P) : Prop where
  sound : SeparationSound J V den
  choice : PermittedChoice J V env
  values : StartArgsAreValues c
  covered : CoveredThrough c env V den m
  positions : PositionReadsApart J V den
  sites : SitesFaithfulIn c J V den env m
  localRows : RowsStayLocalIn c env m
  layered : RowsKeptBy (FrozenBorrow.Order.Supported c env V den m) c env m
  tails : FirstFrameTailsIn c V env m
  names : CopiesUnnamedIn c env m

theorem RaceInputs.step {Q : Type} {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    {u m : Machine P} {s : StepSource} (inputs : RaceInputs c env J V den m)
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u s = some m) (free : ¬ Race u.trace)
    (order : HandlesInOrder u) (past : Before c env HandlesCountedIn m) (now : HandlesCountedIn m) :
    ¬ Race m.trace ∧ HandlesInOrder m :=
  orderStep reach step free order inputs.sound inputs.choice inputs.values inputs.covered inputs.positions
    inputs.sites inputs.localRows inputs.layered inputs.tails inputs.names past now

end Kernel.JointInduction
