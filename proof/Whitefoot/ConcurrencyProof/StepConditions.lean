module

public import Whitefoot.Objects

/-!
# What the statements about a strand's step name

The points a control goes on at, a strand's own row and the events and steps
it owes.
-/

@[expose] public section

namespace Kernel

variable {C P : Type}

/-- A control that goes on in its own activation at a point `now`, and begins
others at points `fresh`, or `member` where the activation is an overlap
site's member. -/
def Control.LeadsTo (now fresh member : P → Prop) : Control P → Prop
  | .goto n | .join n | .joinOne _ n | .create _ _ _ _ n | .share _ _ n | .close _ _ n | .scopeExit _ _ n
  | .atomicBegin _ _ n | .atomicEnd n | .host _ _ _ _ _ n | .input _ n => now n
  | .call entry _ _ n | .start entry _ _ n _ => now n ∧ fresh entry
  | .tail entry _ _ => fresh entry
  | .overlap members _ n => now n ∧ ∀ e ∈ members, member e.1
  | .ret _ | .endExecution .. => True

end Kernel

namespace Kernel

variable {P : Type}

namespace CleanupOrder

/-- An event of a strand's own step. -/
def event (s g : StrandId) (k : EvKind) : Event := { strand := s, kind := k, origin := g }

/-- Every step the strands owe. -/
def owedAll (n : Machine P) : List Pending := n.strands.flatMap (·.pending)

theorem mem_owedAll {n : Machine P} {q : Pending} : q ∈ owedAll n ↔ ∃ st ∈ n.strands, q ∈ st.pending :=
  List.mem_flatMap

end CleanupOrder

end Kernel

namespace Kernel

namespace StepUses

section

variable {C P : Type} [Code C P]

/-- The strand of record `x` runs a row at `m`, which gives the control. -/
structure Ran (c : C) (m : Machine P) (x : Strand P) (f : Frame P) (callers : List (Frame P))
    (store : Store) (evs : List RowEvent) (ctl : Control P) : Prop where
  owes : x.pending = []
  mode : x.mode = .run
  frames : x.frames = f :: callers
  row : execRow x.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl

end

end StepUses

end Kernel
