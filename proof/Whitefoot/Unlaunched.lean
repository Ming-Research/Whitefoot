module

public import Whitefoot.Realizes

/-!
# An execution that launches no parallel group (#1890)

Nothing here formalizes a sentence of the specification: it is a condition on
part L1's machine that part L8's pieces take (`DescribePremises.unlaunched`),
and that part L14 divides executions by (`InOrderGroupsGiveFacts`).
-/

@[expose] public section


namespace Kernel

/-- No row that a strand of an execution runs launches a parallel group: no
frame stands at the row that begins one, whether its members would run in order
or beside each other [PAR-1]. A row is judged at each reached machine, so an
execution that meets exhaustion at a launch is not one of these either. -/
def LaunchesNone {C P : Type} [Code C P] (c : C) (env : Env) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P), RunningFrame c env m s st f →
    ∀ (store : Store) (events : List RowEvent) (members : List (P × List (String × Held))) (cells : List Cell) (next : P),
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] ≠ .ok store events (.overlap members cells next)

end Kernel
