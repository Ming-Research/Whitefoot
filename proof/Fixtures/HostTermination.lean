import Fixtures.ConcurrencyCounterexamples

/-!
# What overlapped execution keeps where the host terminates it (HOST-2)

Instances of `TerminatedFollowsInOrder` [HOST-1, HOST-2, EXEC-7]. What an
execution observed before the host's termination need not be a prefix of what
an execution in order observes: a later member's host effect may have come
while an earlier member has not completed [HOST-1]. With those effects set
aside, the statement's `late`, it is what an execution in order observes that
the host terminates, with the same status, after the effects that are left.
-/

namespace Probe.HostTermination

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyCounterexamples

/-- The history of a machine as shown, without the host's termination. -/
def before (m : Machine Pt) : List (StrandId × String) :=
  ((history m.trace).filter fun e => !(e.kind matches .hostTermination _)).map fun e =>
    (e.proj.1, renderKind e.proj.2)

/-- The machines an execution in order ends at when the host terminates it
after `k` host effects, under the host order `order`. -/
def cutInOrder (c : Script) (env : Env) (order : List StrandId) (k : Nat) : List (Machine Pt) :=
  let inputs := { env.inputs with hostOrder := order, termination := env.inputs.termination.map fun t => (k, t.2) }
  ((explore c (Env.inOrder { env with inputs }) 80 (Machine.start c)).getD []).filter (·.endedByHost)

/-- Whether an execution in order under one of `orders`, ended by the host with
the same status, observes what `m` observed before its termination, the
effects `late` picks set aside. -/
def matched (c : Script) (env : Env) (orders : List (List StrandId)) (late : Machine Pt → StrandId → Bool)
    (m : Machine Pt) : Bool :=
  let kept := (before m).filter fun e => !late m e.1
  orders.any fun order => (cutInOrder c env order kept.length).any fun n =>
    before n == kept && (seen n).ended == (seen m).ended

/-- Every final of the taken site is one the host ended and meets `ok`. -/
def everyEnd (c : Script) (env : Env) (ok : Machine Pt → Bool) : Bool :=
  (explore c env 80 (Machine.start c)).map (fun ms => !ms.isEmpty && ms.all fun m => m.endedByHost && ok m) == some true

def bothOrders : List (List StrandId) := [[[0], [1], []], [[1], [0], []]]

-- The host terminates after every member completed and before the join: what
-- was observed is what an execution in order observes.
#guard everyEnd localWrite terminatedLocal (matched localWrite terminatedLocal [[[]]] fun _ _ => false)

-- The second member's effect comes first and the termination takes the next
-- place. No execution in order, terminated after that many effects, observes it.
#guard everyEnd twoHosts terminatedHosts fun m =>
  !matched twoHosts terminatedHosts bothOrders (fun _ _ => false) m
-- With the effects of members after one that has not completed set aside, one does.
#guard everyEnd twoHosts terminatedHosts (matched twoHosts terminatedHosts bothOrders afterIncompleteB)

/-- The first member's effect first, then the termination. -/
def terminatedFirst : Env :=
  { terminatedHosts with inputs := { terminatedHosts.inputs with hostOrder := [[0], [1]] } }

-- Nothing is late then, and an execution in order observes the same effect.
#guard everyEnd twoHosts terminatedFirst fun m =>
  (before m).length == 1 && matched twoHosts terminatedFirst bothOrders (fun _ _ => false) m

end Probe.HostTermination
