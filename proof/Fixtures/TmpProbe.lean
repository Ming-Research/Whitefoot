import Fixtures.FrameReads
namespace Probe.TmpProbe
open Kernel Probe Probe.Concurrency Probe.ConcurrencyLemmas Probe.FrameReads

def timed {α : Type} [Repr α] (n : String) (f : Unit → α) : IO Unit := do
  let t ← IO.monoMsNow
  let r ← IO.lazyPure f
  let s := reprStr r
  let t' ← IO.monoMsNow
  IO.println s!"PROBE {n}: {s} in {t' - t} ms"

def across (n : String) (cls : StepClass) (c : Script) (env : Env) (fuel : Nat) : IO Unit :=
  timed s!"{n} {fuel}" fun _ => ((statesOf c env.unordered fuel).length, repeatsAcross cls c env.unordered fuel)

#eval across "sites localWrite takeAll" .sites localWrite takeAll 16
#eval across "sites localWrite" .sites localWrite {} 16
#eval across "sites reduction" .sites reduction takeAll 16
#eval across "rows localWrite" .rows localWrite takeAll 16
#eval across "rows endedBeforeReturn" .rows endedBeforeReturn {} 12
#eval across "rows endedBeforeReturn" .rows endedBeforeReturn {} 20
#eval across "rows endedApart" .rows endedApart {} 26
#eval across "rows twoClaims" .rows twoClaims {} 16
#eval across "objects close" .objects closeDuringStatement {} 20
#eval across "objects guard" .objects (guardOnWord true) {} 20
#eval across "objects ended" .objects endedByAnother {} 20
#eval across "objects frozen" .objects frozenLastHandle {} 16
#eval across "objects claimed" .objects claimedByAnother {} 24
#eval across "sites nested" .sites nestedAccumulation takeAll 20
#eval across "sites binding" .sites bindingJoin {} 16
#eval across "sites consumer" .sites consumer {} 20
#eval across "sites endedApart" .sites endedApart {} 26
#eval across "sites endedApart" .sites endedApart {} 22
#eval across "sites tailApart" .sites tailApart {} 26
#eval across "sites tailApart" .sites tailApart {} 22
#eval timed "ex reread" fun _ => exchangesHold effectBesideReread {} 24
#eval timed "ex reread 16" fun _ => exchangesHold effectBesideReread {} 16
#eval timed "ex ended" fun _ => exchangesHold endedByAnother {} 20
#eval timed "ex third" fun _ => exchangesHold thirdScopeEnd {} 20
#eval timed "ex share" fun _ => exchangesHold shareBeside {} 16
#eval timed "safe endedByAnother" fun _ => Probe.Determinism.safe endedByAnother (Env.unordered {}) 30
#eval timed "safe endedApart" fun _ => Probe.Determinism.safe endedApart (Env.unordered {}) 40
#eval timed "safe tailApart" fun _ => Probe.Determinism.safe tailApart (Env.unordered {}) 40
#eval timed "safe before" fun _ => Probe.Determinism.safe endedBeforeReturn (Env.unordered {}) 40
#eval timed "ex guard" fun _ => exchangesHold guardBesideStatement {} 24
end Probe.TmpProbe
