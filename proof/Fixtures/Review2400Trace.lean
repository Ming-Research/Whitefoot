import Fixtures.MemberCopies

namespace Probe.Review2400Trace
open Kernel MemberProbe MemberProbe.CopyCases

-- Check both ways of running the outer loop and the inner site.
-- The inner launch must actually see an older activation. At that
-- instant dropping it must invalidate the hit while preserving a miss.
private def nested (t : Turn) (outer inner : Bool) : Bool := Id.run do
  let some st := t.pre.strand? t.who | return false
  let some g := st.frames.head? | return false
  let some w := g.point.inside | return false
  let fresh := t.post.members.filter fun e => !t.pre.members.contains e
  if fresh.isEmpty || st.member != outer || !(fresh.all fun e => e.2.taken == inner) then
    return false
  let s := t.pre.store
  let miss := w.home g.act "unused"
  return miss == g.act && (w.seen.any fun (n, a) =>
    a != g.act && w.home g.act n == a && s.acts.contains a &&
    !(s.dropActivation a).acts.contains (w.home g.act n) &&
    (s.dropActivation a).acts.contains miss) &&
    (!outer || !st.redirect.isEmpty)

private def live (m : Machine SourcePt) : Bool :=
  m.strands.all fun st => st.completed || st.frames.all fun f =>
    m.store.acts.contains f.act && (f.point.inside.toList.all fun w =>
      w.seen.all fun (name, a) =>
        m.store.acts.contains a && m.store.acts.contains (w.home f.act name))

private def walk (c : Started SiteCode) (env : Env) (pick : Nat → Nat → Nat) :
    Nat → Machine SourcePt → Option (List Turn)
  | 0, _ => none
  | n + 1, m => do
    let choices := strandSteps c env m
    let some (y, u) := choices[pick n choices.length]? | return []
    return ⟨m, u, y⟩ :: (← walk c env pick n u)

#eval show IO Unit from do
  let c : Started SiteCode := ⟨mixed.code, {}, EntryStart.formed_empty⟩
  for outer in [true, false] do
    for inner in [true, false] do
      let env : Env := { overlap := fun o _ => if o.isEmpty then outer else inner }
      for pick in picks do
        let some steps := walk c env.unordered pick fuel (Machine.start c)
          | throw <| IO.userError "trace exceeded fuel"
        unless steps.any (nested · outer inner) && steps.all (fun t => live t.pre && live t.post) do
          throw <| IO.userError s!"missing nested launch or stale home, outer {outer}, inner {inner}"

end Probe.Review2400Trace
