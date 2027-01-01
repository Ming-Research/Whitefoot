import Fixtures.Examples
import Whitefoot.Arrivals
import Whitefoot.WalkClosure

/-!
# Reusing the numbers of a guard that released its reservation

The writer owns the first turn. The reader may reserve before the writer
and see either false or a true answer it cannot use yet. Both members of
its helper read the held state and deliver to separate local bindings.
-/

namespace Probe.GuardSchedules

open Kernel

private def header (a : ActId) : Atomic :=
  { resultBinding := some "ready"
    test := fun _ => .read (v a "ready") fun h =>
      if h == .owned (.bool true) then .result true
      else if h == .owned (.bool false) then .result false
      else .outside "missing guard result" }

private def program (initial : Int) : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 initial) (v a "h") (0, 1)),
    fun a => .read (v a "h") (handleOf fun o => .finish (.share o (v a "b") (0, 2))),
    fun a => .consume (v a "b") fun h => .finish (.start (1, 0) [("h", h)] none (0, 3)),
    fun a => .read (v a "h") (handleOf fun o => .finish (.atomicBegin o (header a) (0, 4))),
    fun a => .read (v a "h") (handleOf fun o =>
      .finish (.call (2, 0) [("p", .ref ⟨.state o, []⟩)] [v a "ready"] (0, 5))),
    fun _ => .finish (.atomicEnd (0, 6)),
    fun _ => .finish (.join (0, 7)),
    fun a => .finish (.call (4, 0) [] [v a "byte"] (0, 8)),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "later") (0, 9)),
    fun a => .finish (.input (v a "input") (0, 10)),
    fun a => .finish (.host "now" [] false (v a "time") [] (0, 11)),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles), (v a "later", Owned.handles)] (0, 12)),
    fun a => .read (v a "byte") fun h => match h with
      | .owned (.int 8 false n) => .finish (.ret [statusOwned n])
      | _ => .outside "missing parity" ],
  [ fun a => .read (v a "h") (handleOf fun o => .finish (.atomicBegin o {} (1, 1))),
    fun a => .read (v a "h") (handleOf fun o =>
      .write ⟨.state o, []⟩ (.owned (u8 1)) (.finish (.atomicEnd (1, 2)))),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 3)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "p") fun p => .finish (.overlap
      [((3, 0), [("from", p), ("to", .ref (v a "x"))]),
       ((3, 0), [("from", p), ("to", .ref (v a "y"))])] [] (2, 1)),
    fun a => .read (v a "x") fun x => .read (v a "y") fun y =>
      .finish (.goto (if x == .owned (u8 1) && y == x then (2, 3) else (2, 2))),
    fun a => .write (v a "answer") (.owned (.bool false)) (.finish (.goto (2, 4))),
    fun a => .write (v a "answer") (.owned (.bool true)) (.finish (.goto (2, 4))),
    fun a => .read (v a "answer") fun h => match h with
      | .owned answer => .finish (.ret [answer])
      | _ => .outside "missing branch result" ],
  [ fun a => .read (v a "from") fun src => .read (v a "to") fun dst =>
      match src, dst with
      | .ref p _, .ref q _ => .read p fun h => .write q h (.finish (.goto (3, 1)))
      | _, _ => .outside "missing member reference",
    fun _ => .finish (.ret []) ],
  [ fun a => .finish (.ret [u8 (Int.ofNat (a.2 % 2))]) ]
]⟩

private def drive (c : Script) (env : Env) (m : Machine Pt) (ids : List StrandId) :=
  ids.foldlM (stepBy c env) m

/-- A raw row can name the outer destination from a nested call.
That return still has a helper on the stack. Neither answer may finish
the guard or rewind a counter past that live activation. -/
private def nestedDestination (answer : Bool) : Option Bool := do
  let c : Script := ⟨[
    [ fun a => .finish (.create .shared Owned.handles (u8 0) (v a "h") (0, 1)),
      fun a => .read (v a "h") (handleOf fun o => .finish (.atomicBegin o (header a) (0, 2))),
      fun a => .finish (.call (1, 0) [] [v a "ready"] (0, 3)),
      fun _ => .finish (.atomicEnd (0, 4)) ],
    [ fun _ => .finish (.call (2, 0) [] [v ([], 0) "ready"] (1, 1)),
      fun _ => .finish (.ret [.bool false]) ],
    [ fun _ => .finish (.ret [.bool answer]) ]
  ]⟩
  let env : Env := { inputs := {} }
  let m ← drive c env (Machine.start c) [[], [], [], [], [], []]
  let st ← m.strand? []
  let f ← st.frames.head?
  let lost := m.setStrand { st with holding := [] }
  let rejected : Bool := match stepStrand c env lost [] with
    | .stop (.stuck "a guard returned without its reserved objects") => true
    | _ => false
  return rejected && st.attempt.isSome && st.holding == [([], 0)] && f.point == (1, 1) &&
    m.shared == 0 && m.store.acts.contains f.act && f.act.2 < (m.counts []).acts

#guard nestedDestination false == some true
#guard nestedDestination true == some true

private def deliveries (taken : Bool) : List StrandId :=
  if taken then [[4], [3], [3], [4], []] else [[], [], [], []]

private def attempt (c : Script) (env : Env) (taken : Bool) (m : Machine Pt) :
    Option (Machine Pt) := do
  let launched ← drive c env m [[], [], []]
  let parent ← launched.strand? []
  guard (parent.attempt.isSome && parent.holding == [([], 3)] && launched.shared == m.shared)
  guard (launched.ended.isNone && (stepBy c env launched [2]).isNone)
  guard (launched.members == [([3], ⟨[], 4, 0, taken⟩), ([4], ⟨[], 4, 1, taken⟩)] &&
    launched.launches == [(([], 4), (2, 0))])
  let joined ← drive c env launched (deliveries taken)
  guard (joined.store.get? (v ([], 6) "x") == joined.store.root? (.state ([], 3)) &&
    joined.store.get? (v ([], 6) "y") == joined.store.root? (.state ([], 3)))
  let returning ← drive c env joined [[], []]
  let st ← returning.strand? []
  let f :: fs := st.frames | none
  -- Isolate the return boundary with a pending caller record. The
  -- helper has no operation of its own to report to that caller.
  let prior : List (ActId × List WindowExtent) :=
    [(([], 0), [⟨v ([], 0) "window", 2, 0, 4⟩])]
  let suspended := { st with windows := prior }
  guard (windowBoundary c returning.store returning.store suspended f fs (.ret [])).isNone
  let resumed ← stepBy c env (returning.setStrand suspended) []
  let caller ← resumed.strand? []
  guard (caller.windows == prior)
  let result ← stepBy c env returning []
  -- Each parallel child took two steps. Count these once when the
  -- records disappear, never on publication or on the ordered path.
  let retired := if taken && result.shared == returning.shared then 8 else 0
  guard (result.retiredTaken == returning.retiredTaken + retired)
  guard (result.retiredOverlap == (returning.retiredOverlap || retired != 0))
  -- Isolate the evidence from the actual retiring strands.
  if taken && result.shared == returning.shared then
    -- A completed private member cannot be recycled while another
    -- strand still names it in a join or a frame's children.
    let other ← returning.strand? [2]
    let head :: tail := other.frames | none
    let waiting := returning.setStrand { other with mode := .joining [[3]] [] head.point }
    let listed := returning.setStrand { other with frames := { head with children := [[4]] } :: tail }
    guard ((stepBy c env waiting []).isNone && (stepBy c env listed []).isNone)
    -- A stale saved caller must not resurrect a child absent from
    -- the physical stack. The older real child [2] remains listed.
    let some saved := st.attempt | none
    let top :: below := saved.frames | none
    let staleCaller := { saved with frames := { top with children := [1] :: top.children } :: below }
    let malformed := returning.setStrand { st with attempt := some staleCaller }
    guard (stepBy c env malformed []).isNone
    let noKeys ← stepBy c env { returning with members := [], retiredOverlap := false } []
    guard (noKeys.retiredOverlap && noKeys.retiredTaken == result.retiredTaken)
  -- Seed both kinds of private recipient at the last return. Reusing
  -- the caller's next ordinal or a member id must not reuse its changes.
  if result.shared == returning.shared then
    -- A script outside REP-1 may leave an object at a number that
    -- retirement would free, either here or under a member origin.
    let (_, obj) ← returning.objects.head?
    let blockedObject := fun origin =>
      let k := returning.counts origin
      let advanced := returning.setCounts origin { k with creations := k.creations + 1 }
      let leaked := { advanced with objects := ((origin, k.creations), obj) :: returning.objects }
      (stepBy c env leaked []).isNone
    guard (blockedObject [] && blockedObject [3])
    let stale : List (ActId × List WindowExtent) :=
      [(([], 6), [⟨v ([], 6) "inner", 3, 1, 5⟩]),
       (([3], 0), [⟨v ([3], 0) "member", 1, 0, 2⟩])]
    let marked := returning.setStrand { st with windows := stale ++ prior }
    let retried ← stepBy c env marked []
    let again ← retried.strand? []
    guard (again.windows == prior)
  -- A missing join, a pending drop or an independent context in
  -- place of a completed member must prevent number reuse.
  if taken && result.shared == returning.shared then
    let member ← returning.strand? [3]
    guard (member.completed && member.pending.isEmpty && member.member)
    let blocked := fun x => (stepBy c env (returning.setStrand x) []).isNone
    guard (blocked { member with completed := false } &&
      blocked { member with pending := [.drop ([3], 0)] } &&
      blocked { member with member := false })
  let accesses := (result.trace.toList.drop returning.trace.size).filterMap fun e =>
    match e.kind with
    | .access x => if x.place == v ([], 0) "ready" then some x.kind else none
    | _ => none
  guard (accesses == if returning.record then [.write, .read, .consume] else [])
  pure result

-- Run cleanup through the last pending release, allowing no extra steps
-- once the writer has returned or the execution has ended.
private def drain (c : Script) (env : Env) (m : Machine Pt) (s : StrandId) : Machine Pt :=
  (List.range 12).foldl (fun u _ => (stepBy c env u s).getD u) m

private def schedule (record taken early : Bool) (initial : Int) : Option Bool := do
  let c := program initial
  let env : Env := {
    overlap := fun o i => taken && o == [] && i == 4
    inputs := {
      sharedOrder := [[2], []]
      hostOrder := [[], []]
      firstEnd := [[]]
      inputValue := fun _ i => .owned (u8 (Int.ofNat i))
      hostOutcome := fun _ i => .owned (u8 (Int.ofNat i)) } }
  let start := (Machine.start c record).setCounts []
    { acts := 6, started := 2, creations := 3, sites := 4, inputs := 5, hostCalls := 6 }
  let begun ← drive c env start [[], [], [], [], [2]]
  let waiting ← if early then do
    let failed ← attempt c env taken begun
    let st ← failed.strand? []
    let k := failed.counts []
    guard (st.holding.isEmpty && st.attempt.isNone && failed.shared == 0 &&
      st.waitTurn.isSome == (initial == 1) && st.waitStates.isSome == (initial == 0) &&
      (stepBy c env failed []).isNone && failed.ended.isNone)
    guard (k.acts == 6 && k.started == 3 && k.sites == 4 && failed.members.isEmpty &&
      failed.launches.isEmpty && (failed.strand? [3]).isNone && (failed.strand? [4]).isNone)
    pure failed
  else pure begun
  let written := drain c env waiting [2]
  guard (written.shared == 1)
  let accepted ← attempt c env taken written
  guard (accepted.shared == 2 && (accepted.store.get? (v ([], 0) "ready")).isNone)
  let called ← drive c env accepted [[], [], [], []]
  let f ← (called.strand? []).bind (·.frames.head?)
  guard (f.point == (4, 0) && f.act == ([], 7))
  let observed ← drive c env called [[], [], [], []]
  let k := observed.counts []
  guard (k.acts == 8 && k.started == 5 && k.sites == 5 && k.creations == 5 &&
    k.inputs == 6 && k.hostCalls == 7 &&
    observed.store.get? (v ([], 0) "later") == some (.owned (.handle ([], 4))) &&
    observed.store.get? (v ([], 0) "input") == some (.owned (u8 5)) &&
    observed.store.get? (v ([], 0) "time") == some (.owned (u8 6)))
  let ended := drain c env observed []
  return ended.ended == some [status 1] && ended.record == record && ended.hostDone == 2 &&
    ended.objects.length == 2 && ended.objects.all (fun o => !o.2.live) &&
    -- The writer's block and the guard read one state. Neither a failed
    -- attempt nor the one that succeeds may race with it [EXEC-4, SHARE-3].
    !races ended.trace

#guard [false, true].all fun record => [false, true].all fun taken =>
  schedule record taken false 0 == some true
#guard [false, true].all fun record => [false, true].all fun taken =>
  schedule record taken true 0 == some true
#guard [false, true].all fun record => [false, true].all fun taken =>
  schedule record taken true 1 == some true

/-- Keep every intermediate machine so the pre-entry lookup and the
choice after each branch can be checked on the same execution. -/
private def path (c : Script) (env : Env) (m : Machine Pt) :
    List StrandId → Option (List (Machine Pt))
  | [] => some [m]
  | s :: rest => do
    let next ← stepBy c env m s
    return m :: (← path c env next rest)

private def choices (record taken : Bool) : Option Bool := do
  let c := program 0
  let env : Env := { overlap := fun _ _ => taken, inputs := { sharedOrder := [[2], []] } }
  let start := (Machine.start c record).setCounts [] { acts := 6, started := 2, sites := 4 }
  let beginIds : List StrandId := [[], [], [], [], [2]]
  let throughJoin := [[], [], []] ++ deliveries taken ++ [[], []]
  -- The writer was already at its header. Its next two steps acquire
  -- the state and write 1. It may finish its cleanup later.
  let first := beginIds ++ throughJoin
  let second := first ++ [[], [2], [2]]
  let history ← path c env start (second ++ throughJoin ++ [[]])
  let joinMap : JoinMap Pt := {
    terminal := fun p => if p == (2, 4) then some "answer" else none }
  let preds : Pt → List Pt := fun _ => [(2, 2), (2, 3)]
  let states := arrivalRecords joinMap preds (fun _ => []) history
  let key : StrandId × ActId := ([], ([], 6))
  let old ← states[first.length]?
  let retired ← states[first.length + 1]?
  let before ← states[second.length + 1]?
  let entered ← states[second.length + 2]?
  let later ← states[second.length + throughJoin.length]?
  let a ← ArrivalState.get old key
  let b ← ArrivalState.get entered key
  let z ← ArrivalState.get later key
  guard (a.last == (2, 4) && a.took == [("answer", 0)] &&
    b.last == (2, 0) && b.took.isEmpty && b.opened.isEmpty &&
    z.last == (2, 4) && z.took == [("answer", 1)])
  guard ((ArrivalState.get retired key).isNone && (ArrivalState.get before key).isNone)
  -- Replay the second entry with the unretired table. The same edge
  -- then wrongly keeps both the old choice and the old entry store.
  let prev ← history[second.length + 1]?
  let next ← history[second.length + 2]?
  let stale := arrivalsInto joinMap preds (fun _ => []) old (stepArrivals prev next) next
  let bad ← ArrivalState.get stale key
  guard (bad.took == [("answer", 0)] && bad.entry.root? (.state ([], 0)) == some (.owned (u8 0)))
  let caller : StrandId × ActId := ([], ([], 0))
  let prior ← ArrivalState.get old caller
  let saved ← ArrivalState.get retired caller
  guard (prior.last == saved.last && prior.took == saved.took && prior.opened == saved.opened)
  let memberKey : StrandId × ActId := (if taken then [3] else [], ([3], 0))
  guard ((ArrivalState.get old memberKey).isSome && (ArrivalState.get retired memberKey).isNone &&
    (ArrivalState.get later memberKey).isSome)
  return a.entry.root? (.state ([], 0)) == some (.owned (u8 0)) &&
    b.entry.root? (.state ([], 0)) == some (.owned (u8 1))

#guard [false, true].all fun record => [false, true].all fun taken =>
  choices record taken == some true

/-- No walk or header is compared here. A change to just the saved
wait condition or the history of overlap must distinguish machines. -/
private def differentKeys : Option Bool := do
  let c := program 0
  let m ← drive c { inputs := {} } (Machine.start c) [[], [], []]
  let st ← m.strand? []
  let same := Machine.compareWith (P := Pt)
    (Strand.compareWith (fun _ => Mode.sameB) Pending.sameB (fun x y => x.isNone && y.isNone))
    (fun xs ys => decide (xs.map Prod.fst = ys.map Prod.fst))
  return same m m && !same m (m.setStrand { st with waitTurn := some 0 }) &&
    !same m (m.setStrand { st with waitStates := some [some (.owned (u8 0))] }) &&
    !same m { m with retiredOverlap := true }

#guard differentKeys == some true

end Probe.GuardSchedules
