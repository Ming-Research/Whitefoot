import Fixtures.Examples
import Whitefoot.Arrivals
import Whitefoot.GuardRetry

/-!
# Evaluating a guard again after it was false

A reader waits until a byte is 1. Its guard calls a helper, whose two members
read the held state and deliver to separate local bindings. The reader may
evaluate the guard before the writer writes, and finds it false.
-/

namespace Probe.GuardSchedules

open Kernel

private def program (initial : Int) : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 initial) (v a "h") (0, 1)),
    fun a => .read (v a "h") (handleOf fun o => .finish (.share o (v a "b") (0, 2))),
    fun a => .consume (v a "b") fun h => .finish (.start (1, 0) [("h", h)] none (0, 3)),
    fun a => .read (v a "h") (handleOf fun o => .finish (.atomicBegin o {} (0, 4))),
    fun a => .read (v a "h") (handleOf fun o =>
      .finish (.call (2, 0) [("p", .ref ⟨.state o, []⟩)] [v a "ready"] (0, 5))),
    fun a => .read (v a "ready") fun h =>
      if h == .owned (.bool true) then .finish (.goto (0, 6))
      else if h == .owned (.bool false) then .outside whyFalseGuard
      else .outside "missing guard result",
    fun _ => .finish (.atomicEnd (0, 7)),
    fun _ => .finish (.join (0, 8)),
    fun a => .finish (.call (4, 0) [] [v a "byte"] (0, 9)),
    fun a => .finish (.create .shared Owned.handles (u8 0) (v a "later") (0, 10)),
    fun a => .finish (.input (v a "input") (0, 11)),
    fun a => .finish (.host "now" [] false (v a "time") [] (0, 12)),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles), (v a "later", Owned.handles)] (0, 13)),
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

private def drive (c : Script) (env : Env) (w : Running Pt) (ids : List StrandId) : Option (Running Pt) :=
  ids.foldlM (fun w s => w.step c env (.strand s)) w

/-- The machines of an execution from its start, and its steps. -/
private def machines (w : Running Pt) : List (Machine Pt) := (w.past.map (·.2)).reverse ++ [w.machine]

private def sources (w : Running Pt) : List StepSource := (w.past.map (·.1)).reverse

private def deliveries (taken : Bool) : List StrandId :=
  if taken then [[4], [3], [3], [4], []] else [[], [], [], []]

/-- What an evaluation must not leave behind. -/
private def rest (m : Machine Pt) :=
  (m.store.acts, m.objects, m.trace.toList, m.shared, m.hostDone, m.ends,
    m.origins.map (fun x => (x.1, x.2.acts, x.2.started, x.2.creations, x.2.sites, x.2.inputs, x.2.hostCalls)),
    m.members, m.endedBindings, m.launches, m.memberWindows)

private def strandView (x : Strand Pt) :=
  (x.id, x.frames.map (fun f => (f.point, f.act, f.dests, f.children, f.origin)), x.holding, x.pending.length,
    x.completed, x.steps)

private def same (a b : Machine Pt) : Bool :=
  a.store.roots == b.store.roots && rest a == rest b && a.strands.map strandView == b.strands.map strandView

/-- One evaluation: what it holds and numbers, and the value of its guard. -/
private def evaluate (c : Script) (env : Env) (taken : Bool) (w : Running Pt) : Option (Running Pt) := do
  let launched ← drive c env w [[], [], []]
  let reader ← launched.machine.strand? []
  guard (reader.holding == [([], 3)] && launched.machine.ended.isNone)
  -- No other statement takes effect on the object meanwhile.
  guard ((launched.step c env (.strand [2])).isNone)
  guard (launched.machine.members == [([3], ⟨[], 4, 0, taken⟩), ([4], ⟨[], 4, 1, taken⟩)] &&
    launched.machine.launches == [(([], 4), (2, 0))])
  let joined ← drive c env launched (deliveries taken)
  let state := joined.machine.store.root? (.state ([], 3))
  guard (state.isSome && joined.machine.store.get? (v ([], 6) "x") == state &&
    joined.machine.store.get? (v ([], 6) "y") == state)
  drive c env joined [[], [], []]

-- Run cleanup through the last pending release, allowing no extra steps
-- once the writer has returned or the execution has ended.
private def drain (c : Script) (env : Env) (w : Running Pt) (s : StrandId) : Running Pt :=
  (List.range 12).foldl (fun u _ => (u.step c env (.strand s)).getD u) w

private def inputs : Inputs := {
  hostOrder := [[], []]
  firstEnd := [[]]
  inputValue := fun _ i => .owned (u8 (Int.ofNat i))
  hostOutcome := fun _ i => .owned (u8 (Int.ofNat i)) }

private def envOf (taken : Bool) : Env := { overlap := fun o i => taken && o == [] && i == 4, inputs }

/-- Every machine before the last, those of an evaluation that was taken back
among them, is free of races. -/
private def quiet (w : Running Pt) : Bool := (machines w).all fun m => !races m.trace

private def schedule (record taken early : Bool) : Option Bool := do
  let c := program 0
  let env := envOf taken
  let counts : Counts := { acts := 6, started := 2, creations := 3, sites := 4, inputs := 5, hostCalls := 6 }
  let start : Running Pt := { machine := (Machine.start c record).setCounts [] counts }
  let begun ← drive c env start [[], [], [], [], [2]]
  let waiting ← if early then do
    let failed ← evaluate c env taken begun
    guard (quiet failed && failed.machine.atFalseGuard c env [])
    guard (failed.machine.shared == 1 && (failed.machine.counts []).acts == 7 &&
      (failed.machine.counts []).started == 5)
    let back ← failed.step c env (.strand [])
    guard (same back.machine begun.machine && sources back == sources begun && back.machine.atStatement [])
    -- It evaluates the guard again only once the state has changed.
    guard ((back.step c env (.strand [])).isNone)
    pure back
  else pure begun
  let written := drain c env waiting [2]
  guard (written.machine.shared == 1 && written.machine.store.root? (.state ([], 3)) == some (.owned (u8 1)))
  let evaluated ← evaluate c env taken written
  guard (!evaluated.machine.atFalseGuard c env [])
  let accepted ← drive c env evaluated [[]]
  guard (accepted.machine.shared == 2)
  let called ← drive c env accepted [[], [], [], []]
  let f ← (called.machine.strand? []).bind (·.frames.head?)
  guard (f.point == (4, 0) && f.act == ([], 7))
  let observed ← drive c env called [[], [], [], []]
  let k := observed.machine.counts []
  guard (k.acts == 8 && k.started == 5 && k.sites == 5 && k.creations == 5 &&
    k.inputs == 6 && k.hostCalls == 7 &&
    observed.machine.store.get? (v ([], 0) "later") == some (.owned (.handle ([], 4))) &&
    observed.machine.store.get? (v ([], 0) "input") == some (.owned (u8 5)) &&
    observed.machine.store.get? (v ([], 0) "time") == some (.owned (u8 6)))
  let ended := drain c env observed []
  let m := ended.machine
  guard (m.ended == some [status 1] && m.record == record && m.hostDone == 2 &&
    m.objects.length == 2 && m.objects.all (fun o => !o.2.live) && quiet ended)
  -- The steps that remain are an execution of the inputs whose shared
  -- effects are the writer's and then the reader's, and of no other order.
  let under := fun (order : List StrandId) =>
    ((sources ended).foldlM (stepAt c { env with inputs := { inputs with sharedOrder := order } }) start.machine).isSome
  return under [[2], []] && !under [[], [2]]

#guard [false, true].all fun record => [false, true].all fun taken => [false, true].all fun early =>
  schedule record taken early == some true

/-- An evaluation keeps every step another strand takes meanwhile: the writer
comes to its statement only after the reader has its members. -/
private def besideOthers (record taken : Bool) : Option Bool := do
  let c := program 0
  let env := envOf taken
  let counts : Counts := { acts := 6, started := 2, creations := 3, sites := 4 }
  let start : Running Pt := { machine := (Machine.start c record).setCounts [] counts }
  let begun ← drive c env start [[], [], [], []]
  let launched ← drive c env begun [[], [], []]
  let met ← drive c env launched [[2]]
  let failed ← drive c env met (deliveries taken ++ [[], [], []])
  let back ← drive c env failed [[]]
  let straight ← drive c env begun [[2]]
  return back.machine.atStatement [2] && same back.machine straight.machine && sources back == sources straight

#guard [false, true].all fun record => [false, true].all fun taken => besideOthers record taken == some true

/-- The records of an execution's arrivals. -/
private def records (w : Running Pt) : Option (ArrivalState Pt) :=
  let joinMap : JoinMap Pt := { terminal := fun p => if p == (2, 4) then some "answer" else none }
  (arrivalRecords joinMap (fun _ => [(2, 2), (2, 3)]) (fun _ => []) (machines w)).getLast?

/-- The evaluation after a false one is a first entry of its activation, though
both have one number: it finds the new state, and no choice or predecessor of
the old one. -/
private def choices (record taken : Bool) : Option Bool := do
  let c := program 0
  let env := envOf taken
  let start : Running Pt := { machine := (Machine.start c record).setCounts [] { acts := 6, started := 2, creations := 3, sites := 4 } }
  let begun ← drive c env start [[], [], [], [], [2]]
  let inside := [[], [], []] ++ deliveries taken ++ [[], []]
  let first ← drive c env begun inside
  let failed ← drive c env first [[]]
  let back ← drive c env failed [[]]
  let written ← drive c env back [[2], [2]]
  let entered ← drive c env written [[], []]
  let second ← drive c env written inside
  let key : StrandId × ActId := ([], ([], 6))
  let caller : StrandId × ActId := ([], ([], 0))
  let member : StrandId × ActId := (if taken then [3] else [], ([3], 0))
  let a ← ArrivalState.get (← records first) key
  let b ← ArrivalState.get (← records entered) key
  let z ← ArrivalState.get (← records second) key
  guard (a.last == (2, 4) && a.took == [("answer", 0)] &&
    b.last == (2, 0) && b.took.isEmpty && b.opened.isEmpty &&
    z.last == (2, 4) && z.took == [("answer", 1)])
  guard (a.entry.root? (.state ([], 3)) == some (.owned (u8 0)) &&
    b.entry.root? (.state ([], 3)) == some (.owned (u8 1)))
  let old ← records back
  guard ((ArrivalState.get old key).isNone && (ArrivalState.get old member).isNone &&
    (ArrivalState.get (← records first) member).isSome && (ArrivalState.get (← records second) member).isSome)
  let prior ← ArrivalState.get (← records begun) caller
  let kept ← ArrivalState.get old caller
  return prior.last == kept.last && prior.took == kept.took && prior.opened == kept.opened

#guard [false, true].all fun record => [false, true].all fun taken => choices record taken == some true

end Probe.GuardSchedules
