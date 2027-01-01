import Fixtures.HostRequests

namespace Kernel.HostReplay

/-- Only the auxiliary machine receives these leaves. A zero-width integer
cannot be a Whitefoot scalar. Unlike a tag number it cannot coincide with
an ordinary enum variant, even inside an untyped store snapshot. -/
def labelled (id : Nat) : Owned := .agg false 0 (.full (.int 0 false id) .nil)

def label? : Owned → Option Nat
  | .agg false 0 (.full (.int 0 false n) .nil) => some n.toNat
  | _ => none

mutual
def eraseValue : Owned → Owned
  | .agg h t ps =>
    match label? (.agg h t ps) with
    | some _ => .agg false 0 .nil
    | none => .agg h t (eraseParts ps)
  | .keyed cells => .keyed (eraseCells cells)
  | v => v

def eraseParts : Parts → Parts
  | .nil => .nil
  | .vacant ps => .vacant (eraseParts ps)
  | .full v ps => .full (eraseValue v) (eraseParts ps)

def eraseCells : Sparse → Sparse
  | .nil b => .nil b
  | .cell g ps r => .cell g (eraseParts ps) (eraseCells r)
end

def eraseHeld : Held → Held
  | .owned v => .owned (eraseValue v)
  | h => h

def eraseEvent (e : Event) : Event :=
  { e with kind := match e.kind with
    | .hostCall f vs k => .hostCall f (vs.map eraseValue) k
    | .hostNow f vs k v ws xs => .hostNow f (vs.map eraseValue) k (eraseHeld v) (ws.map eraseHeld) xs
    | .hostProduce k v ws => .hostProduce k (eraseHeld v) (ws.map eraseHeld)
    | .hostTermination v => .hostTermination (eraseHeld v)
    | k => k }

def eraseArgument (a : Argument) : Argument :=
  { a with value := eraseHeld a.value
           contents := a.contents.map fun (p, v) => (p, v.map eraseHeld) }

structure Tracking (P : Type) where
  actual : Machine P
  auxiliary : Option (Machine P)
  steps : Nat := 0
  repeated : Nat := 0

namespace Tracking

variable {P : Type} [DecidableEq P]

def current (t : Tracking P) := t.auxiliary.getD t.actual

/-- Compare the queue entries in order. Release walks and other functions
come from the shared code. Their effects are compared when executed. -/
private def samePending : Pending → Pending → Bool
  | .release p _, .release q _ => p == q
  | .endOfLife o p, .endOfLife u q => o == u && p == q
  | .drop a, .drop b => a == b
  | _, _ => false

private def sameList {α : Type} (test : α → α → Bool) (xs ys : List α) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun (x, y) => test x y

private def sameCell (a b : Cell) : Bool :=
  a.cell == b.cell && a.elements.map Elements.steps == b.elements.map Elements.steps &&
    match a.family, b.family with
    | .op x _, .op y _ | .mark x, .mark y => x == eraseValue y
    | _, _ => false

private def sameMode : Kernel.Mode P → Kernel.Mode P → Bool
  | .run, .run => true
  | .joining xs cs p, .joining ys ds q => xs == ys && p == q && sameList sameCell cs ds
  | .host k d xs p v, .host l e ys q w =>
    k == l && d == e && xs == ys && p == q && v == w.map eraseHeld
  | .atomic o h xs p, .atomic u g ys q =>
    o == u && p == q && h.readOnly == g.readOnly && h.words == g.words && h.beside == g.beside &&
    xs == ys.map (fun (v, n) => (eraseHeld v, n))
  | _, _ => false

private def sameStrand (a b : Strand P) : Bool :=
  let frame := fun (f : Frame P) => (f.point, f.act, f.dests, f.children, f.origin)
  let redirect := fun (s : Strand P) => s.redirect.map fun (c, p) => (c.toPlace, c.elements.map Elements.steps, p)
  a.id == b.id && a.completed == b.completed && a.steps == b.steps &&
  a.frames.map frame == b.frames.map frame && sameMode a.mode b.mode &&
  sameList samePending a.pending b.pending && a.holding == b.holding && a.readOnly == b.readOnly &&
  a.member == b.member && a.starter == b.starter && redirect a == redirect b &&
  a.within == b.within && a.withinReadOnly == b.withinReadOnly && a.windows == b.windows &&
  a.resultTo == b.resultTo && a.result == b.result.map eraseHeld &&
  a.resultRelease.isSome == b.resultRelease.isSome

private def counts (m : Machine P) :=
  m.origins.map fun (o, c) => (o, c.acts, c.started, c.creations, c.inputs, c.hostCalls, c.sites)

def agrees (a b : Machine P) (fromIndex : Nat) : Bool :=
  a.hostDone == b.hostDone && a.shared == b.shared && a.ends == b.ends &&
  a.endedByHost == b.endedByHost && a.ended == b.ended.map (·.map eraseHeld) &&
  a.objects == b.objects && sameList sameStrand a.strands b.strands &&
  a.record == b.record && counts a == counts b && a.members == b.members &&
  a.endedBindings == b.endedBindings && a.launches == b.launches &&
  a.memberWindows == b.memberWindows && a.walks.map Prod.fst == b.walks.map Prod.fst &&
  a.store.acts == b.store.acts &&
  a.store.roots == b.store.roots.map (fun (r, h) => (r, eraseHeld h)) &&
  a.trace.size == b.trace.size &&
  a.trace.extract fromIndex a.trace.size == (b.trace.extract fromIndex b.trace.size).map eraseEvent

def beginRun (m : Machine P) (marked : Option (Machine P)) : Except String (Tracking P) := do
  if let some b := marked then
    unless agrees m b 0 do throw "entry projection"
  return ⟨m, marked, 0, 0⟩

/-- The first labelled delivery forks the state *before* its step. Both
environments contain only values, so neither step performs external I/O. -/
def advance {C : Type} [Code C P] (t : Tracking P) (c : C) (src : StepSource)
    (plain marked : Env) (introduces : Bool) : Except String (Tracking P) := do
  if t.actual.ended.isSome then throw "step after end"
  let some a := stepAt c plain t.actual src | throw s!"stopped at {t.steps} {reprStr src}"
  if !introduces && t.auxiliary.isNone then
    return { t with actual := a, steps := t.steps + 1 }
  let some b := stepAt c marked t.current src | throw s!"auxiliary stopped at {t.steps}"
  unless agrees a b t.actual.trace.size do throw s!"projection at {t.steps}"
  return ⟨a, some b, t.steps + 1, t.repeated + 1⟩

end Tracking
end Kernel.HostReplay

namespace Kernel.HostReplay

structure Observed (P : Type) where
  calls : List (Request P)
  returned : List Held
  byHost : Bool
  deriving DecidableEq

def Reply.erase (r : Reply) : Reply :=
  { r with outcome := eraseHeld r.outcome, writes := r.writes.map eraseHeld }

structure Recorded (P : Type) where
  observed : Observed P
  steps : Nat
  repeated : Nat

/-- Reconstruct the observed requests from the selected rows before using
each reply. Observations can only reject a run, never supply values. -/
def traceRun {C P : Type} [DecidableEq P] [Code C P] (b : ReadProgram.Built)
    (c probe : C) (targetName : P → Option String) (start : Machine P)
    (markedStart : Option (Machine P)) (inputs : Inputs) (schedule : List StepSource)
    (replies : List Reply) (expected : Option (Observed P)) : Except String (Recorded P) := do
  let plainReplies := replies.map Reply.erase
  let termination := inputs.termination.map fun (n, h) => (n, eraseHeld h)
  let plain := environment { inputs with termination } plainReplies
  let marked := environment inputs replies
  let mut t ← Tracking.beginRun start markedStart
  let mut remaining := replies
  let mut calls : Array (Request P) := #[]
  for source in schedule do
    let r ← request b c probe targetName t.current source
    if t.auxiliary.isSome then
      let original ← request b c probe targetName t.actual source
      unless original == r.map (fun x => { x with args := x.args.map eraseArgument }) do
        throw s!"request projection at {t.steps}"
    if let some call := r then
      if let some saved := expected then
        unless saved.calls[calls.size]? == some call do
          throw s!"request mismatch at {call.origin} call {call.call}"
      calls := calls.push call
    let mut introduces := false
    if let some d := delivery c t.actual source then
      let reply ← (d.check remaining).mapError reprStr
      introduces := reply != reply.erase
      remaining := remaining.tail
    if source == .terminate then introduces := inputs.termination != plain.inputs.termination
    t ← t.advance c source plain marked introduces
  unless remaining.isEmpty do throw "unused replies"
  let _ ← (finish t.actual inputs.hostOrder plainReplies).mapError reprStr
  let _ ← (finish t.current inputs.hostOrder replies).mapError reprStr
  let some result := t.current.ended | throw "unfinished"
  let observed : Observed P := ⟨calls.toList, result, t.current.endedByHost⟩
  if let some saved := expected then
    unless saved.calls.length == calls.size do throw "unused requests"
    unless saved.byHost == observed.byHost do throw "end mismatch"
    unless saved.returned == result do throw "returned source mismatch"
  return ⟨observed, t.steps, t.repeated⟩

end Kernel.HostReplay
