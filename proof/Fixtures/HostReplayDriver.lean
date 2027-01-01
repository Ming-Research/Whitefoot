import Whitefoot.Host

/-! Consume finite replies at the steps that use them. The machine takes
total input functions and permits a partial order. A saved run has to give
all its inputs, including an explicit reply for a unit result. -/

namespace Kernel.HostReplay

structure Reply where
  origin : StrandId
  call : Nat
  outcome : Held
  writes : List Held
  deriving DecidableEq

structure Delivery where
  origin : StrandId
  call : Nat
  targets : List Place

variable {C P : Type} [Code C P]

/-- Waiting results enter at production. A nonwaiting call asks for its
result in the row itself, before there can be a hostNow event. -/
def delivery (c : C) (m : Machine P) (source : StepSource) : Option Delivery := do
  let st ← m.strand? source.concerns
  match source with
  | .terminate => none
  | .host _ =>
    let .host k _ writes _ none := st.mode | none
    return ⟨st.origin, k, writes.map st.reached⟩
  | .strand _ =>
    guard st.pending.isEmpty
    let .run := st.mode | none
    let f ← st.frames.head?
    let .ok _ _ (.host _ _ false _ writes _) :=
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] | none
    return ⟨st.origin, (m.counts st.origin).hostCalls, writes.map st.reached⟩

inductive Failure where
  | missing (origin : StrandId) (call : Nat)
  | wrongOrigin (expected actual : StrandId)
  | wrongCall (expected actual : Nat)
  | excessWrites (count limit : Nat)
  | stopped (source : StepSource)
  | extraReplies
  | unfinished
  | afterEnd
  | consumption
  | order
  | history
  deriving DecidableEq, Repr

def Delivery.check (d : Delivery) (replies : List Reply) : Except Failure Reply := do
  let r :: _ := replies | throw (.missing d.origin d.call)
  if r.origin != d.origin then throw (.wrongOrigin d.origin r.origin)
  if r.call != d.call then throw (.wrongCall d.call r.call)
  if r.writes.length > d.targets.length then throw (.excessWrites r.writes.length d.targets.length)
  return r

def consumed (events : List Event) : List Reply :=
  events.filterMap fun e => match e.kind with
    | .hostNow _ _ k v ws _ | .hostProduce k v ws => some ⟨e.origin, k, v, ws⟩
    | _ => none

def finish (m : Machine P) (order : List StrandId) (replies : List Reply) : Except Failure Unit := do
  if m.ended.isNone then throw .unfinished
  let es := Kernel.history m.trace
  unless wellFormedFrom [] [] [] false es do throw .history
  unless es.map (·.origin) == order && m.hostDone == order.length do throw .order
  unless consumed es == replies do throw .consumption

def environment (inputs : Inputs) (replies : List Reply) : Env :=
  let lookup := fun o k => replies.find? fun r => r.origin == o && r.call == k
  { inputs := { inputs with
    hostOutcome := fun o k => ((lookup o k).map (·.outcome)).getD (.owned .unit)
    hostWrites := fun o k => ((lookup o k).map (·.writes)).getD [] } }

/-- The same input functions apply throughout replay. Check the next key
before each lookup and compare the committed events with the full list. -/
def replay (c : C) (start : Machine P) (inputs : Inputs) (schedule : List StepSource)
    (replies : List Reply) : Except Failure (Machine P) := do
  let env := environment inputs replies
  let mut m := start
  let mut remaining := replies
  for source in schedule do
    if m.ended.isSome then throw .afterEnd
    if let some d := delivery c m source then
      let _ ← d.check remaining
      remaining := remaining.tail
    let some next := stepAt c env m source | throw (.stopped source)
    m := next
  unless remaining.isEmpty do throw .extraReplies
  finish m inputs.hostOrder replies
  return m

end Kernel.HostReplay
