import Whitefoot.ReadProgram.RowInputs
import Fixtures.HostReplayDriver

namespace Kernel.HostReplay

open ReadProgram Prelude

/-- The reference itself retains the base, offset and selectors even for an
empty range. The snapshot lists the redirected locations in argument order. -/
structure Argument where
  name : String
  value : Held
  contents : List (Place × Option Held)
  deriving DecidableEq

structure Request (P : Type) where
  point : P
  strand : StrandId
  origin : StrandId
  call : Nat
  fn : HostFn
  args : List Argument
  waits : Bool
  ends : Bool
  destination : Option Place
  targets : List Place
  cancellation : Option (ObjId × Bool) := none
  deriving DecidableEq

/-- Stop the observation at the control which still contains withPassed's
bindings. Never enter the observation target or commit its store. -/
def captureParams (params : RowParams) : RowParams :=
  { params with target := fun caller i => (params.target caller i).map fun t =>
    match t.kind with
    | .host .. => { t with kind := .supplied { fn := t.name, pos := [] } }
    | _ => t }

private def rowRecord (e : RowEvent) : EvKind × Option Held :=
  (e.toEvKind, match e with | .access _ v => v | _ => none)

def request {C P : Type} [Code C P] (b : Built) (c probe : C) (targetName : P → Option String)
    (m : Machine P) (source : StepSource) : Except String (Option (Request P)) := do
  let .strand s := source | return none
  let some st := m.strand? s | return none
  if st.completed || !st.pending.isEmpty then return none
  let .run := st.mode | return none
  let f :: _ := st.frames | return none
  let .ok actual events ctl := execRow st.reach (Code.rowAt c f.point f.act) m.store [] | return none
  let some (fn, values, waits, ends, dest, writes) := (match ctl with
    | .host fn vs waits dest ws _ => some (fn, vs, waits, false, some dest, ws)
    | .endExecution fn vs _ dest => some (fn, vs, true, true, dest, [])
    | _ => none) | return none
  let some decl := b.callable? fn | throw s!"missing declaration {fn}"
  let some boundary := b.boundary? decl | throw s!"missing boundary {fn}"
  if decl.bodied || waits != boundary.waits then throw s!"wrong host target {fn}"
  let .ok store es (.call point bindings destinations _) :=
    execRow st.reach (Code.rowAt probe f.point f.act) m.store [] | throw s!"missing bindings {fn}"
  unless destinations == dest.toList && targetName point == some fn && actual.roots == store.roots && actual.acts == store.acts &&
      events.map rowRecord == es.map rowRecord do throw s!"observation changed row {fn}"
  let params := boundary.params.map fun p => (p.name, p.mode)
  let args ← passArgs params ((bindings.take params.length).map Prod.snd)
  unless boundArgs (referencesOf params) args == bindings do throw s!"wrong bindings {fn}"
  let owned := args.filterMap fun a => match a.2 with | .owned v => some v | _ => none
  unless owned == values do throw s!"wrong owned arguments {fn}"
  let roots := (boundary.row.filter (·.cat == .writes)).map (·.root)
  let targets := roots.flatMap fun x => ((args.lookup x).bind (·.targets)).getD []
  unless ends || targets == writes do throw s!"wrong write targets {fn}"
  let snapshot := args.map fun (name, value) =>
    let places := (value.targets.getD []).map st.reached
    Argument.mk name value (places.map fun p => (p, store.get? p))
  -- A CancelWatch contains a shared read handle. Keep the object and
  -- its current flag in the observation, including on frozen replay.
  let cancellation : Option (ObjId × Bool) ← match snapshot.find? (·.name == "cancel") with
    | none => pure none
    | some arg => do
      let [(_, some (.owned watch))] := arg.contents | throw "missing cancellation watch"
      let some (.handle obj) := watch.at? [0] | throw "missing cancellation state handle"
      let some (.owned state) := store.root? (.state obj) | throw "missing cancellation state"
      let some flag := state.at? [0] | throw "missing cancellation flag"
      unless flag == Owned.bool false || flag == Owned.bool true do throw "invalid cancellation flag"
      pure (some (obj, flag == Owned.bool true))
  return some ⟨f.point, s, st.origin, (m.counts st.origin).hostCalls, fn, snapshot,
    waits, ends, dest.map st.reached, writes.map st.reached, cancellation⟩

end Kernel.HostReplay
