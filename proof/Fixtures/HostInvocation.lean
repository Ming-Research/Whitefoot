import Std.Data.HashSet
import Fixtures.HostIdentities
import Fixtures.HostStorage
import Whitefoot.Prelude.ReaderCode
import Cases

namespace Kernel.HostReplay
open ReadProgram Prelude

/-- The caller supplies the same reading and link operation used for its
source judgments. No expectation crosses this boundary. -/
structure Invocation where
  id : String
  built : Built
  prepare : Inputs → Except String LinkedSites
  arrange : Conformance.Arrangement
  storage : StorageSetting := {}

/-- Linking and every step use the same map inputs. -/
def Invocation.inputs (inv : Invocation) (order : List StrandId := []) : Inputs :=
  { maps := inv.storage.maps, hostOrder := order }

structure InputValue where
  value : Owned
  identities : Identities := []

def pack (xs : List Owned) (tag : Nat := 0) :=
  Owned.agg false tag (Parts.ofList (xs.map some))

def processEntry (inv : Invocation) (drivers pid : Nat) : Except String (List (String × InputValue)) := do
  let h := pack []
  let v := pack [h, .int 64 false drivers, pack [h, h], h, h, h, h, h, h, h, h,
    pack [h] 1, pack [.int 64 false pid] 1, h]
  let some decl := inv.built.callable? inv.built.source.entryPt.fn | throw "missing entry"
  if decl.params.isEmpty then return []
  let [(name, .owned ty)] := decl.params | throw "expected one owned argument"
  let tc := executionCells inv.built.inv {}
  let fields ← requiredLeaves tc ty v
  let ids := fields.zipIdx.map fun (leaf, i) =>
    Identity.mk (.argument name) leaf i (some (.resource i))
  return [(name, ⟨v, ids⟩)]

structure Answer where
  origin : StrandId
  call : Nat
  result : InputValue
  writes : List InputValue := []

structure Frozen where
  id : String
  reading : Modules.Program
  arrange : Conformance.Arrangement
  storage : StorageSetting
  entry : List (String × InputValue)
  schedule : Array StepSource
  answers : Array Answer
  counted : Array Counted
  order : List StrandId
  observed : Observed SourcePt
  exit : UInt8
  steps : Nat
  repeated : Nat

/-- Only generation has a provider. A waiting request starts once and can
be polled while other contexts make progress. -/
structure Provider where
  submit : Request SourcePt → IO Unit
  receive : Request SourcePt → Bool → IO (Option Answer)
  update : Store → IO Unit := fun _ => pure ()
  waitReady : IO Unit := pure ()

private def unpackInput (tc : TypeCells Ty) (ids : Identities) (site : DeliverySite)
    (ty : Ty) (v : InputValue) :=
  restoreTyped tc ids site ty v.value v.identities

private def starts (b : Built) (tc : TypeCells Ty) (c : LinkedSites)
    (args : List (String × InputValue)) : Except String (Tracking SourcePt × Identities) := do
  let some decl := b.callable? (Code.entry c).fn | throw "missing entry declaration"
  unless decl.params.map Prod.fst == args.map Prod.fst do throw "entry arguments"
  let mut ids := []
  let mut labelledArgs := #[]
  for (name, input) in args, (_, mt) in decl.params do
    let some ty := mt.ownedTy? | throw "entry needs caller storage"
    let (value, next) ← unpackInput tc ids (.argument name) ty input
    ids := next
    labelledArgs := labelledArgs.push (name, Held.owned value)
  let start := startWith c { args := args.map fun (n, v) => (n, .owned v.value) }
  let marked := if ids.isEmpty then none else some (startWith c { args := labelledArgs.toList })
  return (← Tracking.beginRun start marked, ids)

/-- Rows binds multiple host results from the fields of one aggregate.
Check every declared result before restoring identities at their field paths. -/
private def unpackResults (tc : TypeCells Ty) (ids : Identities) (site : DeliverySite)
    (types : List Ty) (input : InputValue) : Except String (Owned × Identities) := do
  match types with
  | [] => throw "missing host result declaration"
  | [ty] => unpackInput tc ids site ty input
  | _ =>
    let .agg false 0 parts := input.value | throw "expected host result list"
    let values := parts.toList
    unless values.length == types.length do throw "host result count"
    let mut required : Array Leaf := #[]
    for ty in types, field in values, i in [:types.length] do
      let some v := field | throw "missing host result field"
      for leaf in (← requiredLeaves tc ty v) do
        required := required.push { leaf with path := i :: leaf.path }
    restore ids site input.value required.toList input.identities

/-- Sharing gives a new factory value that spends the same handle credits. -/
def factoryGroup (ids : Identities) (r : Request SourcePt) : Except String Nat := do
  let some arg := r.args.find? (·.name == "factory") | throw "missing factory"
  let [(_, some (.owned v))] := arg.contents | throw "missing factory reference"
  let some id := label? v | throw "missing factory identity"
  let some old := ids.find? (fun x => x.id == id && x.definition.isSome) | throw "unknown factory"
  unless old.leaf.typeName == "std::io::HandleFactory" do throw "wrong factory type"
  let some (.resource group) := old.definition | throw "missing factory budget"
  return group

private def decode (b : Built) (tc : TypeCells Ty) (ids : Identities)
    (r : Request SourcePt) (a : Answer) : Except String (Reply × Identities) := do
  unless r.origin == a.origin && r.call == a.call do throw "wrong reply key"
  let some decl := b.callable? r.fn | throw "missing declaration"
  let some bd := b.boundary? decl | throw "missing boundary"
  let (v, initial) ← unpackResults tc ids (.result r.origin r.call) bd.results a.result
  if let .decl m "factory_share" := decl.inst.fn then
    if m.pkg == b.parts.raw.stdRoot && m.path == ["io"] then
      let [shared] := a.result.identities | throw "missing shared factory"
      let some (.resource group) := shared.definition | throw "missing shared budget"
      unless group == (← factoryGroup ids r) do throw "factory budget mismatch"
  let mut types := #[]
  for effect in bd.row do
    if effect.cat == .writes then
      let some p := bd.params.find? (·.name == effect.root) | throw "write parameter"
      let some arg := r.args.find? (·.name == effect.root) | throw "write argument"
      let elem := match p.type with | .run _ e => e | t => t
      for _ in arg.contents do types := types.push elem
  unless types.size == r.targets.length && a.writes.length ≤ types.size do throw "write count"
  let mut table := initial
  let mut ws := #[]
  for w in a.writes, t in types, i in [:a.writes.length] do
    let (value, next) ← unpackInput tc table (.write r.origin r.call i) t w
    table := next
    ws := ws.push (Held.owned value)
  return (⟨a.origin, a.call, .owned v, ws.toList⟩, table)

private def checked {α : Type} (id : String) (x : Except String α) : IO α :=
  match x with
  | .ok v => pure v
  | .error why => throw (IO.userError s!"{id}: {why}")

private def reported (ids : Identities) (result : List Held) : Except String UInt8 :=
  match result with
  | [.owned .unit] => pure 0
  | _ => statusCode ids result

private def sources (values : List Held) : List Nat :=
  values.filterMap fun v => match v with
    | .owned value => label? value
    | _ => none

private def argumentSources (r : Request SourcePt) : List Nat :=
  sources (r.args.flatMap fun arg => arg.value :: arg.contents.filterMap Prod.snd)

inductive Mode where
  | generate (provider : Provider)
  | replay (record : Frozen)

/-- Commit only selected steps. The order of the supplied host effects
is checked even when the interpreter itself would admit a shorter list. -/
def executePrepared (inv : Invocation) (c : LinkedSites) (entry : List (String × InputValue)) (mode : Mode)
    (limit : Nat) (inputs : Inputs) : IO Frozen := do
  let id := inv.id
  let b := inv.built
  if let .replay f := mode then
    unless f.id == id && f.reading == b.parts.raw && f.arrange == inv.arrange &&
        f.storage == inv.storage do
      throw (IO.userError s!"{id}: invocation mismatch")
  let base := c.sites.base
  let probe := { c with sites := { c.sites with base := { base with params := captureParams base.params } } }
  let tc := executionCells b.inv inputs
  let (initial, initialIds) ← checked id (starts b tc c entry)
  let mut t := initial
  let mut ids := initialIds
  let mut schedule : Array StepSource := #[]
  let mut answers : Array Answer := #[]
  let mut calls : Array (Request SourcePt) := #[]
  let mut replies : Array Reply := #[]
  let mut pending : List (Request SourcePt) := []
  let mut taken : Array Counted := #[]
  let accounts := readsStorage b
  let mut objects : List (ObjId × Ty) := []
  let saved := match mode with | .generate _ => none | .replay f => some f
  for i in [:limit] do
    if t.actual.ended.isSome then break
    let mut ready : Option StepSource := none
    let mut response : Option Answer := none
    match mode with
    | .replay f => ready := f.schedule[i]?
    | .generate provider =>
      provider.update t.actual.store
      for st in t.actual.strands do
        let src := StepSource.strand st.id
        if (delivery c t.actual src).isSome || (stepAt c { inputs } t.actual src).isSome then
          ready := some src
          break
      if ready.isNone && !pending.isEmpty then
        provider.waitReady
        for r in pending do
          if let some a ← provider.receive r false then
            response := some a
            ready := some (.host r.strand)
            break
    let some source := ready | do
      let points := t.actual.strands.map fun st => (st.id, st.frames.head?.map (·.point))
      let reasons := stopsOf c { inputs } t.actual
      throw (IO.userError s!"{id}: stopped at step {i}, {reprStr points}, {reprStr reasons}")
    let read := request b c probe (fun p => some p.fn)
    let call ← checked id (read t.current source)
    if t.auxiliary.isSome then
      let actual ← checked id (read t.actual source)
      unless actual == call.map (fun r => { r with args := r.args.map eraseArgument }) do
        throw (IO.userError s!"{id}: request projection at {i}")
    if let some r := call then
      match mode with
      | .replay f =>
        let recorded := f.observed.calls[calls.size]?
        unless recorded == some r do
          let context := s!"{id}: request mismatch {r.origin} call {r.call} at {reprStr r.point}"
          let some prior := recorded | throw (IO.userError s!"{context}, missing observation")
          let actual := argumentSources r
          let expected := argumentSources prior
          if actual != expected then
            throw (IO.userError s!"{context}, sources actual {actual}, recorded {expected}")
          throw (IO.userError context)
      | .generate p =>
        unless r.ends do
          match ← checked id (storageReading b c tc inv.storage t.actual objects r.fn) with
          | none => p.submit r
          | some _ => pure ()
      calls := calls.push r
      if !r.ends then pending := r :: pending
    let mut values := []
    if let some d := delivery c t.actual source then
      let key := fun (r : Request SourcePt) => r.origin == d.origin && r.call == d.call
      let some r := pending.find? key | throw (IO.userError s!"{id}: no request at {i}")
      unless d.targets == r.targets do throw (IO.userError s!"{id}: write targets at {i}")
      let reading ← checked id (storageReading b c tc inv.storage t.actual objects r.fn)
      let answer ← match mode, reading with
        | .replay f, _ => pure f.answers[answers.size]?
        | .generate _, some n => pure (some ⟨r.origin, r.call, ⟨.int 64 false n, []⟩, []⟩)
        | .generate p, none => if r.waits then pure response else p.receive r true
      let context := s!"{id} {r.origin} call {r.call} at {reprStr r.point}"
      let some a := answer | throw (IO.userError s!"{context}: missing reply")
      if let some n := reading then
        unless a.result.value == .int 64 false n do
          throw (IO.userError s!"{context}: storage reading mismatch, actual {n}")
      let (v, next) ← checked context (decode b tc ids r a)
      ids := next
      values := [v]
      replies := replies.push v
      answers := answers.push a
      pending := pending.filter (fun r => !key r)
    if let some n ← checked id (counted c inputs.maps inv.storage t.actual source) then
      if let .replay f := mode then
        unless f.counted[taken.size]? == some n do
          throw (IO.userError s!"{id}: counted input mismatch at {i}, actual {n.value}")
      taken := taken.push n
    let inputs := { inputs with inputValue := countedValue taken }
    let plain := values.map Reply.erase
    t ← checked id (t.advance c source (environment inputs plain) (environment inputs values) (plain != values))
    if accounts then objects := noteObjects b c tc inv.storage t.actual objects
    schedule := schedule.push source
  let some result := t.current.ended | throw (IO.userError s!"{id}: unfinished after {t.steps} steps")
  let order := (history t.actual.trace).map (·.origin)
  let obs : Observed SourcePt := ⟨calls.toList, result, t.current.endedByHost⟩
  if let some f := saved then
    unless order == f.order && schedule == f.schedule && answers.size == f.answers.size &&
        taken.size == f.counted.size &&
        calls.size == f.observed.calls.length do throw (IO.userError s!"{id}: unconsumed history")
    unless obs.byHost == f.observed.byHost do throw (IO.userError s!"{id}: end mismatch")
    unless obs.returned == f.observed.returned do
      let actual := sources obs.returned
      let recorded := sources f.observed.returned
      throw (IO.userError s!"{id}: returned source mismatch, actual {actual}, recorded {recorded}")
  let _ ← checked id ((finish t.actual order (replies.toList.map Reply.erase)).mapError reprStr)
  let _ ← checked id ((finish t.current order replies.toList).mapError reprStr)
  let code ← checked id (reported ids result)
  if let some f := saved then
    unless f.steps == t.steps && f.repeated == t.repeated do
      throw (IO.userError s!"{id}: tracking counts")
    unless code == f.exit do throw (IO.userError s!"{id}: reported exit mismatch")
  return ⟨id, b.parts.raw, inv.arrange, inv.storage, entry, schedule, answers, taken, order, obs, code, t.steps, t.repeated⟩

def execute (inv : Invocation) (entry : List (String × InputValue)) (mode : Mode)
    (limit : Nat) (order : List StrandId := []) : IO Frozen := do
  let inputs := inv.inputs order
  let c ← checked inv.id (inv.prepare inputs)
  executePrepared inv c entry mode limit inputs

def verify (inv : Invocation) (record : Frozen) : IO Frozen :=
  execute inv record.entry (.replay record) record.steps record.order

/-- Only the final comparison takes a verdict. -/
def compareExit (id : String) (expected : Int) (result : Frozen) : Except String Unit := do
  unless result.id == id do throw s!"{id}: wrong case {result.id}"
  unless expected == Int.ofNat result.exit.toNat do
    throw s!"{id}: expected exit {expected}, got {result.exit}"

/-- Both lists must be unique, including the manifest side. -/
def coverage (cases : List Conformance.Case) (results : List String) : Except String Unit := do
  let mut ids : Std.HashSet String := {}
  for c in cases do
    if c.kind == "run" then
      if ids.contains c.id then throw s!"duplicate run case {c.id}"
      ids := ids.insert c.id
  let mut seen : Std.HashSet String := {}
  for id in results do
    if seen.contains id then throw s!"duplicate result {id}"
    unless ids.contains id do throw s!"unexpected result {id}"
    seen := seen.insert id
  for c in cases do
    if c.kind == "run" && !seen.contains c.id then throw s!"missing result {c.id}"

end Kernel.HostReplay
