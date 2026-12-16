import Whitefoot.TypeProof.Sources

/-! # The consumers of FN-6 and MOD-17

The two queues have different elements and different bounds. No
conclusion about one queue depends on a budget for the other.
-/

namespace Kernel
namespace L3
open Modules (Program Params DeclRef Inst Rejection BoundUnit)

def Successors (enc : Encoding) (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) : Prop :=
  ∀ i, Reachable pr l3 p r i → ∀ j,
    j ∈ Modules.succsOf pr (p.typed pr l3) (enc.pack i) ↔
      ∃ dst, Calls pr l3 p i dst ∧ j = enc.pack dst

/-- Success covers the written applications even if the collector omitted
a slot. An open expression must evaluate in the receiver's integer range. -/
def ConstSuccess (sc : NameScope) (ρ : List CArg) : Prop :=
  ∀ src σ, ConstContext sc ρ src σ →
    ∀ slot ty, WrittenConst src slot ty →
      let site := slot.sites.instanceSite.getD slot.sites.argument
      ∃ a, elabConst slot.source slot.point site slot.value = .ok a ∧
        (a.closed = false → ∃ v bits signed,
          evalConstArg (some ty) (constNameInt slot.source slot.point site) (a.subst σ) = some (.ok v) ∧
          ty.intRange? = some (bits, signed) ∧ inRange bits signed v = true)

/-- Each failure must reach the report even when another argument fails.
Use the source expression's free parameters to identify instance checks. -/
def CheckedConsts (sc : NameScope) (ρ : List CArg) : Prop :=
  (constQuestions sc ρ = [] → ConstSuccess sc ρ) ∧
  ∀ bad, bad ∈ constQuestions sc ρ ↔
    ∃ src σ slot ty a fault, ConstContext sc ρ src σ ∧ WrittenConst src slot ty ∧
      let site := slot.sites.instanceSite.getD slot.sites.argument
      elabConst slot.source slot.point site slot.value = .ok a ∧ a.closed = false ∧
      evalConstArg (some ty) (constNameInt slot.source slot.point site) (a.subst σ) = some (.error fault) ∧
      bad = condRej "CONST-1" 4 site (slot.value.spelling :: fault.payload)

def questionsAt (sc : NameScope) (inv : Inventory) (i : Instance) : List Rejection :=
  let ρ := constants i.args
  let cs := if ρ.all CArg.isValue then constQuestions sc ρ else []
  let places := functionQuestions (typeDecl sc inv).2 (some (typeParts i.args, ρ))
  cs ++ placementReports inv places

def CheckedAt (enc : Encoding) (pr : Params) (l3 : L3Params) (p : Program) (i : Instance) : Prop :=
  let inv := Inventory.ofProgram pr l3 p
  let key := enc.pack i
  let errors := chapter6InstanceCheck pr l3 (p.typed pr l3) key
  (instanceScope pr l3 p i.fn = none → errors = []) ∧
  ∀ sc, instanceScope pr l3 p i.fn = some sc →
    instanceArgs inv (typeBinders sc.d.header.generics).length key.tys =
      some (typeParts i.args, constants i.args) ∧
    errors = questionsAt sc inv i ∧
    ((constants i.args).all CArg.isValue = true → CheckedConsts sc (constants i.args))

/-- Assign the visits of one entry by the index of their requesting
function in the breadth-first traversal. -/
abbrev NominalVisits :=
  Params → L3Params → Program → List (Inst × Option Nat) → Array (List NominalDemand)

def visitKeys (visits : List (Nat × NominalDemand)) : List Argument :=
  visits.map fun v => v.2.term

def nominalQuestions (inv : Inventory) (fn : DeclRef) (d : NominalDemand) : List Rejection :=
  (nominalFaults inv d).map fun bad =>
    { bad with payload := bad.payload ++ [d.scope.m.text, d.scope.d.name, fn.text, reprStr d.request] }

private def requestingCall (pr : Params) (typed : Program)
    (vs : List (Inst × Option Nat)) (k : Nat) : Option (DeclRef × Modules.Site) := do
  let (callee, parent) ← vs[k]?
  let j ← parent
  let (caller, _) ← vs[j]?
  (Modules.callsOf pr typed caller).findSome? fun
    | .inst i site => if i == callee then some (caller.fn, site) else none
    | _ => none

/-- The selected closure determines the requests. Hide the graph's entry
list from the schedule, then check each request in its original program
so the declaration scope is the one used by Requested. -/
def entryChecks (visit : NominalVisits) (pr : Params) (l3 : L3Params) (p : Program) :
    Modules.InstanceChecks NominalDemand :=
  let inv := Inventory.ofProgram pr l3 p
  { schedule := fun _ vs =>
      (visit pr l3 (Modules.withEntries p []) vs).map fun ds =>
        ds.map fun d => { d with scope := { d.scope with p := p } }
    inspect := fun typed vs k i task =>
      let faults := match task with
        | none => chapter6InstanceCheck pr l3 typed i
        | some d => nominalQuestions inv i.fn d
      faults.map fun bad =>
        match requestingCall pr typed vs k with
        | none => bad
        | some (caller, site) => { bad with payload := bad.payload ++ [caller.text, reprStr site] } }

def inspectedNominals (run : Modules.EntryRun NominalDemand) : List (Nat × NominalDemand) :=
  (Modules.indexed run.checked).flatMap fun (k, row) => row.2.map fun x => (k, x.1)

/-- Check coverage on the rows L13 inspected, independently of the
encoding used to identify their callers. The keys are compared up to
`Argument.erase`, as the instance key is: a nominal check reads the type
and const arguments alone (`nominalFaults`). -/
def CheckedNominals (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef)
    (run : Modules.EntryRun NominalDemand) : Prop :=
  let visits := inspectedNominals run
  let keys := (visitKeys visits).map Argument.erase
  keys.Nodup ∧ (∀ key, key ∈ keys ↔ ∃ needed, Needed pr l3 p r needed ∧ key = needed.erase) ∧
  ∀ k d, (k, d) ∈ visits →
    (∀ enc, EncodingFaithful enc → ViewOf enc pr l3 p →
      ∃ i, (run.functions[k]?).map Prod.fst = some (enc.pack i) ∧
        Reachable pr l3 p r i ∧ Requested pr l3 p i d) ∧
    fullArgument d.scope [] d.term = true ∧
    CheckedConsts d.scope (constants d.args)

/-- The scope contains the program and fuel. Compare the instance,
request site and individual results independently of those fields. -/
def inspectionTrace (run : Modules.EntryRun NominalDemand) :=
  run.checked.map fun row =>
    (row.1, row.2.map fun (d, reports) => (d.term, d.request, reports))

/-- MOD-9 compares the runs made with separately constructed checks.
The function and parent at each index identify the requesting path,
including for visits whose inspections produced no report. -/
def EntryChecksIndependent (visit : NominalVisits) (pr : Params) (l3 : L3Params)
    (p : Program) : Prop :=
  ∀ es (e : Modules.EntryDecl),
    let q := Modules.withEntries p es
    GraphForms p → GraphForms q →
    let run (src : Program) :=
      let typed := src.typed pr l3
      Modules.runEntry pr (entryChecks visit pr l3 src) typed (Modules.entryFunction typed.ownRoot e)
    let a := run p
    let b := run q
    a.functions = b.functions ∧ inspectionTrace a = inspectionTrace b ∧ a.reports = b.reports

/-- Keep the template's diagnostic and identify a requesting call for
each non-root failure. The parent is the first caller in the breadth-first
order. A function merely supplied as an argument cannot be a parent. -/
def ReportedAt (pr : Params) (l3 : L3Params) (p : Program)
    (vs : List (Inst × Option Nat)) (k : Nat) (bad report : Rejection) : Prop :=
  report.rule = bad.rule ∧ report.site = bad.site ∧ report.repair = bad.repair ∧
  ((k = 0 ∧ report = bad) ∨
    ∃ j caller callee site, j < k ∧ vs[k]? = some (callee, some j) ∧
      (vs[j]?).map Prod.fst = some caller ∧
      Modules.CallStep.inst callee site ∈ Modules.callsOf pr (p.typed pr l3) caller ∧
      report.payload = bad.payload ++ [caller.fn.text, reprStr site])

def ReportsFor (pr : Params) (l3 : L3Params) (p : Program) (vs : List (Inst × Option Nat))
    (k : Nat) (failures reports : List Rejection) : Prop :=
  reports.length = failures.length ∧
    ∀ (j : Nat) bad, failures[j]? = some bad →
      ∃ report, reports[j]? = some report ∧ ReportedAt pr l3 p vs k bad report

def CheckedReports (pr : Params) (l3 : L3Params) (p : Program)
    (run : Modules.EntryRun NominalDemand) : Prop :=
  let inv := Inventory.ofProgram pr l3 p
  run.checked.length = run.functions.length ∧
    ∀ (k : Nat) i parent, run.functions[k]? = some (i, parent) →
      ∃ fs visits, run.checked[k]? = some (fs, visits) ∧
        ReportsFor pr l3 p run.functions k (chapter6InstanceCheck pr l3 (p.typed pr l3) i) fs ∧
        ∀ d rs, (d, rs) ∈ visits →
          ReportsFor pr l3 p run.functions k (nominalQuestions inv i.fn d) rs

/-- First-discovery order with the calling index recorded at insertion.
Replaying a prefix only asks for the written successors of its last call. -/
def BreadthFirst (next : Inst → List Inst) (r : DeclRef) (vs : List (Inst × Option Nat)) : Prop :=
  vs.head? = some (⟨r, [], []⟩, none) ∧
  (vs.map Prod.fst).Nodup ∧
  (∀ (k : Nat) i parent, vs[k]? = some (i, some parent) →
    parent < k ∧ ∃ j, (vs[parent]?).map Prod.fst = some j ∧ i ∈ next j ∧
      ∀ h x, h < parent → (vs[h]?).map Prod.fst = some x → i ∉ next x) ∧
  vs.drop 1 = (Modules.indexed vs).flatMap fun (k, v) =>
    let earlier := (vs.take k).flatMap fun pair => next pair.1
    ((next v.1).filter fun i => i != (⟨r, [], []⟩ : Inst) && !earlier.contains i).map fun i => (i, some k)

/-- The component and path selection used by L13. The introducing
component and then its own user are chosen in that same order. -/
def heapReport (pr : Params) (p : Program) (vs : List (Inst × Option Nat)) : Option Rejection := do
  let is_ := vs.map Prod.fst
  let next := Modules.succsOf pr p
  let users := is_.filter (Modules.usesHeapOnOwn pr p)
  let req := Modules.requiresSet next users is_
  let first ← is_.find? fun i => Modules.introduces next req (Modules.componentOf next is_ i)
  let comp := Modules.componentOf next is_ first
  let (k, pair) ← (Modules.indexed vs).find? fun x =>
    comp.contains x.2.1 && users.contains x.2.1
  return Modules.rej "MOD-17" (Modules.declSite p pair.1.fn) (Modules.callPath vs k)

def EntryCoverage (visit : NominalVisits) (pr : Params) (l3 : L3Params) (supplied : DeclRef → Bool)
    (p : Program) (u : BoundUnit) : Prop :=
  let typed := p.typed pr l3
  ∀ e, Selected pr l3 p e →
    let r := Modules.entryFunction typed.ownRoot e
    let check := entryChecks visit pr l3 p
    let run := Modules.runEntry pr check typed r
    let vs := run.functions
    let verdicts := Modules.entryConditions pr check supplied typed u e
    Entry pr l3 p r ∧ Modules.closureEnds pr typed r = true ∧
    BreadthFirst (Modules.succsOf pr typed) r vs ∧
    (∀ fuel, pr.fuel ≤ fuel →
      let more := { pr with fuel }
      let checks := entryChecks visit more l3 p
      let other := Modules.runEntry more checks typed r
      Modules.closureEnds more typed r = true ∧ other.functions = vs ∧
      inspectionTrace other = inspectionTrace run ∧
      Modules.entryConditions more checks supplied typed u e = verdicts) ∧
    (∀ enc, EncodingFaithful enc → ViewOf enc pr l3 p →
      Successors enc pr l3 p r ∧
      (∀ key, key ∈ vs.map Prod.fst ↔ ∃ i, Reachable pr l3 p r i ∧ key = enc.pack i) ∧
      ∀ i, Reachable pr l3 p r i → CheckedAt enc pr l3 p i) ∧
    Modules.noHeapReport pr typed r = heapReport pr typed vs ∧
    CheckedNominals pr l3 p r run ∧ CheckedReports pr l3 p run ∧
    (∀ enc, EncodingFaithful enc → ViewOf enc pr l3 p →
      (run.reports = [] ↔ EntrySuccess enc pr l3 p r)) ∧
    verdicts = (u.modules.flatMap (Modules.pendingDecls typed supplied) ++ run.reports ++
      (if e.noHeap then (heapReport pr typed vs).toList else [])).map fun x =>
        (Modules.Stage.semantic, x)

/-- The structural rule is an independent input for specialization of
EntryCoverage. Its owner supplies the judgment, the finite counterexample
and the cost arguments on both outcomes. No such condition is imposed by
AcceptedClosureEnds or the mathematical reachability definitions. -/
structure ExpansionRule where
  condition : Program → Prop
  judge : Program → Option (List Nat)
  witnesses : Program → List Nat → Prop

def RuleSource (rule : ExpansionRule) : Prop :=
  ∀ p, (rule.judge p = none → rule.condition p) ∧
    ∀ w, rule.judge p = some w → rule.witnesses p w ∧ ¬ rule.condition p

/-- The size includes the written proofs. Charge both discovering the
instances and the work repeated for each, even on a rejected input. -/
def ExpansionCost (rule : ExpansionRule) (written discovery repeated : Program → Nat)
    (bound : Nat → Nat) : Prop :=
  (∀ p, rule.judge p = none → discovery p + repeated p ≤ bound (written p)) ∧
  (∀ p w, rule.judge p = some w → discovery p + repeated p ≤ bound (written p))

def ConditionalCoverage (rule : ExpansionRule) (visit : NominalVisits) (pr : Params) (l3 : L3Params)
    (supplied : DeclRef → Bool) (p : Program) (u : BoundUnit) : Prop :=
  rule.condition p → EntryCoverage visit pr l3 supplied p u

def WalksParts (pr : Params) (inv : Inventory) (t : Ty) : Prop :=
  let ref := t.toTyRef 0
  (Modules.holdsHeap pr ref = true ↔ ContainsHeap inv t) ∧
  (∃ xs : List Ty, xs.Nodup ∧ (∀ u, u ∈ xs ↔ OwnedPart inv t u) ∧
    Modules.partsEndLoop pr xs.length [ref] [ref] = true ∧
    Modules.partsLoop pr xs.length [ref] [ref] = Modules.holdsHeap pr ref) ∧
  ∀ n, pr.fuel ≤ n → Modules.holdsHeap { pr with fuel := n } ref = Modules.holdsHeap pr ref

def UsesHeap (pr : Params) (l3 : L3Params) (p : Program) (enc : Encoding) (i : Instance) : Prop :=
  (∃ k result site, Modules.CallStep.op k result site ∈ Modules.callsOf pr (p.typed pr l3) (enc.pack i) ∧
    Modules.heapAllocating pr k result = true) ∨
  ∃ t, TypeRoot pr l3 p i t ∧ ContainsHeap (Inventory.ofProgram pr l3 p) t

end L3

/-- At an actual root the part walk must return the semantic answer even
when the function closure has only one element. -/
def HeapWalkDecides : Prop :=
  (∀ pr inv t, L3.UsesRows pr inv → L3.Regular inv → L3.Concrete inv t →
    L3.WalksParts pr inv t) ∧
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u →
    L3.ExternalResults pr l3 p →
    L3.UsesRows pr (Inventory.ofProgram pr l3 p) →
    ∀ enc, L3.EncodingFaithful enc → L3.ViewOf enc pr l3 p →
    ∀ r, L3.Entry pr l3 p r → ∀ i, L3.Reachable pr l3 p r i →
      let typed := p.typed pr l3
      L3.EntrySuccess enc pr l3 p r →
      (Modules.usesHeapOnOwn pr typed (enc.pack i) = true ↔ L3.UsesHeap pr l3 p enc i)

end Kernel
