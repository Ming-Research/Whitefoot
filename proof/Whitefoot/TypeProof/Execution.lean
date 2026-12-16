import Whitefoot.TypeProof.Sources

/-! # The consumers of FN-6 and MOD-17

Closure, nominal requests and owned parts have separate queues. The
same fuel bounds each walk independently.
-/

namespace Kernel
namespace L3
open Modules (Program Params DeclRef Inst Rejection BoundUnit)

def Successors (enc : Encoding) (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) : Prop :=
  ∀ i, Reachable pr l3 p r i → ∀ j,
    j ∈ Modules.succsOf pr (p.typed pr l3) (enc.pack i) ↔
      ∃ dst, Calls pr l3 p i dst ∧ j = enc.pack dst

/-- Only positions mentioned in the original expression contribute inputs.
In particular a written name and a name inside an input are distinct. -/
def ConstInputs (ρ : List CArg) (a : CArg) : Prop :=
  ∀ k, Subterm (.constant a) (.constant (.param k)) →
    ∃ x, ρ[k]? = some x ∧ x.isValue = true

theorem inputsReady_iff (ρ : List CArg) (a : CArg) :
    a.inputsReady ρ = true ↔ ConstInputs ρ a := by
  induction a with
  | lit _ | named _ =>
    constructor
    · intro _ _ h
      cases h
    · intro _
      rfl
  | param k =>
    constructor
    · intro ready j h
      have eq : k = j := by cases h; rfl
      subst j
      cases e : ρ[k]? with
      | none => simp [CArg.inputsReady, e] at ready
      | some x => exact ⟨x, rfl, by simpa [CArg.inputsReady, e] using ready⟩
    · intro h
      obtain ⟨x, e, v⟩ := h k (.self _)
      simp [CArg.inputsReady, e, v]
  | op o a b left right =>
    rw [CArg.inputsReady, Bool.and_eq_true, left, right]
    constructor
    · rintro ⟨ha, hb⟩ k sub
      cases sub with
      | left _ _ _ _ h => exact ha k h
      | right _ _ _ _ h => exact hb k h
    · intro h
      exact ⟨fun k sub => h k (.left o a b _ sub), fun k sub => h k (.right o a b _ sub)⟩

def LiteralConsts (ρ : List CArg) : Prop :=
  ∀ c ∈ ρ, ∃ n, c = .lit n

/-- Success covers the written applications even if the collector omitted
a slot. An open expression must evaluate in the receiver's integer range. -/
def ConstSuccess (sc : NameScope) (ρ : List CArg) : Prop :=
  ∀ src σ, ConstContext sc ρ src σ →
    ∀ slot ty, WrittenConst src slot ty →
      let site := slot.sites.argument
      ∃ a, elabConst slot.source slot.point site slot.value = .ok a ∧
        (a.closed = false → ∃ v bits signed,
          evalConstArg (some ty) (constNameInt slot.source slot.point site) (a.subst σ) = some (.ok v) ∧
          ty.intRange? = some (bits, signed) ∧ inRange bits signed v = true)

/-- Silence suffices for success on literal inputs. The failure equivalence
holds even when an unrelated argument has already failed. -/
def CheckedConsts (sc : NameScope) (ρ : List CArg) : Prop :=
  (LiteralConsts ρ → constQuestions sc ρ = [] → ConstSuccess sc ρ) ∧
  ∀ bad, bad ∈ constQuestions sc ρ ↔
    ∃ src σ slot ty a fault, ConstContext sc ρ src σ ∧ WrittenConst src slot ty ∧
      let site := slot.sites.argument
      elabConst slot.source slot.point site slot.value = .ok a ∧ a.closed = false ∧
      ConstInputs σ a ∧
      evalConstArg (some ty) (constNameInt slot.source slot.point site) (a.subst σ) = some (.error fault) ∧
      bad = condRej "CONST-1" 4 (slot.sites.instanceSite.getD site) (slot.value.spelling :: fault.payload)

def questionsAt (sc : NameScope) (inv : Inventory) (i : Instance) : List Rejection :=
  let places := (fnPlaces (typeDecl sc inv).2).map fun (t, s) =>
    (⟨.value (AtInstance i t), s, .targ⟩ : PlaceQuestion)
  constQuestions sc (constants i.args) ++ ((judgeType9 inv places).toRejection sc.d.site).toList

def FunctionReadback (enc : Encoding) (pr : Params) (l3 : L3Params) (p : Program) (i : Instance) : Prop :=
  let inv := Inventory.ofProgram pr l3 p
  let key := enc.pack i
  let errors := chapter6InstanceCheck pr l3 (p.typed pr l3) key
  (Modules.definitionOf p i.fn = none → errors = []) ∧
  ∀ sc, Defined pr l3 p i.fn sc →
    instanceArgs inv (typeBinders sc.d.header.generics).length key.tys =
      some (typeParts i.args, constants i.args) ∧
    errors = questionsAt sc inv i

def CheckedAt (enc : Encoding) (pr : Params) (l3 : L3Params) (p : Program) (i : Instance) : Prop :=
  FunctionReadback enc pr l3 p i ∧
    ∀ sc, Defined pr l3 p i.fn sc → CheckedConsts sc (constants i.args)

/-- Assign the visits of one entry by the index of their requesting
function in the breadth-first traversal. The visits are a walk of their
own within the fuel, which says whether it ended. -/
abbrev NominalVisits :=
  Params → L3Params → Nat → Program → List (Inst × Option Nat) → Array (List NominalDemand) × Bool

def visitKeys (visits : List (Nat × NominalDemand)) : List Argument :=
  visits.map fun v => v.2.term

def NominalDemand.inProgram (p : Program) (d : NominalDemand) : NominalDemand :=
  { d with scope := { d.scope with p := p } }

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
  { schedule := fun fuel _ vs =>
      let visits := visit pr l3 fuel (Modules.withEntries p []) vs
      (visits.1.map fun ds => ds.map (NominalDemand.inProgram p), visits.2)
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

/-- Each recorded requester must be a reachable function at this very
index under every faithful interpretation of the typed calls. -/
def RequestAt (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef)
    (vs : List (Inst × Option Nat)) (k : Nat) (d : NominalDemand) : Prop :=
  ∀ enc, EncodingFaithful enc → ViewOf enc pr l3 p →
    ∃ i, (vs[k]?).map Prod.fst = some (enc.pack i) ∧
      Reachable pr l3 p r i ∧ Requested pr l3 p i d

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
    RequestAt pr l3 p r run.functions k d ∧
    fullArgument d.scope [] d.term = true ∧
    CheckedConsts d.scope (constants d.args)

/-- Compare the instance, request site and individual results independently
of the program stored in the scope. -/
def inspectionTrace (run : Modules.EntryRun NominalDemand) :=
  run.checked.map fun row =>
    (row.1, row.2.map fun (d, reports) => (d.term, d.request, reports))

/-- MOD-9 compares the runs made with separately constructed checks.
The function and parent at each index identify the requesting path,
including for visits whose inspections produced no report, and whether
the schedule ended within the fuel. -/
def EntryChecksIndependent (visit : NominalVisits) (pr : Params) (fuel : Nat) (l3 : L3Params)
    (p : Program) : Prop :=
  ∀ es (e : Modules.EntryDecl),
    let q := Modules.withEntries p es
    GraphForms p → GraphForms q →
    let run (src : Program) :=
      let typed := src.typed pr l3
      Modules.runEntry pr fuel (entryChecks visit pr l3 src) typed (Modules.entryFunction typed.ownRoot e)
    let ends (src : Program) :=
      Modules.scheduleEnds pr fuel (entryChecks visit pr l3 src) (src.typed pr l3) e
    let a := run p
    let b := run q
    a.functions = b.functions ∧ inspectionTrace a = inspectionTrace b ∧ a.reports = b.reports ∧
      ends p = ends q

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
def heapReport (pr : Params) (fuel : Nat) (p : Program) (vs : List (Inst × Option Nat)) :
    Option Rejection := do
  let is_ := vs.map Prod.fst
  let next := Modules.succsOf pr p
  let users := is_.filter fun i => Modules.usesHeapOnOwn pr fuel p i == some true
  let req := Modules.requiresSet next users is_
  let first ← is_.find? fun i => Modules.introduces next req (Modules.componentOf next is_ i)
  let comp := Modules.componentOf next is_ first
  let (k, pair) ← (Modules.indexed vs).find? fun x =>
    comp.contains x.2.1 && users.contains x.2.1
  return Modules.rej "MOD-17" (Modules.declSite p pair.1.fn) (Modules.callPath vs k)

/-- What the entry's conditions read once the walks they read ended within
the fuel: a larger fuel changes nothing, and the walks' results are the
mathematical closure and checks. -/
def EntryCoverage (visit : NominalVisits) (pr : Params) (fuel : Nat) (l3 : L3Params)
    (supplied : DeclRef → Bool) (p : Program) (u : BoundUnit) : Prop :=
  let typed := p.typed pr l3
  let check := entryChecks visit pr l3 p
  ∀ e, Selected pr l3 p e → Modules.entryWalksEnd pr fuel check typed e = true →
    let r := Modules.entryFunction typed.ownRoot e
    let run := Modules.runEntry pr fuel check typed r
    let vs := run.functions
    let verdicts := Modules.entryConditions pr fuel check supplied typed u e
    Entry pr l3 p r ∧
    BreadthFirst (Modules.succsOf pr typed) r vs ∧
    (∀ more, fuel ≤ more →
      let other := Modules.runEntry pr more check typed r
      Modules.entryWalksEnd pr more check typed e = true ∧ other.functions = vs ∧
      inspectionTrace other = inspectionTrace run ∧
      Modules.entryConditions pr more check supplied typed u e = verdicts) ∧
    (∀ enc, EncodingFaithful enc → ViewOf enc pr l3 p →
      Successors enc pr l3 p r ∧
      (∀ key, key ∈ vs.map Prod.fst ↔ ∃ i, Reachable pr l3 p r i ∧ key = enc.pack i) ∧
      ∀ i, Reachable pr l3 p r i → CheckedAt enc pr l3 p i) ∧
    ((∀ x ∈ vs, (Modules.usesHeapOnOwn pr fuel typed x.1).isSome = true) →
      Modules.noHeapReport pr fuel typed r = heapReport pr fuel typed vs) ∧
    CheckedNominals pr l3 p r run ∧ CheckedReports pr l3 p run ∧
    (∀ enc, EncodingFaithful enc → ViewOf enc pr l3 p →
      (run.reports = [] ↔ EntrySuccess enc pr l3 p r)) ∧
    verdicts = (u.modules.flatMap (Modules.pendingDecls typed supplied) ++ run.reports ++
      (if e.noHeap then (heapReport pr fuel typed vs).toList else [])).map fun x =>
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

def ConditionalCoverage (rule : ExpansionRule) (visit : NominalVisits) (pr : Params) (fuel : Nat)
    (l3 : L3Params) (supplied : DeclRef → Bool) (p : Program) (u : BoundUnit) : Prop :=
  rule.condition p → EntryCoverage visit pr fuel l3 supplied p u

/-- The walk of a type's parts at a fuel: an answer it gives is TYPE-12's,
it gives one at the number of the type's owned parts, and a larger fuel
keeps it. -/
def WalksParts (pr : Params) (fuel : Nat) (inv : Inventory) (t : Ty) : Prop :=
  let ref := t.toTyRef 0
  (∀ b, Modules.holdsHeap pr fuel ref = some b → (b = true ↔ ContainsHeap inv t)) ∧
  (∃ xs : List Ty, xs.Nodup ∧ (∀ u, u ∈ xs ↔ OwnedPart inv t u) ∧
    (Modules.holdsHeap pr xs.length ref).isSome = true) ∧
  ∀ n b, fuel ≤ n → Modules.holdsHeap pr fuel ref = some b → Modules.holdsHeap pr n ref = some b

/-- MOD-17 independently of the fuel used to decide it. -/
def UsesHeap (pr : Params) (l3 : L3Params) (p : Program) (enc : Encoding) (i : Instance) : Prop :=
  (∃ k result site, Modules.CallStep.op k result site ∈ Modules.callsOf pr (p.typed pr l3) (enc.pack i) ∧
    Modules.heapAllocating pr k result = true) ∨
  ∃ t, TypeRoot pr l3 p i t ∧ ContainsHeap (Inventory.ofProgram pr l3 p) t

end L3

/-- At an actual root the part walk must return the semantic answer even
when the function closure has only one element. An answer the walks give
within a fuel is the semantic one. -/
def HeapWalkDecides : Prop :=
  (∀ pr fuel inv t, L3.UsesRows pr inv → L3.Regular inv → L3.Concrete inv t →
    L3.WalksParts pr fuel inv t) ∧
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u →
    ∀ enc, L3.EncodingFaithful enc → L3.ViewOf enc pr l3 p →
    ∀ r, L3.Entry pr l3 p r → ∀ i, L3.Reachable pr l3 p r i →
      let typed := p.typed pr l3
      ∀ fuel b, Modules.usesHeapOnOwn pr fuel typed (enc.pack i) = some b →
        (∀ more, fuel ≤ more → Modules.usesHeapOnOwn pr more typed (enc.pack i) = some b) ∧
        (L3.UsesRows pr (Inventory.ofProgram pr l3 p) → L3.EntrySuccess enc pr l3 p r →
          (b = true ↔ L3.UsesHeap pr l3 p enc i))

end Kernel
