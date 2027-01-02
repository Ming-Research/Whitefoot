module

public import Whitefoot.ReadProgram.Bindings
public import Whitefoot.ReadProgram.Hosts
public import Whitefoot.ReadProgram.HostEntries
public import Whitefoot.TypeProof.Expansion
public import Whitefoot.TypeProof.Sources
public import Whitefoot.TypeProof.Execution
public import Whitefoot.ReadProgram.HostChecks
public import Whitefoot.ReadProgram.ConstantChecks
public import Whitefoot.ConcurrencyProof.WaitCalls
public import Whitefoot.ReadProgram.ReferenceChecks
public import Whitefoot.TypeProof.EntryRequests
public import Whitefoot.TypeProof.EntryRows
public import Whitefoot.TypeProof.EntryVisits
public import Whitefoot.QueryAnswers

@[expose] public section


namespace Kernel.ReadProgram

local instance : DecidableEq Ty := Ty.decEq

/-- rowByPosition has already replaced parameter names by ordinals.
Each suffix is one normalized token from readEffect. Retain the entire
path together with its access and parameter. -/
def normalizedEffects (row : List Modules.STok) : List (List Modules.STok) :=
  if row == [.lit "pure"] then [] else
  let (pending, entries) := row.foldr (init := ([], [])) fun t (tail, entries) =>
    if t == .lit "reads" || t == .lit "writes" then ([], (t :: tail) :: entries)
    else (t :: tail, entries)
  if pending.isEmpty then entries else pending :: entries

/-- EFF-1 coverage after ordinal normalization. A write includes reads. -/
def effectCovered : List Modules.STok → List Modules.STok → Bool
  | a :: x :: xs, b :: y :: ys =>
    (a == b || (a == .lit "reads" && b == .lit "writes")) && x == y && ys.isPrefixOf xs
  | _, _ => false

def typeInput : L3Params where
  opNames := ((OpFamily.all.map OpFamily.spelling).filter isIdentifier).eraseDups
  opKind n :=
    if ["grow", "grow_paged"].contains n then some .growsWindow
    else if ["box_new", "array_filled", "slots_new", "ring_new", "slots_from_array", "slots_into_array",
             "box_array_filled", "box_segments_filled", "box_slots_new", "box_ring_new", "box_paged_new"].contains n
    then some .construction else none
  rowSubset a b := (normalizedEffects a).all fun e => (normalizedEffects b).any (effectCovered e)

/-- Read the inventory before following the heap and part questions. The
two callbacks of the seed are replaced together by the type rows. -/
def inputs (p : SourceProgram) (entry : Option Modules.DeclRef) (fuel : Nat) : Given :=
  let seed : Modules.Params := ⟨fun _ => false, fun _ => []⟩
  let inv := Inventory.ofProgram seed typeInput (ReadRecords.readProgram p)
  ⟨L3.withRows inv seed, typeInput, fuel, entry⟩

def checks (g : Given) : Modules.InstanceChecks L3.NominalDemand :=
  let ops := L3.entryRequestOps L3.FullArguments.read
  let visit := L3.EntryVisits.schedule ops (L3.EntryRows.liftRows L3.encoding ops)
  let atProgram := L3.entryChecks visit g.modules g.types
  ⟨fun fuel p => (atProgram p).schedule fuel p, fun p => (atProgram p).inspect p⟩

/-- Whether the source declares no function repeatable. The writes of entries,
the releases and the moves out of a box that REP-1 judges in such a body are
not read, so a program with one gets no verdict. -/
def Parallel.repeatableAbsent (r : Parallel) : Bool := r.code.base.source.fns.all (!·.repeatable)

/-- The functions that do not declare `waits` and make a call that waits, and
those that call a host function that ends the execution without declaring it
[WAIT-1]. The calls are those the rows take. -/
def Parallel.waitFailures (r : Parallel) : List Failure :=
  r.code.base.source.fns.filterMap fun f =>
    if WaitCalls.declaredIn r.code.base.params r.code.base.source f then none
    else some (declarationFailure .requirement "WAIT-1" f.name)

theorem Parallel.waitFailures_nil {r : Parallel} (none : r.waitFailures = []) :
    CallsDeclareWaits r.code.base.params r.code.base.source = true := by
  refine List.all_eq_true.mpr fun f own => ?_
  have one := List.filterMap_eq_nil_iff.mp none f own
  split at one
  · assumption
  · contradiction

/-- Whether execution starts at the first node of the first ownership body.
The placement of launches and the numbering of nodes are checked on the
actual reading. A program whose first point was not read gets no verdict. -/
def Parallel.entryRead (r : Parallel) : Bool :=
  decide (r.code.nodeOf r.calls.points.bodies (Code.entry r.code : SourcePt) = some (0, 0))

/-- Whether every part of the program was read. A generic function is judged
at its concrete instances [FN-2], the calls through its function parameters
there among them [FN-5]. Its body under symbolic bounds is left to #2449, so a
generic function with no instance does not keep a program from a verdict. -/
def complete (g : Given) (p : SourceProgram) : Bool :=
  (readParallel g p).toOption.any fun r => r.unread.isEmpty && (r.memberFailures.isSome && r.constantFailures.isSome) &&
    certificatesRead r.built r.outer r.code.base.params && (r.declarationsFit && (r.referencesFit &&
      (r.repeatableAbsent && (r.hostCallsFit && r.entryRead))))

/-- Total projections for the Reader interface. The domain check reads the
original Except, so the error branch cannot supply an acceptance. -/
def project (g : Given) (p : SourceProgram) : Parallel :=
  match readParallel g p with
  | .ok r => r
  | .error _ =>
    let b := builtOf g p
    let o := outerOf b
    let prm := rowInputs b o (selectedOf b)
    let ps : Points := ⟨⟨[], []⟩, ⟨⟨b.source, prm⟩, []⟩⟩
    ⟨b, o, ⟨ps, [], [], b.relationInput.cells, fun _ _ => none⟩, ⟨[], []⟩, unreadSource g p⟩

namespace Parallel
variable (r : Parallel)

def mapping : ViewMap := ⟨fun k => (r.calls.points.bodies.parts[k]?.map Prod.fst).getD "", fun _ j => j⟩
def heads (i j : Nat) := (r.calls.points.sourcePoint i j).map fun pt => s!"L{pt.pos}"
def derive := localDerives r.built r.outer r.code.base.params r.input
def atNode (i j : Nat) := (r.calls.points.sourcePoint i j).bind fun pt =>
  stateAt (srcCode r.code.base.params r.params r.code.base.source) r.derive (SPt.of pt)

def proves (i j : Nat) (q : Query Ty) : Bool :=
  letI := r.built.typeSys
  (r.calls.functions.fn? (r.mapping.name i)).any fun f =>
    ((r.calls.nodeStates (r.mapping.name i) j).withRow f.boundary).pr q

def typeList : List Ty :=
  let ts := r.built.callables.flatMap Callable.types ++ r.outer.apps.flatMap (·.1.types)
  let localTypes := r.calls.points.bodies.prog.flatMap fun b =>
    (b.params ++ b.locals).map (·.2.1) ++ b.consts.map Prod.snd ++ b.results
  let all := (ts ++ localTypes).eraseDups
  let states := all.filterMap r.calls.cells.state
  (all ++ states ++ (all ++ states).flatMap r.built.carrying.parts).eraseDups

def table : TypeTable where
  facts i := match r.typeList[i]? with
    | none => { name := "", placesAsState := false }
    | some t =>
      let inv := r.built.inv
      let row := rowOf inv t
      { name := reprStr t, linear := !r.calls.cells.drop t
        placesAsState := row.placement.admits .sharedState
        sharedAccess := row.shared.filled
        handleTo := (r.calls.cells.state t).map (r.typeList.idxOf ·) }
  parts i := match r.typeList[i]? with
    | none => [i]
    | some t => (r.built.carrying.parts t).map (r.typeList.idxOf ·)

def typing : SourceTyping where
  table := r.table
  typeOf name := r.typeList.findIdx fun t =>
    String.join (((typeWords r.built.parts.name t).getD []).map Prod.snd) == name
  handle fn pos k := match r.built.handleAt fn pos k with
    | none => .other "unread handle"
    | some t => if (r.calls.cells.state t).isNone then .other t.text
                else if r.calls.cells.readOnly t then .sharedRead else .shared
  settles fn pos k := (r.built.onceAt fn pos k).getD false
  -- The modules and the writes of an atomic binding are not read here. A cell
  -- that settles counts as written from outside, which SHARE-2 refuses.
  atomicWrites _ _ _ := ["unread writes"]
  externalState _ _ _ := true
  -- No body of a repeatable function is judged here (`repeatableAbsent`).
  -- These values refuse one [REP-1].
  entryWrites _ := ["unread writes"]
  releases _ := ["unread releases"]
  boxMoves _ := ["unread moves"]
  resultDrops fn := (r.calls.functions.fn? fn).any fun f => f.boundary.results.all r.calls.cells.drop

/-- Read each surviving operand of the host call the point's row makes, in
the store left by the row. A move can have consumed an owned argument, for
example the file being closed. The factory reference still supplies the
target of the write. -/
def hostRoots (pt : SourcePt) (act : ActId) (store : Store) :
    List (RootEntry r.input.chapterSetting.toRelSetting) := Option.getD (dflt := []) do
  let prm := r.code.base.params
  let src := r.code.base.source
  let f ← src.fn? pt.fn
  let (e, scope, fuel) ← MemberEntry.expressionAt prm src f pt
  let (target, args) ← instanceOf? prm src pt.fn none e
  let .host fn _ _ := target.kind | none
  let (sig, _, _) ← declarationOf? r.built r.outer r.input.chapterSetting some fn
  return MemberEntry.readHostEntries sig target prm src pt act scope fuel store args

def inputType (pt : SourcePt) : Option MT := do
  let .enter k := Prelude.LinkedPoints.linkedAt pt | none
  let (a, _) ← r.outer.apps[k]?
  guard (["key_set_new", "key_set_bytes", "map_scan", "map_scan_within"].contains a.name)
  return .owned Ty.u64

end Parallel

def Built.invariantFailures (b : Built) : List Failure :=
  let σ : RelSetting := { b.relationInput.relSetting with
    isInteger := fun t : MT => match t with
      | .owned (.param _) => true
      | u => b.relationInput.relSetting.isInteger u }
  b.carrying.table.flatMap fun (id, d) =>
    let ty : Ty := .named id ((List.range d.typeParams.length).map Ty.param)
      ((List.range d.constParams.length).map CArg.param) []
    let admits := match id with
      | .program m name =>
        (moduleDecls b.parts.raw m).any fun (_, view) =>
          view.kind == .struct && view.name == name &&
          (b.inv.find? id).any fun decl =>
            !decl.isOpaque && view.fields.all fun field => !field.isPublic || field.readonly
      | _ => false
    let items := d.invariants.map (·.measures σ (MT.owned ty))
    items.filterMap fun item =>
      typeInvariantFailure σ { declAdmits := admits, binder := some (item.binder, MT.owned ty)
                               consts := b.constantNames } items item

abbrev Report := Modules.Stage × Modules.Rejection

/-- A byte offset whose text compares as its number does: the count of
digits, itself of two digits, comes first. -/
def offsetChars (n : Nat) (tail : List Char) : List Char :=
  ReadRecords.natChars (10 + (toString n).length) (ReadRecords.natChars n tail)

def reportKey (x : Report) :=
  let r := x.2
  String.ofList (ReadRecords.natChars (10 + x.1.index) (Modules.frame Modules.component r.site.file.1
    (Modules.component r.site.file.2 (offsetChars r.site.start (offsetChars r.site.stop
      (Modules.component r.rule (Modules.frame Modules.component r.payload
        (Modules.frame Modules.component r.repair.toList []))))))))

def earlier (a b : Report) : Bool := decide (reportKey a ≤ reportKey b)

def selectReport : Modules.Select := fun xs => ((xs.mergeSort earlier).head?).map Prod.snd

/-- Modules.check composes every named entry. BUILD-1 also permits
the build to select an ordinary function that has no graph entry.
Use the same closure and schedule on the selected declaration itself,
which may belong to another package. No named heap restriction applies. -/
def selectedComposition (g : Given) (p : SourceProgram) : Bool :=
  let raw := typedProgram g p
  match Modules.boundUnit raw, entryOf g raw with
  | .ok u, some fn =>
    if (Modules.namedEntries raw).any (fun e => Modules.entryFunction raw.ownRoot e == fn) then true
    else
      let walk := Modules.closureLoop g.modules raw g.fuel [0] [(⟨fn,[],[]⟩,none)]
      let tasks := (checks g).schedule g.fuel raw walk.1
      let visit := { functions := walk.1, visits := tasks.1, heap := none,
                     ended := walk.2 && tasks.2 : Modules.EntryWalk L3.NominalDemand }
      (Modules.unitVerdicts g.modules selectReport (chapter6Judgments g.modules g.types)
        raw u.modules []).isNone && visit.ended &&
        (Modules.finishEntry g.modules (checks g) (suppliedByBuild p.stdRoot) raw u visit).isEmpty
  | _, _ => false

def reader (g : Given) (std : Modules.DirId) : Reader where
  readable p := decide (p.stdRoot = std) && complete g p && hostRecords p && selectedComposition g p
  invariantFailures p :=
    let r := project g p
    r.built.invariantFailures ++ (r.memberFailures.getD [] ++ (r.constantFailures.getD [] ++ r.waitFailures)) ++ r.contractFailures
  source p := (project g p).code.base.source
  params p := (project g p).code.base.params
  sites p := (project g p).code.sites
  modules := typedProgram g
  selectedEntry := g.entry
  moduleParams := g.modules
  fuel _ := g.fuel
  select := selectReport
  judgments := chapter6Judgments g.modules g.types
  Request := L3.NominalDemand
  instances := checks g
  suppliedDecl := suppliedByBuild std
  typing p := (project g p).typing
  OverlapPlace := SitePlace
  judges p := (project g p).judges
  views p := (project g p).views
  certified p := (project g p).certified
  setting p := (project g p).input.chapterSetting
  stateParams p := (project g p).params
  derives p := (project g p).derive
  bindings p := let r := project g p; bindingsOf r.built r.outer r.code.base.params
  history _ := ValidityDigest.ofTrace
  BodyTy := Ty
  bodyTyEq := Ty.decEq
  cells p := (project g p).calls.cells
  bodies p := (project g p).calls.points.bodies.prog
  ownType _ := MT.ownedTy?
  answers p := (project g p).proves
  bodyTypes p := (project g p).built.typeSys
  Clause := RelClause
  clauseReads := inferInstanceAs (ContractReads RelClause)
  functions p := (project g p).calls.functions
  nodeStates p := (project g p).calls.nodeStates
  layout p := let r := project g p; r.calls.points.layout r.built r.outer
  declaration p := let r := project g p; declarationOf? r.built r.outer r.input.chapterSetting some
  hostArguments p := (project g p).hostRoots
  inputTy p := (project g p).inputType

def programReader (p : SourceProgram) (entry : Option Modules.DeclRef) (fuel : Nat) : Reader :=
  reader (inputs p entry fuel) p.stdRoot

end Kernel.ReadProgram

namespace Kernel

/-- SAFE-1 of each program, read from its records, in which no call goes through a
function parameter. -/
def ProgramNeverStuck : Prop :=
  ∀ p entry fuel,
    let r := ReadProgram.programReader p entry fuel
    r.Accepts p → r.CallsDirect p → ∀ permits env start, r.TrustedBase permits p env start → r.NeverStuckAt p env start

/-- SAFE-2 of each program, read from its records, in which no call goes through a
function parameter. -/
def ProgramFactsHold : Prop :=
  ∀ p entry fuel,
    let r := ReadProgram.programReader p entry fuel
    r.Accepts p → r.CallsDirect p → ∀ permits env start, r.TrustedBase permits p env start → r.FactsHoldAt p env start

/-- SAFE-3 of each program, read from its records, in which no call goes through a
function parameter. -/
def ProgramRaceFree : Prop :=
  ∀ p entry fuel,
    let r := ReadProgram.programReader p entry fuel
    r.Accepts p → r.CallsDirect p → ∀ permits env start, r.TrustedBase permits p env start → r.RaceFreeAt p env start

/-- SAFE-1 to SAFE-3 of each program, read from its records, in which some call
goes through a function parameter. Such a call enters the function bound to the
parameter and is judged by the parameter's declaration [FN-5]. -/
def ProgramFormalCallsSafe : Prop :=
  ∀ p entry fuel,
    let r := ReadProgram.programReader p entry fuel
    r.Accepts p → ¬ r.CallsDirect p → ∀ permits env start, r.TrustedBase permits p env start →
      r.NeverStuckAt p env start ∧ r.FactsHoldAt p env start ∧ r.RaceFreeAt p env start

/-- The four statements together give the three guarantees of chapter 1 for
every accepted program. -/
theorem programSafe (stuck : ProgramNeverStuck) (facts : ProgramFactsHold) (races : ProgramRaceFree)
    (through : ProgramFormalCallsSafe) (p : SourceProgram) (entry : Option Modules.DeclRef) (fuel : Nat) :
    let r := ReadProgram.programReader p entry fuel
    r.Accepts p → ∀ permits env start, r.TrustedBase permits p env start →
      r.NeverStuckAt p env start ∧ r.FactsHoldAt p env start ∧ r.RaceFreeAt p env start := by
  intro r accepts permits env start base
  by_cases direct : r.CallsDirect p
  · exact ⟨stuck p entry fuel accepts direct permits env start base,
      facts p entry fuel accepts direct permits env start base,
      races p entry fuel accepts direct permits env start base⟩
  · exact through p entry fuel accepts direct permits env start base

end Kernel
