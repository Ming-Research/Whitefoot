module

public import Whitefoot.FrameSlot
public import Whitefoot.StateJudgments
public import Whitefoot.StateStatements
public import Whitefoot.StatementsL3
public import Whitefoot.SourceSites
public import Whitefoot.Prelude.LinkedSites
public import Whitefoot.MemberView
public import Whitefoot.LaunchViews
public import Whitefoot.SourceViews
public import Whitefoot.Realize
public import Whitefoot.Modules.Composition
public import Whitefoot.Interface.Constructs
public import Whitefoot.Judge
public import Whitefoot.Host
public import Whitefoot.ReadyArrivals
public import Whitefoot.RelStatements
public import Whitefoot.Render
public import Whitefoot.Delivery
public import Whitefoot.Front
public import Whitefoot.StartTyped
public import Whitefoot.OwnTypes

/-!
# The safety statement (chapter 1, part L14)

The three theorems of chapter 1, for every program: no execution of an
accepted program reaches a stuck state [SAFE-1] (`Reader.NeverStuck`), every
fact recorded at a point holds at every arrival there of an execution that
overlaps no members [SAFE-2] (`Reader.FactsHold`), and no execution has a race [SAFE-3]
(`Reader.RaceFree`).

The judgments of the chapters read views of a program: chapter 7 a body of
ownership events, chapter 8 and 11 a symbolic code, chapter 9 a program of
boundaries and nodes, chapter 12 the sites of overlap. A `Reader` gives those
views as functions of the program's records, and nothing else: what a proof
of the statements needs beyond them, a map between two views or a valuation
of a run, is no part of it, so the statements ask for no such thing and
`Accepts` says only that the judgments accept. The machine's code is no part
of it either: it is the construct table's rows (`Rows.lean`) over the
source, with the rows of the overlap sites (`SourceSites.lean`).

The statements hold on the condition that the trusted base is correct
[SCOPE-3], which `TrustedBase` spells out. They say nothing of a reader that
misreads the records: each takes the reader as a parameter, and the safety
statement is their instance at the reader that reads every view from the
records as chapters 3 to 12 state it. A reader whose judgments accept
everything makes them false, as `SafetyControls.lean` shows.
-/

@[expose] public section


namespace Kernel

/-! ## A program and how it is read -/

-- spec BUILD-1 c95d2e58110e0e0b
/-- A program as the build receives it: the directory tree the host gives,
the standard library's directory, what the build checks, and the bytes of
each record with its kind [PROG-1, BUILD-1]. -/
structure SourceProgram where
  host : Modules.Host := {}
  stdRoot : Modules.DirId
  main : Modules.Main
  records : List (Modules.FileId × RecordKind × Bytes)

-- spec BUILD-1 0d17d90242bd1d37
-- spec BUILD-1 cc5c603b45192f80
/-- Whether a source bundle's records bind into one unit [BUILD-1]: there is
one, each logical path is made of path components, compared byte for byte,
and no two are the same. A bundle whose records do not bind is a failure of
the input and is neither accepted nor rejected. The conditions on a module's
directory and a package's root are `Modules.moduleRecords`' and
`Modules.graphFormation`'s, which `Modules.check` reads. -/
def SourceProgram.binds (p : SourceProgram) : Bool :=
  match p.main with
  | .bundle rs => !rs.isEmpty && rs.all (fun f => (f.1 ++ [f.2]).all Modules.isComponent) &&
      rs.eraseDups.length == rs.length
  | .graph _ => true

/-- Where the points of a code stand: the function and node of a point of a
body, the point a function's call enters, and the function whose definition
the build supplies a point belongs to [HOST-3]. -/
structure PointLayout (P : Type) where
  site : P → Option (String × Nat)
  entry : String → Option P
  supplied : P → Option String := fun _ => none

namespace Prelude.LinkedSites

/-- Project the same row lookup as dispatch. A definition with no
continuation contributes only its entry. -/
def layout (c : LinkedSites) (src : PointLayout SourcePt) : PointLayout SourcePt where
  site pt := if pt.fn = suppliedFn then none else src.site pt
  entry name := match indexIn name (c.definitions.map (·.fn.name)) with
    | some i => some (suppliedPt i)
    | none => src.entry name
  supplied pt := (suppliedRow? c.definitions pt).map Prod.fst

end Prelude.LinkedSites

/-- The concrete PRE-1 instances in the order used by the call targets.
The call form belongs to the caller, even when two calls select the same
instance. None of these choices depends on the execution's inputs. -/
structure SourceLibrary where
  inventory : Inventory
  applications : List Prelude.Application
  indirect : SourcePt → Bool

/-- What acceptance and execution read of a program, each a function of its
records. Each group names the chapters whose views it gives. -/
structure Reader where
  library : SourceProgram → SourceLibrary
  /-- The source the rows run, every name of the program resolved to one
  function of it, whose entry is named `main` [PROG-3]. -/
  source : SourceProgram → Source
  /-- What the rows read of the operation table, name resolution, release,
  places and typing. -/
  params : SourceProgram → RowParams
  /-- The overlap sites of the source [PAR-1, PAR-2]. -/
  sites : SourceProgram → List SourceSite
  /-- Chapter 5: the views of the records. -/
  modules : SourceProgram → Modules.Program
  moduleParams : Modules.Params
  /-- How far the module walks are followed. A walk that does not end within
  it gives no verdict. -/
  fuel : SourceProgram → Nat
  select : Modules.Select
  /-- The judgments of chapters 3, 4, 6 and 10 on a module's records. -/
  judgments : List Modules.ModuleJudgment
  /-- What identifies one request for a concrete instance [FN-2, FN-6]. -/
  Request : Type
  instances : Modules.InstanceChecks Request
  suppliedDecl : Modules.DeclRef → Bool
  /-- Chapter 12: the typing its views read, the judges of the overlap sites,
  and the view of the site launched at each point of the code. An execution
  reads a launch's view at the point it is made from (`viewsAt`). -/
  typing : SourceProgram → SourceTyping
  OverlapPlace : Type
  judges : SourceProgram → Judges OverlapPlace
  views : SourceProgram → SourcePt → SiteView OverlapPlace
  certified : SourceProgram → List (CertifiedLoop OverlapPlace)
  /-- Chapters 8, 10 and 11: the setting of the states, what the symbolic
  code and the judgments of its states read of typing, calls, relations and
  the operation table, the one derivation, and the history a reference's
  validity reads. -/
  setting : SourceProgram → StateSetting
  stateParams : (p : SourceProgram) → SourceStateParams (setting p)
  derives : (p : SourceProgram) → State (setting p) → Obligation → Bool
  history : (p : SourceProgram) → Array Event → (setting p).History
  /-- The types the views of chapters 7 and 9 give a body's places, values
  and declarations. -/
  BodyTy : Type
  bodyTyEq : DecidableEq BodyTy
  /-- Chapter 7: the type cells, the ownership bodies and the derivation's
  answers at each function's nodes. -/
  cells : SourceProgram → TypeCells BodyTy
  bodies : SourceProgram → OwnProgram BodyTy
  /-- Chapter 7's type for a type of the setting, both read from one program;
  `none` for one that is no type of a value. Of a state whose type no type of
  the setting maps to, the trusted base states nothing in its terms (`StatesMeet`);
  that the map is right is a premise of its own (`TypesMatch`,
  `BindingsMatch`). -/
  ownType : (p : SourceProgram) → (setting p).Ty → Option BodyTy
  answers : SourceProgram → Nat → Nat → Query BodyTy → Bool
  /-- Chapter 9: what it reads of a program's types, from the program's own
  declarations; the functions with their boundaries and nodes; and what
  OWN-7's judgment reads at each node. -/
  bodyTypes : SourceProgram → TypeSys BodyTy
  Clause : Type
  clauseReads : ContractReads Clause
  functions : SourceProgram → Prog BodyTy Clause
  nodeStates : SourceProgram → String → Nat → OverlapAt BodyTy
  layout : SourceProgram → PointLayout SourcePt
  /-- The declaration of each function whose definition the build supplies,
  as its caller reads it, with its result's type and the type of each place
  its row writes, in the row's order. -/
  declaration : (p : SourceProgram) → String → Option (EntrySig (setting p) × (setting p).Ty × List (setting p).Ty)
  /-- What the parameters of the host function called at a point hold, read
  in the store at the call. -/
  hostArguments : (p : SourceProgram) → SourcePt → ActId → Store → List (RootEntry (setting p).toRelSetting)
  /-- The type of the value a row at a point receives as an input of the
  execution [EXEC-7]. -/
  inputTy : (p : SourceProgram) → SourcePt → Option (setting p).Ty

attribute [instance] Reader.bodyTyEq Reader.clauseReads

namespace Reader

variable (R : Reader)

/-- The code of a program: the construct table's rows over its source, with
the rows of its overlap sites. -/
def code (src : SourceProgram) : SiteCode :=
  { base := { source := R.source src, params := R.params src }, sites := R.sites src }

open Prelude in
/-- Keep the source sites and refresh supplied targets with the same
release walks as the executable definitions. -/
def executionCode (src : SourceProgram) (inv : Inventory)
    (apps : List Application) (inputs : Inputs) : Option LinkedSites := do
  let definitions ← sourceDefinitions inv inputs apps
  let sites := R.code src
  let params := linkedParams sites.base.params (executionCells inv inputs) apps (definitions.map (·.fn)) []
  return { sites := { sites with base := { sites.base with params } }, definitions, indirect := (R.library src).indirect }

/-- A failed specialization leaves no executable code. An empty library
still gives a machine for the source and its host calls. -/
def codeFor (src : SourceProgram) (inputs : Inputs) : Option Prelude.LinkedSites :=
  let lib := R.library src
  R.executionCode src lib.inventory lib.applications inputs

/-- Whether a point stands in a function of the program's source. A frame at
any other point runs a definition the build supplies, in which the checker
records no state. -/
abbrev InSource (src : SourceProgram) (pt : SourcePt) : Prop := (R.source src).has pt

/-- The symbolic code of a program [STATE-1], which part L8 reads from the
same source. -/
def symbolic (src : SourceProgram) : SrcCode (R.setting src) :=
  srcCode (R.params src) (R.stateParams src) (R.source src)

/-- The state the checker records at a point. -/
def stateAt (src : SourceProgram) (pt : SPt) : Option (State (R.setting src)) :=
  Kernel.stateAt (R.symbolic src) (R.derives src) pt

/-! ## Acceptance -/

-- spec SCOPE-2 fcc2572857fa96ce
-- spec SCOPE-2 97f41e8214be68fc
-- spec SCOPE-2 89a1e275b3b8bbe6
-- spec ERR-4 2dfbfc6bfeaeb4d0
-- spec DIAG-4 6702c8d93c2ac6aa
/-- The judgments of chapters 3 to 12 accept a program [SCOPE-2]: each
record derives by the canonical grammar, is its own canonical rendering and
delivers its values where GIVE-1 asks; the modules' check, which holds the
judgments of chapters 3 to 6 and 10 on the records, accepts; and each judgment
that reads a view of the bodies rejects nothing. An obligation the
derivation does not derive is among the rejections, so nothing is accepted
unproved. A projection that leaves out a reachable point or a call, or has a
step its states do not follow, gives no verdict, so it accepts nothing
(`complete`); the theorems over accepted programs then say nothing of a program whose steps these definitions cannot
yet express, though the specification may accept it. A call that `spawn` starts owes
its callee's requirements at its start, as every other call does where it is
made (`requirements`). Every other obligation the states decide, of an
operation, a subscript, a run, an end, an invariant and an entry, is derived
or refused, and one that cannot be read is refused (`states`). An obligation of a function, an operation, a bound, a reference or
a separation is one of these judgments' [ERR-4]; an expected failure is a
value of its operation and enters none. A program is accepted only when every
one succeeds, so nothing holds of a program part of which is judged [DIAG-4].

The rules' stages and the choice of the rejection reported among several
[DIAG-4] do not enter: a program is accepted exactly when no judgment
rejects it. -/
structure Accepts (src : SourceProgram) : Prop where
  binds : src.binds = true
  records : ∀ r ∈ src.records, ∃ tree toks, judgeRecord r.2.1 r.2.2 = .derived tree toks ∧
    canonical tree r.2.2 = true ∧ giveFailures tree = []
  modules : Modules.check R.moduleParams (R.fuel src) R.select R.judgments R.instances R.suppliedDecl
    (R.modules src) = .accept
  ownership : accepted (R.cells src) (R.answers src) (R.bodies src) = true
  calls : letI := R.bodyTypes src; Accepted (R.functions src) (R.nodeStates src)
  complete : incompleteFlow (R.params src) (R.source src) (R.symbolic src)
      (statesOf (R.symbolic src) (R.derives src)) = [] ∧
    missingCalls (R.params src) (R.stateParams src) (R.source src) (R.symbolic src) = [] ∧
    unformedCalls (R.symbolic src) (statesOf (R.symbolic src) (R.derives src)) = [] ∧
    unformedSteps (R.symbolic src) (R.derives src) (statesOf (R.symbolic src) (R.derives src)) = []
  headers : HeadersAccepted (R.setting src) (R.symbolic src) (R.derives src)
  requirements : callRejections (R.symbolic src) (R.derives src) = []
  states : stateRejections (R.stateParams src) (R.source src) (R.symbolic src) (R.derives src) = []
  contexts : sourceRejections (R.params src) (R.source src) (R.typing src) = []
  certificates : ∀ l ∈ R.certified src, (R.judges src).certificate l = none

end Reader

/-! ## The start of an execution -/

section Start

variable {C P : Type} [Code C P]

/-- The machine at the start of an execution whose entry receives `start`:
the start of `Machine.start`, with `start` in the place of what the code
says its entry receives. -/
def startWith (c : C) (start : EntryStart) : Machine P :=
  Machine.startAt (Code.entry c) (Code.consts c) start

/-- An execution whose entry receives `start` is one of the code that carries
`start` (`Started`), whose start a caller established. -/
theorem startWith_started (c : C) (start : EntryStart) (formed : start.Formed) :
    (startWith c start : Machine P) = Machine.start (⟨c, start, formed⟩ : Started C) := rfl

/-- An entry that takes nothing starts at the start of a code that says its
entry receives nothing. -/
theorem startWith_empty (c : C) (none : Code.entryStart c = {}) :
    (startWith c {} : Machine P) = Machine.start c := by
  unfold Machine.start startWith
  rw [none]

/-- What an entry receives changes no step: each reads the code's rows. -/
theorem stepStrand_started (c : Started C) (env : Env) (m : Machine P) (s : StrandId) :
    stepStrand c env m s = stepStrand c.code env m s :=
  stepStrand_of_rows (fun _ _ => rfl) rfl env m s

theorem stepBy_started (c : Started C) (env : Env) (m : Machine P) (s : StrandId) :
    stepBy c env m s = stepBy c.code env m s := by
  unfold stepBy
  rw [stepStrand_started]

theorem stepAt_started (c : Started C) (env : Env) (m : Machine P) (src : StepSource) :
    stepAt c env m src = stepAt c.code env m src := by
  cases src with
  | strand s => exact stepBy_started c env m s
  | host s => rfl
  | terminate => rfl

theorem reaches_started {c : Started C} {env : Env} {m n : Machine P} :
    Reaches c env m n ↔ Reaches c.code env m n := by
  constructor
  · intro h
    induction h with
    | refl m => exact .refl m
    | step m m' n src hs _ ih => exact .step m m' n src ((stepAt_started c env m src).symm.trans hs) ih
  · intro h
    induction h with
    | refl m => exact .refl m
    | step m m' n src hs _ ih => exact .step m m' n src ((stepAt_started c env m src).trans hs) ih

/-- The machines of an execution from machine `start`, newest first, as
`Execution` lists those from the machine's start. -/
def ExecutionFrom (c : C) (env : Env) (start : Machine P) : List (Machine P) → Prop
  | [] => False
  | [m] => m = start
  | m' :: m :: rest => (∃ src, stepAt c env m src = some m') ∧ ExecutionFrom c env start (m :: rest)

theorem executionFrom_start {c : C} {env : Env} :
    ∀ ms : List (Machine P), ExecutionFrom c env (Machine.start c) ms ↔ Execution c env ms
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | _ :: m :: rest => and_congr Iff.rfl (executionFrom_start (m :: rest))

/-- An execution of a code from what its entry receives is one of the code
that carries it. -/
theorem executionFrom_started {c : Started C} {env : Env} :
    ∀ ms : List (Machine P), ExecutionFrom c.code env (startWith c.code c.start) ms ↔ Execution c env ms
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | m' :: m :: rest => and_congr
      (exists_congr fun src => by rw [stepAt_started c env m src]) (executionFrom_started (m :: rest))

/-- Strand `s` runs the row of its frame `f` at machine `m` of an execution
from `start`, as `RunningFrame` says from the machine's start. -/
def RunningFrom (c : C) (env : Env) (start m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) : Prop :=
  Reaches c env start m ∧ m.ended = none ∧ m.strand? s = some st ∧ st.pending = [] ∧
    st.mode = .run ∧ ∃ rest, st.frames = f :: rest

/-- Both running cuts belong to one execution, with the entry frame
continuously present below any intervening calls. -/
def Invocation (c : C) (env : Env) (start m n : Machine P) (s t : StrandId)
    (x y : Strand P) (f g : Frame P) : Prop :=
  ∃ before later, ExecutionFrom c env start (n :: later) ∧
    FrameSlot.Same (m :: before) (n :: later) s t x y f g

theorem extendExecution {c : C} {env : Env} {start m n : Machine P}
    (path : Reaches c env m n) {before : List (Machine P)}
    (ex : ExecutionFrom c env start (m :: before)) :
    ∃ later, ExecutionFrom c env start (n :: later) ∧ (m :: before) <:+ (n :: later) := by
  induction path generalizing before with
  | refl => exact ⟨before, ex, List.suffix_refl _⟩
  | step m u n src step _ ih =>
    have next : ExecutionFrom c env start (u :: m :: before) := ⟨⟨src, step⟩, ex⟩
    obtain ⟨later, ran, sub⟩ := ih next
    exact ⟨later, ran, (List.suffix_cons _ _).trans sub⟩

theorem Invocation.refl {c : C} {env : Env} {start m : Machine P} {s : StrandId}
    {x : Strand P} {f : Frame P} (run : RunningFrom c env start m s x f) :
    Invocation c env start m m s s x x f f := by
  obtain ⟨path, _, look, _, _, below, stack⟩ := run
  obtain ⟨prior, ex, _⟩ := extendExecution path (before := []) (by rfl)
  refine ⟨prior, prior, ex, rfl, rfl, rfl, FrameSlot.Through.refl ?_⟩
  rw [stack, List.tail_cons]
  exact FrameSlot.at_top look stack

end Start

/-! ## The trusted base -/

/-- The conditions a call establishes before it enters its callee, read at
the callee's entry [PROG-3, FN-1, REL-6]: each parameter holds a value of its
declared type, an owned value where it is passed by value and a valid
reference to a value of the referent's type where it is not; the places the
row and the contract reach through two arguments are apart where one writes
[EFF-5]; and the requirements hold, those REL-3 gives by type invariants
among them. -/
def EntryMeets (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ) : Prop :=
  (∀ x ty isRef, (x, ty, isRef) ∈ sig.params → ∃ p h, a.place x = some p ∧ a.store.get? p = some h ∧
    typedHeld σ h ty = true ∧
    (isRef = false → ∃ w, h = .owned w) ∧
    (isRef = true → σ.refValid a.history p.root = true ∧
      ∃ q rty, a.place (referentName x) = some q ∧ σ.referent ty = some rty ∧
        captureTyped σ rty (sig.ranges.lookup x) a.entry q h = true)) ∧
  comparedApart σ sig a.entry (entryFrame σ sig a).roots = true ∧
  (∀ s ∈ sig.contract.requires, Holds σ.toRelSetting (entryFrame σ sig a) s) ∧
  InvariantsAtEntry σ sig a

/-- What a declaration says of its result [FN-1, REL-1, CALL-6]: the value is
an owned value of the result's type and holds no reference, and the written
postconditions hold of it between the store before the call and the store
after it. -/
def ResultMeets (σ : StateSetting) (sig : EntrySig σ) (ty : σ.Ty) (params : List (RootEntry σ.toRelSetting))
    (root : Root) (before after : Store) (history : σ.History) (h : Held) : Prop :=
  (∃ w, h = .owned w) ∧ typedHeld σ h ty = true ∧
  let f := returnFrame σ params { name := sig.contract.result, root, held := h, ty } before after history
  ∀ e ∈ sig.contract.ensures,
    ExitHolds σ.toRelSetting f sig.contract.result
      (returnClause σ sig.contract f (e.atResult sig.contract.result))

/-- The store after the host has written through a call's arguments. -/
def hostWritten (store : Store) (writes : List (Place × Held)) : Store :=
  writes.foldl (fun s x => (s.put x.1 (some x.2)).getD s) store

/-- The places selected by whole host write parameters, in row order, with
the type of each write. A range contributes its elements in capture order,
including none for an empty range, as in chapter 7's `hostWriteTargets`. -/
def hostTargets? (σ : StateSetting) (params : List (RootEntry σ.toRelSetting))
    (names : List String) : Option (List (Place × σ.Ty)) := do
  let groups : List (List (Place × σ.Ty)) ← names.mapM fun x => do
    let e ← params.find? (·.name == x)
    let ty ← σ.referent e.ty
    match e.held with
    | .ref p _ => return [(p, ty)]
    | .range _ es _ =>
      let el ← σ.element ty
      return es.map (·, el)
    | .owned _ => none
  return groups.flatten

/-- Each value written is owned and has the type of its individual target.
A shorter answer writes just the corresponding prefix [HOST-2], and a value
beyond the last target goes nowhere. -/
def hostWritesFit (σ : StateSetting) (targets : List (Place × σ.Ty)) (values : List Held) : Bool :=
  (targets.zip values).all fun ((_, ty), v) => match v with
    | .owned _ => typedHeld σ v ty
    | _ => false

section Conditions

variable {C P : Type} [Code C P]

/-- The points of the definitions the build supplies are its own: each is at
no node of a body; the entry of a function whose definition the build
supplies and no host module declares is one of its points; and each row at
one of those ends in a control that no node kind owns, that is no overlapped
run and whose continuations are its points, or returns one value for each
declared result, and is not defined only for a reason chapter 9's judgments
do not exclude. The guard of an atomic statement a definition begins is part
of the condition (`ownedByNoKind`): its test, which the machine evaluates at a
later step, is not defined only for such a reason either. -/
def SuppliedConfined {T K : Type} (c : C) (prog : Prog T K) (l : PointLayout P) : Prop :=
  (∀ pt : P, l.supplied pt ≠ none → l.site pt = none) ∧
  ∀ (fn : String) (f : Fn T K), prog.fn? fn = some f → f.body = none → f.host = false →
    (∀ e : P, l.entry fn = some e → l.supplied e = some fn) ∧
    ∀ (pt : P) (act : ActId), l.supplied pt = some fn →
      RowEnds (fun ctl =>
          (ownedByNoKind ctl ∧ ctl.memberEntries = [] ∧
            ∀ n ∈ ctl.continuations, l.supplied n = some fn) ∨
          ∃ rs : List Owned, ctl = .ret rs ∧ rs.length = f.boundary.results.length)
        (fun why => ¬ L6Stuck why) (Code.rowAt c pt act)

-- spec SCOPE-3 23af8107e29430d1
/-- A definition the build supplies does what its declaration says, as a body
of the language would [SCOPE-3]: in an activation entered with the
declaration's conditions met (`EntryMeets`), each step is defined, each
access at a place the activation was passed (`PassedIn`; it opens no state of
an object itself) lies at a place its row names, a write at a place its row
writes, and the value it returns meets the declaration
(`ResultMeets`). -/
def SuppliedMeets [PointReading P] (σ : StateSetting) (hist : Array Event → σ.History)
    (declaration : String → Option (EntrySig σ × σ.Ty × List σ.Ty)) (l : PointLayout P) (c : C) (env : Env)
    (start : Machine P) : Prop :=
  ∀ (m₀ m : Machine P) (s₀ s : StrandId) (st₀ st : Strand P) (f₀ f : Frame P) (fn : String)
    (sig : EntrySig σ) (ty : σ.Ty) (written : List σ.Ty),
    RunningFrom c env start m₀ s₀ st₀ f₀ → l.entry fn = some f₀.point → l.supplied f₀.point = some fn →
    Reaches c env m₀ m → RunningFrom c env start m s st f →
    Invocation c env start m₀ m s₀ s st₀ st f₀ f → l.supplied f.point = some fn →
    declaration fn = some (sig, ty, written) →
    EntryMeets σ sig (arrivalRead σ hist referentBinding none s₀ f₀ m₀) →
    let params := (entryFrame σ sig (arrivalRead σ hist referentBinding none s₀ f₀ m₀)).roots
    (∀ why, stepStrand c env m s ≠ .stop (.stuck why)) ∧
    ∀ (store : Store) (evs : List RowEvent) (ctl : Control P),
      execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl →
      (∀ a ∈ RowEvent.accesses evs, PassedIn [] m.store f.act a.place →
        ∃ parts, comparisonParts σ sig m₀.store params = some parts ∧
          ∃ p ∈ parts, p.permitsAccess a.writes a.place = true) ∧
      ∀ rs, ctl = .ret rs → ∃ v, rs = [v] ∧
        ResultMeets σ sig ty params (.binding f.act sig.contract.result) m₀.store store (hist m.trace) (.owned v)

/-- The host keeps to appendix B [HOST-2, HOST-3]: its history is one the
appendix permits (`permits`); the outcome of each host call and each value it
writes through the call's arguments is an owned value of its declared type,
holding no reference, and the outcome meets the postconditions; and each
other input value is of the type the row that receives it declares. The
status a termination carries is an owned value.

The declared type of a written value is that of the place it goes to
(`hostTargets?`): the referent of the parameter the row writes through, and of
a range the element's, for each element the argument selects. The types of the
parameters are part of the boundary [FN-1], the host writes only through its
arguments within the row [HOST-3], and the definition that makes the call
implements its declaration as a body of the language would [SCOPE-3], whose
writes are of the places' types. -/
structure HostMeets (permits : HostPermits) (σ : StateSetting) (hist : Array Event → σ.History)
    (declaration : String → Option (EntrySig σ × σ.Ty × List σ.Ty))
    (arguments : P → ActId → Store → List (RootEntry σ.toRelSetting)) (inputTy : P → Option σ.Ty)
    (c : C) (env : Env) (start : Machine P) : Prop where
  histories : ∀ m : Machine P, Reaches c env start m → permits (Kernel.history m.trace)
  outcomes : ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (store : Store)
    (evs : List RowEvent) (fn : HostFn) (args : List Owned) (waits : Bool) (dest : Place)
    (writes : List Place) (next : P) (sig : EntrySig σ) (ty : σ.Ty) (written : List σ.Ty),
    RunningFrom c env start m s st f →
    execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.host fn args waits dest writes next) →
    declaration fn = some (sig, ty, written) →
    let call := (m.counts f.origin).hostCalls
    let values := env.inputs.hostWrites f.origin call
    (∀ targets, hostTargets? σ (arguments f.point f.act store) ((σ.rowWrites sig.fn).map (·.1)) = some targets →
        hostWritesFit σ targets values = true) ∧
      ResultMeets σ sig ty (arguments f.point f.act store) (.binding f.act sig.contract.result) store
        (hostWritten store ((writes.map st.reached).zip values)) (hist m.trace)
        (env.inputs.hostOutcome f.origin call)
  inputs : ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (store : Store)
    (evs : List RowEvent) (dest : Place) (next : P) (ty : σ.Ty),
    RunningFrom c env start m s st f →
    execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.input dest next) →
    inputTy f.point = some ty →
    let h := env.inputs.inputValue f.origin (m.counts f.origin).inputs
    (∃ w, h = .owned w) ∧ typedHeld σ h ty = true
  status : ∀ n h, env.inputs.termination = some (n, h) → ∃ w, h = .owned w

/-- The machine starts with what the entry's caller owns [PROG-3, EXEC-2]:
every caller establishes it (`EntryStart.Formed`), each frozen object a
reference argument reaches keeps a handle the entry does not end
(`FrozenKept`), and all of it is of its types under one typing of the caller's
bindings and of the objects (`StartTyped`), over the cells chapter 7 reads,
the entry's body and the program's named constants, of which there are none
where none is given. `meets` is what that typing of the objects owes beside
(`StatesMeet`). -/
structure StartFormed {Ty : Type} [DecidableEq Ty] (tc : TypeCells Ty) (entry : Option (Body Ty))
    (start : EntryStart) (meets : (Nat → Ty) → Prop := fun _ => True)
    (constants : List (String × Ty × Owned) := []) : Prop where
  formed : start.Formed
  kept : ∀ b, entry = some b → FrozenKept b start
  typed : ∃ callerTy objectTy, StartTyped tc entry constants start callerTy objectTy ∧ meets objectTy

/-- The state of each shared object of the start is a value of its type, as
chapters 8, 10 and 11 read types, and meets every invariant the type carries
[INV-2]: an atomic statement's block assumes both of the state it finds
[SHARE-2] (`State.atomicEntry`), and each block that ran before owed the
invariants as it ended [REL-3]. Object `i` holds a value of type `objectTy i`, and
`ownType` gives chapter 7's type for a type of the setting. A frozen object's
value gives no such fact: a call that passes a place of it owes them. -/
def StatesMeet {σ : StateSetting} {Ty : Type} (ownType : σ.Ty → Option Ty) (history : σ.History) (store : Store)
    (start : EntryStart) (objectTy : Nat → Ty) : Prop :=
  ∀ (i : Nat) (x : StartObject), start.objects[i]? = some x → x.kind = .shared →
    ∀ ty : σ.Ty, ownType ty = some (objectTy i) →
      typedHeld σ (.owned x.value) ty = true ∧ InvariantsMet σ history store (.state ([], i)) x.value ty

/-- The entry's call passes each parameter's argument under its name, in
order, and after them, for each reference parameter, the reference it passes,
again, under the name of the binding that keeps what the parameter selected at
the entry (`entryName`), as every call of the model binds (`Body.boundNames`,
`entriesPaired`). -/
def Receives {T : Type} (params : List (String × T × Bool)) (args : List (String × Held)) : Prop :=
  (args.take params.length).map (·.1) = params.map (·.1) ∧
    args.drop params.length =
      (params.zip args).filterMap fun x => if x.1.2.2 then some (entryName x.1.1, x.2.2) else none

/-- The entry writes no named constant and no frozen object [CONST-2,
SHARE-1]: no place its row writes through an argument lies under one. -/
def WritesNoFrozen (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ) : Prop :=
  ∀ parts, comparisonParts σ sig a.entry (entryFrame σ sig a).roots = some parts →
    ∀ p ∈ parts, p.writes = true → (∀ x, p.place.root ≠ .constant x) ∧ ∀ o, p.place.root ≠ .frozen o

end Conditions

namespace Reader

variable (R : Reader)

def firstFrame {C : Type} [Code C SourcePt] (machine : C) (start : EntryStart) : Frame SourcePt :=
  { point := Code.entry machine, act := start.act, origin := [] }

/-- The frame an execution of a program whose entry receives `start` starts
in. -/
def entryFrame (src : SourceProgram) (start : EntryStart) : Frame SourcePt :=
  firstFrame (R.code src) start

/-- The start of an execution of a program whose entry receives `start`. -/
def startOf (src : SourceProgram) (start : EntryStart) : Machine SourcePt := startWith (R.code src) start

/-- What the entry function's signature gives its entry. -/
def entrySig (src : SourceProgram) : Option (EntrySig (R.setting src)) :=
  ((R.source src).fn? "main").bind (R.stateParams src).entry

-- spec SCOPE-3 b9816a8784617113
-- spec SCOPE-3 816758ad4dad899a
/-- The condition the safety statement holds on: the trusted base is correct
[SCOPE-3]. Each field is one of its parts, with the sentence that makes it
one.

- `entry`: the implementation establishes the entry's arguments, their
  declared types, their ownership and the entry's requirements, before the
  call [PROG-3], and each object with a state of its type that meets the
  invariants the type carries [INV-2], and the walk of that type [STOR-3]. The
  place an argument lets the entry write is no constant's and
  no frozen object's.
- `host`: the host's execution histories meet appendix B, and the outcomes it
  produces its declarations [HOST-2, HOST-3]. The construct table's rows
  call the host where the reader names a host function's instance
  (`RowParams.target`).
- `supplied` and `definitions`: each definition the build supplies implements
  its declaration [HOST-3, SCOPE-3]. The layout names the entries and
  continuations of the definitions the machine executes.
- `choice`: at each launch an execution reaches, the compiler overlaps only
  what the judgment permits of the place it is made from [PAR-1].

What else the trusted base holds correct, the rest of the compiler and the
runtime, the allocator, the operating system and the target machine, is that
an execution is one of the machine's (`Reaches`): the machine is what they
implement, so there is nothing of them to state about it. The availability of
resources is not a condition: the statements hold for every trusted base's
exhaustion (`Env.exhaust`), which stops an execution [EXEC-8]. -/
structure TrustedBaseFor {C : Type} [Code C SourcePt] (machine : C) (points : PointLayout SourcePt)
    (permits : HostPermits) (src : SourceProgram) (env : Env) (start : EntryStart) : Prop where
  entry : (∃ sig, R.entrySig src = some sig ∧ Receives sig.params start.args ∧
      EntryMeets (R.setting src) sig
        (arrivalRead (R.setting src) (R.history src) referentBinding none [] (firstFrame machine start)
          (startWith machine start)) ∧
      WritesNoFrozen (R.setting src) sig
        (arrivalRead (R.setting src) (R.history src) referentBinding none [] (firstFrame machine start)
          (startWith machine start))) ∧
    StartFormed (R.cells src) (R.bodies src)[0]? start
      (StatesMeet (σ := R.setting src) (R.ownType src) (R.history src (startWith machine start).trace)
        (startWith machine start).store start) ((R.bodies src).constants (Code.consts machine))
  host : HostMeets permits (R.setting src) (R.history src) (R.declaration src) (R.hostArguments src)
    (R.inputTy src) machine env (startWith machine start)
  supplied : SuppliedConfined machine (R.functions src) points
  definitions : SuppliedMeets (R.setting src) (R.history src) (R.declaration src) points machine env
    (startWith machine start)
  choice : PermittedLaunches machine env (R.judges src) (R.views src) (startWith machine start)

abbrev TrustedBase (permits : HostPermits) (src : SourceProgram) (env : Env) (start : EntryStart) :=
  R.TrustedBaseFor (R.code src) (R.layout src) permits src env start

/-! ## The three statements -/

/-- No machine the program's execution reaches from `start` under `env` has a
stuck strand. -/
def NeverStuckOn {C : Type} [Code C SourcePt] (machine : C) (env : Env) (start : EntryStart) : Prop :=
  ∀ m, Reaches machine env (startWith machine start) m →
    ∀ s why, stepStrand machine env m s ≠ .stop (.stuck why)

abbrev NeverStuckAt (src : SourceProgram) (env : Env) (start : EntryStart) : Prop :=
  NeverStuckOn (R.code src) env start

/-- Every arrival in a function of the source, in every execution of the program
from `start` under `env` that overlaps no members (`NoneTaken`), is at a point
with a recorded state, and that state covers it: under the valuation STATE-1 gives the arrival, each
root's version is what the store holds and each fact whose condition holds is
true (`Covers`). The checker records nothing in a definition the build supplies,
so nothing is said of an arrival there (`InSource`). A member that overlaps an earlier one may arrive before the
earlier one has written, so nothing is said of an execution once it overlaps
members; `NeverStuckAt` and `RaceFreeAt` speak of it all the same, and PAR-1
says what every place holds at the end of the members. The states are of the
source's statements, so the arrivals are read as those have them
(`Machine.asStatements`): a member run in order is a statement of the activation
that reached its site [PAR-1, PAR-2]. -/
def FactsHoldOn {C : Type} [Code C SourcePt] (machine : C) (sites : SiteCode) (src : SourceProgram) (env : Env) (start : EntryStart) : Prop :=
  ∀ ms, ExecutionFrom machine env (startWith machine start) ms → (∀ m ∈ ms, NoneTaken m) →
    ∀ x ∈ arrivalsOf (R.setting src) (R.history src) (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens
        referentBinding (fromStart (ms.map (Machine.asStatements sites))), R.InSource src x.1 →
      ∃ st, R.stateAt src (SPt.of x.1) = some st ∧ Covers (R.setting src) st x.2

abbrev FactsHoldAt (src : SourceProgram) (env : Env) (start : EntryStart) : Prop :=
  R.FactsHoldOn (R.code src) (R.code src) src env start

/-- No machine the program's execution reaches from `start` under `env` has a
trace with a race. -/
def RaceFreeOn {C : Type} [Code C SourcePt] (machine : C) (env : Env) (start : EntryStart) : Prop :=
  ∀ m, Reaches machine env (startWith machine start) m → ¬ Race m.trace

abbrev RaceFreeAt (src : SourceProgram) (env : Env) (start : EntryStart) : Prop :=
  RaceFreeOn (R.code src) env start

/-- Linking is a conclusion for every accepted source and input. The
trusted base applies only after the link has produced its rows. -/
def OnExecutions (claim : SourceProgram → Prelude.LinkedSites → Env → EntryStart → Prop) : Prop :=
  ∀ src, R.Accepts src → ∀ env : Env, ∃ c, R.codeFor src env.inputs = some c ∧
    ∀ permits start, R.TrustedBaseFor c (c.layout (R.layout src)) permits src env start →
      claim src c env start

-- spec SAFE-1 8fad4386bed601d2
-- spec SAFE-1 f2993489237d8bce
/-- The first theorem of the safety statement [SAFE-1]: no execution of an
accepted program reaches a stuck state, for every input of the execution,
every host whose histories meet appendix B, every exhaustion of resources and
every start of the entry the trusted base may make. A strand that has not
completed and takes no further step is then in one of the three other stops
(`stops_legally`). -/
def NeverStuck : Prop :=
  R.OnExecutions (fun _ c => NeverStuckOn c)

-- spec SAFE-2 1aefcc7900f2c705
-- spec SAFE-2 f2993489237d8bce
/-- The second theorem of the safety statement [SAFE-2]: every fact the
checker records at a point of an accepted program holds at every arrival there
of an execution that overlaps no members. -/
def FactsHold : Prop :=
  R.OnExecutions (fun src c => R.FactsHoldOn c c.sites src)

-- spec SAFE-3 b931d9b92afe92b0
-- spec SAFE-3 83b5500d3a3125ac
-- spec SAFE-3 f2993489237d8bce
/-- The third theorem of the safety statement [SAFE-3]: no execution of an
accepted program has a race. The order in which atomic statements take effect
is an input of the execution (`Inputs.sharedOrder`), over which the statement
quantifies, so it excludes no order of theirs. -/
def RaceFree : Prop :=
  R.OnExecutions (fun _ c => RaceFreeOn c)

/-- Where no strand is stuck, a strand that has not completed and takes no
further step waits legally, has met resource exhaustion, or belongs to an
execution that has ended [SAFE-1, EXEC-8]. -/
theorem stops_legally {C : Type} [Code C SourcePt] {c : C} {env : Env} {start : EntryStart}
    (h : NeverStuckOn c env start) {m : Machine SourcePt} (hr : Reaches c env (startWith c start) m)
    {s : StrandId} {x : Stop} (hx : stepStrand c env m s = .stop x) :
    (∃ w, x = .waits w) ∨ x = .exhausted ∨ x = .ended := by
  cases x with
  | waits w => exact .inl ⟨w, rfl⟩
  | exhausted => exact .inr (.inl rfl)
  | ended => exact .inr (.inr rfl)
  | stuck why => exact absurd hx (h m hr s why)

end Reader

end Kernel
