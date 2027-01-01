module

public import Whitefoot.LedPlaces
public import Whitefoot.TableOperands
public import Whitefoot.SuppliedSites
public import Whitefoot.StateProof.SuppliedComparison
public import Whitefoot.PlaceTypes
public import Whitefoot.OwnProofs.CreationTrail
public import Whitefoot.OwnProofs.WholeRuns
public import Whitefoot.CallRuns
public import Whitefoot.DescribeStatements.SuppliedOperands
public import Whitefoot.DescribeStatements.SuppliedTables
public import Whitefoot.Unlaunched
public import Whitefoot.PartReadsListed
public import Whitefoot.SafetyPremises.Calls
public import Whitefoot.SafetyPremises.Contexts
public import Whitefoot.SafetyPremises.Ownership
public import Whitefoot.SafetyPremises.Rows

/-!
`DescribePremises.ownership` supplies the chapter 7 answers.
Description and those answers are proved together by induction over machines
(#1967). A piece can use the answers through the newest machine it describes.
-/

@[expose] public section


namespace Kernel

variable {R : Reader}

namespace DescribeProof.GuardedStates

/-- The execution to `m` made or brought the object as one whose state has chapter 7's
type `t`. -/
abbrev Typed (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    (m : Machine SourcePt) (o : ObjId) (t : R.BodyTy) : Prop :=
  CreatedAs (R.started src start received) env (R.bodies src) w.nodeOf m o t

/-- The object is recorded at `n`, where it has the one type `own`. -/
structure OneType (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    (n : Machine SourcePt) (o : ObjId) (own : R.BodyTy) : Prop where
  there : n.obj? o ≠ none
  typed : Typed w src env start received n o own
  one : ∀ t, Typed w src env start received n o t → t = own

end DescribeProof.GuardedStates

/-- Reading a creation from the linked program (#2452). A symbolic
creation belongs to a source node. For a private shared creation the
declaration and operand correspond to the same row and ownership type.
No judgment about the new state's invariants is assumed here. -/
structure CreationSitesRead (w : Witness R) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed) : Prop where
  source : ∀ m s st f store es k walk v d next,
    RunningFrame (R.started src start received) env m s st f →
    execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok store es (.create k walk v d next) →
    ∀ acts x, (SPt.of f.point, acts, x) ∈ (R.symbolic src).objects → w.nodeOf.node f.point ≠ none
  supplied : ∀ m s st f store es walk v d next,
    RunningFrame (R.started src start received) env m s st f → w.nodeOf.node f.point = none →
    execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok store es (.create .shared walk v d next) →
    ∀ own, w.nodeOf.creationType (R.bodies src) f.point .shared = some own →
      ∃ ty, R.SuppliedShare src m s f (f.origin, (m.counts f.origin).creations) ty own

/-- At the handback, the type carried by Some.value is the object's one
recorded state type. #2452 owes this correspondence for the actual close. -/
def CloseHandleTyped (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) : Prop :=
  CloseReturns R src env start received fun args first last result ty state =>
    ∀ o n prior, HandedBack (R.setting src).toRelSetting args first last result ty o n prior →
      ∃ own, DescribeProof.GuardedStates.OneType w src env start received n o own ∧ R.ownType src state = some own

/-- The typing of the objects brought at entry agrees with the witness
on every object present at entry, and the values meet that typing. -/
def StartedStatesMeet {σ : StateSetting} {T : Type} (ownType : σ.Ty → Option T) (history : σ.History)
    (store : Store) (start : EntryStart) (object : Nat → Option T) : Prop :=
  ∃ objectTy : Nat → T, (∀ i x, start.objects[i]? = some x → object i = some (objectTy i)) ∧
    StatesMeet (σ := σ) ownType history store start objectTy

/-- The state types the value a row hands to the creation event. Even
when the destination is a hidden slot, the event gives the content type. -/
def CreationTypesAgree {σ : StateSetting} {T : Type} (ownType : σ.Ty → Option T)
    (st : State σ) (x : String) (node : Node T) : Prop :=
  ∀ ty y from_ own, st.tyOf (st.canon x) = some ty → node.evs.getLast? = some (.share y from_ own) →
    ownType ty = some own

/-- No binding in scope hides a named constant used by a type invariant [TYPE-6]. -/
def ConstantsVisible {σ : StateSetting} (st : State σ) : Prop :=
  ∀ x, (σ.constant x).isSome = true → st.names.lookup x = none

/-- `name` is the name of the function the point `p` belongs to, as far as the
source and the layout say: that of the source function `p` is in, or that of
the library instance the layout marks `p` with. Every point of a definition the
build supplies has one placeholder for its `fn` (`suppliedFn`), so there the
mark alone gives the name. Nothing here says that `p` is in the source, and a
point that is neither in a source function nor marked is left open. -/
structure PointLayout.NamedAt (l : PointLayout SourcePt) (src : Source) (p : SourcePt) (name : String) : Prop where
  source : ∀ f ∈ src.fns, p.fn = f.name → f.name = name
  supplied : ∀ fn, l.supplied p = some fn → fn = name

/-- Chapter 7's callees are the functions the symbolic code names. The name
chapter 9's view gives the body of a point's node is that of the point's
function, in the source or in the library (`functions`, `PointLayout.NamedAt`);
which of the two it is follows from the call that entered it
(`DescribeProof/CalleeNames.lean`), never from the node. Where the
node of a point ends with a call, the call the symbolic code makes there is of
that callee (`calls`), as `sameNode` has it of chapter 9's node. -/
structure CalleesNamed (w : Witness R) (src : SourceProgram) : Prop where
  functions : ∀ (p : SourcePt) (k n : Nat), w.nodeOf.node p = some (k, n) →
    (R.layout src).NamedAt (R.source src) p (w.views.name k)
  calls : ∀ (p : SourcePt) (k j : Nat) (b : Body R.BodyTy) (node : Node R.BodyTy) (e : Ev R.BodyTy) (callee : Nat)
    (writes : List (RPlace R.BodyTy)), w.nodeOf.node p = some (k, j) → (R.bodies src)[k]? = some b →
    b.nodes[j]? = some node → node.evs.getLast? = some e → e.callee = some (callee, writes) →
    ∀ q before (info : CallInfo (R.setting src)) after,
      SymCode.into (R.symbolic src) q = .continuation (SPt.of p) before info after → info.callee = w.views.name callee

/-- The actual signature and its own declaration, before any refinement
to a formal. The caller supplies the cells. Resolution here is of the
declaration's parameter-relative paths, before substituting the operands.
No program point in the supplied body is needed. -/
structure SuppliedRegions {σ : StateSetting} {T K : Type} [TypeSys T] [ContractReads K]
    (sig : EntrySig σ) (tyOf : T → σ.Ty) (actual : Boundary T K) (o : OverlapAt T) : Prop where
  views : CallViewsAgree sig.fn sig tyOf actual
  ranges : ∀ p ∈ actual.params, (p.mode == .rangeRef) = (sig.ranges.lookup p.name).isSome
  listed : ∀ x ty, (x, ty, true) ∈ sig.params →
    ∃ t, (∃ param ∈ actual.params, param.name = x ∧ param.type = t) ∧
      σ.referent ty = some (tyOf t) ∧
      RegionReads.EntryListed σ o.tc actual o (formalReads σ sig x) (tyOf t) t

/-- The symbolic call uses the actual instance's parameter names
(`declaredCall?`, `startedCall?`). Chapter 9 may instead judge the
written formal. A direct site retains exact boundary identity. -/
def SuppliedBinding {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    (path : List String) (name : String) (site : CallSite) (actual formal : Boundary T K) : Prop :=
  if site.callee = name then formal = actual
  else site.callee = String.intercalate "::" path ∧
    StateProof.SuppliedComparison.agrees actual formal site.args = true

open DescribeProof.EntryArguments in
/-- The counterpart of `EntriesRead` for direct calls, at the caller.
The source operand reading identifies the path passed for each reference
and types its places. Position terms use the ordered, frozen inputs.
This only concerns the single calling row, before any library step. -/
def SuppliedEvaluation (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (p entry : SourcePt) (name fn : String) (i : Nat) (site : CallSite)
    (actual : Boundary R.BodyTy R.Clause) (sig : EntrySig (R.setting src)) (tyOf : R.BodyTy → (R.setting src).Ty)
    (o : OverlapAt R.BodyTy) : Prop :=
  letI := R.bodyTypes src
  site.callee = name → RaceFreeRuns (R.started src start received) env →
    ∀ m sid strand fr, NoneTaken m → RunningFrame (R.started src start received) env m sid strand fr →
    fr.point = p → ∀ store events args dests resume,
    execRow strand.reach (Code.rowAt (R.code src) p fr.act) m.store [] =
      .ok store events (.call entry args dests resume) →
    ∀ params : List (RootEntry (R.setting src).toRelSetting),
      sig.params = params.map (fun e => (e.name, e.ty, ((R.setting src).referent e.ty).isSome)) →
      (∀ e ∈ params, (e.name, e.held) ∈ args) → Captures sig m.store params →
      Interpreted (w.realization src) m fr fn i site actual sig tyOf o params

/-- Use the callee token of this statement and phase for the target
lookup. The source site supplies the formal boundary and the selected
instance supplies the actual declaration, including for a start. -/
def SuppliedReading (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) : Prop :=
  letI := R.bodyTypes src
  ∃ tyOf : R.BodyTy → (R.setting src).Ty,
    CallReading (R.source src) (R.stateParams src) tyOf (R.functions src) ∧
    ∀ p offset path target, DescribeProof.EntryCalls.AtToken (R.params src) (R.source src) p offset path →
      (R.params src).target p.fn offset = some target →
      ∀ entry, target.kind = .supplied entry →
      ∀ sig ty written, R.declaration src target.name = some (sig, ty, written) →
      ∀ before info, (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls →
        ∃ fn i f body site actual formal resolve, (R.layout src).site p = some (fn, i) ∧
          (R.functions src).fn? fn = some f ∧ f.body = some body ∧
          (body.node i).callSite? = some site ∧ info.callee = target.name ∧
          boundaryOf (R.functions src) target.name = some actual ∧
          boundaryOf (R.functions src) site.callee = some formal ∧
          SuppliedBinding path target.name site actual formal ∧
          (R.nodeStates src fn i).tc = R.cells src ∧
          SuppliedRegions sig tyOf actual { R.nodeStates src fn i with resolve := resolve } ∧
          SuppliedEvaluation w src env start received p entry target.name fn i site actual sig tyOf
            { R.nodeStates src fn i with resolve := resolve }

/-- What an activation of `b` receives in `args` keeps what the contract of
`callee`, its boundary, reads apart from what the body's row writes, as EFF-5
has it of a call. A captured count needs no place. No place the row writes lies strictly above what a passed
reference the contract reads through selects, or at or above its range's base
or a key set it depends on. -/
def ReadsKeptApart {T K : Type} [TypeSys T] [ContractReads K] (callee : Boundary T K) (b : Body T)
    (args : List (String × Held)) (store : Store) (act : ActId) : Prop :=
  ∀ rd ∈ callee.contractReads, rd.read.isCapturedLength callee.params = false → ∀ v ts,
    (entryName rd.read.param, v) ∈ args → v.targets = some ts → ∀ c ∈ writeEntryPlaces store b act,
      (∀ q ∈ ts, machineRel.properPrefix c q = false) ∧ ∀ q ∈ v.support.places, c.covers q = false

/-- What the implementation passes the entry function keeps the entry's contract
reads apart from its writes (`ReadsKeptApart`). The row is chapter 7's, each
path cut before its first position or window part, as the calls' are
(`cutCallOk`). -/
def EntryReadsApart (w : Witness R) (src : SourceProgram) (start : EntryStart) (received : start.Formed) : Prop :=
  letI := R.bodyTypes src
  ∀ b, (R.bodies src)[0]? = some b → ∀ callee, boundaryOf (R.functions src) (w.views.name 0) = some callee →
    ReadsKeptApart callee b start.args (Machine.start (R.started src start received)).store start.act

/-- The body `b` does not declare by reference a binding that keeps a value a
return at `pos` returns until its activation ends, where the function has
several results: a function returns owned values only [REF-3]. -/
def ReturnSlotsOwned {T : Type} (results : List String) (b : Body T) (pos : SPos) : Prop :=
  results.length ≠ 1 → ∀ i, i < results.length → ∀ t, b.decl? (hiddenName s!"ret{i}" pos) ≠ some (t, .ref)

/-- Which points stand in a function of the source.

- `source`: a point at a node of a body does, and so does a point where a member
  of an overlapped run ends.
- `supplied`: a point of a definition the build supplies does not.
- `entries`: the layout enters each function of the source at its first point. -/
structure PointsPlaced {R : Reader} (w : Witness R) (src : SourceProgram) : Prop where
  source : ∀ p, ((R.layout src).site p).isSome = true ∨ (w.memberEnd p).isSome = true → R.InSource src p
  supplied : ∀ p, ((R.layout src).supplied p).isSome = true → ¬ R.InSource src p
  entries : ∀ g ∈ (R.source src).fns, (R.layout src).entry g.name = some (entryOf g)

/-- The declaration used at calls and the signature of the same body
give each reference parameter the same carried clauses [REL-3]. The
result and the rest of the two place contexts need not coincide. -/
def ParameterClausesAgree {σ : StateSetting} (sig : EntrySig σ) (d : DeclaredFn σ) : Prop :=
  ∀ x ty, (x, ty, true) ∈ sig.params →
    ∀ k, k = PlaceKind.requirement ∨ k = PlaceKind.postcondition →
      (invariantPositions σ.toRelSetting d.ctx).filterMap (carriedAt σ x k) =
        (invariantPositions σ.toRelSetting sig.ctx).filterMap (carriedAt σ x k)

/-- The body and the signature one lookup of a host function selects have each
reference parameter at one index and of one type. The update operand counts
towards the index. The kind recorded for a parameter says whether it takes
a range, and of what, so an empty range is still known as one. -/
def HostReferenceParameters (w : Witness R) (src : SourceProgram)
    (index : Nat) (cb : Body R.BodyTy) (sig : EntrySig (R.setting src)) : Prop :=
  ∀ (k : Nat) x ty rty, sig.params[k]? = some (x, ty, true) →
    (R.setting src).referent ty = some rty → ∃ t, cb.params[k]? = some (x, t, BindMode.ref) ∧
      R.ownType src rty = some t ∧
        w.types.runs index x = (sig.ranges.lookup x).map fun _ => ((R.setting src).entryElement rty).isSome

/-- What the reading gives of the declaration of each host function a call
names, whether or not a run reaches the call: its clauses are those of the
declaration the caller's state has, and its reference parameters those of the
body chapter 7 gives the function. `index` is the body the last event of the
row names, so no activation of the host is needed. -/
def HostDeclared (w : Witness R) (src : SourceProgram) : Prop :=
  ∀ caller offset target, (R.params src).target caller offset = some target →
    ∀ host names, target.kind = .host host names false →
    ∀ sig ty written, R.declaration src target.name = some (sig, ty, written) →
    ∀ d, (R.stateParams src).declared target.name = some d →
      ParameterClausesAgree sig d ∧
      ∀ index cb, w.views.name index = target.name → (R.bodies src)[index]? = some cb →
        HostReferenceParameters w src index cb sig

/-- Each reference parameter holds what a path of the site's argument at
the same index selects, even if that is an empty range. -/
def HostOperands (w : Witness R) (src : SourceProgram) (m : Machine SourcePt)
    (g : Frame SourcePt) (store : Store) (fn : String) (i : Nat) (site : CallSite)
    (sig : EntrySig (R.setting src)) (params : List (RootEntry (R.setting src).toRelSetting)) : Prop :=
  ∀ (k : Nat) x ty rty u, sig.params[k]? = some (x, ty, true) → (R.setting src).referent ty = some rty →
    (params.map (·.held))[k]? = some u → u.targets.isSome = true →
    ∃ paths path l ts, site.args[k]? = some (.ref paths) ∧ path ∈ paths ∧
      (R.nodeStates src fn i).resolve path = some l ∧ u.targets = some ts ∧
      argLocHolds (R.cells src) (w.callVal m g) store g.act l ts u.base = true

open DescribeProof.EntryArguments in
/-- The counterpart of `SuppliedEvaluation` for a call of the host. The control
carries the owned arguments and the places written, but no other reference, so
the operands are those the site's paths select (`HostOperands`). At the
machine that makes the call the boundary chapter 9 has of the function lists
what the declaration reads and writes, and the paths of the site lead to the
operands. The host's answer and later machines have no part in it. -/
def HostInterpreted (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) : Prop :=
  letI := R.bodyTypes src
  ∀ made s strand g, NoneTaken made → RunningFrame (R.started src start received) env made s strand g →
    ∀ store events host args waits dest writes next,
      execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] =
        .ok store events (.host host args waits dest writes next) →
    ∀ sig ty written, R.declaration src host = some (sig, ty, written) →
    ∀ fn i f b site, AtNode (R.functions src) (w.realization src) g.point fn i f b →
      (b.node i).callSite? = some site → site.callee = host →
    ∀ actual, boundaryOf (R.functions src) host = some actual →
    ∀ params, params.map (fun e => (e.name, e.ty, e.held.targets.isSome)) = sig.params →
      HostValuesAgree params args → HostOperands w src made g store fn i site sig params →
      Captures sig made.store params →
      ∃ (tyOf : R.BodyTy → (R.setting src).Ty) (o : OverlapAt R.BodyTy), o.tc = R.cells src ∧
        SuppliedRegions sig tyOf actual o ∧
        Interpreted (w.realization src) made g fn i site actual sig tyOf o params

/-- What the reading of a program gives of the host functions its calls name.
The premises on source functions (`parameterClauses`) and on supplied
definitions (`SuppliedReading`) say nothing of them. #2169 and #2170 prove
`declared`, and #2170 proves `interpreted`, of the reading #2173 gives. -/
structure HostReading (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) : Prop where
  declared : HostDeclared w src
  interpreted : RaceFreeRuns (R.started src start received) env → HostInterpreted w src env start received

/-- Entry selections use the declarations of the caller and the initial
creation list. Ordinary calls obtain their list at the calling row. -/
def EntrySelections (w : Witness R) (src : SourceProgram) (start : EntryStart) (received : start.Formed) : Prop :=
  let store := (Machine.start (R.started src start received) : Machine SourcePt).store
  ∀ b, (R.bodies src)[0]? = some b → ∀ x t v, (x, t, BindMode.ref) ∈ b.params → (x, v) ∈ start.args →
    ∃ z, v.sel? = some z ∧ argSelection (R.cells src) store
      (HandleTypes.withFrozen (stackRootTy (R.bodies src) w.nodeOf [] store)
        (start.creations w.nodeOf.object)) b x t z = true

/-- Whether an arrival at an entry passes activation `act` a reference into a
frozen value. -/
def FrozenArgument (σ : StateSetting) (sig : EntrySig σ) (act : ActId) (a : ArrivalAt σ) : Prop :=
  ∃ x tx held z, (x, tx, true) ∈ sig.params ∧ a.store.get? (Place.binding act x) = some held ∧
    held.sel? = some z ∧ z.storage.root.isFrozen = true

/-- Ordinary storage always has a place type. Where a reference can
select frozen storage, the same map also covers the creation declarations
and the entry selections use the initial declarations. -/
def SitePlaces (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) : Prop :=
  ∃ placeTy, PlaceTypes (R.setting src) (R.cells src) (R.ownType src) placeTy (R.bodies src) w.nodeOf ∧
    (RaceFreeRuns (R.started src start received) env → LaunchesNone (R.started src start received) env →
    ∀ m, Reaches (R.started src start received) env (Machine.start (R.started src start received)) m →
      ∀ sig act (a : ArrivalAt (R.setting src)), a.store = m.store → FrozenArgument (R.setting src) sig act a →
        EntrySelections w src start received ∧ HandleTypes.FrozenImages (w.realized src env start received).run placeTy)

/-- What each piece takes of a program, and the composition with them: that
it is accepted, by a reading that is true of its records and under a trusted
base that is correct; the laws of the setting and the soundness of the
derivation, at an exit's clauses too, whose counts need no element
(`counted`, which `exitDerivationSound` gives of the derivation of part L9 from
`laws`); that the setting reads the validity of references of the trace
(`validity`); and what the other chapters' statements take. `callsRead` says
that chapter 9's boundaries are those of the source, one map giving each of its
types the setting's: without it EFF-5's judgment says nothing of the calls the
symbolic code compares. `suppliedRead` extends the reading to the actual
supplied declarations at their callers, including reads and clauses. `hostRead`
says the same of the host functions, whose calls enter no body. `compared` is EFF-5's judgment in the store of each
call (`ComparedCallsApart`) of an execution that took no parallel group's
permission. `hostPaths` is the path part of that judgment at a call of the host,
which passes nothing to an activation (`ComparedHostPaths`); `comparedHostPaths`
proves it at one machine. `apart` says that the function's row and contract hold two places
apart in the store of each such machine (`RowApartHoldsAt`), and `ranges` that
they do for the elements a range still has where its window lost others
(`RowRangesApartHoldsAt`). `own` says it of the entries of one parameter that EFF-5
compares (`OwnEntriesApartHoldsAt`; #1967, as `apart` and `ranges`). `writes` says that
chapters 7 and 9 list each write the acts make through a reference (`WriteActsListed`;
#2170), without which the row's entry for the write says nothing of the act. No proof
takes it yet: #814 needs it for `ParametersReach.reached`. `callWrites` says that chapter 9
lists the writes a call makes through a reference (`CallWritesListed`, #2170),
which #814 needs for `ParametersReach.called`.
`regions` says that the regions a state reads of a parameter are the paths
chapter 9 compares (`RegionsListed`; #2170), and `ends` that none goes on after a
selection of many elements, below which a path selects nothing
(`AllSelectionsEnd`; #2090 takes the condition away). `parts` says that the row or the
contract names what chooses the slot of a ring's subscript and the payload of a value
(`PartReadsListed`; #2170), without which a parameter's version and the store can lead
a path to two places. `entries` says what `regions`
does of the regions a caller compares at a function's entry (`EntryRegionsListed`;
#2170). `parameterClauses` compares the carried clauses at each reference
parameter of a body with the declaration callers read (#2170), and
`entered` says what an activation finds of its regions there (`EntriesRead`; #814).
`callPaths` and `callRuns` say what the cover of a call's writes by its row takes
of the program's paths and of the machines passed (`CallPathsRead`,
`CallsRunCovered`), which the store after a call rests on.
`runs` says that a point is one node in the views of chapters 7 and 9, which read one
value for a symbol there (`RunsAgree`; #762 for the nodes and #2088 for the values).
`placed` says which points the source's functions have and which the library
definitions (`PointsPlaced`; #762, and #2452 for the definitions it links).

`paths` and `summaries` say of chapter 9's view what the reading of a program
gives (#2170, #762): place resolution takes a path step by step
(`PathsResolveByStep`), and no path of a row or a contract names an unknown
descendant. With them EFF-5's judgment of a
contract's read says what no write of the call lies above (`ReturnsReadThere`).

`callees` says that the views name one callee at each call (`CalleesNamed`), so
what the callee's clauses read is what EFF-5 compared; the reading of a program
gives it (#2170). `typed` says that the setting's judgment of a value is
chapter 7's, `fitsTy` (#2087). `entryReads` is EFF-5's comparison of the
entry's own arguments (`EntryReadsApart`), which no call in the program makes.
It has the limit the calls have (#2018).

The last eight are of the functions with no source body
(`SuppliedConditions.lean` and `SuppliedTables.lean`): `declarations` and `hostArguments`, that a caller's
state and the trusted base agree on the declaration, and on the postconditions and the places written with
the arguments passed (#2173). The fields `tableRows`, `keeps` and `guards` describe
what a library function does beyond its declaration, and `closes` and `closeTypes`
the state a close hands back and its type (#2452). `suppliedTables` says what the
store after a library call takes of the declarations, the linked rows and the
operation table (#2173 and #2452).

`types` and `bindings` say that chapter 7's view of the program gives its
types and bindings the types this part's view does (`Reader.ownType`). The
body of a function is the one the witness maps the function's points to. An
object the execution starts with has a type in chapter 7's view alone, and
its handles reach the atomic statements through the bindings of both.
`returnSlots` says that no such body declares the slot of a returned value by
reference (`ReturnSlotsOwned`), which is [REF-3]'s (#2170, as `bindings`). The
source gives such a slot no type, so `bindings` says nothing of it.

`started` says that the state of each such object is a value of the type the
witness gives it: the trusted base says so under some typing of the start
(`StartFormed.typed`), and the handle a statement begins on is typed by the
witness's (`CreatedAs`). `created` says that the value a row makes an object
with has the type of the event that makes it in chapter 7's body.
`constantsSeen` says that no state has a binding in scope under the spelling of
a named constant, which TYPE-6 forbids: a type invariant names the constants it
reads by their spellings, and a state in which a binding hides one judges the
invariant of the binding. -/
structure SitePremises (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed) : Prop where
  accepts : R.Accepts src
  reads : R.Reads src
  types : TypesMatch (R.stateParams src) (R.cells src) (R.ownType src)
  places : SitePlaces w src env start received
  bindings : ∀ f ∈ (R.source src).fns, ∀ (p : SourcePt) (k n : Nat) (b : Body R.BodyTy),
    p.fn = f.name → w.nodeOf.node p = some (k, n) → (R.bodies src)[k]? = some b →
      BindingsMatch (R.params src) (R.stateParams src) (R.source src) (R.ownType src) f b
  returnSlots : ∀ f ∈ (R.source src).fns, ∀ (p : SourcePt) (k n : Nat) (b : Body R.BodyTy),
    p.fn = f.name → w.nodeOf.node p = some (k, n) → (R.bodies src)[k]? = some b →
      ReturnSlotsOwned f.results b p.pos

  started : StartedStatesMeet (σ := R.setting src) (R.ownType src) (R.history src (R.startOf src start).trace)
    (R.startOf src start).store start w.nodeOf.object
  creationSites : CreationSitesRead w src env start received
  created : ∀ (p : SourcePt) (acts : List (Act (R.setting src))) (x : String) (st : State (R.setting src))
    (k n : Nat) (b : Body R.BodyTy) (node : Node R.BodyTy),
    (SPt.of p, acts, x) ∈ (R.symbolic src).objects → R.stateAt src (SPt.of p) = some st →
      w.nodeOf.node p = some (k, n) → (R.bodies src)[k]? = some b → b.nodes[n]? = some node →
      CreationTypesAgree (R.ownType src) (st.applyAll acts) x node
  constantsSeen : ∀ p st acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
    acts = pre ++ post → ConstantsVisible (st.applyAll pre)
  base : R.TrustedBase permits src env start
  laws : StateLaws (R.setting src)
  counted : DerivesCountedSound (R.setting src) (R.derives src)
  validity : ReadsTrace (R.setting src) (R.history src)
  ownership : OwnershipPremises w src env start received
  calls : CallPremises w src env start received
  contexts : ContextPremises w src env start received
  rows : RowPremises w src env start received
  callsRead : letI := R.bodyTypes src; ∃ tyOf : R.BodyTy → (R.setting src).Ty,
    CallReading (R.source src) (R.stateParams src) tyOf (R.functions src)
  suppliedRead : SuppliedReading w src env start received
  hostRead : HostReading w src env start received
  compared : RaceFreeRuns (R.started src start received) env → ∀ m, NoneTaken m →
    ComparedCallsApart w src env start received m
  hostPaths : RaceFreeRuns (R.started src start received) env → ∀ m, NoneTaken m →
    ComparedHostPaths w src env start received m
  paths : letI := R.bodyTypes src; PathsResolveByStep (R.functions src) (w.realization src)
  summaries : letI := R.bodyTypes src; ∀ f ∈ R.functions src, f.boundary.NamesNoSummary
  callees : CalleesNamed w src
  typed : ∀ (t : (R.setting src).Ty) (s : R.BodyTy), R.ownType src t = some s →
    ∀ u, (R.setting src).typed u t = fitsTy (R.cells src) s u
  entryReads : EntryReadsApart w src start received
  apart : RaceFreeRuns (R.started src start received) env → ∀ m, NoneTaken m →
    letI := R.bodyTypes src; RowApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) m
  ranges : RaceFreeRuns (R.started src start received) env → ∀ m, NoneTaken m →
    letI := R.bodyTypes src; RowRangesApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) m
  own : RaceFreeRuns (R.started src start received) env → ∀ m, NoneTaken m →
    letI := R.bodyTypes src; OwnEntriesApartHoldsAt (R.started src start received) env (R.functions src) (w.realization src) m
  writes : WriteActsListed ((R.symbolic src).transfers (R.derives src)) w.nodeOf.node (R.bodies src)
    (writtenPaths (R.functions src) (R.nodeStates src) w.views)
  tableOperands : TableOperandsListed ((R.symbolic src).calls (R.derives src))
  tablePaths : TablePathsListed ((R.symbolic src).calls (R.derives src)) (R.source src).fns w.nodeOf.node
    (R.functions src) (R.nodeStates src) w.views
  callWrites : CallWritesListed ((R.symbolic src).calls (R.derives src)) w.nodeOf.node
    (contributedPaths (R.functions src) (R.nodeStates src) w.views)
  regions : letI := R.bodyTypes src
    RegionReads.RegionsListed (R.setting src) (R.cells src) ((R.symbolic src).transfers (R.derives src)) w.nodeOf.node
      (R.bodies src) (R.functions src) (R.nodeStates src) w.views
  ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src))
  parts : PartReadsListed (R.derives src) ((R.symbolic src).transfers (R.derives src))
  entries : letI := R.bodyTypes src
    RegionReads.EntryRegionsListed (R.setting src) (R.cells src)
      ((R.source src).fns.filterMap fun g => ((R.stateParams src).entry g).map fun sig => (entryOf g, sig))
      w.nodeOf.node (R.bodies src) (R.functions src) (R.nodeStates src) w.views
  parameterClauses : ∀ g ∈ (R.source src).fns, ∀ sig, (R.stateParams src).entry g = some sig →
    ∀ d, (R.stateParams src).declared g.name = some d → ParameterClausesAgree sig d
  entered : RaceFreeRuns (R.started src start received) env → EntriesRead w src env start received
  callPaths : letI := R.bodyTypes src
    CallPathsRead (R.bodies src) (R.functions src) (w.realization src) w.views
  callRuns : RaceFreeRuns (R.started src start received) env → ∀ (ms : Nat → Machine SourcePt) (p : Nat),
    RunTo (R.started src start received) env ms p → NoneTaken (ms p) →
      letI := R.bodyTypes src
      CallsRunCovered (R.started src start received) env (R.functions src) (w.realization src) ms p
  runs : RunsAgree w.views w.nodeOf (w.realization src) w.ownVal
  placed : PointsPlaced w src
  declarations : DeclarationsAgree R src
  hostArguments : HostArgumentsAgree R src env start
  tableRows : TableRowsFollowed R src env start
  suppliedTables : DescribeProof.Returns.SuppliedTables R src env start
  closes : ClosesHandBackState R src env start received
  closeTypes : CloseHandleTyped w src env start received
  keeps : SuppliedKeepsParameters R src env start
  guards : SuppliedGuardsDefined R src env start

/-- What every piece but the exit's takes of the derivation. -/
theorem SitePremises.sound {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : SitePremises w permits src env start received) :
    DerivesSound (R.setting src) (R.derives src) := h.counted.sound

/-- Each overlap site of a code is a run of calls. -/
def SitesRunCalls (c : SiteCode) : Prop :=
  ∀ s ∈ c.sites, s.form = .run ∧ ∀ f, c.base.source.fn? s.fn = some f → ∀ p ∈ s.positions, ∀ pi,
    posInfo f p = some pi → callStatement c.base.params c.base.source pi.stmt = true

/-- The root typing used for the arguments also places the storage
of every range, even one with no elements. -/
def ArgumentsLocated (σ : StateSetting) (sig : EntrySig σ) (a : ArrivalAt σ) : Prop :=
  (∃ T : Root → Option σ.Ty,
    (∀ x ty isRef p, (x, ty, isRef) ∈ sig.params → a.place x = some p → p.path = [] ∧ T p.root = some ty) ∧
    (∀ x tx p h ty, (x, tx, true) ∈ sig.params → a.place x = some p → a.store.get? p = some h →
      σ.referent tx = some ty → ∀ u ∈ h.typedPlaces ty, PlaceLed σ T a.store u.1 u.2 ∨
        (∀ row, (x, row) ∉ σ.rowWrites sig.fn) ∧ PlaceWord σ T a.store u.1 ∧ WordType σ u.2) ∧
    ∀ x tx p base es ks ty, (x, tx, true) ∈ sig.params → a.place x = some p →
      a.store.get? p = some (.range base es ks) → σ.referent tx = some ty →
      ∃ u, PlaceLed σ T a.store base.toPlace u ∧ (∀ y ∈ es, ∃ k, y = base.below [Layout.slots, k]) ∧
        ∀ tag path el, TypeStep σ tag u path el → ∃ k, path = [Layout.slots, k]) ∧
  ∀ x tx p b es ks ty, (x, tx, true) ∈ sig.params → a.place x = some p → a.store.get? p = some (.range b es ks) →
    σ.referent tx = some ty → ∀ e ∈ es, b.covers e = true ∧ (slotUnder σ ty (e.path.drop b.path.length)).isSome = true

/-- No reference of a store selects, or depends on, a place of a frozen value. -/
def ReferencesOrdinary (store : Store) : Prop :=
  ∀ (r : Root) (v : Held), store.root? r = some v → ∀ q ∈ v.places, q.root.isFrozen = false

theorem ReferencesOrdinary.no_frozen_argument {σ : StateSetting} {a : ArrivalAt σ}
    (ordinary : ReferencesOrdinary a.store) (sig : EntrySig σ) (act : ActId) :
    ¬ FrozenArgument σ sig act a := by
  rintro ⟨x, _, held, z, _, found, sel, frozen⟩
  have part : z.storage ∈ held.places := by
    cases held with
    | owned => cases sel
    | ref => cases sel; exact List.mem_cons_self
    | range => cases sel; exact List.mem_append_right _ List.mem_cons_self
  have plain := ordinary (.binding act x) held found z.storage part
  exact Bool.false_ne_true (plain.symm.trans frozen)

theorem sitePlaces_of_ordinary {w : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed}
    (ordinary : RaceFreeRuns (R.started src start received) env → LaunchesNone (R.started src start received) env →
      ∀ m, Reaches (R.started src start received) env (Machine.start (R.started src start received)) m →
        ReferencesOrdinary m.store) :
    SitePlaces w src env start received ↔
      ∃ placeTy, PlaceTypes (R.setting src) (R.cells src) (R.ownType src) placeTy (R.bodies src) w.nodeOf := by
  constructor
  · rintro ⟨placeTy, types, _⟩
    exact ⟨placeTy, types⟩
  · rintro ⟨placeTy, types⟩
    refine ⟨placeTy, types, ?_⟩
    intro free quiet m reach sig act a store frozen
    have plain : ReferencesOrdinary a.store := by rw [store]; exact ordinary free quiet m reach
    exact (plain.no_frozen_argument sig act frozen).elim

theorem ReferencesOrdinary.roots {store : Store} (h : ReferencesOrdinary store) {r : Root} {v : Held} {ts : List Place}
    (root : store.root? r = some v) (targets : v.targets = some ts) :
    ExitFacts.rootsOf ts v.support (·.isFrozen = false) := by
  have all := h r v root
  unfold Held.places at all
  rw [targets] at all
  exact ⟨fun q hq => all q (List.mem_append_left _ hq), fun q hq => all q (List.mem_append_right _ hq)⟩

/-- No reference an execution holds leads into a frozen value, at a machine or
as a row ends, and no row accesses one. Chapter 7's arrivals agree with the
machine at the roots a strand reads by itself (`StrandLocal.Readable`), which
no frozen value is. #2121 extends that agreement to the values the strand's
handles name and removes this premise. -/
def FrozenUnread {C P : Type} [Code C P] (c : C) (env : Env) : Prop :=
  ∀ m : Machine P, Reaches c env (Machine.start c) m → ReferencesOrdinary m.store ∧
    ∀ (s : StrandId) (st : Strand P) (f : Frame P) (store : Store) (evs : List RowEvent) (ctl : Control P),
      RunningFrame c env m s st f → execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl →
        ReferencesOrdinary store ∧ ∀ a ∈ RowEvent.accesses evs, a.place.root.isFrozen = false

/-- The last reference the trace records for each binding selects, and depends
on, no place of a frozen value. A binding the store no longer holds still has
its record, so `FrozenUnread` does not say this. #2279 removes both premises. -/
def RecordsOrdinary {C P : Type} [Code C P] (c : C) (env : Env) : Prop :=
  ∀ m : Machine P, Reaches c env (Machine.start c) m → ∀ (r : Root) (i : Nat) (ts : List Place) (b : RefSupport),
    lastBind m.trace r = some (i, ts, b) → ExitFacts.rootsOf ts b (·.isFrozen = false)

/-- What each piece takes of a program (`SitePremises`), and that no execution
of it launches a parallel group (`unlaunched`). The pieces read a running frame
in its own activation, at a point that saves no caller. A member's frame is
neither, so #2253 proves the pieces for members run in order and removes
`unlaunched`. Chapter 7's conclusions do not take it, and neither do the
statements of what a group's own steps do (`EverySited`). It speaks of whole
executions, so a program that launches a group in any of them has no conclusion
here even at the machines before the launch. -/
structure DescribePremises (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed) : Prop extends SitePremises w permits src env start received where
  unlaunched : LaunchesNone (R.started src start received) env
  frozenUnread : FrozenUnread (P := SourcePt) (R.started src start received) env
  recordsOrdinary : RaceFreeRuns (R.started src start received) env →
    RecordsOrdinary (P := SourcePt) (R.started src start received) env

/-- What a piece takes of one execution in which no overlap site's permission is
taken: every machine before the newest is described. The members that run are
calls (`CallsOrLaunch`). A run of calls that reads references first leaves a
`.launch` frame. The pieces speak of it too, but `piecesDescribe` uses them only
while every machine satisfies `CallsOnly`, and `EveryViewed` from the first
that does not. -/
structure DescribedSoFar (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  execution : Execution (R.started src start received) env (m :: prior)
  inOrder : NoneTaken m
  calls : ∀ n ∈ m :: prior, n.CallsOrLaunch (R.code src)
  before : R.DescribedBefore src env start prior

/-- A statement of every program a piece takes, where no execution has a race,
and of every execution of it in which no overlap site's permission is taken and
every machine satisfies `CallsOrLaunch`. -/
def EveryDescribed (S : ∀ (_ : Reader) (_ : SourceProgram) (_ : Env) (_ : EntryStart) (_ : Machine SourcePt)
    (_ : List (Machine SourcePt)), Prop) : Prop :=
  ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed),
    DescribePremises w permits src env start received → RaceFreeRuns (R.started src start received) env →
      ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
        DescribedSoFar (R := R) src env start received m prior → S R src env start m prior

/-- `EveryDescribed`, with programs that launch groups of calls among them. -/
def EverySited (S : ∀ (_ : Reader) (_ : SourceProgram) (_ : Env) (_ : EntryStart) (_ : Machine SourcePt)
    (_ : List (Machine SourcePt)), Prop) : Prop :=
  ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed),
    SitePremises w permits src env start received →
      SitesRunCalls (R.code src) ∨ LaunchesNone (R.started src start received) env →
        RaceFreeRuns (R.started src start received) env →
          ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
            DescribedSoFar (R := R) src env start received m prior → S R src env start m prior

end Kernel
