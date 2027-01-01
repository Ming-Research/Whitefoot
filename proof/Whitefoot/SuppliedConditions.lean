module

public import Whitefoot.RelSubstitution
public import Whitefoot.DescribeStatements.Began
public import Whitefoot.Prelude.Boundary
public import Whitefoot.SafetyPremises.States
public import Whitefoot.OwnProofs.PlaceConditions

/-!
# What calls of library and host functions rest on (part L8)

A library function has a definition the build supplies, and a host function
none at all: the source has no body of either. A caller's state reads a call of
one by its declaration alone (`SourceStateParams.declared`), and the trusted
base says that the definition, or the host, does what the declaration
`Reader.declaration` gives says (`SuppliedMeets`, `HostMeets`). These facts stand
between the two, and none is part of the trusted base:

- `DeclarationsAgree` and `HostArgumentsAgree` (#2173): the two declarations are
  one, but for what a close of a shared object hands back, and a host call's
  written postconditions hold with the arguments its row passed.
- `TableRowsFollowed` (#2452): a library function that is a row of the operation
  table does what the row's cells say.
- `ClosesHandBackState` (#2452): a close of the last handle gives the value the
  object's state held while no strand held the object.
- `SuppliedKeepsParameters` (#2452): a library function leaves the references it
  was passed as they were, and values of their types behind them.
- `SuppliedGuardsDefined` (#2452): a guard a library function waits at is
  defined.

Use the `For` forms of the table, parameter and close conditions with
the code prepared by `Reader.codeFor` and its linked layout. The original
abbreviations use the source sites alone, which stop at `whyUnlinked`
on a supplied point.
-/

@[expose] public section


namespace Kernel

variable (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)

/-! ## The two declarations -/

/-- Whether a call in the source names a function of the name `fn` that closes a
handle and hands back the object's state (`CallTarget.closes`). -/
def Reader.Closes (fn : String) : Prop :=
  ∃ caller offset t, (R.params src).target caller offset = some t ∧ t.name = fn ∧ t.closes = true

/-- The contract `c` with more postconditions after its own. -/
def Contract.promising (c : Contract) (more : List Ensures) : Contract :=
  { c with ensures := c.ensures ++ more }

/-- What a caller's state reads of the instance `t` is what the trusted base
speaks of: one function of the reader's program with no source body, whose
declarations have the same parameters, modes, ranges, types, context and written
contract. The caller's contract has beside it only the type invariants of the
state a close hands back (`Prelude.closedInvariants`), which no definition
promises (`ClosedStatesHold`).

- `formed`, `plain`: the declaration is formed as acceptance asks of a source
  function's (`EntrySig.formed`), and no parameter is spelled as a reserved
  name: a referent's root (`x^`), a binding of a body (`x@p`) or what a reference
  parameter held at entry (`$inx`). A source parameter is none by its spelling
  [LEX-5].
- `referents`: the type used by `callInfoBy` identifies exactly the reference
  parameters marked by the signature. `ranges` distinguishes range references.
- `result`: a declaration of one result gives it the type `ty`, and `ty` has a
  field for each of several, in their order [FN-1].
- `supplied`: a library or host call adds no automatic type postconditions
  [REL-3]. Its two contexts must still agree on the requirements.
- `entered`: a call of a library function enters it at the point the layout
  gives it, which is in no function of the source.
- `rows`: the setting's row of the function writes through its reference
  parameters.
- `host`: the row calls the host by the instance's name, and writes what the
  setting's row of it writes, in that order, each entry the whole referent of its
  parameter (`hostTargets?`). A host function closes no shared object. No
  postcondition of one reads through a reference [PRE-2], as the caller adds it
  (`Ensures.atResult`), since the machine binds no parameter of a host call. -/
structure DeclarationAgrees (t : CallTarget) (sig : EntrySig (R.setting src)) (ty : (R.setting src).Ty)
    (written : List (R.setting src).Ty) (d : DeclaredFn (R.setting src)) : Prop where
  formed : sig.formed = true
  plain : ∀ x ∈ t.params.map (·.1), referentBinding x = none ∧ declaredInBody x = false ∧ isEntryName x = false
  name : sig.fn = t.name
  params : sig.params.map (·.1) = t.params.map (·.1) ∧ d.params = t.params.map (·.1)
  modes : sig.params.map (·.2.2) = t.params.map (·.2 != .owned)
  referents : ∀ p ∈ sig.params, ((R.setting src).referent p.2.1).isSome = p.2.2
  ranges : ∀ p ∈ t.params, (sig.ranges.lookup p.1).isSome = (p.2 == .rangeRef)
  result : d.resultTy = ty ∧
    (d.ctx.results.map (·.2) = [ty] ∨ ∀ i r, d.ctx.results[i]? = some r → (R.setting src).field ty r.1 = some (i, r.2))
  types : d.ctx.params = sig.params.map fun (x, ty, _) => (x, ty)
  context : ∀ x, x ∈ invariantPositions (R.setting src).toRelSetting sig.ctx ↔
    x ∈ invariantPositions (R.setting src).toRelSetting d.ctx
  supplied : d.ctx.supplied = true
  contract : d.contract =
    sig.contract.promising (if t.closes then Prelude.closedInvariants (R.setting src) ty else [])
  /-- Neither substitution in a close captures a free name of the
  invariant. This concerns resolved names, including those of constants. -/
  closeNames : t.closes = true → ∀ i state, (R.setting src).payloadField ty "Some" "value" = some (i, state) →
    ∀ c ∈ (R.setting src).carries state,
      let clause := (R.setting src).carriedClause c
      RelSubst.StatedOver (fun y => y = clause.1 ∨ y ≠ "closed state" ∧ y ≠ sig.contract.result) clause.2
  /-- The state a close hands back carries clauses formed in the scope of
  their binder and constants, before the caller adds its parameters. -/
  closeFormed : t.closes = true → ∀ i state, (R.setting src).payloadField ty "Some" "value" = some (i, state) →
    carriedUnformed (R.setting src) state = []
  entered : ∀ e, t.kind = .supplied e →
    (R.layout src).entry t.name = some e ∧ (R.layout src).supplied e = some t.name ∧
      (R.source src).fn? e.fn = none
  rows : ∀ w ∈ (R.setting src).rowWrites t.name, w.1 ∈ t.referenceParams
  host : ∀ fn writes ends, t.kind = .host fn writes ends →
    fn = t.name ∧ t.closes = false ∧ writes = ((R.setting src).rowWrites t.name).map (·.1) ∧
      (∀ w ∈ (R.setting src).rowWrites t.name, w.2 = { path := [] }) ∧
      ∀ e ∈ sig.contract.ensures, ∀ u ∈ (e.atResult sig.contract.result).1.readUses, u.selection = none
  /-- Appendix B postconditions compare values, including payloads of the
  result. Their truth survives a change of store that preserves constants.
  The absence of selected names alone does not exclude every dereference. -/
  hostStable : ∀ fn writes ends, t.kind = .host fn writes ends →
    ∀ e ∈ sig.contract.ensures, (e.atResult sig.contract.result).1.stable = true
  /-- The target of a host call has no operation-table entry. Its effect
  row can still select destinations, including whole ranges. -/
  hostNoRow : ∀ fn writes ends, t.kind = .host fn writes ends →
    (R.setting src).rowOp t.name = none

/-- Each instance that a call of the source names has both declarations, and
they agree (`DeclarationAgrees`). #2173 proves it. -/
def DeclarationsAgree : Prop :=
  ∀ caller offset t, (R.params src).target caller offset = some t →
    ∃ sig ty written d, R.declaration src t.name = some (sig, ty, written) ∧
      (R.stateParams src).declared t.name = some d ∧ DeclarationAgrees R src t sig ty written d

/-- What a parameter's value selects in the store: the places its reference
names, or none of a value. -/
def selectedBy {σ : RelSetting} (params : List (RootEntry σ)) (x : String) : List Place :=
  ((params.find? (·.name == x)).bind (·.held.targets)).getD []

/-- The values passed to the host in declaration order (`enterTarget`).
A reference selects storage and contributes no value, including when the call
ends the execution. -/
abbrev HostValuesAgree {σ : RelSetting} (params : List (RootEntry σ)) (args : List Owned) : Prop :=
  (params.filterMap fun e => match e.held with | .owned w => some w | _ => none) = args

/-- What the caller passed, as in `ArgumentsGiven`. The control carries the
owned arguments even where the row consumed their bindings. Its places are
those selected before the strand redirects them. -/
def HostPassed (σ : StateSetting) (sig : EntrySig σ) (args : List Owned) (writes : List Place)
    (params : List (RootEntry σ.toRelSetting)) (targets : List (Place × σ.Ty)) : Prop :=
  params.map (fun e => (e.name, e.ty, e.held.targets.isSome)) = sig.params ∧
    (∀ e ∈ params, e.held.base.isSome = (sig.ranges.lookup e.name).isSome) ∧
    HostValuesAgree params args ∧
    hostTargets? σ params ((σ.rowWrites sig.fn).map (·.1)) = some targets ∧ targets.map (·.1) = writes

/-- The postconditions read the same facts with the actual parameters as
with the roots the trusted contract reads. This concerns only the contract,
independently of any particular outcome. -/
def HostPostsAgree (σ : StateSetting) (sig : EntrySig σ) (ty : σ.Ty)
    (read passed : List (RootEntry σ.toRelSetting)) (root : Root) (store : Store) : Prop :=
  ∀ after history v, ResultMeets σ sig ty read root store after history v →
    ResultMeets σ sig ty passed root store after history v

/-- In particular, a close with no postcondition needs no reading of the
consumed directory. The type of the outcome does not depend on the roots. -/
theorem hostPostsAgree_empty {σ : StateSetting} {sig : EntrySig σ} (empty : sig.contract.ensures = [])
    (ty : σ.Ty) (read passed : List (RootEntry σ.toRelSetting)) (root : Root) (store : Store) :
    HostPostsAgree σ sig ty read passed root store := by
  intro after history v h
  exact ⟨h.1, h.2.1, fun e he => by rw [empty] at he; cases he⟩

/-- What `Reader.hostArguments` reads agrees with what the caller passed. #2173
owes both halves. The postconditions read the same (including the start and end
of an I/O call), and the parameters the row writes through select the same
places, of the same types (`hostTargets?`), so what the trusted base says of each
written value is said of the place it goes to. The reader of the store left by
the row need not reconstruct an unmentioned argument that the row moved. -/
def HostArgumentsAgree : Prop :=
  ∀ (m : Machine SourcePt) (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (store : Store)
    (evs : List RowEvent) (fn : HostFn) (args : List Owned) (waits : Bool) (dest : Place) (writes : List Place)
    (next : SourcePt) (sig : EntrySig (R.setting src)) (ty : (R.setting src).Ty) (written : List (R.setting src).Ty),
    RunningFrom (R.code src) env (R.startOf src start) m s st f →
    execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok store evs (.host fn args waits dest writes next) →
    R.declaration src fn = some (sig, ty, written) →
    ∀ params targets, HostPassed (R.setting src) sig args writes params targets →
      HostPostsAgree (R.setting src) sig ty (R.hostArguments src f.point f.act store) params
          (.binding f.act sig.contract.result) store ∧
        hostTargets? (R.setting src) (R.hostArguments src f.point f.act store)
          (((R.setting src).rowWrites sig.fn).map (·.1)) = some targets

/-! ## What the definitions do beyond their postconditions -/

/-- The parameters of a supplied definition as its entry has them, in the
machine `m₀` in which frame `f₀` of strand `s₀` stands there. -/
def Reader.enteredWith (sig : EntrySig (R.setting src)) (m₀ : Machine SourcePt) (s₀ : StrandId)
    (f₀ : Frame SourcePt) : List (RootEntry (R.setting src).toRelSetting) :=
  (_root_.Kernel.entryFrame (R.setting src) sig
    (arrivalRead (R.setting src) (R.history src) referentBinding none s₀ f₀ m₀)).roots

/-- A library function that is a row of the operation table does what the row's
cells say [OP-17]: where a call entered with its conditions met returns, the
windows its parameters name hold what the row gives at the operands they had,
and the result is the row's (`rowExecuted`). Its postconditions speak of the
windows' lengths alone, so this says more than the trusted base does. It holds
of a function that is no row without a premise. #2452 proves it of the
definitions it links. -/
def TableRowsFollowedFor {C : Type} [Code C SourcePt] (code : C) (layout : PointLayout SourcePt) : Prop :=
  ∀ m₀ s₀ st₀ f₀ m s st f fn sig ty written,
    SuppliedRunsFor (R := R) src env start code layout m₀ s₀ st₀ f₀ m s st f fn sig ty written →
    ∀ store evs rs, execRow st.reach (Code.rowAt code f.point f.act) m.store [] = .ok store evs (.ret rs) →
      rowExecuted (R.setting src) fn (R.enteredWith src sig m₀ s₀ f₀)
        { name := sig.contract.result, root := .binding f.act sig.contract.result, held := .owned (packResults rs), ty }
        m₀.store store = true

abbrev TableRowsFollowed := TableRowsFollowedFor R src env start (R.code src) (R.layout src)

/-- The state a close hands back in its result `v`, of the type `ty`: the
payload of `Some`, where it holds that. -/
def closedState? (σ : RelSetting) (ty : σ.Ty) (v : Owned) : Option Owned :=
  match σ.variants ty, v.tag?, σ.payloadField ty "Some" "value" with
  | some vs, some tag, some (i, _) => if indexIn "Some" vs == some tag then v.at? [i] else none
  | _, _, _ => none

/-- The two obligations of a close concern the same execution. Its lists run
newest first. The entry is the machine reached by the actual call or start,
and the final row returns the variant that carries the state [STATE-2]. -/
def CloseReturnsFor {C : Type} [Code C SourcePt] (code : C) (layout : PointLayout SourcePt)
    (received : start.Formed)
    (P : List (RootEntry (R.setting src).toRelSetting) → List (Machine SourcePt) → List (Machine SourcePt) →
      Owned → (R.setting src).Ty → (R.setting src).Ty → Prop) : Prop :=
  ∀ m₀ s₀ st₀ f₀ m s st f fn sig ty written, R.Closes src fn →
    SuppliedRunsFor (R := R) src env start code layout m₀ s₀ st₀ f₀ m s st f fn sig ty written →
    ∀ made earlier later, DescribeProof.Began (⟨code, start, received⟩ : Started C) made m₀ s₀ f₀ →
      Execution (⟨code, start, received⟩ : Started C) env (m :: later) →
      FrameSlot.Same (m₀ :: made :: earlier) (m :: later) s₀ s st₀ st f₀ f →
    ∀ store evs rs, execRow st.reach (Code.rowAt code f.point f.act) m.store [] = .ok store evs (.ret rs) →
    ∀ vs tag i state, (R.setting src).variants ty = some vs → (packResults rs).tag? = some tag →
      indexIn "Some" vs = some tag → (R.setting src).payloadField ty "Some" "value" = some (i, state) →
      P (R.enteredWith src sig m₀ s₀ f₀) (m₀ :: made :: earlier) (m :: later) (packResults rs) ty state

abbrev CloseReturns := CloseReturnsFor R src env start (R.code src) (R.layout src)

/-- The state of the object named by an argument, while unheld during
this close, is exactly the value handed back. -/
structure HandedBack (σ : RelSetting) (args : List (RootEntry σ)) (first last : List (Machine SourcePt))
    (result : Owned) (ty : σ.Ty) (o : ObjId) (n : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  handle : ∃ e ∈ args, e.held = .owned (.handle o)
  since : first <:+ (n :: prior)
  untilReturn : (n :: prior) <:+ last
  free : ∀ y ∈ n.strands, o ∉ y.holding
  value : ∃ v, closedState? σ ty result = some v ∧ n.store.get? { root := .state o, path := [] } = some (.owned v)

/-- Every selected Some route gives a handback, including the existence of
its payload. The invariant follows separately from ObjectStatesHold. #2452
proves this of the definition it links. -/
def ClosesHandBackStateFor {C : Type} [Code C SourcePt] (code : C) (layout : PointLayout SourcePt)
    (received : start.Formed) : Prop :=
  CloseReturnsFor R src env start code layout received fun args first last result ty _ =>
    ∃ o n prior, HandedBack (R.setting src).toRelSetting args first last result ty o n prior

abbrev ClosesHandBackState := ClosesHandBackStateFor R src env start (R.code src) (R.layout src)

/-- A clause that a call's continuation adds reads through the reference the
parameter named `x` holds, at the return or as it was at the call.
A direct count alone requires only the argument value. -/
def CallInfo.readsThrough {σ : StateSetting} (info : CallInfo σ) (x : String) : Prop :=
  ∃ s tag, (s, tag) ∈ info.returnClauses ∧ ∃ u ∈ s.readUses, u.root = x ∧ u.selection.isSome = true ∧
    info.capturedCount u = false

/-- Facts about the individual events of a supplied step. The binding
condition (`PreservesRef.binds`) is separate from scope and atomic completion
and from the places a write or a take reaches. In particular an unmarked
take of the target itself counts as a write for `SuppliedMeets` but ends
the reference [REF-2]. No validity judgment is assumed here. -/
def ParameterEvents (t t' : History) (r : Root) (h : Held) : Prop :=
  ∃ events : List Event, t' = t ++ events.toArray ∧
    ∀ ts, h.targets = some ts → ∀ e ∈ events, CallWrites.PreservesRef r ts h.support e

/-- What a definition, entered in the machine `m₀` by the activation `act` of the
strand `s`, leaves of the reference `h` that its parameter `x` was passed.

- `kept`: a step the strand makes, or the host makes for it, keeps what the
  parameter's binding holds and what the binding that keeps the argument
  (`entryName`) holds, as long as the activation goes on.
- `atEnd`: the row that returns keeps the second, up to the end of the
  activation's bindings; and what the reference selects holds values of its
  referent's type then, as at the entry. -/
structure ParameterKeptFor {C : Type} [Code C SourcePt] (code : C)
    (sig : EntrySig (R.setting src)) (m₀ : Machine SourcePt) (s : StrandId)
    (depth : Nat) (act : ActId) (x : String) (ty : (R.setting src).Ty) (h : Held) : Prop where
  kept : ∀ m m' by_ before prior,
    ExecutionFrom code env (startWith code start) (m' :: m :: prior) →
    (m₀ :: before) <:+ (m :: prior) →
    (FrameSlot.mk s depth act).Through (m₀ :: before) (m' :: m :: prior) →
    by_ = .strand s ∨ by_ = .host s → stepAt code env m by_ = some m' →
    ∀ y, y = x ∨ y = entryName x → ParameterEvents m.trace m'.trace (.binding act y) h
  atEnd : ∀ m (st : Strand SourcePt) f store evs rs before prior,
    ExecutionFrom code env (startWith code start) (m :: prior) →
    (FrameSlot.mk s depth act).Through (m₀ :: before) (m :: prior) →
    st.frames.tail.length = depth →
    RunningFrom code env (startWith code start) m s st f → f.act = act →
    execRow st.reach (Code.rowAt code f.point f.act) m.store [] = .ok store evs (.ret rs) →
      ParameterEvents m.trace (m.afterRow s store evs).trace (.binding act (entryName x)) h ∧
        ∀ rty q, (R.setting src).referent ty = some rty →
          captureTyped (R.setting src) rty (sig.ranges.lookup x) m₀.store q h = true →
            captureTyped (R.setting src) rty (sig.ranges.lookup x) store q h = true

abbrev ParameterKept := ParameterKeptFor R src env start (R.code src)

/-- A library function keeps each reference it was passed that a clause of a
call's return reads through (`ParameterKept`). Its declaration does not say so:
what it may access of the places it was passed is `SuppliedMeets`, which speaks
of no binding of its own and allows it to take what it may write, and a
postcondition need not say what a written place holds. A reference no clause
reads through is left out, since a write through another parameter may end it.
It speaks of the definition's own steps alone: that no other strand ends such a
reference is proved (`DescribeProof/SuppliedReferences.lean`). #2452 proves it of
the definitions it links, entered with their conditions met. -/
def SuppliedKeepsParametersFor {C : Type} [Code C SourcePt] (code : C) (layout : PointLayout SourcePt) : Prop :=
  ∀ m₀ s₀ st₀ f₀ fn sig ty written,
    SuppliedRunsFor (R := R) src env start code layout m₀ s₀ st₀ f₀ m₀ s₀ st₀ f₀ fn sig ty written →
    ∀ q p before info after, SymCode.into (R.symbolic src) q = .continuation p before info after → info.callee = fn →
    ∀ x pty h, (x, pty, true) ∈ sig.params → info.readsThrough x → m₀.store.root? (.binding f₀.act x) = some h →
      ParameterKeptFor R src env start code sig m₀ s₀ st₀.frames.tail.length f₀.act x pty h

abbrev SuppliedKeepsParameters := SuppliedKeepsParametersFor R src env start (R.code src) (R.layout src)

/-- The guard of an atomic statement that a definition waits at is not
undefined for a reason of an operation's. `SuppliedConfined` says it for
chapter 9's reasons alone, and `SuppliedMeets` speaks of a strand at a row. A
definition that begins no atomic statement gives nothing to prove. -/
def SuppliedGuardsDefinedFor {C : Type} [Code C SourcePt] (code : C)
    (layout : PointLayout SourcePt) (env : Env) (start : EntryStart) : Prop :=
  ∀ (m : Machine SourcePt) (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (rest : List (Frame SourcePt))
    (fn : String) (o : ObjId) (header : Atomic) (seen : List (Held × Nat)) (next : SourcePt),
    Reaches code env (startWith code start) m → m.strand? s = some st → st.frames = f :: rest →
      layout.supplied f.point = some fn → st.mode = .atomic o header seen next →
      ∀ why, evalTest (header.held o) (header.test (seen.map (·.1))) m.store [] = .error why →
        stuckOwner why ≠ some .operations

/-- The safety premise uses exactly the code and point lookup of this reader. -/
def SuppliedGuardsDefined : Prop :=
  SuppliedGuardsDefinedFor (R.code src) (R.layout src) env start

/-! ## What the host gives -/

/-- The contract on the arguments the caller passed, and the types of the
writes the host actually made. -/
def HostGives (made : Machine SourcePt) (g : Frame SourcePt) (strand : Strand SourcePt) (store : Store)
    (fn : HostFn) (args : List Owned) (writes : List Place) (params : List (RootEntry (R.setting src).toRelSetting))
    (v : Held) (values : List Held) : Prop :=
  ∃ sig ty written targets, R.declaration src fn = some (sig, ty, written) ∧
    HostPassed (R.setting src) sig args writes params targets ∧ hostWritesFit (R.setting src) targets values = true ∧
    ResultMeets (R.setting src) sig ty params (.binding g.act sig.contract.result) store
      (hostWritten store ((writes.map strand.reached).zip values)) (R.history src made.trace) v

variable {R src env start}

/-- Agreement transfers what the trusted base says of the postconditions and of
the written values to the arguments the caller passed. -/
theorem hostGives_of_base {permits : HostPermits} (base : R.TrustedBase permits src env start)
    (agree : HostArgumentsAgree R src env start) {made : Machine SourcePt}
    {s : StrandId} {st : Strand SourcePt} {g : Frame SourcePt} {store : Store} {evs : List RowEvent} {fn : HostFn}
    {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {params : List (RootEntry (R.setting src).toRelSetting)} {targets : List (Place × (R.setting src).Ty)}
    (runs : RunningFrom (R.code src) env (R.startOf src start) made s st g)
    (row : execRow st.reach (Code.rowAt (R.code src) g.point g.act) made.store [] =
      .ok store evs (.host fn args waits dest writes next))
    (declared : R.declaration src fn = some (sig, ty, written))
    (passed : HostPassed (R.setting src) sig args writes params targets) :
    HostGives R src made g st store fn args writes params
      (env.inputs.hostOutcome g.origin (made.counts g.origin).hostCalls)
      (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls) := by
  have met := base.host.outcomes made s st g store evs fn args waits dest writes next sig ty written runs row declared
  obtain ⟨posts, selected⟩ := agree made s st g store evs fn args waits dest writes next sig ty written runs row declared
    params targets passed
  exact ⟨sig, ty, written, targets, declared, passed, met.1 targets selected, posts _ _ _ met.2⟩

end Kernel
