import Whitefoot.RelSubstitution
import Whitefoot.SafetyPremises
import Whitefoot.Prelude.Boundary

/-!
# What calls of library and host functions rest on (part L8)

A library function has a definition the build supplies, and a host function
none at all: the source has no body of either. A caller's state reads a call of
one by its declaration alone (`SourceStateParams.declared`), and the trusted
base says that the definition, or the host, does what the declaration
`Reader.declaration` gives says (`SuppliedMeets`, `HostMeets`). Three facts stand
between the two, and none is part of the trusted base:

- `DeclarationsAgree` and `HostArgumentsAgree` (#2169): the two declarations are
  one, but for what a close of a shared object hands back, and a host call's
  written postconditions hold with the arguments its row passed.
- `TableRowsFollowed` (#1872): a library function that is a row of the operation
  table does what the row's cells say.
- `ClosesHandBackState` (#1872): a close of the last handle gives the value the
  object's state held while no strand held the object.

They are stated for the definitions the code runs. `Reader.code` links none yet
(`whyUnlinked`, #1872), so the last two speak of no step of a program today.
-/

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
  setting's row of it writes, in that order, each entry the whole referent of the
  type the declaration gives. The static list of write types stops before
  the first range. A range selects a dynamic number of places (`hostTargets?`).
  No postcondition of a host function reads through a
  reference [PRE-2], since the machine binds no parameter of a host call. -/
structure DeclarationAgrees (t : CallTarget) (sig : EntrySig (R.setting src)) (ty : (R.setting src).Ty)
    (written : List (R.setting src).Ty) (d : DeclaredFn (R.setting src)) : Prop where
  name : sig.fn = t.name
  params : sig.params.map (·.1) = t.params.map (·.1) ∧ d.params = t.params.map (·.1)
  modes : sig.params.map (·.2.2) = t.params.map (·.2 != .owned)
  referents : ∀ p ∈ sig.params, ((R.setting src).referent p.2.1).isSome = p.2.2
  ranges : ∀ p ∈ t.params, (sig.ranges.lookup p.1).isSome = (p.2 == .rangeRef)
  result : d.resultTy = ty ∧
    (d.ctx.results.map (·.2) = [ty] ∨ ∀ i r, d.ctx.results[i]? = some r → (R.setting src).field ty r.1 = some (i, r.2))
  types : d.ctx.params = sig.params.map fun (x, ty, _) => (x, ty)
  supplied : d.ctx.supplied = true
  context : ∀ x, x ∈ invariantPositions (R.setting src).toRelSetting sig.ctx ↔
    x ∈ invariantPositions (R.setting src).toRelSetting d.ctx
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
    fn = t.name ∧ writes = ((R.setting src).rowWrites t.name).map (·.1) ∧
      (∀ w ∈ (R.setting src).rowWrites t.name, w.2 = { path := [] }) ∧
      written.map some = (((R.setting src).rowWrites t.name).takeWhile fun w =>
        (sig.ranges.lookup w.1).isNone).map (fun w =>
        (sig.params.find? (·.1 == w.1)).bind fun p => (R.setting src).referent p.2.1) ∧
      ∀ e ∈ sig.contract.ensures, ∀ u ∈ e.body.readUses, u.selection = none

/-- Each instance that a call of the source names has both declarations, and
they agree (`DeclarationAgrees`). #2169 proves it. -/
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

/-- #2169 owes agreement on the postconditions' reads (including the start
and end of an I/O call). The reader of the store left by the row need not
reconstruct an unmentioned argument that the row moved. -/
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
        (.binding f.act sig.contract.result) store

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
of a function that is no row without a premise. #1872 proves it of the
definitions it links. -/
def TableRowsFollowed : Prop :=
  ∀ m₀ s₀ st₀ f₀ m s st f fn sig ty written,
    SuppliedRuns (R := R) src env start m₀ s₀ st₀ f₀ m s st f fn sig ty written →
    ∀ store evs rs, execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store evs (.ret rs) →
      rowExecuted (R.setting src) fn (R.enteredWith src sig m₀ s₀ f₀)
        { name := sig.contract.result, root := .binding f.act sig.contract.result, held := .owned (packResults rs), ty }
        m₀.store store = true

/-- The state a close hands back in its result `v`, of the type `ty`: the
payload of `Some`, where it holds that. -/
def closedState? (σ : RelSetting) (ty : σ.Ty) (v : Owned) : Option Owned :=
  match σ.variants ty, v.tag?, σ.payloadField ty "Some" "value" with
  | some vs, some tag, some (i, _) => if indexIn "Some" vs == some tag then v.at? [i] else none
  | _, _, _ => none

/-- A close that hands back a state gives the value the object's state held:
that of the object its handle names, in a machine between its entry and its
return in which no strand holds the object. The invariants such a value
satisfies are the object's (`Reader.ObjectStatesHold`), and nothing the
definition promises. #1872 proves it of the definition it links. -/
def ClosesHandBackState : Prop :=
  ∀ m₀ s₀ st₀ f₀ m s st f fn sig ty written, R.Closes src fn →
    SuppliedRuns (R := R) src env start m₀ s₀ st₀ f₀ m s st f fn sig ty written →
    ∀ store evs rs w, execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store evs (.ret rs) →
      closedState? (R.setting src).toRelSetting ty (packResults rs) = some w →
      ∃ e ∈ R.enteredWith src sig m₀ s₀ f₀, ∃ o n, e.held = .owned (.handle o) ∧
        Reaches (R.code src) env m₀ n ∧ Reaches (R.code src) env n m ∧ (∀ y ∈ n.strands, o ∉ y.holding) ∧
          n.store.get? { root := .state o, path := [] } = some (.owned w)

/-! ## What the host gives -/

/-- Each value written is owned and has the type of its individual target.
A shorter answer writes just the corresponding prefix [HOST-2]. -/
def hostWritesFit (σ : StateSetting) (targets : List (Place × σ.Ty)) (values : List Held) : Bool :=
  (targets.zip values).all fun ((_, ty), v) => match v with
    | .owned _ => typedHeld σ v ty
    | _ => false

/-- Where the list of target types is fixed, the trusted write typing
already gives the individual checks, also for a shorter answer. -/
theorem hostWritesFit_static (σ : StateSetting) (targets : List (Place × σ.Ty)) (values : List Held)
    (typed : ∀ x ∈ values.zip (targets.map Prod.snd), (∃ w, x.1 = .owned w) ∧ typedHeld σ x.1 x.2 = true) :
    hostWritesFit σ targets values = true := by
  induction targets generalizing values with
  | nil => cases values <;> rfl
  | cons t ts ih =>
    cases values with
    | nil => rfl
    | cons v vs =>
      simp only [List.map_cons, List.zip_cons_cons] at typed
      obtain ⟨⟨w, hw⟩, good⟩ := typed (v, t.2) List.mem_cons_self
      change v = .owned w at hw
      subst v
      have rest := ih vs fun x hx => typed x (List.mem_cons_of_mem _ hx)
      exact Bool.and_eq_true_iff.2 ⟨good, rest⟩

/-- The contract on the arguments the caller passed, and the types of the
writes the host actually made. `HostMeets.outcomes` alone types only a static
list. The correspondence with the selected targets is needed separately. -/
def HostGives (made : Machine SourcePt) (g : Frame SourcePt) (strand : Strand SourcePt) (store : Store)
    (fn : HostFn) (args : List Owned) (writes : List Place) (params : List (RootEntry (R.setting src).toRelSetting))
    (v : Held) (values : List Held) : Prop :=
  ∃ sig ty written targets, R.declaration src fn = some (sig, ty, written) ∧
    HostPassed (R.setting src) sig args writes params targets ∧ hostWritesFit (R.setting src) targets values = true ∧
    ResultMeets (R.setting src) sig ty params (.binding g.act sig.contract.result) store
      (hostWritten store ((writes.map strand.reached).zip values)) (R.history src made.trace) v

variable {R src env start}

/-- Agreement transfers the trusted postconditions to the actual arguments.
For a range, `fit` needs the per-target typing of chapter 7's `controlValuesFit`
and its correspondence to chapter 8. No static declaration supplies it. -/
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
    (passed : HostPassed (R.setting src) sig args writes params targets)
    (fit : targets.map Prod.snd ≠ written →
      hostWritesFit (R.setting src) targets (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls) = true) :
    HostGives R src made g st store fn args writes params
      (env.inputs.hostOutcome g.origin (made.counts g.origin).hostCalls)
      (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls) := by
  have met := base.host.outcomes made s st g store evs fn args waits dest writes next sig ty written runs row declared
  have posts := agree made s st g store evs fn args waits dest writes next sig ty written runs row declared
    params targets passed
  refine ⟨sig, ty, written, targets, declared, passed, ?_, posts _ _ _ met.2⟩
  by_cases equal : targets.map Prod.snd = written
  · subst written
    exact hostWritesFit_static _ _ _ met.1
  · exact fit equal

end Kernel
