module

public import Whitefoot.DescribeProof.HostFinish
public import Whitefoot.DescribeProof.HeaderParts
public import Whitefoot.DescribeProof.StartsPrecede
public import Whitefoot.OwnProofs.CountRows

/-!
# Returning host calls (#2385)

The callee edge, the row that called and the production identify one call. The
theorem below puts together its parameter writes, its result and the way
on from it. It takes no conclusion about calls that ran a body or were joined.

Three facts about the machine that makes the call are not proved here and are
conditions of the theorem:

- `HostReferencesFormed`: the reference the caller's state gives each parameter
  is the one chapter 7's path at the same index forms in the store of the row.
- `HostTargetsReached`: a written target that starts at a parameter of the
  caller is selected by a path of the call site that starts there too.
- `HostNamesStart`: the names the arguments start with hold what was saved.

The first gives the order of the operands (`HostReferencesFormed.ordered`),
and the second the root of each written argument.
-/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

open CallProof PrefixInduction StateProof StateProof.CallWrites
open FormsProof (PartsFollow)
open _root_.Kernel.DescribeProof.EntryArguments ReferentVersions
open _root_.Kernel.DescribeProof.Formed (walkLeaves)

/-- The reference the caller's state gives each parameter is the one that the
path of the last event's argument at the same index forms in the store of the
row: the same selection, taken with the same key sets. An update's old value
counts towards the index. `HostReferencesMatch` gives membership among the
operands alone, which two swapped read-only references of one type satisfy.
The paths of the site do not give the index either: after a join an argument
can have several, and no premise relates the symbolic valuation that picks one
to chapter 7's. -/
def HostReferencesFormed {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (prior : List (Machine SourcePt)) : Prop :=
  ∀ r : RowDone (Started SiteCode) SourcePt R.BodyTy, r.R = (w.realized src env start received).run →
    ∀ act earlier fn args waits dest writes next,
      CallRow R src prior r.strand act r.m earlier r.f r.st r.store r.events (.host fn args waits dest writes next) →
    r.ctl = .host fn args waits dest writes next → ∀ e, r.node.evs.getLast? = some e →
    ∀ q before info after st inputs a1 out,
      ArgumentsAt R src r.m earlier r.strand r.f q before info after st inputs a1 out →
      ArgumentsGiven R src r.m r.strand r.f st before info (R.reading src r.m earlier r.strand r.f) inputs r.store
        r.events (.host fn args waits dest writes next) a1 out →
      ∀ params, HostArgumentsAt (st.applyAll before) info a1 out args writes params →
      ∀ (k : Nat) u, (params.map (·.held))[k]? = some u → u.targets.isSome = true →
        ∃ i p, k = i + callOffset e ∧ (CallAccess.callActuals e)[i]? = some (.ref p) ∧
          u.sel? = resolveFormation r.context (r.R.val r.m r.f) r.store r.f.act [] p ∧
          some u.selectors = argumentSelectors r.context (r.R.val r.m r.f) r.store r.f.act p

/-- A reference is its selection and the key sets it was taken with. -/
theorem held_of_selection {u v : Held} (ref : u.targets.isSome = true) (sel : u.sel? = v.sel?)
    (keys : u.selectors = v.selectors) : u = v := by
  cases u with
  | owned => cases ref
  | ref q ks =>
    cases v with
    | owned | range => cases sel
    | ref q' ks' =>
      have place : q = q' := Sel.one.inj (Option.some.inj sel)
      have same : ks = ks' := keys
      rw [place, same]
  | range b es ks =>
    cases v with
    | owned | ref => cases sel
    | range b' es' ks' =>
      obtain ⟨base, elements⟩ := Sel.elems.inj (Option.some.inj sel)
      have same : ks = ks' := keys
      rw [base, elements, same]

/-- Every written argument occupies one slot, including a reference
whose evaluation makes no access. Only owned arguments consume values
from the list of host inputs. -/
private theorem hostArgs_reference {T : Type} {c : Ctx T} {val : Valuation}
    {store : Store} {act : ActId} {xs : List (Arg T)} {vs : List Owned} {hs : List Held}
    {i : Nat} {p : RPlace T} {u : Held}
    (passed : hostArgs c val store act xs vs = some hs) (actual : xs[i]? = some (.ref p))
    (ref : u.targets.isSome = true) (sel : u.sel? = resolveFormation c val store act [] p)
    (keys : some u.selectors = argumentSelectors c val store act p) : hs[i]? = some u := by
  induction xs generalizing vs hs i with
  | nil => simp at actual
  | cons a xs ih =>
    cases a with
    | own l =>
      cases vs with
      | nil => cases passed
      | cons v vs =>
        rw [hostArgs] at passed
        obtain ⟨rest, tail, rfl⟩ := Option.map_eq_some_iff.mp passed
        cases i with
        | zero => simp at actual
        | succ i =>
          rw [List.getElem?_cons_succ] at actual ⊢
          exact ih tail actual
    | ref q =>
      rw [hostArgs] at passed
      cases formed : resolveFormation c val store act [] q with
      | none => simp [formed] at passed
      | some z =>
        cases selectors : argumentSelectors c val store act q with
        | none => simp [formed, selectors] at passed
        | some ks =>
          cases tail : hostArgs c val store act xs vs with
          | none => simp [formed, selectors, tail] at passed
          | some rest =>
            simp only [formed, selectors, tail, Option.some.injEq] at passed
            subst hs
            cases i with
            | zero =>
              rw [List.getElem?_cons_zero] at actual ⊢
              obtain rfl : q = p := Arg.ref.inj (Option.some.inj actual)
              have chosen : (z.capture ks).sel? = some z := by cases z <;> rfl
              have deps : (z.capture ks).selectors = ks := by cases z <;> rfl
              have eq := held_of_selection (v := z.capture ks) ref ((sel.trans formed).trans chosen.symm)
                ((Option.some.inj (keys.trans selectors)).trans deps.symm)
              exact congrArg some eq.symm
            | succ i =>
              rw [List.getElem?_cons_succ] at actual ⊢
              exact ih tail actual

/-- Locate the exact reference from a successful host argument reconstruction.
An update prepends the owned target and shifts every written slot by one. -/
theorem hostPassed_reference {T : Type} {c : Ctx T} {val : Valuation}
    {store : Store} {act : ActId} {e : Ev T} {vs : List Owned} {hs : List Held}
    {i : Nat} {p : RPlace T} {u : Held}
    (passed : hostPassed c val store act e vs = some hs)
    (actual : (CallAccess.callActuals e)[i]? = some (.ref p))
    (ref : u.targets.isSome = true) (sel : u.sel? = resolveFormation c val store act [] p)
    (keys : some u.selectors = argumentSelectors c val store act p) :
    hs[i + callOffset e]? = some u := by
  cases e with
  | call =>
    rw [hostPassed] at passed
    simp only [callOffset, Nat.add_zero, CallAccess.callActuals] at actual ⊢
    exact hostArgs_reference passed actual ref sel keys
  | update =>
    cases vs with
    | nil => cases passed
    | cons v vs =>
      rw [hostPassed] at passed
      obtain ⟨rest, tail, rfl⟩ := Option.map_eq_some_iff.mp passed
      simp only [callOffset, CallAccess.callActuals, List.getElem?_cons_succ] at actual ⊢
      exact hostArgs_reference tail actual ref sel keys
  | _ => simp [CallAccess.callActuals] at actual

/-- The last event and the successful host control identify the same
reconstruction, including repeated references and empty ranges. -/
theorem formed_references {C P T : Type} [Code C P] [DecidableEq T] {σ : RelSetting}
    {params : List (RootEntry σ)} (d : RowDone C P T) {dest : Place} {writes : List Place}
    (call : HostPlaces.HostCall d dest writes)
    (formed : ∀ (k : Nat) u, (params.map (·.held))[k]? = some u → u.targets.isSome = true →
      ∃ i p, k = i + callOffset call.e ∧ (CallAccess.callActuals call.e)[i]? = some (.ref p) ∧
        u.sel? = resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p ∧
        some u.selectors = argumentSelectors d.context (d.R.val d.m d.f) d.store d.f.act p) : HostReferencesAt params call.hs := by
  intro k u at_ ref
  obtain ⟨i, p, rfl, actual, sel, keys⟩ := formed k u at_ ref
  obtain ⟨name, args, waits, next, ctl⟩ := call.control
  exact hostPassed_reference (call.passed name args waits next ctl) actual ref sel keys

/-- The order of the operands, from the references the paths form. -/
theorem HostReferencesFormed.ordered {R : Reader} {w : Witness R} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {prior : List (Machine SourcePt)}
    (formed : HostReferencesFormed w src env start received prior)
    (r : RowDone (Started SiteCode) SourcePt R.BodyTy) (run : r.R = (w.realized src env start received).run)
    {act : ActId} {earlier : List (Machine SourcePt)} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior r.strand act r.m earlier r.f r.st r.store r.events
      (.host fn args waits dest writes next))
    (ctl : r.ctl = .host fn args waits dest writes next) (hc : HostPlaces.HostCall r dest writes)
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src r.m earlier r.strand r.f q before info after st inputs a1 out)
    (given : ArgumentsGiven R src r.m r.strand r.f st before info (R.reading src r.m earlier r.strand r.f) inputs
      r.store r.events (.host fn args waits dest writes next) a1 out)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (arguments : HostArgumentsAt (st.applyAll before) info a1 out args writes params) :
    HostReferencesAt params hc.hs :=
  formed_references r hc
    (formed r run _ _ _ _ _ _ _ _ row ctl hc.e hc.last _ _ _ _ _ _ _ _ at_ given params arguments)

/-- Of each argument the host writes through that is not plain, and that
selected some place: the names the argument acts start with hold what was
saved at the reading. -/
def HostNamesStart (R : Reader) (src : SourceProgram) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act made earlier g strand store events fn args waits dest writes next,
    CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next) →
    ∀ q before info after st inputs a1 out, ArgumentsAt R src made earlier s g q before info after st inputs a1 out →
    ∀ params, HostArgumentsAt (st.applyAll before) info a1 out args writes params →
    ∀ v, out v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ∀ e ∈ params, ∀ region, (e.name, region) ∈ (R.setting src).rowWrites info.callee →
    ∀ x, info.actualWrite (st.applyAll before).canon (e.name, region) = some x →
    ∀ t, chosenTargets (st.applyAll before) v x = [t] → ¬ PlainReference (st.applyAll before) x.1 t e.held →
      heldPlaces e.held ≠ [] → HostNameStart st before (R.reading src made earlier s g) inputs

/-- `HostTargetReached` of each host call: chapter 7's site and the symbolic
target agree on the parameter of the caller that a write goes through. -/
def HostTargetsReached {R : Reader} (w : Witness R) (src : SourceProgram) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act made earlier g strand store events fn args waits dest writes next,
    CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next) →
    ∀ q before info after st inputs a1 out, ArgumentsAt R src made earlier s g q before info after st inputs a1 out →
    ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 out →
    ∀ params, HostArgumentsAt (st.applyAll before) info a1 out args writes params →
      HostTargetReached w src made g store (st.applyAll before) info a1 out params

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The body of the host function the last event names is that of the
target the row was made for. `CalleesNamed` gives it from the continuation. -/
theorem host_body_named (h : DescribePremises w permits src env start received)
    (r : RowDone (Started SiteCode) SourcePt R.BodyTy) (run : r.R = (w.realized src env start received).run)
    {dest : Place} {writes : List Place} (hc : HostPlaces.HostCall r dest writes)
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of r.f.point) before info after) :
    info.callee = w.views.name hc.f ∧ (R.bodies src)[hc.f]? = some hc.cb := by
  have point := r.point
  have body := r.body
  have callee := hc.body
  rw [run] at point body callee
  exact ⟨h.callees.calls r.f.point r.fn r.j r.b r.node hc.e hc.f hc.ws point body r.atNode hc.last hc.callee
    q before info after into, callee⟩

/-- A call of the host is what `HostCallDescribed` says at each machine of an
execution, given the three conditions for the execution. The
version of a parameter's referent comes from the caller's own run. -/
theorem host_call_described (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (accepted : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (writesBack : HostCallWritesBack R src env start m prior)
    (apart : CallWriteApart R src env start m prior) (reads : ReadsThere R src m prior)
    (frames : FramesAgree) (reach : ParametersReachStorage) (led : EveryDescribed CallLed)
    (selects : EveryDescribed SelectsReferences)
    (versions : ∀ s act made earlier g strand store events fn args waits dest writes next,
      CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next) →
        HostVersionInputs w src made earlier s g)
    (references : HostReferencesFormed w src env start received prior)
    (names : HostNamesStart R src prior) (reached : HostTargetsReached w src prior) :
    HostCallDescribed R src env start m prior := by
  intro s f ready arrives made earlier g strand store events fn args waits dest writes next row passes
  obtain ⟨closed, caller, t, e, live, source, dst, c, called, landed, into, atCall⟩ :=
    delivery_at h covered free so row .host passes
  refine ⟨e.callPoint, e.acts, c.info, (walkLeaves e c.after).2, into, ?_⟩
  intro st inputs a1 out at_ initial slots given
  have here := atCall st inputs a1 out at_ initial slots
  obtain ⟨five, offset, target, listed, sig, ty, written, d, found, kind, _, name, callee, declared, symbolic, agree,
    contract, ctx, type⟩ := host_declaration h row landed here at_
  obtain ⟨clauses, parameters⟩ :=
    h.hostRead.declared g.point.fn offset target found fn listed kind sig ty written declared d symbolic
  have before := soFar_before so row.before
  have current := newest_reached before.execution
  refine written_delivery h covered free so known accepted writesBack apart reads ready arrives row at_ given dst here
    landed live source called closed parts frames reach led selects kind declared agree callee contract ctx type clauses
    ?_ ?_ ?_
  · intro r run rm rs rf rst rstore rev ctl hc
    subst rm rs rf rst rstore rev
    obtain ⟨calleeName, body⟩ := host_body_named h r run hc at_.into
    exact ⟨parameters hc.f hc.cb (calleeName.symm.trans callee) body,
      fun _ arguments => references.ordered r run row ctl hc at_ given arguments⟩
  · intro params args_ callerRow calleeRow fn' i f' b site node call selections named actual lookup _ captures
    obtain ⟨alive, st', at', _, pending, mode, rest⟩ := row.ready
    obtain rfl := Option.some.inj (row.running.symm.trans at')
    rw [← name] at declared lookup named
    obtain ⟨⟨_, _, _, ret⟩, owned, _⟩ := args_
    have good := EntryRows.owed_formed h.accepts
      (InPlaceCalls.continuation_given h.accepts h.reads at_.into five).2 at_.state
    have order := parameter_modes agree.formed (by rw [ctx]; exact agree.types) good ret
    obtain ⟨tyOf, o, cells, regions, operands⟩ := h.hostRead.interpreted free made s strand g before.inOrder
      ⟨current, alive, row.running, pending, mode, rest⟩ store events fn args waits dest writes next row.row
      sig ty written declared fn' i f' b site node call named actual lookup params order owned selections.operands captures
    refine ⟨tyOf, o, ?_, regions, operands⟩
    rw [cells]
    exact CountRows.cells_lawful ((h.runsAt free current).owned).1
  · intro _ params args_ _ _
    refine ⟨fun v hv cov a mem region written_ x actual t' only indirect => ⟨?_, fun _ _ => ?_⟩, ?_⟩
    · exact names _ _ _ _ _ _ _ _ _ _ _ _ _ _ row _ _ _ _ _ _ _ _ at_ params args_ v hv cov a mem region written_ x
        actual t' only indirect
    · exact versions _ _ _ _ _ _ _ _ _ _ _ _ _ _ row
    · exact reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ row _ _ _ _ _ _ _ _ at_ given params args_

/-- The host half of the calls that enter no body, from the statements that
other proofs own and the three conditions above. The versions are those of the
caller where it makes the call. -/
theorem hostCallsDescribed_of (referents : ReferentsTyped)
    (entries : LoopsPassTheirEntry) (headers : LoopHeadersUnderCuts) (calls : CallWritesUnderCuts)
    (ended : EndedStayEnded) (filled : WrittenReferentsThere)
    (given : ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
      (start : EntryStart) (received : start.Formed), DescribePremises w permits src env start received →
        RaceFreeRuns (R.started src start received) env →
        ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
          DescribedSoFar (R := R) src env start received m prior →
            HostReferencesFormed w src env start received prior ∧ HostNamesStart R src prior ∧
              HostTargetsReached w src prior) :
    HostCallsDescribed := by
  intro _ back led frames reach writes covered formed typed others rows ways references reads R w permits src env start
    received h free m prior so
  obtain ⟨operands, names, reached⟩ := given R w permits src env start received h free m prior so
  exact host_call_described h covered formed free so (codeKnown covered formed startedCallsPrecede h.static)
    (fun p q e eacts acts info est st T => headerPartsFollow formed R src h.accepts h.reads h.laws q e p eacts acts info est st T)
    (back writes covered formed typed others rows ways references reads R w permits src env start received h free m
      prior so)
    (writes covered formed typed others rows ways references reads R w permits src env start received h free m prior so)
    (reads covered formed R w permits src env start received h free m prior so) frames reach led
    (references covered formed ways)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ row => host_version_inputs covered typed ways references referents entries
      headers calls ended filled h free so row)
    operands names reached

end Kernel.DescribeProof.HostCalls
