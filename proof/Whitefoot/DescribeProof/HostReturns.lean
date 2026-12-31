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

Three facts are not proved here and are its hypotheses:

- `HostOperandsOrdered`: each reference parameter is given the reference the
  last event of the row resolves at the same index.
- `HostNamesStart`: the names the arguments start with hold what was saved.
- `HostRootsMatch`: the parameter a written argument leads to is the one
  the symbolic target names.
-/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

open CallProof PrefixInduction StateProof StateProof.CallWrites
open _root_.Kernel.DescribeProof.EntryArguments ReferentVersions
open _root_.Kernel.DescribeProof.Formed (walkLeaves)

/-- The references the call's arguments stand for, in the order of the
parameters, are those chapter 7 resolves at the last event of the same row.
`HostReferencesMatch` gives membership alone, which two swapped read-only
references of one type satisfy. -/
def HostOperandsOrdered {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (prior : List (Machine SourcePt)) : Prop :=
  ∀ r : RowDone (Started SiteCode) SourcePt R.BodyTy, r.R = (w.realized src env start received).run →
    ∀ act earlier fn args waits dest writes next,
      CallRow R src prior r.strand act r.m earlier r.f r.st r.store r.events (.host fn args waits dest writes next) →
    r.ctl = .host fn args waits dest writes next → ∀ hc : HostPlaces.HostCall r dest writes,
    ∀ q before info after st inputs a1 out,
      ArgumentsAt R src r.m earlier r.strand r.f q before info after st inputs a1 out →
      ArgumentsGiven R src r.m r.strand r.f st before info (R.reading src r.m earlier r.strand r.f) inputs r.store
        r.events (.host fn args waits dest writes next) a1 out →
      ∀ params, HostArgumentsAt (st.applyAll before) info a1 out args writes params → HostReferencesAt params hc.hs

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

/-- `ResidualHostRoots` of each host call. -/
def HostRootsMatch {R : Reader} (w : Witness R) (src : SourceProgram) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act made earlier g strand store events fn args waits dest writes next,
    CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next) →
    ∀ q before info after st inputs a1 out, ArgumentsAt R src made earlier s g q before info after st inputs a1 out →
    ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 out →
    ∀ params, HostArgumentsAt (st.applyAll before) info a1 out args writes params →
      ResidualHostRoots w src made g store (st.applyAll before) info a1 out params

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
execution, given the three hypotheses for the execution. The
version of a parameter's referent comes from the caller's own run. -/
theorem host_call_described (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (accepted : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (writesBack : HostCallWritesBack R src env start m prior)
    (apart : CallWriteApart R src env start m prior) (reads : ReadsThere R src m prior)
    (reachRows : ParametersReachAtRows) (led : EveryDescribed CallLed)
    (selects : EveryDescribed SelectsReferences)
    (versions : ∀ s act made earlier g strand store events fn args waits dest writes next,
      CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next) →
        HostVersionInputs w src made earlier s g)
    (ordered : HostOperandsOrdered w src env start received prior)
    (names : HostNamesStart R src prior) (roots : HostRootsMatch w src prior) :
    HostCallDescribed R src env start m prior := by
  intro s f ready arrives made earlier g strand store events fn args waits dest writes next row passes
  obtain ⟨closed, caller, t, e, live, source, dst, c, called, landed, into, atCall⟩ :=
    delivery_at h covered free known so row .host passes
  refine ⟨e.callPoint, e.acts, c.info, (walkLeaves e c.after).2, into, ?_⟩
  intro st inputs a1 out at_ initial slots given
  have here := atCall st inputs a1 out at_ initial slots
  obtain ⟨five, offset, target, listed, sig, ty, written, d, found, kind, _, name, callee, declared, symbolic, agree,
    contract, ctx, type⟩ := host_declaration h row landed here at_
  obtain ⟨clauses, parameters⟩ :=
    h.hostRead.declared g.point.fn offset target found fn listed kind sig ty written declared d symbolic
  have before := soFar_before so row.before
  have reach := newest_reached before.execution
  refine written_delivery h covered free so known accepted writesBack apart reads ready arrives row at_ given dst here
    landed live source called closed parts reachRows led selects kind declared agree callee contract ctx type clauses
    ?_ ?_ ?_
  · intro r run rm rs rf rst rstore rev ctl hc
    subst rm rs rf rst rstore rev
    obtain ⟨calleeName, body⟩ := host_body_named h r run hc at_.into
    exact ⟨parameters hc.f hc.cb (calleeName.symm.trans callee) body,
      ordered r run _ _ _ _ _ _ _ _ row ctl hc _ _ _ _ _ _ _ _ at_ given⟩
  · intro params args_ callerRow calleeRow fn' i f' b site node call selections named actual lookup _ captures
    obtain ⟨alive, st', at', _, pending, mode, rest⟩ := row.ready
    obtain rfl := Option.some.inj (row.running.symm.trans at')
    rw [← name] at declared lookup named
    obtain ⟨⟨_, _, _, ret⟩, owned, _⟩ := args_
    have good := EntryRows.owed_formed h.accepts
      (InPlaceCalls.continuation_given h.accepts h.reads at_.into five).2 at_.state
    have order := parameter_modes agree.formed (by rw [ctx]; exact agree.types) good ret
    obtain ⟨tyOf, o, cells, regions, operands⟩ := h.hostRead.interpreted free made s strand g before.inOrder
      ⟨reach, alive, row.running, pending, mode, rest⟩ store events fn args waits dest writes next row.row
      sig ty written declared fn' i f' b site node call named actual lookup params order owned selections.operands captures
    refine ⟨tyOf, o, ?_, regions, operands⟩
    rw [cells]
    exact CountRows.cells_lawful ((h.runsAt free reach).owned).1
  · intro _ params args_ _ _
    refine ⟨fun v hv cov a mem region written_ x actual t' only indirect => ⟨?_, fun _ _ => ?_⟩, ?_⟩
    · exact names _ _ _ _ _ _ _ _ _ _ _ _ _ _ row _ _ _ _ _ _ _ _ at_ params args_ v hv cov a mem region written_ x
        actual t' only indirect
    · exact versions _ _ _ _ _ _ _ _ _ _ _ _ _ _ row
    · exact roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ row _ _ _ _ _ _ _ _ at_ given params args_

/-- The host half of the calls that enter no body, from the statements that
other proofs own and the three hypotheses above. The versions are those of the
caller where it makes the call. -/
theorem hostCallsDescribed_of (referents : ReferentsTyped)
    (entries : LoopsPassTheirEntry) (headers : LoopHeadersUnderCuts) (calls : CallWritesUnderCuts)
    (ended : EndedStayEnded) (filled : WrittenReferentsThere)
    (given : ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
      (start : EntryStart) (received : start.Formed), DescribePremises w permits src env start received →
        RaceFreeRuns (R.started src start received) env →
        ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
          DescribedSoFar (R := R) src env start received m prior →
            HostOperandsOrdered w src env start received prior ∧ HostNamesStart R src prior ∧
              HostRootsMatch w src prior) :
    HostCallsDescribed := by
  intro _ back led reach writes covered formed typed others rows ways references reads R w permits src env start
    received h free m prior so
  obtain ⟨ordered, names, roots⟩ := given R w permits src env start received h free m prior so
  exact host_call_described h covered formed free so (codeKnown covered formed startedCallsPrecede h.static)
    (fun p q e eacts acts info est st T => headerPartsFollow formed R src h.accepts h.reads h.laws q e p eacts acts info est st T)
    (back writes covered formed typed others rows ways references reads R w permits src env start received h free m
      prior so)
    (writes covered formed typed others rows ways references reads R w permits src env start received h free m prior so)
    (reads covered formed R w permits src env start received h free m prior so) reach led
    (references covered formed ways)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ row => host_version_inputs covered typed ways references referents entries
      headers calls ended filled h free so row)
    ordered names roots

end Kernel.DescribeProof.HostCalls
