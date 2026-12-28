import Whitefoot.DescribeProof.PassedEntry
import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd

/-!
# A passed reference in the store the row leaves (part L8)

The entry node and the parameter declaration are read at the caller.
Agreement of the mode with the actual value is used only for the capture.
-/

namespace Kernel.DescribeProof.EntryRows

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {permits : HostPermits}

theorem passed_store (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    (ready : Ready m s f) (found : m.strand? s = some strand)
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (state : R.stateAt src (SPt.of f.point) = some st)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).owedCalls)
    {store : Store} {events : List RowEvent} {c : Control SourcePt} {pt : SourcePt} {args : List (String × Held)}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (enters : Entering c pt args)
    {a a1 : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop}
    (given : ArgumentsGiven R src m s f st before info a inputs store events c a1 values)
    {v : SValuation} (hv : values v) (cover : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {x r : String} {u : Held} {ty rty : (R.setting src).Ty}
    (ref : info.refs.lookup x = some r)
    (content : contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon r) = some u)
    (type : (st.applyAll before).tyOf ((st.applyAll before).canon r) = some ty)
    (referent : (R.setting src).referent ty = some rty) :
    u.targets = some (heldPlaces u) ∧ selectorRootsLive store u = true ∧
    (∀ q ∈ heldPlaces u, a1.store.get? q = store.get? q) ∧
    ∃ boundary p, boundaryOf (R.functions src) info.callee = some boundary ∧ p ∈ boundary.params ∧
      p.name = x ∧ (∃ rt, ReferenceAt (R.cells src) store rt p.type u) ∧
      (u.base.isSome = (p.mode == .rangeRef) → ∀ sig, R.SignatureOf src pt info.callee sig →
        ∃ q, captureTyped (R.setting src) rty (sig.ranges.lookup x) store q u = true) := by
  obtain ⟨_, _, i, g, sig, node, mem, point, name, key, lookup, entered, unique⟩ :=
    passed_entry h free so ready found state listed ran enters
  obtain ⟨param, passed, _, entry, dests, resume, ctl⟩ :=
    reference_call ran enters.passes given (owed_formed h.accepts listed state) hv cover ref content type
  subst c
  have same : entry = pt := Entering.unique (.inl ⟨dests, resume, rfl⟩) enters
  subst entry
  have reach := newest_reached so.execution
  obtain ⟨owned, agreed⟩ := Others.owned_reached h free reach
  obtain ⟨live, strand', there, _, pending, mode, rest, stack⟩ := ready
  have sameStrand : strand' = strand := Option.some.inj (there.symm.trans found)
  subst strand'
  have running : RunningFrame (w.realized src env start received).code (w.realized src env start received).env
      m s strand f := ⟨reach, live, found, pending, mode, rest, stack⟩
  have row : (w.realized src env start received).result m strand f =
      .ok store events (.call pt args dests resume) := ran
  obtain ⟨_, _, _, _, _, _, at'⟩ := SharesKept.at_of owned running row
  let d : RowDone (Started SiteCode) SourcePt R.BodyTy := SharesKept.contextOf owned agreed running stack row at'
  obtain ⟨_, fa, cb, _, _, enter, body, _⟩ := rowCallArguments d rfl
  have eq : fa = i := (Prod.mk.inj (Option.some.inj (enter.symm.trans node))).1
  subst fa
  obtain ⟨_, fa', _, _, _, _, enter', last', called', _⟩ := callEdge at'.atNode at'.control
  have sameFn : fa' = i := (Prod.mk.inj (Option.some.inj (enter'.symm.trans enter))).1
  subst fa'
  obtain ⟨⟨_, bind⟩, _⟩ := d.checkedCall rfl last' called' body
  obtain ⟨boundary, p, of_g, hp, pname, inBody, own, declared, _, _⟩ :=
    passed_parameter h body bind.distinct mem key (by rw [← point]; exact node) lookup entered param referent
  obtain ⟨targets, fit, kind, selectors, kept⟩ :=
    passed_contents d rfl enter body inBody passed given.2.2.2.2.1
  rw [name] at of_g
  refine ⟨targets, selectors, kept, boundary, p, of_g, hp, pname, ⟨_, fit⟩, ?_⟩
  intro matchesMode other actual
  rw [(unique other).1 actual]
  exact passed_capture h own fit kind (matchesMode.trans declared.symm)

end Kernel.DescribeProof.EntryRows
