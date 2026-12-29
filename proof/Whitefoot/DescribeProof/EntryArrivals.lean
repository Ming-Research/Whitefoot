import Whitefoot.OwnProofs.PassedValid
import Whitefoot.DescribeProof.EntryGiven
import Whitefoot.DescribeProof.EntryRows
import Whitefoot.DescribeProof.EntryWay
import Whitefoot.StateProof.RunConstants
import Whitefoot.SyntaxProof.ReferentOperand

/-!
# What a caller's row gives its callee's first arrival (part L8, #1992)

An activation that arrives for the first time reads the machine it arrives in,
its own store at its entry (`first_places`). The arguments bound at creation
are still there at readiness (`Received`), so each parameter's place holds its
argument, and the root of a reference parameter's referent is where the
reference leads (`passed_arrived`). The caller's state derived the entry's
clauses of those arguments, so they hold at the arrival (`passed_meets`).

The caller's arguments were evaluated in one store and are read in another.
Between them the row writes nothing under a reference it passes
(`ArgumentsPassed`), and binding the arguments writes only in the new
activation, which no reference of the caller leads into (`Bound.kept`).
-/

namespace Kernel.DescribeProof.EntryRows

open _root_.Kernel.DescribeProof.Formed

open ReadyArrivalsProof Others in
/-- A newly allocated activation has no earlier record. Its first
ready frame is an arrival even when the caller resumes at the same point. -/
theorem fresh_arrival {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {next made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (next :: made :: earlier))
    (ready : Ready next s f) (fresh : ¬ FrameStep.Allocated made f.act) :
    Reader.Arrives (next :: made :: earlier) s f ∧ R.lastPoint src (made :: earlier) s f = none := by
  obtain ⟨⟨_, step⟩, older⟩ := execution_tail ex
  have read := read_ready (h.lands free ex) ready
  have missing : recordOf R src (made :: earlier) s f.readAct = none := by
    cases found : recordOf R src (made :: earlier) s f.readAct with
    | none => rfl
    | some r =>
      have old := EntryRecords.recorded_numbered (h.lands free older) older found
      rw [read] at old
      exact (fresh old).elim
  have changed : next.strand? s ≠ made.strand? s := by
    intro same
    have old := ready_of_same (running_of_stepAt step) ready same
    have present := ready_recorded (R := R) (src := src) older old
    rw [missing] at present
    cases present
  obtain ⟨a, mem, strand, frame⟩ := stepArrives (newest_reached older) step ready changed
  have h0 : (fromStart (next :: made :: earlier))[earlier.length]? = some made := by
    have len : (fromStart (made :: earlier)).length = earlier.length + 1 := by simp [fromStart]
    rw [fromStart_cons, snoc_get, len, ite_eq_left (Nat.lt_succ_self _)]
    exact fromStart_last made earlier
  have h1 : (fromStart (next :: made :: earlier))[earlier.length + 1]? = some next :=
    fromStart_last next (made :: earlier)
  have plain := ready_plain (h.runsAt free (newest_reached ex)) ready
  refine ⟨⟨a, ?_, strand, frame, ?_, ?_⟩, ?_⟩
  · rw [← arrivalsAt_succ h0 h1] at mem
    exact mem
  · simp [SourcePt.callAct?, plain]
  · rintro ⟨_, _, _, there⟩
    exact Option.some_ne_none _ (there.symm.trans plain)
  · change (recordOf R src (made :: earlier) s f.readAct).map (·.last) = none
    rw [missing]
    rfl

/-! ## Places at an entry -/

theorem parameter_place {entry : Store} {opened : List (String × Place)} {act : ActId} {x : String}
    (plain : referentBinding x = none) :
    placesAt entry opened act referentBinding x = some (Place.binding act x) := by
  simp only [placesAt, plain]

theorem referent_place {entry : Store} {act : ActId} {x : String} (undeclared : declaredInBody x = false) :
    placesAt entry [] act referentBinding (referentName x) = referredPlace entry act x := by
  simp [placesAt, referentBinding_referentName, undeclared]

/-- The referent of a binding is the place its typed capture was taken of. -/
theorem captured_referred {σ : StateSetting} {s t : Store} {act : ActId} {x : String} {h : Held} {rty : σ.Ty}
    {mode : Option RangeMode} {q : Place} (root : s.get? (Place.binding act x) = some h)
    (captured : captureTyped σ rty mode t q h = true) : referredPlace s act x = some q := by
  cases h with
  | owned => cases captured
  | ref p ks =>
    simp only [captureTyped, Bool.and_eq_true] at captured
    simp only [referredPlace, root]
    rw [beq_iff_eq.1 captured.1.2]
  | range b es ks =>
    simp only [captureTyped, Bool.and_eq_true] at captured
    simp only [referredPlace, root]
    rw [beq_iff_eq.1 captured.1.1.1.2]

/-- Binding the arguments leaves what the row's store holds. -/
theorem Bound.kept {m : Machine SourcePt} {store : Store} {act : ActId} {args : List (String × Held)}
    (h : Bound m store act args) {q : Place} {w : Held} (there : store.get? q = some w) :
    store.get? q = m.store.get? q := by
  by_cases own : ∃ x, q.root = .binding act x
  · obtain ⟨x, eq⟩ := own
    have gone := h.fresh x
    rw [← eq] at gone
    unfold Store.get? at there
    rw [gone] at there
    split at there <;> simp_all
  · rw [h.stored]
    exact (FrameStep.get?_of_root (bindArgs_other store act args q.root (fun x eq => own ⟨x, eq⟩))).symm

/-- What the first ready machine reads from the argument row. The row
may precede the arrival by any number of pending or intervening steps.
Only the selected argument contents have to agree with that row. -/
structure Received (m : Machine SourcePt) (store : Store) (act : ActId) (args : List (String × Held)) : Prop where
  bindings : EntryBindings m store act args
  valid : ∀ x v ts, (x, v) ∈ args → v.targets = some ts → refValid m.trace (.binding act x) = true
  selected : ∀ x v ts, (x, v) ∈ args → v.targets = some ts → ∀ p ∈ ts,
    (∀ z, p.root ≠ .binding act z) → m.store.root? p.root = store.root? p.root

theorem Received.kept {m : Machine SourcePt} {store : Store} {act : ActId} {args : List (String × Held)}
    (h : Received m store act args) (x : String) (v : Held) (mem : (x, v) ∈ args)
    (p : Place) (hp : p ∈ heldPlaces v) (w : Held) (there : store.get? p = some w) :
    store.get? p = m.store.get? p := by
  have targets : v.targets = some (heldPlaces v) := by
    cases v <;> first | rfl | cases hp
  refine (FrameStep.get?_of_root (h.selected x v _ mem targets p hp ?_)).symm
  intro z eq
  have gone := h.bindings.fresh z
  rw [← eq] at gone
  rw [FrameStep.get?_of_root?_none gone] at there
  cases there

/-- The same entry evidence supports physical return validity and the
selection needed by the contract of an activation that transfers. -/
theorem Received.readyArgs {C Ty : Type} [Code C SourcePt] [DecidableEq Ty] {A : Realized C SourcePt Ty}
    {W : CallWrites.Ongoing A} {m : Machine SourcePt} {store : Store} {args : List (String × Held)}
    (h : Received m store W.call.act args) (under : W.At m) (first : W.first.val = W.call.act.2)
    (reach : A.Reached m) {y : Strand SourcePt} {g : Frame SourcePt}
    (running : RunningFrame A.code A.env m W.call.strand y g) (act : g.act = W.call.act) :
    CallWrites.ReadyArgs W m store args := by
  refine ⟨under, first, reach, ⟨y, g, running, act⟩, fun mem => h.bindings.placed _ _ mem, h.valid, ?_⟩
  intro x v ts mem targets p hp old
  refine h.selected x v ts mem targets p hp fun z eq => ?_
  rw [eq] at old
  exact CallWrites.Ongoing.young (w := W) (a := W.call.act) (x := z) (Nat.le_refl _) old

/-- Calls and starts without cleanup are ready at installation. -/
theorem Bound.received {m : Machine SourcePt} {store : Store} {act : ActId} {args : List (String × Held)}
    (h : Bound m store act args) : Received m store act args := by
  refine ⟨h.bindings, h.valid, fun _ _ _ _ _ p _ outside => ?_⟩
  rw [h.stored]
  exact bindArgs_other _ _ _ _ outside

/-- Transfer the binding event's validity and the captured contents
through cleanup. The protected roots must include the selecting keys
and range support even when the range itself has no elements. -/
theorem Bound.after_cleanup {installed m : Machine SourcePt} {store : Store} {act : ActId}
    {args : List (String × Held)} {Z : Root → Prop} (bound : Bound installed store act args)
    (logged : ExitHistory.Logged installed.store installed.trace)
    (kept : EntryRecords.Preserved Z installed m) (own : ∀ x, Z (.binding act x))
    (selected : ∀ x v ts, (x, v) ∈ args → v.targets = some ts →
      ∀ p ∈ ts ++ v.support.places, Z p.root) : Received m store act args := by
  refine ⟨⟨fun x => (kept.roots _ (own x)).trans (bound.bindings.roots x),
    bound.distinct, bound.fresh⟩, ?_, ?_⟩
  · intro x v ts mem targets
    obtain ⟨_, _, last, _⟩ := logged _ _ _ (bound.bindings.placed x v mem) targets
    have safe := selected x v ts mem targets
    exact kept.valid last (bound.valid x v ts mem targets) (own x)
      (fun p hp => safe p (List.mem_append.mpr (.inl hp)))
      (fun p hp => safe p (List.mem_append.mpr (.inr hp)))
  intro x v ts mem targets p hp outside
  have safe := selected x v _ mem targets p (List.mem_append.mpr (.inl hp))
  rw [kept.roots p.root safe, bound.stored]
  exact bindArgs_other _ _ _ _ outside

section Source

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart}
  {received : entryStart.Formed}

/-- The transfer evaluated the arguments before the releases. At readiness
their bindings and selected contents still agree with that evaluation. -/
theorem clearing_received {w : Witness R} {permits : HostPermits} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {y : Strand SourcePt} {g : Frame SourcePt}
    (path : Clearing (R.started src entryStart received) env g m prior y)
    (h : LandsAt w permits src env entryStart received m)
    (ex : Execution (R.started src entryStart received) env (m :: prior)) (live : m.ended = none) :
    ∃ made earlier installed st f callers store events args rel,
      (installed :: made :: earlier) <:+ (m :: prior) ∧ (made :: earlier) <:+ prior ∧
      RanRow (R.started src entryStart received) made y.id st f callers store events (.tail g.point args rel) ∧
      g.dests = f.dests ∧ ¬ FrameStep.Allocated made g.act ∧ Bound installed store g.act args ∧
      Received m store g.act args := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, sub, before, ran, dests, fresh, bound, _, _, _, _,
    own, selected, preserved, _⟩ := clearing_bound path h ex
  exact ⟨_, _, _, _, _, _, _, _, _, _, sub, before, ran, dests, fresh, bound,
    bound.after_cleanup (ExitHistory.recordedAt (h.suffix ex sub).landed.arrived)
      (preserved live) own selected⟩

/-- Locate the argument row in the execution before the first arrival.
A call or start is adjacent. A transfer can have intervening cleanup
and steps by other strands. -/
theorem entered {w : Witness R} {permits : HostPermits} {m last : Machine SourcePt}
    (h : LandsAt w permits src env entryStart received m) (covered : StepStaysCovered)
    {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env entryStart received m (last :: prior))
    (calls : ∀ made earlier, (made :: earlier) <:+ (last :: prior) → CallsTake R src env entryStart made earlier)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (source : R.InSource src f.point) (first : R.lastPoint src (last :: prior) s f = none) :
    ∃ made earlier caller g st0 store events c fn args st before info inputs a1 values,
      (made :: earlier) <:+ (last :: prior) ∧ f.point = entryOf fn ∧ Received m store f.act args ∧
        Passed R src made earlier caller g st0 store events c fn args st before info inputs a1 values := by
  rcases first_origin h so.execution ready first with began | ⟨y, _, path⟩
  · have runs := h.earlier so.execution (List.suffix_refl _)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, bound, passed⟩ :=
      began_with h covered so (calls _ _ (List.suffix_refl _)) (fun row _ =>
        SiteCode.has_of_ran h.contexts.sites (Others.ready_plain runs row.ready) row.ran) began
    obtain ⟨_, point, passed⟩ := passed.source h.declarations source
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, List.suffix_refl _, point, bound.received, passed⟩
  obtain ⟨made, earlier, _, _, _, _, _, _, _, rel, _, sub, row, _, _, _, bound⟩ :=
    clearing_received path h so.execution ready.1
  have runs := h.earlier so.execution sub
  obtain ⟨_, _, _, _, _, _, passed⟩ := row_passes runs covered (so.before _ sub)
    (calls made earlier sub) row (.inr (.inr ⟨rel, rfl⟩))
    (SiteCode.has_of_ran h.contexts.sites (Others.ready_plain runs row.ready) row.ran)
  obtain ⟨_, point, passed⟩ := passed.source h.declarations source
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sub, point, bound, passed⟩

/-- The first arrival of an activation reads its store at its entry, with each
root where the activation's entry puts it. -/
theorem first_places {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src entryStart received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt}
    (arrives : Reader.Arrives (m :: prior) s f) (first : R.lastPoint src prior s f = none) :
    (R.reading src m prior s f).entry = m.store ∧
      (R.reading src m prior s f).place = placesAt m.store [] f.readAct referentBinding := by
  obtain ⟨r, hr, opened, -, entry⟩ := first_record ex arrives first
  constructor
  · unfold Reader.reading arrivalRead recordKey
    simp only [hr, Option.map_some, Option.getD_some, entry]
  · unfold Reader.reading arrivalRead recordKey
    simp only [hr, Option.map_some, Option.getD_some, opened, entry]

/-- A function's entry is formed, as acceptance asks of each point. -/
theorem entry_formed (accepts : R.Accepts src) (reads : R.Reads src) {g : SourceFn}
    (hg : g ∈ (R.source src).fns) {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry g = some sig) :
    sig.formed = true := by
  have code := acceptedCodeFormed R src accepts reads
  have into := entry_into reads hg entry
  have here := code.2 _ (code.1.2.2 (entryPt g) (.inl (by rw [into]; rfl)))
  simp only [SymCode.formedAt, Bool.and_eq_true] at here
  have one := here.2
  rw [into] at one
  exact one

/-- The call is given its callee's own signature. -/
theorem entered_signature (accepts : R.Accepts src) (reads : R.Reads src) {g : SourceFn}
    (hg : g ∈ (R.source src).fns) {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry g = some sig)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (given : CallEdges.Given (R.stateParams src) before info) (callee : info.callee = g.name) :
    EntryFrame.Entered sig info := by
  obtain ⟨d, declared, contract, ctx, -⟩ := given.contract
  rw [callee] at declared
  obtain ⟨sig', entry', -, contract', params, -⟩ := reads.declared g hg d declared
  rw [entry] at entry'
  cases entry'
  refine ⟨entry_formed accepts reads hg entry, ?_, by rw [contract, contract'], by rw [contract, contract'],
    fun x c mem => ?_⟩
  · rw [ctx, params]
  · rw [ctx]
    exact reads.required g hg sig d entry declared x c mem

/-- The function or library definition entered at `entry` by the call `info`
has the signature `sig`: the call's facts are its own (`EntryFrame.Entered`), and no
parameter is spelled as a referent's root or a binding of a body. -/
structure Signed (R : Reader) (src : SourceProgram) (entry : SourcePt) (info : CallInfo (R.setting src))
    (sig : EntrySig (R.setting src)) : Prop where
  entered : EntryFrame.Entered sig info
  plain : ∀ p ∈ sig.params, referentBinding p.1 = none ∧ declaredInBody p.1 = false
  signature : R.SignatureOf src entry info.callee sig

theorem source_signed (accepts : R.Accepts src) (reads : R.Reads src) {g : SourceFn}
    (hg : g ∈ (R.source src).fns) {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry g = some sig)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (given : CallEdges.Given (R.stateParams src) before info) (callee : info.callee = g.name) :
    Signed R src (entryOf g) info sig := by
  refine ⟨entered_signature accepts reads hg entry given callee, fun p hp => ?_, .inl ⟨g, hg, rfl, callee.symm, entry⟩⟩
  obtain ⟨sig', entry', -, names, -⟩ := reads.entry g hg
  rw [entry] at entry'
  cases entry'
  exact reads.parameters g hg p.1 (by rw [← names]; exact List.mem_map.2 ⟨_, hp, rfl⟩)

/-- The caller's facts of a library definition are its declaration's
(`DeclarationAgrees`), and the point entered is the instance's entry. -/
theorem supplied_signed (declarations : DeclarationsAgree R src) {caller : String} {entry : SourcePt}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (given : CallEdges.Given (R.stateParams src) before info) {offset : Nat} {t : CallTarget}
    (there : (R.params src).target caller offset = some t) (kind : t.kind = .supplied entry)
    (named : t.name = info.callee) :
    ∃ sig ty written, R.declaration src info.callee = some (sig, ty, written) ∧
      (R.layout src).entry info.callee = some entry ∧ (R.layout src).supplied entry = some info.callee ∧
      Signed R src entry info sig := by
  obtain ⟨sig, ty, written, d, decl, found, agrees⟩ := declarations _ _ _ there
  obtain ⟨d', declared, contract, ctx, -⟩ := given.contract
  rw [named] at decl found
  obtain rfl := Option.some.inj (found.symm.trans declared)
  obtain ⟨at_, marked, -⟩ := agrees.entered entry kind
  rw [named] at at_ marked
  refine ⟨sig, ty, written, decl, at_, marked, ⟨agrees.formed, ?_, ?_, ?_, fun x c mem => ?_⟩, fun p hp => ?_,
    .inr ⟨ty, written, at_, marked, decl⟩⟩
  · rw [ctx, agrees.types]
  · rw [contract, agrees.contract]
    rfl
  · rw [contract, agrees.contract]
    rfl
  · rw [ctx]
    exact (agrees.context _).1 mem
  · have plain := agrees.plain p.1 (by rw [← agrees.params.1]; exact List.mem_map.2 ⟨_, hp, rfl⟩)
    exact ⟨plain.1, plain.2.1⟩

theorem read_of (reads : R.Reads src) : EntryFrame.Read (R.setting src) :=
  ⟨fun x ty k hk => (reads.constants x ty k hk).1, reads.counts, reads.integers, reads.unmeasured⟩

/-- A machine an execution reaches holds each named constant's value. -/
theorem constant_there (reads : R.Reads src) {x : String} {ty : (R.setting src).Ty} {k : Option Int}
    (hk : (R.setting src).constant x = some (ty, k)) :
    ∃ w, (∀ n : Machine SourcePt,
      Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) n →
      n.store.get? ⟨.constant x, []⟩ = some (.owned w)) ∧ ∀ z, k = some z → ∃ bits signed, w = .int bits signed z := by
  obtain ⟨-, w, hw, -, int⟩ := reads.constants x ty k hk
  exact ⟨w, fun n reach => ClauseReads.constants_stand reach hw, int⟩

/-- The entry frame of an arrival that reads a machine has the constants. -/
theorem constants_at (reads : R.Reads src) {m : Machine SourcePt}
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    {a : ArrivalAt (R.setting src)}
    (store : a.store = m.store) (same : a.entry = a.store) (sig : EntrySig (R.setting src)) :
    ConstantsInStore (R.setting src).toRelSetting (entryFrame (R.setting src) sig a) := by
  intro x ty k hk
  obtain ⟨w, there, int⟩ := constant_there (env := env) (received := received) reads hk
  refine ⟨?_, fun z h hz held => ?_⟩
  · show a.entry.get? _ = a.store.get? _
    rw [same]
  · have held : a.store.get? ⟨.constant x, []⟩ = some h := held
    rw [store, there m reach] at held
    cases held
    obtain ⟨bits, signed, rfl⟩ := int z hz
    exact ⟨bits, signed, rfl⟩

/-- Each reference a formed call passes has known places. -/
theorem references_known {σ : StateSetting} {st : State σ} {info : CallInfo σ} (formed : info.argumentsFormed st = true)
    {x r : String} (passed : info.refs.lookup x = some r) : st.placesKnown r = true := by
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, refs⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := formed
  have one := List.all_eq_true.1 refs _ (StateProof.mem_of_lookup _ passed)
  simp only [Bool.and_eq_true] at one
  exact one.1

/-! ## The arrival -/

section Passing

variable {w : Witness R} {permits : HostPermits} {m made : Machine SourcePt} {earlier : List (Machine SourcePt)}
  {caller s : StrandId} {g f : Frame SourcePt} {st0 : Strand SourcePt} {store : Store} {events : List RowEvent}
  {c : Control SourcePt} {entry : SourcePt} {args : List (String × Held)} {st : State (R.setting src)}
  {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {inputs : SValuation → Prop}
  {a1 : ArrivalAt (R.setting src)} {values : SValuation → Prop} {sig : EntrySig (R.setting src)}

/-- What the caller's state says each argument is, under a valuation of its
state: the row passes it. -/
theorem PassedTo.arguments
    (passed : PassedTo R src made earlier caller g st0 store events c entry args st before info inputs a1 values)
    {v : SValuation} (hv : values v) (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v) :
    ∃ params, ReturnArgs (R.setting src) (st.applyAll before) info v params ∧
      ∀ e ∈ params, (e.name, e.held) ∈ args := by
  have given := passed.taken.2.2.2.2.2
  rcases passed.enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact given v hv cov

/-- The first arrival of the activation a row began reads what the row passed. -/
theorem passed_arrived {prior : List (Machine SourcePt)} (h : LandsAt w permits src env entryStart received m)
    (ex : Execution (R.started src entryStart received) env (m :: prior)) (bound : Received m store f.act args)
    (passed : PassedTo R src made earlier caller g st0 store events c entry args st before info inputs a1 values)
    (gives : ArgumentsPassed R src st before info (R.reading src made earlier caller g) inputs store entry args a1 values)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (first : R.lastPoint src prior s f = none) (signed : Signed R src entry info sig)
    {v : SValuation} (hv : values v) (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (given : ReturnArgs (R.setting src) (st.applyAll before) info v params)
    (mem : ∀ e ∈ params, (e.name, e.held) ∈ args) :
    EntryFrame.Arrived params sig (R.reading src m prior s f) ∧
      ∀ e ∈ params, ∀ q ∈ heldPlaces e.held,
        a1.store.get? q = (R.reading src m prior s f).store.get? q := by
  have read : f.readAct = f.act := Others.read_ready h ready
  obtain ⟨atEntry, place⟩ := first_places ex arrives first
  have formed := owed_formed h.accepts passed.owed passed.state
  have entered := signed.entered
  obtain ⟨-, passes⟩ := EntryFrame.given formed given
  have named : ∀ e ∈ params, referentBinding e.name = none ∧ declaredInBody e.name = false := fun e he => by
    obtain ⟨r, listed⟩ := entered.listed given he
    exact signed.plain _ listed
  have held : ∀ e ∈ params, m.store.get? (Place.binding f.act e.name) = some e.held := fun e he => by
    exact bound.bindings.placed e.name e.held (mem e he)
  -- What the row's premise says of a passed reference.
  have reference : ∀ e ∈ params, ∀ rty, (R.setting src).referent e.ty = some rty → ∃ q,
      captureTyped (R.setting src) rty (sig.ranges.lookup e.name) store q e.held = true ∧
        ∀ p ∈ heldPlaces e.held, a1.store.get? p = store.get? p := by
    intro e he rty referent
    obtain ⟨y, one⟩ := passes e he
    rcases one.kind with ⟨plain, -⟩ | ⟨-, refs, -⟩
    · rw [plain] at referent
      cases referent
    · obtain ⟨-, typed, kept⟩ := gives.references v hv cov e.name y e.held e.ty rty refs one.content one.type referent
      obtain ⟨q, captured⟩ := typed sig signed.signature
      exact ⟨q, captured, kept⟩
  have after : ∀ (e : RootEntry (R.setting src).toRelSetting) {rty mode q},
      e ∈ params → captureTyped (R.setting src) rty mode store q e.held = true → ∀ p ∈ heldPlaces e.held,
        store.get? p = m.store.get? p := by
    intro e _ _ _ he captured p hp
    obtain ⟨_, there⟩ := EntryFrame.captured_present captured p hp
    exact bound.kept e.name e.held (mem e he) p hp _ there
  refine ⟨⟨atEntry, fun e he => ?_, fun e he rty referent => ?_⟩, fun e he p hp => ?_⟩
  · refine ⟨Place.binding f.act e.name, ?_, held e he, fun refers => ?_⟩
    · rw [place, read]
      exact parameter_place (named e he).1
    · obtain ⟨y, one⟩ := passes e he
      have targets : ∃ ts, e.held.targets = some ts := by
        rcases one.kind with ⟨plain, -⟩ | ⟨-, -, ⟨p, ks, eq⟩ | ⟨b, es, ks, eq⟩⟩
        · rw [plain] at refers
          cases refers
        · exact ⟨[p], by rw [eq]; rfl⟩
        · exact ⟨es, by rw [eq]; rfl⟩
      obtain ⟨ts, targets⟩ := targets
      exact ((h.validity m.trace _).1).trans (bound.valid e.name e.held ts (mem e he) targets)
  · obtain ⟨q, captured, -⟩ := reference e he rty referent
    have now : captureTyped (R.setting src) rty (sig.ranges.lookup e.name) m.store q e.held = true :=
      EntryFrame.captured_agree (after e he captured) captured
    refine ⟨q, ?_, now⟩
    rw [place, read, referent_place (named e he).2]
    exact captured_referred (held e he) now
  · obtain ⟨y, one⟩ := passes e he
    rcases one.kind with ⟨-, w, eq⟩ | ⟨refers, -⟩
    · rw [eq] at hp
      cases hp
    · obtain ⟨rty, referent⟩ := Option.isSome_iff_exists.1 refers
      obtain ⟨q, captured, kept⟩ := reference e he rty referent
      exact (kept p hp).trans (after e he captured p hp)

/-- The capture of an argument has the source the caller selects. This
uses only the calling row, so it applies to both entry and return clauses. -/
theorem passed_selection {entry : SourcePt} (h : StaticPremises w permits src env entryStart received)
    (selects : SelectsReferences R src env entryStart made earlier)
    (state : R.stateAt src (SPt.of g.point) = some st)
    (owed : (SPt.of g.point, before, info) ∈ (R.symbolic src).owedCalls)
    (traced : R.Traced src caller g.readAct (made :: earlier) (SPt.of g.point)
      (R.reading src made earlier caller g) inputs)
    (taken : ActsTaken (R.setting src) st before (R.reading src made earlier caller g) a1 inputs values)
    (gives : ArgumentsPassed R src st before info (R.reading src made earlier caller g) inputs store entry args a1 values)
    {v : SValuation} (hv : values v) (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)}
    (given : ReturnArgs (R.setting src) (st.applyAll before) info v params) :
    ∀ e ∈ params, ∀ r rty, info.refs.lookup e.name = some r → (R.setting src).referent e.ty = some rty →
      SelectedSource (R.setting src) (st.applyAll before) v a1.store r e.held rty ∧
        TargetKept (R.setting src) (st.applyAll before) v r := by
  intro e he r rty refs referent
  have formed := owed_formed h.accepts owed state
  obtain ⟨-, passes⟩ := EntryFrame.given formed given
  obtain ⟨y, one⟩ := passes e he
  rcases one.kind with ⟨plain, -⟩ | ⟨-, refs', -⟩
  · rw [plain] at referent
    cases referent
  · cases refs.symm.trans refs'
    obtain ⟨live, -⟩ := gives.references v hv cov e.name r e.held e.ty rty refs one.content one.type referent
    exact (selects caller g.readAct _ _ inputs ⟨_, traced, .inl rfl⟩ st before before []
      (owed_transfer h.reads owed state) state (List.append_nil _).symm a1 values taken
      v hv cov).1 r e.held e.ty rty one.content one.type referent (references_known formed refs) live

/-- The first arrival of the activation a row began meets what its function's
entry asks, but for the comparison of its arguments. -/
theorem passed_meets {prior : List (Machine SourcePt)} (h : LandsAt w permits src env entryStart received m)
    (ex : Execution (R.started src entryStart received) env (m :: prior))
    (sub : (made :: earlier) <:+ prior)
    (selects : SelectsReferences R src env entryStart made earlier)
    (bound : Received m store f.act args)
    (passed : PassedTo R src made earlier caller g st0 store events c entry args st before info inputs a1 values)
    (gives : ArgumentsPassed R src st before info (R.reading src made earlier caller g) inputs store entry args a1 values)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (first : R.lastPoint src prior s f = none) (signed : Signed R src entry info sig) :
    ClauseReads.ParametersGiven (R.setting src) sig (R.reading src m prior s f) ∧
      (∀ t ∈ sig.contract.requires, Holds (R.setting src).toRelSetting
        (entryFrame (R.setting src) sig (R.reading src m prior s f)) t) ∧
      InvariantsAtEntry (R.setting src) sig (R.reading src m prior s f) := by
  obtain ⟨v, hv, cov⟩ := passed.covers
  obtain ⟨params, given, mem⟩ := passed.arguments hv cov
  obtain ⟨arrived, kept⟩ := passed_arrived h ex bound passed gives ready arrives first signed hv cov given mem
  have formed := owed_formed h.accepts passed.owed passed.state
  have entered := signed.entered
  have reach := h.reaches
  have before' := (h.earlier ex sub).reaches
  -- The named constants are the program's in the store of the arguments too.
  have constants : ∀ x ty k, (R.setting src).constant x = some (ty, k) →
      ∃ w, a1.store.get? ⟨.constant x, []⟩ = some (.owned w) ∧ m.store.get? ⟨.constant x, []⟩ = some (.owned w) := by
    intro x ty k hk
    obtain ⟨w, there, -⟩ := constant_there (env := env) (received := received) h.reads hk
    exact ⟨w, ((StateProof.acts_keepConstants passed.taken.1 hv).2.2 x ty k hk).symm.trans (there made before'),
      there m reach⟩
  refine ⟨EntryFrame.parameters_given formed given entered arrived, EntryFrame.clauses_split entered.formed
    (EntryFrame.arrival_clauses h.laws (read_of h.reads) h.sound passed.wellFormed cov passed.folds (fun x hx => ?_)
      (owed_apart h.accepts passed.owed passed.state) formed entered
      (owed_derived h.accepts passed.owed passed.state) given arrived kept (fun x ty k hk => ?_)
      (fun e he r rty refs referent _ => ?_) (fun e he => ?_))⟩
  · obtain ⟨⟨ty, k⟩, hk⟩ := Option.isSome_iff_exists.1 hx
    obtain ⟨w, there, -⟩ := constants x ty k hk
    rw [there]
    rfl
  · obtain ⟨w, one, other⟩ := constants x ty k hk
    exact one.trans other.symm
  · exact (passed_selection h.static selects passed.state passed.owed passed.traced passed.taken.1 gives hv cov given
      e he r rty refs referent).1
  · obtain ⟨p, at_, held, -⟩ := arrived.placed e he
    exact h.countedAt p e.held held

end Passing

end Source

end Kernel.DescribeProof.EntryRows
