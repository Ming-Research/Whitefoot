module

public import Whitefoot.DescribeProof.Returns.TransferReplay

/-!
# What the contract of an activation reads once it was replaced (part L8) [CALL-6]

`Serving` holds what the first row of an activation has of its arguments, kept
apart from how the activation ends. An activation that a transfer ended reads
its contract in its own entry record and in the store of the last row at its
depth. Each reference its owed clauses read through is valid there and names
places that hold values (`Serving.valid`), which no guarantee is needed for.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open CallProof CallWrites ClauseReads ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {W : Ongoing (w.realized src env start received).run} {n m v a b : Machine SourcePt}
  {whole later earlier prior since : List (Machine SourcePt)} {st z under : Strand SourcePt}
  {old g h : Frame SourcePt} {k : Nat} {before store out : Store} {events evs : List RowEvent}
  {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))} {rs : List Owned}
  {rt : Root → Option R.BodyTy} {fn : SourceFn}

/-- The activation of `W` runs its first row at `a`, with the arguments `args`.
What its own row writes lies apart from each reference its contract reads
through. -/
structure Serving (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    (W : Ongoing (w.realized src env start received).run) (a : Machine SourcePt) (since : List (Machine SourcePt))
    (z : Strand SourcePt) (g : Frame SourcePt) (before : Store) (args : List (String × Held))
    (rt : Root → Option R.BodyTy) : Prop where
  ready : ReadyArgs W a before args
  checked : Checked W before args rt
  safe : letI := R.bodyTypes src
    ∀ boundary, boundaryOf (R.functions src) (w.views.name W.call.fn) = some boundary →
      ∀ (i : Nat) (p : BoundaryParam R.BodyTy), boundary.params[i]? = some p → p.mode ≠ .owned →
        ∀ rd ∈ boundary.contractReads, rd.read.param = p.name →
          ∀ u ts, (entryName p.name, u) ∈ args → u.targets = some ts → ∀ c, W.chosen c →
            (∀ q ∈ ts, machineRel.properPrefix c q = false) ∧ ∀ q ∈ u.support.places, c.covers q = false
  first : RunningFrame (R.started src start received) env a W.call.strand z g
  act : g.act = W.call.act
  node : (w.realized src env start received).nodeOf g.point = some (W.call.fn, 0)
  unready : ∀ x l, (x :: l) <:+ since → ∀ y, Ready x W.call.strand y → y.act ≠ W.call.act

/-- The activation a transfer begins serves its call in turn. -/
theorem Replacement.serving (pr : StaticPremises w permits src env start received)
    (ex : Execution (R.started src start received) env (a :: prior))
    (P : Replacement w src env start received W whole m v earlier a prior st old z g k store events args rel)
    (current : W.At m) :
    Serving w src env start received
      (CallWrites.replacing (w.realized src env start received) a W.call.strand z g W.below W.call.fn W.body) a prior z g
      store args ((w.realized src env start received).run.rootTy st.frames store) := by
  letI := R.bodyTypes src
  have body : (R.bodies src)[W.call.fn]? = some W.body := current.body
  have unready := P.unready ex
  exact ⟨P.ready, P.checked, fun boundary named i p hi mode rd hrd eq u ts given targets c chosen =>
    transfer_read_apart pr P.made.1 P.made.2.2.2.2.2.1 P.row P.node body boundary named i p hi mode rd hrd eq u ts given
      targets c (P.checked.writes c chosen), P.first, rfl, P.node, unready⟩

/-- A reference parameter of the function, by the name its contract has for it,
was passed twice: at its own name and at the one that keeps it. -/
theorem Serving.reference (pr : DescribePremises w permits src env start received)
    (S : Serving w src env start received W a prior z g before args rt)
    (mem : fn ∈ (R.source src).fns) (point : g.point = entryOf fn) {q : SPt} {sig : EntrySig (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .entry sig) (same : q.fn = fn.name) {x : String}
    (param : x ∈ sig.params.map (·.1)) {own : ArrivalAt (R.setting src)} (entry : own.entry = a.store)
    (places : ∀ x, referentBinding x = none → own.place x = some (.binding W.call.act x)) {p : Place} {held : Held}
    (place : own.place x = some p) (value : own.entry.get? p = some held) (refers : ∀ u, held ≠ .owned u) :
    letI := R.bodyTypes src
    x ∈ fn.params ∧ (R.stateParams src).entry fn = some sig ∧ ∃ (boundary : Boundary R.BodyTy R.Clause) (i : Nat)
        (y : BoundaryParam R.BodyTy),
      boundaryOf (R.functions src) fn.name = some boundary ∧
      boundaryOf (R.functions src) (w.views.name W.call.fn) = some boundary ∧
      boundary.params[i]? = some y ∧ y.name = x ∧ y.mode ≠ .owned ∧ (x, y.type, BindMode.ref) ∈ W.body.params ∧
      (entryName x, held) ∈ args ∧ ∃ ts, held.targets = some ts ∧ heldPlaces held = ts := by
  letI := R.bodyTypes src
  obtain ⟨f, hf, name, entered⟩ := entry_declared pr.reads into
  obtain rfl : f = fn := Formed.same_of_nodup_map pr.reads.functionKeys f hf fn mem (name.symm.trans same)
  obtain ⟨sig', entered', _, params, _⟩ := pr.reads.entry f hf
  obtain rfl := Option.some.inj (entered.symm.trans entered')
  have listed : x ∈ f.params := params ▸ param
  have own_ : referentBinding x = none := (FormsProof.params_own pr.reads hf x listed).1
  obtain rfl : Place.binding W.call.act x = p := Option.some.inj ((places x own_).symm.trans place)
  rw [entry] at value
  have root : a.store.root? (.binding W.call.act x) = some held := (Store.get?_root _ _).symm.trans value
  have body : (R.bodies src)[W.call.fn]? = some W.body := S.ready.under.body
  have fname : f.name = w.views.name W.call.fn := (pr.callees.functions g.point W.call.fn 0 S.node).source f hf
    (by rw [point]; exact (Formed.entry_point f).1)
  obtain ⟨boundary, of_name, bodyParams, _⟩ := ViewsProof.body_view pr.ownership.views.agree body
  have of_f : boundaryOf (R.functions src) f.name = some boundary := by
    rw [fname]
    exact of_name
  obtain ⟨tyOf, reading⟩ := pr.static.callsRead
  obtain ⟨sig', entered', agree, _⟩ := stateCallsAgree pr.reads reading hf of_f
  obtain rfl := Option.some.inj (entered.symm.trans entered')
  rw [agree.params] at param
  obtain ⟨y, hy, yname⟩ := List.mem_map.1 param
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hy
  have inBody : (x, y.type, if y.mode == .owned then BindMode.own else .ref) ∈ W.body.params := by
    rw [bodyParams]
    exact List.mem_map.2 ⟨y, hy, by rw [yname]⟩
  have byRef := S.ready.reference S.checked inBody root refers
  have mode : y.mode ≠ .owned := by
    intro eq
    simp [eq] at byRef
  rw [byRef] at inBody
  obtain ⟨u, one, two, some_⟩ := entry_pair S.checked.bind.names S.checked.bind.copies inBody
  obtain rfl : u = held := Option.some.inj ((S.ready.root one).symm.trans root)
  obtain ⟨ts, targets⟩ := Option.isSome_iff_exists.1 some_
  refine ⟨listed, entered, boundary, i, y, of_f, of_name, hi, yname, mode, inBody, two, ts, targets, ?_⟩
  cases u <;> cases targets <;> rfl

/-- The places such a reference selects are older than the activation. -/
theorem Serving.older (S : Serving w src env start received W a prior z g before args rt) {x : String} {u : Held}
    {ts : List Place} (copy : (entryName x, u) ∈ args) (targets : u.targets = some ts) : ∀ q ∈ ts, W.Old q.root := by
  obtain ⟨_, _, run, act⟩ := S.ready.running
  exact (S.ready.under.passed_old S.ready.first S.ready.reached run act (S.ready.root copy) targets).1

/-- **What the owed clauses of a replaced activation read through is valid** in
its own entry record, and each place read holds a value in the store of its
entry and in that of the last row at its depth. -/
theorem Serving.valid (pr : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (n :: later))
    (S : Serving w src env start received W a (b :: since) z g before args rt)
    (L : LastRow w src env start received W a b since n later under h out evs (.ret rs))
    (moved : h.act ≠ W.call.act) (mem : fn ∈ (R.source src).fns) (point : g.point = entryOf fn)
    {own : ArrivalAt (R.setting src)} (entry : own.entry = a.store)
    (places : ∀ x, referentBinding x = none → own.place x = some (.binding W.call.act x)) {last : History}
    {q : SPt} {sig : EntrySig (R.setting src)} (into : SymCode.into (R.symbolic src) q = .entry sig)
    (same : q.fn = fn.name) {o : Obligation} (owed : R.OwedAtEnd src sig o) {t : Term} (ht : t ∈ o.rootReads)
    {x : String} {atEntry : Bool} (through : t.throughParameter? = some (x, atEntry))
    (param : x ∈ sig.params.map (·.1))
    (apart : ∀ i route, exitRoute sig.contract o = some (i, route) → ∀ b ∈ route.binds, b.bound ≠ x)
    {p : Place} {held : Held} (place : own.place x = some p) (value : own.entry.get? p = some held)
    (refers : ∀ u, held ≠ .owned u) :
    (R.setting src).refValid (R.history src (contractHistory W.call.act h.act a.trace last))
        (.binding W.call.act (entryName x)) = true ∧
      ∀ q formed, held = .ref q formed → ((if atEntry then own.entry else out).get? q).isSome = true := by
  letI := R.bodyTypes src
  have code := acceptedCodeFormed R src pr.accepts pr.reads
  obtain ⟨_, entered, boundary, i, y, of_f, of_name, hi, yname, mode, inBody, copy, ts, targets, _⟩ :=
    S.reference pr mem point into same param entry places place value refers
  obtain ⟨rd, hrd, at_root⟩ := owed_read_named pr.static code mem entered of_f owed ht through apart
    (List.mem_of_getElem? hi) mode yname
  have clear := S.safe boundary of_name i y hi mode rd hrd (at_root.trans yname.symm) held ts
    (by rw [yname]; exact copy) targets
  have runs := pr.runsAt free L.run.1
  have path := (Realized.run_passesAbove (R := w.realized src env start received)).mpr (L.rest.path ex)
  have run := (Realized.run_running (R := w.realized src env start received)).mpr L.run
  have written := written_chain runs ex L.rest S.ready S.checked L.run L.stack L.ran L.ends
  have fits := S.ready.fits_of_written S.checked path runs.source run L.ran L.ends
    (S.ready.current path runs.source run (by rw [L.stack]; rfl)) inBody copy targets written fun c hc => (clear c hc).1
  refine ⟨?_, fun q ks eq => ?_⟩
  · refine (pr.validity _ _).1.trans ?_
    unfold contractHistory
    rw [ite_eq_right moved]
    exact S.ready.valid _ held ts copy targets
  subst eq
  cases targets
  have older := S.older copy rfl q (List.mem_singleton_self q)
  simp only [Held.sel?, selFitsExcept] at fits
  obtain ⟨_, there⟩ := EntriesTyped.occupied fits.1
  obtain ⟨_, after⟩ := EntriesTyped.occupied fits.2
  have kept := S.ready.selected copy (show (Held.ref q ks).targets = some [q] by rfl) q (List.mem_singleton_self q) older
  have early : (a.store.get? q).isSome = true := by
    rw [FrameStep.get?_of_root kept, there]
    rfl
  have late : (out.get? q).isSome = true := by
    rw [after]
    rfl
  rw [entry]
  cases atEntry with
  | true => simpa using early
  | false => simpa using late

end Kernel.DescribeProof.Returns
