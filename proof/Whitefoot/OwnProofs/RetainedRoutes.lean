module

public import Whitefoot.ConcurrencyProof.ObjectRoots
public import Whitefoot.ConcurrencyProof.MemberOtherSteps
public import Whitefoot.OwnProofs.BoundRecords
public import Whitefoot.OwnProofs.FrozenFrames
public import Whitefoot.OwnProofs.OccupiedSlots
public import Whitefoot.OwnProofs.SharesReached
public import Whitefoot.OwnProofs.TypedHandles

/-!
# References into frozen storage keep the type they were formed at
[SHARE-1, REF-1, WIN-1]

A stack gives a frozen root no type: the type of its value is the one the
handles of the object name. A reference formed through such a handle can
outlive it, so a frame that reads the reference later cannot look the type up
again. What lasts is the cut of the run at which the reference was formed
(`RetainedPosition`). There the position was typed through a handle the store
held, and the values of the frozen objects fitted the types their handles
named.

The frozen value of an object is written once. From the cut to a later machine
at which the object still lives with a handle, no step writes or releases its
value or a value reached through it (`tree_along`). The trace records each
reference variable and each saved argument (`BoundRecords.lean`), so an
induction over the run gives every recorded selection its position at the cut
that recorded it: a row that forms the reference, a call or a self-tail transfer
that passes it, or the entry, whose frozen objects the start declares
(`EntryRealized.frozen`). A reference a running frame may still read names a
live object, and so the position holds where the frame reads it
(`running_retained`).
-/

@[expose] public section


namespace Kernel
namespace RetainedRoutes

open EntriesTyped ObjectPlaces
open FrozenSteps (Lives)

/-! ## A stored frozen value has a registered object -/

section Registered
variable {C P Ty : Type} [Code C P] {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {o : ObjId} {r : Root}

omit [Code C P] in
/-- A shift of a strand changes no object and no root of one. -/
private theorem quiet_shift (ok : Valid o r m) (sh : R.Shift m s m') : ObjectPlaces.Quiet o r m m' := by
  obtain ⟨st, f, rest, pt, origin, base, _, found, _, _, _, frames, _, _, shifts, after⟩ := sh
  subst after
  have target : RootTarget o r := .inl ok.target
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have below := (ok.threads st mem).1
  have own : st.id <+: f.origin := below f (by rw [frames]; exact List.mem_cons_self)
  have above : st.id <+: origin := by
    have id : st.id = s := StepWalk.found_id (m := m) found
    cases shifts with
    | turn _ _ _ under _ _ => rw [id]; exact under
    | note _ => exact own
    | begins _ _ _ _ _ _ _ _ => exact own
    | retires _ _ _ _ _ _ => exact own
  have first : ObjectPlaces.Quiet o r m base := by
    cases shifts with
    | turn _ _ _ _ _ _ => exact .refl _
    | note pt => exact
      (ObjectPlaces.Quiet.counts (.refl m) f.origin
        { m.counts f.origin with sites := (m.counts f.origin).sites + 1 } rfl).trans (.noteLaunch _ _ _)
    | begins entry site i args _ _ _ _ =>
      refine ObjectPlaces.Quiet.trans (n := (inOrderMembers m f.origin site i [(entry, args)]).1) ?_ (.emit s ?_)
      · simp only [inOrderMembers]
        refine ObjectPlaces.Quiet.counts ?_ _ _ rfl
        exact ⟨bindRoot target _ _ _, rfl, rfl, rfl, ⟨[], by simp, by simp⟩,
          fun _ h => List.mem_append_left _ h, fun _ h => .inl h⟩
      · intro k hk a eq
        obtain ⟨⟨name, h⟩, _, bound⟩ := List.mem_filterMap.mp hk
        obtain ⟨ts, _, rfl⟩ := rel_map_some bound
        cases eq
    | retires _ _ _ _ _ _ =>
      refine ObjectPlaces.Quiet.trans (.emit s ?_) (.dropActivations target [_])
      intro k hk a eq
      obtain ⟨_, rfl⟩ := activationEnd_scope hk
      cases eq
  refine first.trans (.strand _ ⟨?_, ?_, ?_⟩)
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | old
    · exact above
    · exact below g (by rw [frames]; exact List.mem_cons_of_mem _ old)
  · intro p hp
    cases hp
  · intro x eq
    rcases ok.target with rfl | rfl <;> cases eq

/-- At each machine of a run an object without a record has no frozen value
and no word. -/
theorem registered (h : R.At m) : RootsEmpty m ∧ ∀ o r, Target o r → Valid o r m := by
  refine h.invariant (fun m => RootsEmpty m ∧ ∀ o r, Target o r → Valid o r m)
    ⟨emptyStart R.code, fun _ _ t => initial R.code t⟩ ?_
  rintro u v src here ⟨empty, ok⟩ goes
  cases here.steps goes with
  | honest step =>
    exact ⟨fun o absent =>
        ⟨emptyOne (stepLaw R.code) (ok o (.frozen o) (.inl rfl)) (fun h => (empty o h).1) step absent,
          emptyOne (stepLaw R.code) (ok o (.word o) (.inr rfl)) (fun h => (empty o h).2) step absent⟩,
      fun o r t => validStep (stepLaw R.code) (ok o r t) step⟩
  | shift sh =>
    have quiet := fun o r t => quiet_shift (ok o r t) sh
    refine ⟨fun o absent => ?_, fun o r t => (quiet o r t).valid (ok o r t)⟩
    have old : life u o = none := (quiet o (.frozen o) (.inl rfl)).live.symm.trans absent
    exact ⟨(quiet o _ (.inl rfl)).root.trans (empty o old).1, (quiet o _ (.inr rfl)).root.trans (empty o old).2⟩

theorem object_there (h : R.At m) {v : Held} (root : m.store.root? (.frozen o) = some v) : m.obj? o ≠ none := by
  intro absent
  rw [((registered h).1 o ((life_none m o).mpr absent)).1] at root
  cases root

/-- An object that lives with a handle after a step did so before it, where it
was there. -/
private theorem lives_back {src : StepSource} (h : R.At m) (goes : R.Goes m src m') (there : m.obj? o ≠ none)
    (living : Lives m' o) : Lives m o := by
  have progress := (h.owes.goes (h.steps goes)).life o
  obtain ⟨y, after, live, held⟩ := living
  rw [after] at progress
  cases before : m.obj? o with
  | none => exact absurd before there
  | some x =>
    rw [before] at progress
    obtain ⟨_, zero, dead, _⟩ := progress
    refine ⟨x, before, ?_, fun none_ => held (zero none_)⟩
    cases alive : x.live with
    | true => rfl
    | false => rw [dead alive] at live; cases live

/-- It is there after the step. -/
private theorem there_next {src : StepSource} (h : R.At m) (goes : R.Goes m src m') (there : m.obj? o ≠ none) :
    m'.obj? o ≠ none := by
  have progress := (h.owes.goes (h.steps goes)).life o
  intro absent
  cases before : m.obj? o with
  | none => exact there before
  | some x => rw [before, absent] at progress; exact progress

end Registered

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' M : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {o : ObjId} {u : Store} {es : List RowEvent}

/-! ## A live object's value along a run -/

private theorem step_tree {src : StepSource} (reach : R.Reached m) (agreed : R.AgreedRun m) (goes : R.Goes m src m')
    (living : Lives m o) : FrozenTree m.store m'.store (.frozen o) := by
  cases reach.2.2.1.steps goes with
  | shift sh => exact .of_same (fun _ => sh.root fun _ _ _ e => nomatch e) rfl
  | honest step =>
    cases src with
    | strand s =>
      have taken : stepBy R.code R.env m s = some m' := step
      have below := FrozenSteps.handles_by reach agreed taken
      obtain ⟨n, e, next, rfl⟩ := ConsumeKeeps.stepBy_commit taken
      have root := FrozenSteps.step_frozen reach agreed next living
      exact ⟨root, .of_kept (.of_handles below)⟩
    | host s => exact .of_same (FrozenSteps.production_frozen reach agreed step) rfl
    | terminate =>
      obtain ⟨_, _, _, _, _, _, same, _⟩ := stepAt_terminate step
      rw [same]
      exact .of_same (fun _ => rfl) rfl

/-- From a machine at which an object is there to a later one at which it lives
with a handle, its value and those reached through it stay. -/
theorem tree_along (path : StepPath R.Goes m M) : R.Reached M → R.At m → m.obj? o ≠ none → Lives M o →
    Lives m o ∧ FrozenTree m.store M.store (.frozen o) := by
  induction path with
  | refl => exact fun _ _ _ living => ⟨living, .of_same (fun _ => rfl) rfl⟩
  | step a b d src first rest ih =>
    intro reach here there living
    obtain ⟨later, tree⟩ := ih reach (here.tail first) (there_next here first there) living
    have now := lives_back here first there later
    have source : R.Reached a := reach.earlier here (.step _ _ _ src first rest)
    exact ⟨now, (step_tree source (allAgree_of_agreeing returnAgrees R a source) first now).trans tree⟩

/-! ## Positions kept up to a fixed machine -/

/-- A selection of type `T` in an object that lives with a handle at `M` has
its position there. -/
def RetainedAt (R : SeqRun C P Ty) (M : Machine P) (T : Ty) (z : Sel) : Prop :=
  ∀ o, z.storage.root = .frozen o → Lives M o → RetainedPosition R.tc M.store T z

/-- A position typed at a cut of the machine `m` is kept up to `M`. -/
theorem keep (reach : R.Reached M) (here : R.At m) (path : R.Passes m M) {rt : Root → Option Ty}
    (same : ∀ i, u.root? (.frozen i) = m.store.root? (.frozen i)) (fit : FrozenFits R.tc rt u) {T : Ty} {z : Sel}
    (pos : SupportedPosition R.tc u rt T z)
    (there : ∀ o, z.storage.root = .frozen o → ∃ v, u.root? (.frozen o) = some v) : RetainedAt R M T z := by
  intro o root living
  obtain ⟨v, get⟩ := there o root
  rw [same] at get
  have tree := (tree_along path reach here (object_there here get) living).2
  refine ⟨u, rt, fit, pos, ?_⟩
  rw [root]
  exact (FrozenTree.of_same (fun i => (same i).symm) rfl).trans tree

omit [DecidableEq Ty] in
private theorem route_there {tc : TypeCells Ty} {rt : Root → Option Ty} {q : Place} {t : Ty}
    (fit : FrozenFits tc rt u) (bare : ∀ o, rt (.frozen o) = none) (route : SupportedRoute tc u rt q t)
    (root : q.root = .frozen o) : ∃ v, u.root? (.frozen o) = some v := by
  obtain ⟨a, decl | ⟨x, eq, found⟩, _⟩ := route
  · rw [root, bare] at decl
    cases decl
  · obtain rfl := Root.frozen.inj (eq.symm.trans root)
    obtain ⟨v, get, _⟩ := fit x a found
    exact ⟨_, get⟩

omit [DecidableEq Ty] in
/-- Where no frozen root has a declared type, the handle that supports a
selection names an object whose value is stored. -/
private theorem supported_there {tc : TypeCells Ty} {rt : Root → Option Ty} {t : Ty} {z : Sel}
    (fit : FrozenFits tc rt u) (bare : ∀ o, rt (.frozen o) = none) (pos : SupportedPosition tc u rt t z) :
    ∀ o, z.storage.root = .frozen o → ∃ v, u.root? (.frozen o) = some v := by
  intro o root
  cases z with
  | one q =>
    rcases pos with route | ⟨_, n, a, _, route, _⟩
    · exact route_there fit bare route root
    · exact route_there fit bare route root
  | elems base es =>
    obtain ⟨a, e, route, _⟩ := pos
    exact route_there fit bare route root

/-! ## The records of a frame -/

/-- The names under which a reference a frame may read stands, with their
types: its reference variables, and the saved copies of its arguments. -/
def Named (b : Body Ty) (x : String) (T : Ty) : Prop :=
  b.decl? x = some (T, .ref) ∨ ∃ y, x = entryName y ∧ (y, T, BindMode.ref) ∈ b.params

/-- Each selection the trace records last for a reference of the frame has its
position at `M`. -/
def RecordsRetained (R : SeqRun C P Ty) (M : Machine P) (t : History) (g : Frame P) : Prop :=
  ∀ fn j b, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → ∀ x T, Named b x T →
    ∀ i ts support z, lastBind t (.binding g.act x) = some (i, ts, support) → recordSel ts support.base = some z →
      RetainedAt R M T z

/-- What is known of each machine passed on the way to `M`. -/
def Toward (R : SeqRun C P Ty) (M x : Machine P) : Prop := R.SourceFacts x ∧ R.Passes x M

theorem toward (reach : R.Reached M) : R.ReachedWith (Toward R M) M :=
  ⟨reach.1, ⟨reach.2.1, .refl M⟩, reach.2.2.1, reach.2.2.2.1,
    fun u v src start step rest => ⟨reach.2.2.2.2.1 u v src start step rest, .step _ _ _ src step rest⟩,
    reach.2.2.2.2.2⟩

theorem plain (reach : R.ReachedWith (Toward R M) m) : R.Reached m :=
  ⟨reach.1, reach.2.1.1, reach.2.2.1, reach.2.2.2.1,
    fun u v src start step rest => (reach.2.2.2.2.1 u v src start step rest).1, reach.2.2.2.2.2⟩

/-! ## One row -/

omit [Code C P] [DecidableEq Ty] in
/-- A record an atomic begin makes selects a shared state. -/
private theorem atomic_selects {act : ActId} {evs : List (Ev Ty)} {r : Root} {ts : List Place} {base : RefSupport}
    (h : atomicBindMatches act evs r ts base = true) {z : Sel} (pick : recordSel ts base.base = some z) :
    ∃ i, z.storage.root = .state i := by
  unfold atomicBindMatches at h
  cases hl : evs.getLast? with
  | none => simp [hl] at h
  | some e =>
    cases e
    case atomicBegin x q g =>
      simp only [hl, Bool.and_eq_true] at h
      obtain ⟨⟨_, bare⟩, one⟩ := h
      obtain rfl := beq_iff_eq.mp bare
      split at one
      · cases pick
        exact ⟨_, rfl⟩
      · cases one
    all_goals simp [hl] at h

/-- The name of a saved argument is declared by no body of the program. -/
private theorem entry_undeclared {K : Machine P → Prop} {now : Prop} (reach : R.ReachedOver now K m) {fn : Nat}
    {b : Body Ty} (body : R.prog[fn]? = some b) {y : String} {d : Ty × BindMode} :
    b.decl? (entryName y) ≠ some d := by
  intro decl
  have names : namesFormed R.prog = true := by
    obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := reach.1
    exact names
  have source := Creation.declared_name (ty := d.1) (mode := d.2) names body decl
  rw [Creation.entry_machine] at source
  cases source

/-- A selection a row records for a reference of its frame is typed at the
access that records it. -/
private theorem record_retained (d : RowDone C P Ty) (reach : d.R.Reached M) (path : d.R.Passes d.m M)
    {x : String} {T : Ty} (named : Named d.b x T) {ts : List Place} {support : RefSupport} {z : Sel}
    (record : .refBind (.binding d.f.act x) ts support ∈ d.events) (pick : recordSel ts support.base = some z) :
    RetainedAt d.R M T z := by
  intro o root living
  obtain ⟨w, here⟩ := RowBegins.record_access d.toRowRun record
  rcases d.toRowRun.source_records.2 w _ ts support here with
    atomic | ⟨pre, e, post, i, name, split, slot, at_, _⟩
  · obtain ⟨i, state⟩ := atomic_selects atomic pick
    rw [root] at state
    cases state
  obtain rfl := (Root.binding.inj at_).2
  have event : e ∈ d.node.evs := by simp [split]
  have decl : d.b.decl? x = some (T, .ref) := by
    rcases named with decl | ⟨y, rfl, _⟩
    · exact decl
    · obtain ⟨t, decl⟩ := RowBinding.binding_declared (d := d.toRowRun) event (List.mem_of_getElem? slot)
      exact absurd decl (entry_undeclared d.reached d.body)
  have bound : x ∈ d.node.evs.flatMap Ev.boundRefs :=
    List.mem_flatMap.mpr ⟨e, event, List.mem_of_getElem? slot⟩
  have inside : z.inFrozen = true := by
    show z.storage.root.isFrozen = true
    rw [root]
    rfl
  obtain ⟨q, k, t, pos, _⟩ :=
    RowFormedStep.position_after_record d.toRowContext.toInput bound decl w here pick inside
  have cut := RowPrefix.step w.path w.advance
  have fit := d.contents cut
  exact keep reach d.reached.2.2.1 path (RowEdit.frozen_root (RowEdit.prefix_frozen cut)) fit pos.current
    (supported_there fit (fun _ => rfl) pos.current) o root living

/-- The selections of the arguments a row passes are typed where the row
ends. -/
private theorem argument_retained (d : RowDone C P Ty) (reach : d.R.Reached M) (path : d.R.Passes d.m M)
    {q : Place} {k : ObjId} {a T : Ty} {z : Sel}
    (pos : PositionAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) q k a T z) : RetainedAt d.R M T z := by
  obtain ⟨_, _, _, finish, _⟩ := d.toRowContext.finalBoundary
  have fit := d.contents finish
  exact keep reach d.reached.2.2.1 path (RowEdit.frozen_root (RowEdit.prefix_frozen finish)) fit pos.current
    (supported_there fit (fun _ => rfl) pos.current)

/-- The frozen selections a row passes the reference parameters of its
callee. -/
private theorem passed_retained (d : RowDone C P Ty) (reach : d.R.Reached M) (path : d.R.Passes d.m M)
    {entry : P} {args : List (String × Held)}
    (ctl : (∃ dests n, d.ctl = .call entry args dests n) ∨ ∃ rel, d.ctl = .tail entry args rel) :
    ∃ fa cb, d.R.nodeOf entry = some (fa, 0) ∧ d.R.prog[fa]? = some cb ∧
      ∀ x T, (x, T, BindMode.ref) ∈ cb.params → ∀ v, (x, v) ∈ args → ∀ z, v.sel? = some z → RetainedAt d.R M T z := by
  have frozen : ∀ {z : Sel} {o : ObjId}, z.storage.root = .frozen o → z.inFrozen = true := by
    intro z o root
    show z.storage.root.isFrozen = true
    rw [root]
    rfl
  rcases ctl with ⟨dests, n, ctl⟩ | ⟨rel, ctl⟩
  · have acts := d.stepChecks.1
    simp only [stepActs, Bool.and_eq_true] at acts
    have ctrl := acts.2
    rw [ctl] at ctrl
    obtain ⟨_, fa, e, ws, _, _, enter, last, callee, _⟩ :=
      callEdge (R := d.R) (m := d.m) (f := d.f) d.atNode ctrl
    obtain ⟨_, other, cb, _, _, target, body, _⟩ := rowCallArguments d ctl
    obtain rfl : other = fa := (Prod.mk.inj (Option.some.inj (target.symm.trans enter))).1
    have positions := EntryKeys.call_positions (d := d) ctl last callee body
    refine ⟨other, cb, enter, body, fun x T param v arg z sel o root living => ?_⟩
    obtain ⟨q, k, a, pos⟩ := positions x T param v arg z sel (frozen root)
    exact argument_retained d reach path pos o root living
  · refine ⟨d.fn, d.b, TailSteps.enters ctl, d.body, fun x T param v arg z sel o root living => ?_⟩
    obtain ⟨y, picked, _, head⟩ := (d.tailEvidence rowBoundarySelected ctl).2 x T param v arg
    obtain rfl : y = z := Option.some.inj (picked.symm.trans sel)
    obtain ⟨q, k, a, pos, _⟩ := head (frozen root)
    exact argument_retained d reach path pos o root living

/-- A fact of every completed row is one of the row a running frame made. -/
private theorem with_row
    {Q : SeqRun C P Ty → Machine P → Strand P → Frame P → Store → List RowEvent → Control P → Nat → Body Ty → Prop}
    (all : ∀ d : RowDone C P Ty, Q d.R d.m d.st d.f d.store d.events d.ctl d.fn d.b)
    {ctl : Control P} (reach : R.Reached m) (run : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok u es ctl) :
    ∃ fn j b, R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ Q R m st f u es ctl fn b := by
  have agreed := allAgree_of_agreeing returnAgrees R m reach
  obtain ⟨⟨fn, j, b, a, point, body, state, agrees⟩, _⟩ := OpenStates.running_agrees agreed run stack
  obtain ⟨node, _, o, atNode, _, out⟩ := ExitOthers.row_node reach run res point body
  let d : RowDone C P Ty := StepRowContext.done
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := o, store := u, events := es
      ctl, reached := reach, running := run, point, body, atNode, state
      out, result := res, agrees, shared := SeqRun.shares_of_running agreed.share run point body state
      history := agreed }
  exact ⟨fn, j, b, point, body, all d⟩

/-! ## The steps of a run -/

private theorem landed {ctl : Control P} (reach : R.Reached M) (here : R.ReachedWith (Toward R M) m)
    (run : R.Running m s st f) (stack : st.frames = f :: callers) (res : R.result m st f = .ok u es ctl)
    (input : RecordsRetained R M m.trace f) (id : StrandId) {fn j : Nat} {b : Body Ty} {node : Node Ty}
    (rf : Hold.RowFacts R f u ctl fn j b node) {n : P} (to : Strands.EdgeTo R.nodeOf fn node n) :
    RecordsRetained R M (m.afterRow id u es).trace { f with point := n } := by
  intro fn' k' b' pt hb x T named i ts support z last pick
  obtain ⟨k, hk, _⟩ := to
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hk.symm.trans pt))
  obtain rfl := Option.some.inj (rf.body.symm.trans hb)
  rw [RowKept.trace_after _ (ExitHistory.recording here)] at last
  rcases FrameSteps.bound_or_old _ _ last with new | old
  · obtain ⟨e, mem, eq⟩ := List.mem_map.mp new
    cases e with
    | access => cases eq
    | refBind r us c =>
      simp only [RowEvent.toEvKind, EvKind.refBind.injEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      obtain ⟨fn', j', b', point', body', typed⟩ := with_row
        (Q := fun R m _ f _ es _ _ b => R.Reached M → R.Passes m M → ∀ {x T}, Named b x T →
          ∀ {ts support z}, RowEvent.refBind (.binding f.act x) ts support ∈ es →
            recordSel ts support.base = some z → RetainedAt R M T z)
        (fun d reach path _ _ named _ _ _ record pick => record_retained d reach path named record pick)
        (plain here) run stack res
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point'.symm.trans rf.point))
      obtain rfl := Option.some.inj (body'.symm.trans rf.body)
      exact typed reach here.2.1.2 named mem pick
  · exact input _ _ _ rf.point rf.body x T named i ts support z old pick

/-- The records of a new activation are its arguments', under each parameter's
name and its saved copy. -/
private theorem entered {K : Machine P → Prop} {now : Prop} {N : Machine P} (after : R.ReachedOver now K N)
    {t : History} {g : Frame P} {args : List (String × Held)} {callee : Nat} {cb : Body Ty}
    (point : R.nodeOf g.point = some (callee, 0)) (body : R.prog[callee]? = some cb)
    (names : (args.map Prod.fst).Nodup) (distinct : cb.boundNames.Nodup)
    (refs : ∀ x v, (x, v) ∈ args → v.targets.isSome = true →
      (∃ t, (x, t, BindMode.ref) ∈ cb.params) ∨ ∃ p ∈ cb.params, x = entryName p.1)
    (copies : ∀ y T, (y, T, BindMode.ref) ∈ cb.params → ∃ v, (y, v) ∈ args ∧ (entryName y, v) ∈ args)
    (good : ∀ x T, (x, T, BindMode.ref) ∈ cb.params → ∀ v, (x, v) ∈ args → ∀ z, v.sel? = some z → RetainedAt R M T z)
    (passed : FrameSteps.Passed t g.act args) : RecordsRetained R M t g := by
  intro fn j b pt hb x T named i ts support z last pick
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans pt))
  obtain rfl := Option.some.inj (body.symm.trans hb)
  obtain ⟨v, mem, targets, rfl⟩ := passed x i ts support last
  have sel : v.sel? = some z := (WritableStates.record_sel targets).symm.trans pick
  rcases named with decl | ⟨y, rfl, param⟩
  · rcases refs x v mem (by rw [targets]; rfl) with ⟨t', param⟩ | ⟨p, _, rfl⟩
    · obtain rfl := (Prod.mk.inj (Option.some.inj ((StructuralRow.param_decl distinct param).symm.trans decl))).1
      exact good x _ param v mem z sel
    · exact absurd decl (entry_undeclared after body)
  · obtain ⟨w, arg, copy⟩ := copies y T param
    have at_ : ∀ {h : Held}, (entryName y, h) ∈ args →
        (bindArgs ⟨[], []⟩ g.act args).root? (.binding g.act (entryName y)) = some h :=
      fun mem => Kernel.bindArgs_root names mem
    obtain rfl : v = w := Option.some.inj ((at_ mem).symm.trans (at_ copy))
    exact good y T param v arg z sel

omit [DecidableEq Ty] in
private theorem paired {cb : Body Ty} {args : List (String × Held)}
    (pairs : ∀ (k : Nat) (x : String) (t : Ty), cb.params[k]? = some (x, t, BindMode.ref) →
      ∃ hx hy, (x, hx) ∈ args ∧ (entryName x, hy) ∈ args ∧ hy.sameRef hx = true) :
    ∀ y T, (y, T, BindMode.ref) ∈ cb.params → ∃ v, (y, v) ∈ args ∧ (entryName y, v) ∈ args := by
  intro y T param
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp param
  obtain ⟨v, w, mem, copy, same⟩ := pairs k y T hk
  obtain ⟨rfl, _⟩ := Held.sameRef_eq same
  exact ⟨_, mem, copy⟩

/-- What a call or a self-tail transfer passes. -/
private theorem passes {ctl : Control P} (reach : R.Reached M) (here : R.ReachedWith (Toward R M) m)
    (run : R.Running m s st f) (stack : st.frames = f :: callers) (res : R.result m st f = .ok u es ctl)
    {entry : P} {args : List (String × Held)}
    (kind : (∃ dests n, ctl = .call entry args dests n) ∨ ∃ rel, ctl = .tail entry args rel) :
    ∃ fa cb, R.nodeOf entry = some (fa, 0) ∧ R.prog[fa]? = some cb ∧
      ∀ x T, (x, T, BindMode.ref) ∈ cb.params → ∀ v, (x, v) ∈ args → ∀ z, v.sel? = some z → RetainedAt R M T z := by
  obtain ⟨_, _, _, _, _, all⟩ := with_row
    (Q := fun R m _ _ _ _ ctl _ _ => R.Reached M → R.Passes m M → ∀ {entry args},
      ((∃ dests n, ctl = .call entry args dests n) ∨ ∃ rel, ctl = .tail entry args rel) →
        ∃ fa cb, R.nodeOf entry = some (fa, 0) ∧ R.prog[fa]? = some cb ∧
          ∀ x T, (x, T, BindMode.ref) ∈ cb.params → ∀ v, (x, v) ∈ args → ∀ z, v.sel? = some z → RetainedAt R M T z)
    (fun d reach path _ _ kind => passed_retained d reach path kind) (plain here) run stack res
  exact all reach here.2.1.2 kind

/-! ## The entry -/

omit [DecidableEq Ty] in
private theorem start_value {i : Nat} {v : Held}
    (root : (Machine.start R.code : Machine P).store.root? (.frozen ([], i)) = some v) :
    ∃ x, (Code.entryStart (P := P) R.code).objects[i]? = some x ∧ x.kind = .frozen ∧ v = .owned x.value := by
  rcases Machine.start_root?_some root with held | ⟨_, _, _, eq, _⟩
  · generalize same : Root.frozen ([], i) = r at held
    cases held with
    | arg => cases same
    | caller => cases same
    | @object j x get =>
      cases kind : x.kind <;> rw [kind] at same <;> cases same
      exact ⟨x, get, kind, rfl⟩
  · cases eq

omit [DecidableEq Ty] in
/-- At the start each handle inside a frozen object names an object of the
type it declares, so the values fit under the declarations. -/
theorem start_fits (e : EntryObjects R.code R.tc R.prog R.nodeOf) :
    FrozenFits R.tc (startFrozenTy R.nodeOf) (Machine.start R.code : Machine P).store := by
  intro o T found
  have started : StartedWith R.code R.nodeOf o (.frozen, T) := by
    refine found.prove (fun o T => StartedWith R.code R.nodeOf o (.frozen, T)) ?_ ?_
    · intro q x t w get addr kind
      obtain ⟨a, decl, path⟩ := Option.bind_eq_some_iff.mp addr
      obtain ⟨r, l⟩ := q
      obtain ⟨v, root, part⟩ := rel_get?_owned get
      obtain ⟨i, rfl, object⟩ : ∃ i, r = .frozen ([], i) ∧ R.nodeOf.object i = some a := by
        change startFrozenTy R.nodeOf r = some a at decl
        unfold startFrozenTy at decl
        split at decl
        · exact ⟨_, rfl, decl⟩
        · cases decl
      obtain ⟨obj, there, _, eq⟩ := start_value root
      obtain rfl := Held.owned.inj eq
      have typed := route_walk l ⟨.frozen ([], i), []⟩ a t path ⟨_, get⟩
      rw [RowKept.walk_owned (show (Machine.start R.code : Machine P).store.get? ⟨.frozen ([], i), []⟩ = _ from root)]
        at typed
      obtain ⟨state, handle⟩ := HandleTypes.frozenType_object kind
      exact e.heldByObjects i a obj object there x _
        (HandleTypes.mem_typed.mpr ⟨l, t, part, typed, handle, state⟩)
    · rintro x t ⟨i, obj, rfl, there, _, object⟩ v root l y c w part typed kind
      obtain ⟨obj', there', _, eq⟩ := start_value root
      obtain rfl := Option.some.inj (there.symm.trans there')
      obtain rfl := Held.owned.inj eq
      obtain ⟨state, handle⟩ := HandleTypes.frozenType_object kind
      exact e.heldByObjects i t obj object there y _
        (HandleTypes.mem_typed.mpr ⟨l, c, part, typed, handle, state⟩)
  obtain ⟨i, obj, rfl, there, kind, object⟩ := started
  obtain ⟨t, object', fit, _⟩ := e.objects i obj there
  obtain rfl : T = t := Option.some.inj (object.symm.trans object')
  have held := Machine.start_root?_of_holds (c := R.code) (record := true) (.object there)
  rw [← kind] at held
  exact ⟨obj.value, held, fit⟩

private theorem initial_retained {now : Prop} (reach : R.Reached M)
    (start : R.ReachedOver now (Toward R M) (Machine.start R.code)) :
    RecordsRetained R M (Machine.start R.code : Machine P).trace
      { point := Code.entry R.code, act := (Code.entryStart (P := P) R.code).act, origin := [] } := by
  have at_ : R.nodeOf (Code.entry R.code) = some (0, 0) := start.1.2.2.2.2.2.2.2.2.2.1
  have real := StartState.realized start.1
  intro fn j b pt hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans pt))
  have args := real.args b hb
  have distinct := StateRuns.names_nodup start hb
  refine entered start (args := (Code.entryStart (P := P) R.code).args) at_ hb (args.names ▸ distinct) distinct
    (fun x v mem ref => ?_) (fun y T param => ?_) (fun x T param v arg z sel => ?_) (fun x i ts support last => ?_)
    0 0 b at_ hb
  · obtain ⟨y, t, par, rfl | rfl⟩ := StartState.reference_names start.1 hb mem ref
    · exact .inl ⟨t, par⟩
    · exact .inr ⟨(y, t, .ref), par, rfl⟩
  · obtain ⟨v, mem, copy, _⟩ := entry_pair args.names args.copies param
    exact ⟨v, mem, copy⟩
  · intro o root living
    have inside : z.inFrozen = true := by
      show z.storage.root.isFrozen = true
      rw [root]
      rfl
    have placed := real.frozen b hb x T v z param arg sel inside
    have pos : SupportedPosition R.tc (Machine.start R.code : Machine P).store (startFrozenTy R.nodeOf) T z := by
      refine .of_addresses (fun q _ a addr => ?_) placed
      obtain ⟨t, decl, path⟩ := Option.bind_eq_some_iff.mp addr
      exact ⟨t, .inl decl, path⟩
    refine keep reach start.2.2.1 start.2.1.2 (fun _ => rfl) (start_fits real.toEntryObjects) pos ?_ o root living
    intro i root'
    have part : z.storage ∈ v.targets.getD [] ∨ z.storage ∈ v.support.places := by
      cases v with
      | owned => cases sel
      | ref => cases sel; exact .inl List.mem_cons_self
      | range => cases sel; exact .inr List.mem_cons_self
    have admits := (Code.entryStart_formed (P := P) R.code).refs (x, v) arg _ part
    rw [root'] at admits
    obtain ⟨k, obj, rfl, there, kind⟩ := admits
    have held := Machine.start_root?_of_holds (c := R.code) (record := true) (.object there)
    rw [kind] at held
    exact ⟨_, held⟩
  · obtain ⟨y, v, root, mem, targets, same⟩ := StartState.last_argument last
    obtain rfl := (Root.binding.inj root).2
    exact ⟨v, mem, targets, same⟩

/-! ## The run -/

/-- The positions of a frame's recorded selections as a fact of the induction
over a run, each at the fixed later machine `M`. -/
private def tracking (reach : R.Reached M) : FrameSteps.Tracking R (Toward R M) where
  At _ t _ g _ := RecordsRetained R M t g
  Wait _ _ _ _ _ := True
  Closed _ := True
  keep hk k fn j b pt hb x T named i ts support z last :=
    k fn j b pt hb x T named i ts support z (((hk _ List.mem_cons_self).2 x).symm.trans last)
  keepWait _ _ := trivial
  children _ k := k
  childrenWait _ _ := trivial
  move _ _ at_ here k := fun fn' j' b' pt hb => k fn' j' b' (at_.trans (here.symm.trans pt)) hb
  reheld _ _ _ k := k
  closed _ _ _ _ _ _ := trivial
  initial start := initial_retained reach start
  landing {m s st f callers u es ctl} here run stack res idle input := by
    obtain ⟨fn, j, b, node, rf⟩ := Hold.row_facts here run res
    have to : ∀ {n}, Strands.EdgeTo R.nodeOf fn node n →
        RecordsRetained R M (m.afterRow s u es).trace { f with point := n } :=
      landed reach here run stack res input s rf
    have edge := rf.edge
    cases ctl
    case goto => exact to edge.2
    case tail => exact True.intro
    case scopeExit => exact to edge.2
    case call => exact to edge.2.2
    case ret => exact True.intro
    case create => exact to edge.2
    case close => exact to edge.2
    case start => exact to edge.2.2
    case join => exact ⟨to edge.2, trivial⟩
    case joinOne => exact ⟨to edge.2, trivial⟩
    case share => exact to edge.2
    case input => exact to edge.2
    case host => exact to edge.2
    case endExecution => exact True.intro
    case atomicBegin => exact ⟨to edge.1, trivial⟩
    case atomicEnd => exact to edge.1
    all_goals exact edge.elim
  call here run stack res _ after _ passed _ := by
    obtain ⟨fa, cb, at_, body, good⟩ := passes reach here run stack res (.inl ⟨_, _, rfl⟩)
    obtain ⟨_, _, body', at', _, names, pairs⟩ := call_entries here.1 run res
    obtain ⟨_, _, body'', at'', _, distinct, refs⟩ := ReferenceNames.call_refs here run res
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans at'))
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans at''))
    obtain rfl := Option.some.inj (body.symm.trans body')
    obtain rfl := Option.some.inj (body.symm.trans body'')
    exact entered after at_ body names distinct refs (paired pairs) good passed
  start here run stack res _ _ _ passed := by
    have owned := (StateHeld.row_leaves atomicStackHolds here run stack res).starts _ _ _ _ _ rfl
    intro fn j b pt hb x T named i ts support z last
    obtain ⟨v, mem, targets, _⟩ := passed x i ts support last
    rw [show v.targets = none from owned _ mem] at targets
    cases targets
  tail here run stack res _ after _ passed _ := by
    obtain ⟨fa, cb, at_, body, good⟩ := passes reach here run stack res (.inr ⟨_, rfl⟩)
    obtain ⟨_, _, body', at', _, names, pairs⟩ := tail_entries here.1 run res
    obtain ⟨_, _, body'', at'', _, distinct, refs⟩ := ReferenceNames.tail_refs here run res
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans at'))
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (at_.symm.trans at''))
    obtain rfl := Option.some.inj (body.symm.trans body')
    obtain rfl := Option.some.inj (body.symm.trans body'')
    exact entered after at_ body names distinct refs (paired pairs) good passed

/-- Each reference a running frame may read, and each saved argument, is typed
in frozen storage at the cut that formed it: what it names lives. -/
theorem running_retained (reach : R.Reached m) (run : R.Running m s st f) (stack : st.frames = f :: callers)
    {fn j : Nat} {b : Body Ty} {a : AState Ty} (point : R.nodeOf f.point = some (fn, j))
    (body : R.prog[fn]? = some b) (state : R.stateAt fn j = some a) :
    BindingsAt b a (RetainedBinding R.tc m.store f.act) := by
  intro x T which h z root sel inside
  have agreed := allAgree_of_agreeing returnAgrees R m reach
  have live := run.2.1
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some run.2.2.1
  have ready := (FrameSteps.ready (tracking reach) (toward reach) live mem).running run.2.2.2.2.1
  rw [stack] at ready
  simp only [FrameSteps.Stack] at ready
  have records : RecordsRetained R m m.trace f := ready.1.2.2
  obtain ⟨ts, targets⟩ := SharesKept.sel_targets sel
  have named : Named b x T := by
    rcases which with ⟨_, _, _, _, decl⟩ | ⟨y, eq, param, _⟩
    · exact .inl decl
    · exact .inr ⟨y, eq, param⟩
  have sound : selectorRootsLive R.lent m.store h = true := by
    rcases which with ⟨g, hg, valid, rfl, _⟩ | ⟨y, rfl, _, _⟩
    · obtain ⟨⟨fn', j', b', a', point', body', state', agrees⟩, _⟩ := OpenStates.running_agrees agreed run stack
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans point'))
      obtain rfl := Option.some.inj (body.symm.trans body')
      obtain rfl := Option.some.inj (state.symm.trans state')
      exact StrandLocal.live_of_agrees agrees hg valid root
    · exact FrozenFrames.argument_live reach agreed live mem (by rw [stack]; exact List.mem_cons_self) root targets
  obtain ⟨o, at_⟩ : ∃ o, z.storage.root = .frozen o := by
    change z.storage.root.isFrozen = true at inside
    cases hr : z.storage.root <;> simp [hr, Root.isFrozen] at inside
    exact ⟨_, rfl⟩
  have part : z.storage ∈ h.named := by
    cases h with
    | owned => cases sel
    | ref => cases sel; simp [Held.named, Held.targets, Sel.storage]
    | range => cases sel; simp [Held.named, Held.basePlace, Held.base, Sel.storage]
  obtain ⟨p, held⟩ := Anchors.object_held (lentKept reach agreed).lentIn sound part at_
  obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt reach _ h ts root targets
  exact records fn j b point body x T named i ts h.support z last ((WritableStates.record_sel targets).trans sel) o at_
    (FrozenSteps.lives reach live held)

end RetainedRoutes

/-- Every successful selection of an in-bounds subscript in a first event holds
a value, including through a reference into frozen storage [WIN-1]. -/
theorem noHoleObserved_of_framesAgree (frames : FramesAgree) (ready : FirstEventReady) : SeqRun.NoHoleObserved :=
  noHoleObserved_of_retained frames ready fun _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨premises, ⟨_, run⟩, point⟩ body state => by
    obtain ⟨_, stack⟩ := run.2.2.2.2.2
    exact RetainedRoutes.running_retained (SeqRun.reached_of_premises premises) run stack point body state

end Kernel
