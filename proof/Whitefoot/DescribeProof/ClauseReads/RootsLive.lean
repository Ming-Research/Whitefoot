module

public import Whitefoot.DescribeProof.ClauseReads.RootsAfter
public import Whitefoot.DescribeProof.ClauseReads.RootsCounter
public import Whitefoot.StateProof.JoinStages

/-!
# The roots an invariant reads are live (part L8, #2028)

`invariantRootsLive` proves `InvariantRootsLive` of the parts before it.

- The body lists each read of an invariant statement and of a loop's header at
  the node the code goes on to from there, or at the one an edge comes from
  (`site_listed`). The way to the arrival passes the point, so it leaves the
  activation's last machine by that edge (`left_by`), and either way the binding
  stands at the moment the way agrees with (`way_stands`).
- So its root is live at the arrival (`way_live`), whose point has the root too,
  by what an invariant statement and a header keep of the roots.
- The counter an invariant after a loop's header reads is listed nowhere: it has
  its value by the loop's rule (`counter_runs`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.RootsLive

open ReadyArrivalsProof _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-! ## The edge the way leaves by -/

/-- A point whose rule is not the default is one of a function's part. -/
theorem in_function (reads : R.Reads src) {q : SPt} {i : Into (R.setting src) SPt}
    (into : SymCode.into (R.symbolic src) q = i) (other : i ≠ .step q []) :
    ∃ g ∈ (R.source src).fns, q.fn = g.name ∧ (q, i) ∈ (partOf R src g).table := by
  have mem := into_listed reads into other
  rw [symbolic_table] at mem
  obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
  exact ⟨g, hg, part_named R src reads hg _ mem, mem⟩

/-- An input of a further iteration is in the header's list of them. -/
theorem next_listed {q p : SPt} {acts : List (Act (R.setting src))}
    (next : (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) :
    ∃ ins, (q, ins) ∈ (R.symbolic src).nexts ∧ (p, acts) ∈ ins := by
  have next : (p, acts) ∈ ((R.symbolic src).nexts.lookup q).getD [] := next
  cases found : (R.symbolic src).nexts.lookup q with
  | none =>
    rw [found] at next
    cases next
  | some ins =>
    rw [found] at next
    exact ⟨ins, found_mem found, next⟩

/-- A return leads to its call's continuation. -/
theorem return_into {p q : SPt} {a a1 a2 a' : ArrivalAt (R.setting src)} {prior args out : SValuation → Prop}
    (back : SymReturn (R.symbolic src) (R.derives src) p a prior a1 args a2 q a' out) :
    ∃ before info after, SymCode.into (R.symbolic src) q = .continuation p before info after := by
  cases back with
  | mk _ _ before after info _ _ _ _ _ _ _ _ _ _ into => exact ⟨before, info, after, into⟩

/-- Where the way of a step begins at the source of an edge or on its walk, the
activation left its last machine at the edge's source. -/
theorem left_by {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {f : Frame SourcePt} {first0 : SPt}
    {a0 : ArrivalAt (R.setting src)} {from0 : SValuation → Prop} (begins : R.Begins src m prior s f first0 a0 from0)
    {g : SourceFn} (hg : g ∈ (R.source src).fns) {e : SymEdge (R.setting src)}
    (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g)
    (on : first0 = SPt.of e.src ∨ OnWalk e first0) :
    ∃ made earlier g' strand store events c, CallRow R src prior s f.readAct made earlier g' strand store events c ∧
      g'.point = e.src := by
  obtain ⟨_, fn, caller, _⟩ := edge_at _ _ _ g (live_edge he).1
  have zero : ∀ {t : SourcePt}, t.caller = none → tagClass (SPt.of t).tag = 0 := fun plain =>
    (congrArg (fun p : SPt => tagClass p.tag) (SPt.of_plain plain)).trans tagClass_empty
  have own : first0.fn = g.name := by
    rcases on with same | ⟨t, same, _⟩ <;> rw [same] <;> exact fn
  obtain ⟨settled, table, _, _⟩ := part_nexts R src g
  obtain ⟨sig, entry, _⟩ := h.reads.entry g hg
  have here : ∀ i, SymCode.into (R.symbolic src) first0 = i → i ≠ .step first0 [] →
      (first0, i) ∈ (buildFn (R.params src) (R.stateParams src) (R.source src) g settled).table := by
    intro i into other
    rw [← table]
    exact in_part h.reads hg (into_listed h.reads into other) own
  have point : ∀ {made earlier g' strand store events c},
      CallRow R src prior s f.readAct made earlier g' strand store events c →
      (SPt.of g'.point = SPt.of e.src ∨ OnWalk e (SPt.of g'.point)) → g'.point = e.src := by
    intro made earlier g' strand store events c row at'
    have plain := Others.ready_plain (h.earlier ex row.before) row.ready
    have same := at'.resolve_right fun on => by
      rcases on.class with c' | c' <;> rw [zero plain] at c' <;> cases c'
    exact of_inj plain caller (congrArg SPt.fn same) same
  cases begins with
  | entry _ sg _ none_ into =>
    have one := entry_class entry (here _ into fun eq => by cases eq)
    exfalso
    rcases on with same | on
    · rw [same, zero caller] at one
      cases one
    · rcases on.class with c' | c' <;> rw [one] at c' <;> cases c'
  | row made earlier g' strand store events c _ row => exact ⟨_, _, _, _, _, _, _, row, point row on⟩
  | guarded made earlier g' strand store events c _ _ _ row => exact ⟨_, _, _, _, _, _, _, row, point row on⟩
  | returned made earlier g' strand store events c atEnd _ a1 a2 _ before args _ row _ _ back _ =>
    obtain ⟨_, _, _, into⟩ := return_into back
    have mem := here _ into fun eq => by cases eq
    have walk := on.resolve_left fun same => continuation_class entry mem (by rw [same]; exact zero caller)
    exact ⟨_, _, _, _, _, _, _, row,
      point row (continuation_source entry he walk mem)⟩

/-! ## The binding at the moment -/

/-- A binding read where a way stands at `p`, whose code goes on to the machine
point `d`, stands at the moment the way agrees with, as the body lists the read
(`Reader.ListedAt`). `S` is the state at the next point `q`. -/
theorem way_stands (covered : StepStaysCovered) {w : Witness R} {permits : HostPermits}
    {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior) {s : StrandId}
    {f : Frame SourcePt} (ready : Ready m s f) (plain : f.point.caller = none) (arrives : Reader.Arrives (m :: prior) s f) {p q : SPt}
    {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop}
    (way : R.OnTheWay src m prior s f p a before q b after) {g : SourceFn} (hg : g ∈ (R.source src).fns)
    {d : SourcePt} (named : q.fn = g.name)
    (toward : Formed.Toward (R.params src) (R.stateParams src) (R.source src) g q d) :
    ∃ (S : State (R.setting src)) (t : MomentView) (ends : List Root), R.stateAt src q = some S ∧
      (Reader.bindingsPlaced S f.readAct b = true ∧ Reader.validAt S f.readAct t.trace ends b = true ∧
        Reader.holdsAt S t.store b = true) ∧
      ∀ (here : String → Prop), (∀ y, here y → (S.rootVer y).isSome = true) →
        ∀ (pl : RPlace R.BodyTy) (mode : BindMode) (x : String),
          R.ListedAt src g w.nodeOf (R.bodies src) p here d pl (some mode) → pl.root = .binding x →
          ∃ bd : Body R.BodyTy, ((bd.decl? x).map (·.2) = some mode ∧
              pl.steps = (if mode = .ref then [.deref] else []) ∧ referentBinding x = none) ∧
            Stands t.store (t.trace.push ⟨[], .scopeEnd (endedIn S f.readAct ends), [], false⟩) bd f.readAct x ∧
            ∀ held : Held, t.store.root? (.binding f.readAct x) = some held → held.counted := by
  obtain ⟨_, t, ends, moment, ⟨first0, a0, from0, begins, wayin⟩, valid, last, to_, rest, _⟩ := way
  obtain ⟨point, S, state⟩ := stands_at h plain hg named toward rest
  refine ⟨S, t, ends, state, valid S state, fun here kept pl mode x listed root => ?_⟩
  rcases listed with listed | supported
  · rw [← point] at listed
    exact before_stands h so.execution ready arrives moment S listed root
  · obtain ⟨e, he, from_, dst, listed⟩ := (way_back h.reads hg (fun _ _ ok => ok.1) wayin supported).some
    obtain ⟨made, earlier, g', strand, store, events, c, row, left⟩ := left_by h so.execution begins hg he from_
    rw [← left, ← point] at listed
    exact after_stands covered h so ready arrives moment row S kept listed root

/-- The root of such a binding is live where it is read, in the state `T` that
covers the arrival there. -/
theorem way_live (covered : StepStaysCovered) {w : Witness R} {permits : HostPermits}
    {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior) {s : StrandId}
    {f : Frame SourcePt} (ready : Ready m s f) (ordinary : f.point.caller = none) (arrives : Reader.Arrives (m :: prior) s f) {p q : SPt}
    {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop}
    (way : R.OnTheWay src m prior s f p a before q b after) {g : SourceFn} (hg : g ∈ (R.source src).fns)
    {d : SourcePt} (named : q.fn = g.name)
    (toward : Formed.Toward (R.params src) (R.stateParams src) (R.source src) g q d)
    {T : State (R.setting src)} (wfT : T.WellFormed = true) {v : SValuation}
    (covers : CoversUnder (R.setting src) T b v)
    {through : Bool} (refers : through = true → ∀ root ver q held ty rty, (root, ver) ∈ T.roots → b.place root = some q →
      (R.setting src).refValid b.history q.root = true → contentIn (evalAll (R.setting src) v T) ver = some held →
      T.tyOf ver = some ty → (R.setting src).referent ty = some rty → T.placesKnown ver = true →
      ReferentThere (R.setting src) b.store rty held)
    (known : ∀ S, R.stateAt src q = some S → S.known = T.known) {here : String → Prop}
    (kept : ∀ S, R.stateAt src q = some S → ∀ y, here y → (S.rootVer y).isSome = true) {pl : RPlace R.BodyTy}
    {x ver : String} {ty : (R.setting src).Ty}
    (listed : R.ListedAt src g w.nodeOf (R.bodies src) p here d pl (T.modeOf x)) (at_ : pl.root = .binding x)
    (steps : through = true → pl.steps ≠ []) (root : T.rootVer x = some ver) (typed : T.tyOf ver = some ty)
    (places : through = true → ((R.setting src).referent ty).isSome = true → T.placesKnown ver = true)
    (plain : T.formal? x = none) (rootS : ∀ S, R.stateAt src q = some S → (S.rootVer x).isSome = true) :
    RootLive (R.setting src) T b x through := by
  obtain ⟨S, t, ends, state, valid, stands⟩ :=
    way_stands covered h so ready ordinary arrives way hg named toward
  have is := modeOf_root root typed
  have listed' := listed
  rw [is] at listed'
  obtain ⟨bd, declared, standing, counted⟩ := stands here (kept S state) pl _ x listed' at_
  exact root_live wfT (accepted_wellFormed R src h.accepts h.reads h.laws q S state) (known S state) covers refers
    valid root typed places plain (rootS S state) is declared standing counted steps

/-! ## An invariant statement -/

/-- What formation says of the names an invariant statement reads. -/
theorem invariant_formed {w : Witness R} {permits : HostPermits} (h : StaticPremises w permits src env start received) {q p : SPt}
    {acts : List (Act (R.setting src))} {inv : LocalInvariant} {site : String} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .invariant p acts inv site) (state : R.stateAt src p = some st) :
    (st.applyAll acts).namedPlacesKnown (Stated.rel inv.rel).readNames = true := by
  have formed := (acceptedCodeFormed R src h.accepts h.reads).2 q
    (listed_order h.accepts h.reads (into_listed h.reads into fun eq => by cases eq))
  unfold SymCode.formedAt at formed
  dsimp only at formed
  rw [into, Bool.and_eq_true] at formed
  have here := formed.2
  have state' : stateAt (R.symbolic src) (R.derives src) p = some st := state
  simp only [Into.formedIn, state', Option.map_some, Option.getD_some, Bool.and_eq_true] at here
  exact here.2

/-- The roots an invariant statement reads are live. -/
theorem invariant_live (covered : StepStaysCovered) {w : Witness R} {permits : HostPermits}
    {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior)
    (selects : TypesReferents R src env start m prior) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (plain : f.point.caller = none)
    (arrives : Reader.Arrives (m :: prior) s f) {q p : SPt} {acts : List (Act (R.setting src))} {inv : LocalInvariant}
    {site : String} {st : State (R.setting src)} {a a' : ArrivalAt (R.setting src)} {inputs out after : SValuation → Prop}
    (into : SymCode.into (R.symbolic src) q = .invariant p acts inv site) (state : R.stateAt src p = some st)
    (taken : ActsTaken (R.setting src) st acts a a' inputs out)
    (way : R.OnTheWay src m prior s f p a inputs q a' after) :
    UsesLive (R.setting src) (st.applyAll acts) a' [.rel inv.rel] none := by
  have inTable := into_listed h.reads into fun eq => by cases eq
  obtain ⟨g, hg, named, mem⟩ := in_function h.reads into fun eq => by cases eq
  obtain ⟨settled, table, _, sites⟩ := site_listed h.ownership.invariantReads h.reads hg
  obtain ⟨sig, entry, _⟩ := h.reads.entry g hg
  rw [table] at mem
  obtain ⟨counter, d, toward, at', which⟩ := invariant_site entry mem
  obtain ⟨listed, direct⟩ := sites.1 at'
  have transfer : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) := by
    have one := listed_transfer (R.symbolic src) (R.derives src) (p := p) (acts := acts)
      (.inl ⟨_, inTable, List.mem_singleton.2 rfl⟩)
    rwa [show (statesOf (R.symbolic src) (R.derives src)).lookup p = some st from state] at one
  obtain ⟨wfT, v, _, covers, refers⟩ := acts_cover h.static covered way.1 state transfer taken
  have quiet : ∀ S, R.stateAt src q = some S → StateProof.Extend.Quiet (st.applyAll acts) S := by
    intro S stateS
    obtain ⟨st', state', rfl⟩ := invariant_made h.static into stateS
    obtain rfl := Option.some.inj (state.symm.trans state')
    exact invariant_quiet h.laws (R.derives src) inv site wfT
  have formed := invariant_formed h.static into state
  intro s' hs u hu unbound _ x name
  obtain rfl := List.mem_singleton.1 hs
  obtain ⟨ver, ty, root, typed, places⟩ := named_known formed (read_named hu unbound) name
  have inSite : u ∈ (statementSite p acts inv).readUses :=
    List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_singleton.2 rfl, hu⟩)
  by_cases own : counter = some u.root
  · have none_ := direct u inSite unbound own
    rcases which with no | ⟨hq, part, found, is, there⟩
    · rw [no] at own
      cases own
    · obtain ⟨rfl, e, eacts, into', behind⟩ := counter_behind h.reads hg entry table hq found there
      rw [is] at own
      obtain ⟨cb, hcb, same⟩ := Option.map_eq_some_iff.1 own
      obtain ⟨name', _⟩ := behind_names h.static into' hcb behind st state
      rw [same] at name'
      obtain rfl := Option.some.inj (name'.symm.trans name)
      obtain ⟨q0, val, place, held⟩ := counter_runs h.static covered into' hcb (traced_run way.1) behind
      cases taken
      refine ⟨q0, _, place, held, fun _ _ _ _ _ => ⟨val, rfl⟩, fun yes => ?_⟩
      rw [none_] at yes
      cases yes
  · refine way_live covered h so ready plain arrives way hg named toward wfT covers (fun _ => refers selects)
      (fun S stateS => (quiet S stateS).known) (here := RootAt (R.stateAt src) (p, acts)) (fun S stateS y here => ?_)
      (listed st state u inSite unbound own x name) rfl (fun yes => ?_) root typed (fun _ => places)
      (formal_named name) (fun S stateS => ?_)
    · obtain ⟨st', state', some_⟩ := here
      obtain rfl := Option.some.inj (state.symm.trans state')
      rw [(quiet S stateS).rootVer]
      exact some_
    · simp [ReadUse.placeOf, yes]
    · rw [(quiet S stateS).rootVer, root]
      rfl

/-! ## A loop's header -/

/-- The endpoints of a counted loop have typed versions on entering it. -/
theorem endpoints_typed {σ : StateSetting} (laws : StateLaws σ) {i : HeaderInfo} {E : State σ} {nexts : List (State σ)}
    (formed : i.formedIn E nexts = true) : ∀ y ∈ i.endpoints, ∀ x, E.names.lookup y = some x →
      ∃ ver ty, E.rootVer x = some ver ∧ E.tyOf ver = some ty := by
  intro y hy x name
  unfold HeaderInfo.endpoints at hy
  cases hc : i.counted with
  | none => simp [hc] at hy
  | some b =>
    obtain ⟨rl, ru, vl, vu, tl, ok⟩ := StateProof.HeaderBinder.countedOk_of laws formed hc
    have hy : y = b.lower ∨ y = b.upper := by simpa [hc] using hy
    rcases hy with rfl | rfl
    · obtain rfl := Option.some.inj (ok.nameLower.symm.trans name)
      exact ⟨vl, tl, ok.verLower, ok.tyLower⟩
    · obtain rfl := Option.some.inj (ok.nameUpper.symm.trans name)
      exact ⟨vu, tl, ok.verUpper, ok.tyUpper⟩

/-- A further iteration observes the referents the loop was entered with. -/
theorem nexts_known {σ : StateSetting} {i : HeaderInfo} {E : State σ} {nexts : List (State σ)}
    (formed : i.formedIn E nexts = true) {T : State σ} (mem : T ∈ nexts) : T.known = E.known := by
  unfold HeaderInfo.formedIn at formed
  simp only [Bool.and_eq_true, and_assoc] at formed
  obtain ⟨_, _, _, _, _, same, _⟩ := formed
  have one := List.all_eq_true.1 same T mem
  simp only [Bool.and_eq_true, and_assoc] at one
  exact StateProof.JoinStages.sameFormals_eq one.1

/-- The roots a loop reads at its header are live, in the state of the edge that
enters it and in that of a further iteration; and in the second the root the
counter takes its next value from. -/
theorem header_live (covered : StepStaysCovered) {w : Witness R} {permits : HostPermits}
    {m : Machine SourcePt} (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (ordinary : f.point.caller = none)
    (arrives : Reader.Arrives (m :: prior) s f) {q p e : SPt} {acts eacts : List (Act (R.setting src))} {i : HeaderInfo}
    {st est : State (R.setting src)} {a a' : ArrivalAt (R.setting src)} {inputs out after : SValuation → Prop}
    (into : SymCode.into (R.symbolic src) q = .header e eacts i)
    (which : (p, acts) = (e, eacts) ∨ (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q)
    (stateE : R.stateAt src e = some est) (state : R.stateAt src p = some st)
    (taken : ActsTaken (R.setting src) st acts a a' inputs out)
    (way : R.OnTheWay src m prior s f p a inputs q a' after) :
    (TypesReferents R src env start m prior → UsesLive (R.setting src) (st.applyAll acts) a' i.stated (i.counted.map (·.name))) ∧
      EndpointsLive (R.setting src) (st.applyAll acts) a' i ∧
      ((p, acts) ∈ SymCode.nextInputs (R.symbolic src) q →
        ∀ b ∈ i.counted, RootLive (R.setting src) (st.applyAll acts) a' b.next false) ∧
      (∃ v, out v ∧ CoversUnder (R.setting src) (st.applyAll acts) a' v) := by
  have inTable := into_listed h.reads into fun eq => by cases eq
  obtain ⟨g, hg, named, mem⟩ := in_function h.reads into fun eq => by cases eq
  obtain ⟨settled, table, nextTable, sites⟩ := site_listed h.ownership.invariantReads h.reads hg
  obtain ⟨sig, entry, _⟩ := h.reads.entry g hg
  rw [table] at mem
  -- The site the relations are read at.
  obtain ⟨d, toward, at'⟩ : ∃ d, Formed.Toward (R.params src) (R.stateParams src) (R.source src) g q d ∧
      HeaderAt (R.params src) (R.stateParams src) (R.source src) g settled
        { input := (p, acts), clauses := i.stated, steps := separationSteps (R.stateParams src) g (some q.pos) }
        i (e, eacts) d := by
    rcases which with same | next
    · rw [same]
      exact header_site entry mem
    · obtain ⟨ins, listed, input⟩ := next_listed next
      rw [symbolic_nexts] at listed
      obtain ⟨g', hg', listed⟩ := List.mem_flatMap.1 listed
      obtain ⟨settled', _, _, nexts'⟩ := part_nexts R src g'
      obtain ⟨sig', entry', _⟩ := h.reads.entry g' hg'
      have own : q.fn = g'.name := by
        have listed := listed
        rw [nexts', buildFn_nexts _ _ _ g' settled' entry'] at listed
        obtain ⟨part, hp, eq⟩ := List.mem_map.1 listed
        obtain ⟨q', _, found⟩ := List.mem_filterMap.1 hp
        obtain ⟨_, _, _, _, _, _, at', _⟩ := headerPart_whole found
        have key : part.2.1.1 = q := congrArg Prod.fst eq
        rw [key] at at'
        rw [show q = headerPt g' q' from at']
      obtain rfl : g' = g := same_of_nodup_map h.reads.functionKeys g' hg' g hg (own.symm.trans named)
      rw [nextTable] at listed
      exact next_site entry mem listed input
  obtain ⟨listed, beside⟩ := (sites (counter := none)).2 at'
  -- The states.
  have transfer : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) := by
    have one := listed_transfer (R.symbolic src) (R.derives src) (p := p) (acts := acts) (by
      rcases which with same | next
      · exact .inl ⟨_, inTable, List.mem_singleton.2 same⟩
      · obtain ⟨ins, listed, input⟩ := next_listed next
        exact .inr ⟨_, listed, input⟩)
    rwa [show (statesOf (R.symbolic src) (R.derives src)).lookup p = some st from state] at one
  obtain ⟨wfT, v, admits, covers, refers⟩ := acts_cover h.static covered way.1 state transfer taken
  obtain ⟨nexts, further, wfE, formed, reads, again, _⟩ := header_formed h.static into stateE
  have among : st.applyAll acts = est.applyAll eacts ∨ st.applyAll acts ∈ nexts := by
    refine which.imp (fun same => ?_) fun next => further p acts st next state
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    rw [Option.some.inj (stateE.symm.trans state)]
  have readsT := reads (st.applyAll acts) (among.elim (fun same => by rw [same]; exact List.mem_cons_self)
    (List.mem_cons_of_mem _))
  have readsE := reads (est.applyAll eacts) List.mem_cons_self
  have known : (st.applyAll acts).known = (est.applyAll eacts).known :=
    among.elim (fun same => by rw [same]) (nexts_known formed)
  have names : ∀ y, (y ∈ i.endpoints ∨ y ∈ i.stated.flatMap Stated.readNames ∧ i.counted.map (·.name) ≠ some y) →
      (st.applyAll acts).names.lookup y = (est.applyAll eacts).names.lookup y :=
    fun y hy => among.elim (fun same => by rw [same]) fun next => (again _ next).2 y hy
  have ends : ∀ y ∈ i.endpoints, ∀ x, (st.applyAll acts).names.lookup y = some x →
      ∃ ver ty, (st.applyAll acts).rootVer x = some ver ∧ (st.applyAll acts).tyOf ver = some ty := by
    intro y hy x name
    rcases among with same | next
    · rw [same] at name ⊢
      exact endpoints_typed h.laws formed y hy x name
    · obtain ⟨ver, ty, root, typed, _⟩ := named_known (again _ next).1 hy name
      exact ⟨ver, ty, root, typed⟩
  have keeps : ∀ S, R.stateAt src q = some S → RootsKept (est.applyAll eacts) S ∧
      ∀ b, i.counted = some b → (S.rootVer b.root).isSome = true := by
    intro S stateS
    obtain ⟨est', stateE', rfl⟩ := header_made h.static into stateS
    obtain rfl := Option.some.inj (stateE.symm.trans stateE')
    obtain ⟨kept, binder⟩ := header_keeps h.laws (R.derives src) wfE formed
    exact ⟨kept, fun b hb => (binder b hb).2⟩
  have knownS : ∀ S, R.stateAt src q = some S → S.known = (st.applyAll acts).known :=
    fun S stateS => (keeps S stateS).1.known.trans known.symm
  have kept : ∀ S, R.stateAt src q = some S → ∀ y, RootAt (R.stateAt src) (e, eacts) y →
      (S.rootVer y).isSome = true := by
    rintro S stateS y ⟨est', stateE', some_⟩
    obtain rfl := Option.some.inj (stateE.symm.trans stateE')
    exact (keeps S stateS).1.roots y some_
  refine ⟨fun selects s' hs u hu unbound apart x name => ?_, fun y hy x name => ?_, fun next b hb => ?_,
    v, admits, covers⟩
  · have readName : u.root ∈ i.stated.flatMap Stated.readNames := List.mem_flatMap.2 ⟨s', hs, read_named hu unbound⟩
    obtain ⟨ver, ty, root, typed, places⟩ := named_known readsT readName name
    obtain ⟨verE, _, rootE, _⟩ :=
      named_known readsE readName ((names _ (.inr ⟨readName, apart⟩)).symm.trans name)
    refine way_live covered h so ready ordinary arrives way hg named toward wfT covers (fun _ => refers selects) knownS kept
      (listed st state u (List.mem_append_left _ (List.mem_flatMap.2 ⟨s', hs, hu⟩)) unbound apart x name) rfl
      (fun yes => ?_) root typed (fun _ => places) (formal_named name)
      (fun S stateS => (keeps S stateS).1.roots x (by rw [rootE]; rfl))
    simp [ReadUse.placeOf, yes]
  · obtain ⟨ver, ty, root, typed⟩ := ends y hy x name
    obtain ⟨verE, _, rootE, _⟩ := endpoints_typed h.laws formed y hy x ((names y (.inl hy)).symm.trans name)
    exact way_live covered h so ready ordinary arrives way hg named toward wfT covers (fun no => by cases no) knownS kept
      (beside st state x false (.endpoint y x hy name)) rfl (fun no => by cases no) root typed
      (fun no => by cases no) (formal_named name) (fun S stateS => (keeps S stateS).1.roots x (by rw [rootE]; rfl))
  · have hb : i.counted = some b := hb
    obtain ⟨_, _, _, _, _, ok⟩ := StateProof.HeaderBinder.countedOk_of h.laws formed hb
    obtain ⟨plain, ver, root, typed⟩ := ok.next _ (further p acts st next state)
    exact way_live covered h so ready ordinary arrives way hg named toward wfT covers (fun no => by cases no) knownS kept
      (beside st state b.next false (.counter b hb (by rw [root]; rfl))) rfl (fun no => by cases no) root typed
      (fun no => by cases no) plain
      (fun S stateS => by rw [counter_next h.reads inTable b hb]; exact (keeps S stateS).2 b hb)

/-- **The roots the invariants read at a landed machine are live there**. -/
theorem invariant_roots (covered : StepStaysCovered) {w : Witness R} {permits : HostPermits} {m : Machine SourcePt}
    (h : LandsAt w permits src env start received m) {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    (selects : TypesReferents R src env start m prior) : InvariantRoots R src m prior := by
  refine ⟨?_, ?_, ?_⟩
  · intro s f ready arrives q p acts i st a a' inputs out into state taken way
    obtain ⟨uses, ends, _⟩ := header_live covered h so ready (Others.arrives_plain h ready arrives) arrives into (.inl rfl)
      state state taken way
    exact ⟨uses selects, ends⟩
  · intro s f ready arrives q p e acts eacts i st est a a' inputs out into next stateE state taken way
    obtain ⟨uses, ends, counter, _⟩ := header_live covered h so ready (Others.arrives_plain h ready arrives) arrives into (.inr next)
      stateE state taken way
    exact ⟨uses selects, ends, counter next⟩
  · intro s f ready arrives q p acts inv site st a a' inputs out into state taken way
    exact invariant_live covered h so selects ready (Others.arrives_plain h ready arrives) arrives into state taken way

end DescribeProof.RootsLive

open DescribeProof.RootsLive in
/-- The roots the invariants of a program read are live where they are read. -/
theorem invariantRootsLive : InvariantRootsLive := by
  intro covered formed typed _ _ ways references referents _ R w permits src env start received h free m prior so
  have runs := h.runsAt free (DescribeProof.newest_reached so.execution)
  exact invariant_roots covered runs.toLandsAt so
    (referents covered formed typed ways references R w permits src env start received h free m prior so)

end Kernel
