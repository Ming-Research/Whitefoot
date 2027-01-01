module

public import Whitefoot.DescribeProof.HeldReferences.Parameters
public import Whitefoot.DescribeProof.HeldReferences.Runs
public import Whitefoot.DescribeProof.ReferentVersions.HeaderRuns
public import Whitefoot.DescribeProof.ReferentVersions.RunSupport
public import Whitefoot.DescribeProof.ReferentVersions.SpotsKept
public import Whitefoot.DescribeProof.ReferentVersions.SpotsReturned
public import Whitefoot.DescribeProof.WaysKept.BodyReferent

/-!
# What the parameters refer to at each arrival of a run (#2263)

An argument's place that a call writes below holds a value of its type after the call,
whether a body or the host wrote it (`return_spots`). So what the parameters a row
writes refer to is typed at every arrival of the activation (`traced_spots`). What a
valid parameter of the others refers to is typed by `ReferentsTyped`, at the
parameter's own binding (`alive_there`). Both together give what a loop header needs of
the store at each edge into it (`headersStored_at`).
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof FormsProof DescribeProof DescribeProof.FormalsApart DescribeProof.RootsMade DescribeProof.Formed
open DescribeProof.HeldReferences (leads_typed point_entry capture_types_of_entry beginsAt_later callEnded_later)
open DescribeProof.ReferencesSelect (tagsAt_owned)

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed}

/-- **A place a call writes** is apart from a set of typed places, or lies below one an
argument holds, to which steps lead from the set, and which holds a value of its type
after the call. -/
theorem return_spots (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {ms : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: ms))
    (direct : ∀ k l, (k :: l) <:+ ms → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId} {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)}
    {inputs args : SValuation → Prop} (ended : R.CallEnded src s act (m :: ms) p q a a1 args a2)
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {A : Place → (R.setting src).Ty → Prop} (held : SpotsHeld (R.setting src) a1.store A)
    (led : ∀ arg t rty x y tp, WaysKept.WritesPlace (R.setting src) (st.applyAll before) info v a1.store arg t x →
      (R.setting src).referent t = some rty → (y, tp) ∈ arg.typedPlaces rty → y.covers x = true →
      (∀ z tz, A z tz → x.overlaps z = false) ∨
      ∃ u tu, A u tu ∧ LedFrom (R.setting src) a1.store u tu y tp ∧ OnlyAt (R.setting src) a2.store A u tu x) :
    ∀ x ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      (∀ z tz, A z tz → x.2.overlaps z = false) ∨
      ∃ (y : Place) (tp : (R.setting src).Ty) (u : Place) (tu : (R.setting src).Ty), y.covers x.2 = true ∧ A u tu ∧
        LedFrom (R.setting src) a1.store u tu y tp ∧
        OnlyAt (R.setting src) a2.store A u tu x.2 ∧ (ownedAt a1.store y).isSome = true ∧
        ∃ w, ownedAt a2.store y = some w ∧ (R.setting src).typed w tp = true := by
  have know := runsKnown covered acceptedCodeFormed h.static
  rintro ⟨label, x⟩ hx
  by_cases off : ∀ z tz, A z tz → x.overlaps z = false
  · exact .inl off
  right
  have led' := fun arg t rty y tp writes refers listed over =>
    (led arg t rty x y tp writes refers listed over).resolve_left off
  rcases WaysKept.return_kinds h covered acceptedCodeFormed free ex ended into state admits covers with
    host | body | none_
  · obtain ⟨arg, t, rty, td, writing, refers, typed, there, puts, _⟩ :=
      WaysKept.host_write h know free ex into state taken admits covers host hx
    obtain ⟨u, tu, hu, way, only⟩ := led' _ _ _ _ _ writing refers typed (ov_covers_refl x)
    refine ⟨x, td, u, tu, ov_covers_refl x, hu, way, only, there, ?_⟩
    rcases puts with kept | ⟨b, got, fits⟩
    · obtain ⟨b, now, old⟩ := held u tu hu
      obtain ⟨r, eq, steps⟩ := way
      obtain ⟨c, left⟩ := Option.isSome_iff_exists.mp there
      have after : ownedAt a2.store x = some c := by
        rw [StateProof.Writes.ownedAt_eq, kept, ← StateProof.Writes.ownedAt_eq]
        exact left
      refine ⟨c, after, ?_⟩
      rw [tagsAt_owned now] at steps
      rw [eq, WaysKept.owned_below, now, Option.bind_some] at left
      exact leads_typed h.laws steps rfl old left
    · refine ⟨b, ?_, fits⟩
      unfold ownedAt
      rw [got]
  · obtain ⟨now, prior, made, earlier, g, strand, store, events, entry, passed, dests, resume, top, rs, atEnd, within,
      row, rfl, rfl, ends, leaves, actual, kept⟩ := body
    obtain ⟨placeTy, places⟩ := h.places
    have ex' := execution_suffix (m :: ms) now prior ex within
    have under : prior <:+ ms := List.suffix_of_suffix_length_le ((List.suffix_cons now prior).trans within)
      (List.suffix_cons m ms) (Nat.le_of_succ_le_succ within.length_le)
    have direct' : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k :=
      fun k l sub => direct k l (sub.trans under)
    obtain ⟨y, tp, U, c, d, over, at_⟩ := WaysKept.argument_place h know free ex' direct' row ends actual kept into state
      admits covers places (A := fun y tp => ∃ u tu, A u tu ∧ LedFrom (R.setting src) a1.store u tu y tp ∧
        OnlyAt (R.setting src) a2.store A u tu x) hx
      (fun arg t rty refers writes p tp listed over => led' arg t rty p tp writes refers listed over)
    obtain ⟨u, tu, hu, way, only⟩ := at_.inA
    exact ⟨y, tp, u, tu, over, hu, way, only, by rw [at_.before]; rfl, d, at_.after, at_.after_typed h⟩
  · unfold callPlaces at hx
    rw [WaysKept.writes_none none_] at hx
    cases hx

variable {m : Machine SourcePt} {prior ms : List (Machine SourcePt)}
  {s : StrandId} {act : ActId} {g : SourceFn} {body : Body R.BodyTy} {p : SPt}
  {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}

/-- **A call keeps what the parameters a row writes refer to typed.** -/
theorem called_spots (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns) (name : p.fn = g.name) (within : ms <:+ m :: prior)
    (filled : FilledAtSource R src env start received) (earlier : R.Traced src s act ms p a inputs)
    {q : SPt} {a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop} {st : State (R.setting src)}
    {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {v : SValuation}
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (ended : R.CallEnded src s act ms p q a a1 args a2)
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post) (state : R.stateAt src p = some st)
    (initial : RowStart (knownOf R src g) body act st a) (taken : ActsTaken (R.setting src) st pre a a1 inputs args)
    (given : args v) (cover : CoversUnder (R.setting src) (st.applyAll pre) a1 v)
    {view : (R.setting src).History}
    (returned : CallReturned (R.setting src) (st.applyAll pre) info v a1 { a2 with history := view } params result)
    (spots : SpotsTyped R src g body act a) : SpotsTyped R src g body act a2 := by
  have know := runsKnown covered acceptedCodeFormed h.static
  obtain ⟨n, later, rfl⟩ := traced_some earlier
  obtain ⟨listed, valid, call⟩ := call_transfer h.accepts h.reads into state
  have first : (p, some st, pre ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    exact listed
  have old := spots_prefix h row initial hg name first taken
    (fills_at (filled n later (so_at so within)) h.accepts h.reads h.laws hg name
      (.standing s act state ⟨a, earlier, .inl rfl⟩) listed) spots v given cover
  have S := initial.acts h.laws valid (known_along h hg first name).2 taken ⟨v, given⟩
  have parented := parented_acts h.laws (Extend.wellFormed_iff.1 (know.states _ _ state)) valid
    (states_parented h.accepts h.reads h.laws state)
  obtain ⟨_, places⟩ := h.places
  have each := return_spots h covered free so.execution (ClauseReads.direct_before (h.lands free so.execution) covered so)
    (callEnded_later within ended) into state taken given cover old.2
    fun arg t rty x y tp writes refers named over => call_led S h.laws places.apart parented call
      (row.selected h hg first name) cover returned
      (fun _ _ formal => transfer_versions h.accepts h.reads h.laws first formal)
      (referent_of h hg first name S) old.1 writes refers named over
  unfold SpotsTyped
  have eq : a2.entry = a1.entry := returned.1.1
  rw [eq]
  exact spots_returned h.laws returned old.1 old.2 each

/-- **What the parameters a row writes refer to is typed at every arrival** of the
activation. -/
theorem traced_spots (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (filled : FilledAtSource R src env start received) (ways : KeepsWays R src env start m prior)
    (row : FnRow R w src g body) (hg : g ∈ (R.source src).fns) (trace : R.Traced src s act ms p a inputs) :
    ms <:+ m :: prior → p.fn = g.name → SpotsTyped R src g body act a := by
  have know := runsKnown covered acceptedCodeFormed h.static
  induction trace with
  | entry ms p sig a into arrival at_ begins =>
    intro sub name
    have here : R.Traced src s act ms p a (fun _ => True) := .entry ms p sig a into arrival at_ begins
    obtain ⟨T, _, state, _⟩ := know.covered _ _ _ (traced_run here)
    obtain ⟨foundBody, other, starts⟩ := traced_start h covered free so here sub hg name
    have sameBody := row.unique other
    subst foundBody
    obtain ⟨f, hf, named, atSig⟩ := ClauseReads.entry_declared h.reads into
    obtain rfl := same_of_nodup_map h.reads.functionKeys f hf g hg (named.symm.trans name)
    exact spots_entry h row hg (starts T state) atSig arrival
      (ways.enters s act p sig a into arrival (beginsAt_later sub begins))
  | along ms p q a b inputs after earlier step run ih =>
    intro sub name
    have before := (ReferencesSelect.step_fn know.reads step).trans name
    obtain ⟨foundBody, other, begins⟩ := traced_start h covered free so earlier sub hg before
    have sameBody := row.unique other
    subst foundBody
    obtain ⟨st, acts, mid, out, state, taken, goes⟩ := decompose_step step
    obtain ⟨T, v, dest, given, cover⟩ := know.covered _ _ _ run
    have edge := goes_listed h.reads state goes
    have listed : (p, some st, acts ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
      rw [List.append_nil]
      exact edge
    obtain ⟨n, later, rfl⟩ := traced_some earlier
    have fills := fills_at (filled n later (so_at so sub)) h.accepts h.reads h.laws hg before
      (.standing s act state ⟨a, earlier, .inl rfl⟩) edge
    have acted := spots_prefix h row (begins st state) hg before listed taken fills (ih sub before)
    have done : SpotsTyped R src g body act mid := by
      have formed := transfers_formed R src h.accepts h.reads _ _ _ edge
      cases goes with
      | step into =>
        obtain ⟨_, made, eq⟩ := Option.map_eq_some_iff.mp (state_made know.formed.1 dest)
        rw [into] at made
        simp only [transferRule, state, Option.map_some, Option.some.injEq] at made
        subst eq
        subst made
        exact acted v given (covers_down h.laws (acts_wellFormed h.laws (know.states _ _ state) formed) cover)
      | join | headerEnter | headerNext | invariant =>
        obtain ⟨u, hu, raw, _⟩ := given
        exact acted u hu raw
    have stores : b.store = mid.store := by cases goes <;> rfl
    exact done.kept (goes_kept goes ⟨v, given⟩).2.1 fun _ _ _ _ _ _ _ => by rw [stores]
  | returned ms p q a b inputs after a1 args a2 earlier back ended ih =>
    intro sub name
    have here : R.Traced src s act ms q b after := .returned ms p q a b inputs after a1 args a2 earlier back ended
    have before := (ReferencesSelect.return_fn know.reads back).trans name
    obtain ⟨foundBody, other, begins⟩ := traced_start h covered free so earlier sub hg before
    have sameBody := row.unique other
    subst foundBody
    obtain ⟨T, x, state, given, cover⟩ := know.covered _ _ _ (traced_run here)
    obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.mp (state_made know.formed.1 state)
    obtain ⟨_, _, formed⟩ := FormsProof.formed_nexts know.formed state
    subst eq
    have spots := ih sub before
    cases back with
    | mk _ _ pre post info st _ _ _ _ _ _ _ params result view into at_ taken ret entry posts invs rest =>
      rw [into] at made formed
      simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
      simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
      subst made
      obtain ⟨listed, valid, call⟩ := call_transfer h.accepts h.reads into at_
      have first : (p, some st, pre ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
        rw [List.append_nil]
        exact listed
      have initial := begins st at_
      obtain ⟨_, ⟨v, hv, cov, _⟩, _⟩ := (unplaced_kept rest ⟨x, given⟩).1
      have S := initial.acts h.laws valid (known_along h hg first before).2 taken ⟨v, hv⟩
      have done := (ret v hv cov).1
      obtain ⟨kept, place, _⟩ := done.1
      have next := S.called h.laws call kept place
      have passed := called_spots h covered free so row hg before sub filled earlier ended into at_ initial taken hv cov
        done spots
      obtain ⟨n, later, rfl⟩ := traced_some earlier
      have fills := filled n later (so_at so sub)
      have posted := post_listed into at_
      exact spots_prefix (rest := []) h row next hg before (by rw [List.append_nil]; exact posted) rest
        (fills_at fills h.accepts h.reads h.laws hg before
          (.returned s act at_ earlier ended into taken ret entry posts invs ⟨b, after, rest⟩) posted)
        passed x given (covers_down h.laws (acts_wellFormed h.laws next.wf.wellFormed formed.2) cover)
  | later m ms p a inputs earlier ih =>
    intro sub
    exact ih ((List.suffix_cons _ _).trans sub)
  | settles m prior f a inputs earlier ready act settle valid took ih =>
    intro sub name
    obtain ⟨T, u, state, hu, first⟩ := know.covered _ _ _ (traced_run earlier)
    obtain ⟨foundBody, other, begins⟩ := traced_start h covered free so earlier sub hg name
    have sameBody := row.unique other
    subst foundBody
    exact (ih sub name).untouched h state (begins T state) first settle.1 (settle.2.2 T state u hu first)

variable {st : State (R.setting src)} {v : SValuation} {r : String} {d : FormalReads} {ty : (R.setting src).Ty} {c : Held}

/-- Such a parameter refers to values of its type, at any arrival with the same entry. -/
theorem SpotsTyped.there {b : ArrivalAt (R.setting src)} (spots : SpotsTyped R src g body act b)
    (entry : b.entry = a.entry) (laws : StateLaws (R.setting src))
    (S : RowStart (knownOf R src g) body act st a) (cover : CoversUnder (R.setting src) st a v)
    (params : ∀ r d, st.formal? r = some d → ParameterRoot st d)
    (versions : ∀ r d, st.formal? r = some d → (st.rootVer r).isSome = true)
    (types : ∀ r d old ty, st.formal? r = some d → st.rootVer r = some old → st.tyOf old = some ty →
      ReferentOf R src g r ty)
    (formal : st.formal? r = some d) (type : st.tyOf (entryVerName r) = some ty)
    (content : contentIn (evalAll (R.setting src) v st) d.capture = some c)
    (written : ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter) : ReferentThere (R.setting src) b.store ty c := by
  obtain ⟨ver, root⟩ := Option.isSome_iff_exists.mp (versions r d formal)
  have saved := (S.saved r d (S.formal formal)).trans (captured laws cover formal root (params r d formal) content)
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, ver) (StateProof.mem_of_lookup _ root)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨c', ty', F⟩ := Iterations.formalParts_of laws agree
  obtain rfl := Option.some.inj (content.symm.trans F.capture)
  obtain rfl := Option.some.inj (type.symm.trans F.entryTy)
  have each : ∀ x tx, (x, tx) ∈ c.typedPlaces ty →
      ∃ w, ownedAt b.store x = some w ∧ typedHeld (R.setting src) (.owned w) tx = true := by
    intro x tx mem
    obtain ⟨w, now, ok⟩ := spots.2 x tx ⟨r, d, ty, c, S.formal formal, types r d ver ty formal root F.verTy,
      (by rw [entry]; exact saved), written, mem⟩
    exact ⟨w, now, Bool.and_eq_true_iff.mpr ⟨inTypeRange_of_typed laws ok, ok⟩⟩
  have held := F.held
  cases c with
  | owned => cases held
  | ref z ks =>
    obtain ⟨w, now, ok⟩ := each z ty List.mem_cons_self
    exact ⟨w, now, ok⟩
  | range base es ks =>
    simp only [captureTyped, Bool.and_eq_true] at held
    obtain ⟨el, elem, all⟩ := (Option.any_eq_true _ _).1 held.2
    exact ⟨projectRange b.store es, rfl, placesApart_nodup held.1.1.2,
      fun q hq => (Bool.and_eq_true_iff.1 (List.all_eq_true.1 all q hq)).1, el, elem,
      fun q hq => each q el (range_spot elem hq)⟩

/-- The binding of a parameter the function never assigns still holds what the activation
was given, and its version there has the parameter's own type. -/
theorem fixed_held (know : RunsKnown R src) (h : DescribePremises w permits src env start received)
    (name : p.fn = g.name) (state : R.stateAt src p = some st) {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) {b : ArrivalAt (R.setting src)}
    (cover : CoversUnder (R.setting src) (st.applyAll pre) b v) (used : UsedIn R src g.name r)
    (formal : (st.applyAll pre).formal? r = some d) (type : (st.applyAll pre).tyOf (entryVerName r) = some ty)
    (content : contentIn (evalAll (R.setting src) v (st.applyAll pre)) d.capture = some c) :
    referentBinding d.parameter = none ∧ (d.parameter, entryVerName d.parameter) ∈ (st.applyAll pre).roots ∧
      (st.applyAll pre).formal? d.parameter = none ∧
      contentIn (evalAll (R.setting src) v (st.applyAll pre)) (entryVerName d.parameter) = some c ∧
      (st.applyAll pre).placesKnown (entryVerName d.parameter) = true ∧
      ∃ t, (st.applyAll pre).tyOf (entryVerName d.parameter) = some t ∧ (R.setting src).referent t = some ty := by
  have use : FixedUse (R := R) (src := src) st pre r d :=
    SourceUse.fixed (p := p) (by unfold SourceUse; rw [name]; exact used) know h.accepts listed formal
  obtain ⟨_, kept, plain⟩ := use.roots pre [] (List.append_nil _).symm
  obtain ⟨ver, root⟩ := Option.isSome_iff_exists.mp (transfer_versions h.accepts h.reads h.laws listed formal)
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, ver) (StateProof.mem_of_lookup _ root)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨c', ty', F⟩ := Iterations.formalParts_of h.laws agree
  obtain rfl := Option.some.inj (content.symm.trans F.capture)
  obtain rfl := Option.some.inj (type.symm.trans F.entryTy)
  have formed := transfers_formed R src h.accepts h.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨wf, sig, hf, nodes, known⟩ := (point_entry know p st state).acts h.laws formed.1
  obtain ⟨places, refers⟩ := capture_types_of_entry h.laws hf wf cover nodes known r ver d ty root formal F.verTy
  exact ⟨use.own, StateProof.mem_of_lookup _ kept, plain, F.parameter, places, Option.bind_eq_some_iff.1 refers⟩

/-- **A parameter the function never assigns refers to values of its type while it is
valid.** The binding holds what the activation was given (`fixed_held`). -/
theorem alive_there (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (types : TypesReferents R src env start m prior) (trace : R.Traced src s act (m :: prior) p a inputs)
    (name : p.fn = g.name) (state : R.stateAt src p = some st) {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) {b : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (taken : ActsTaken (R.setting src) st pre a b inputs out) (given : out v)
    (cover : CoversUnder (R.setting src) (st.applyAll pre) b v) (used : UsedIn R src g.name r) (valid : Unended b d)
    (formal : (st.applyAll pre).formal? r = some d) (type : (st.applyAll pre).tyOf (entryVerName r) = some ty)
    (content : contentIn (evalAll (R.setting src) v (st.applyAll pre)) d.capture = some c) :
    ReferentThere (R.setting src) b.store ty c := by
  have know := runsKnown covered acceptedCodeFormed h.static
  obtain ⟨_, kept, _, holds, places, t, declared, referent⟩ :=
    fixed_held know h name state listed cover used formal type content
  unfold Unended at valid
  obtain ⟨q, place, live⟩ := (Option.any_eq_true _ _).1 valid
  exact types s act p a inputs ⟨a, trace, .inl rfl⟩ st (pre ++ post) pre post listed state rfl b out taken v given cover
    d.parameter _ q c t ty kept place live holds declared referent places

/-- **It refers to values of its type after a call too**, where it is valid on both sides:
the call keeps what a valid reference of the caller refers to (`KeepsWays.returns`). -/
theorem called_there (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (types : TypesReferents R src env start m prior) (ways : KeepsWays R src env start m prior)
    (trace : R.Traced src s act (m :: prior) p a inputs) (name : p.fn = g.name) (state : R.stateAt src p = some st)
    {q : SPt} {a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (ended : R.CallEnded src s act (m :: prior) p q a a1 args a2)
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post)
    (taken : ActsTaken (R.setting src) st pre a a1 inputs args)
    {view : (R.setting src).History}
    (returned : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll pre) a1 v →
      CallReturned (R.setting src) (st.applyAll pre) info v a1 { a2 with history := view } params result ∧
        ReturnArgs (R.setting src) (st.applyAll pre) info v params)
    (given : args v) (cover : CoversUnder (R.setting src) (st.applyAll pre) a1 v) (used : UsedIn R src g.name r)
    (before : Unended a1 d) (after : Unended a2 d) (formal : (st.applyAll pre).formal? r = some d)
    (type : (st.applyAll pre).tyOf (entryVerName r) = some ty)
    (content : contentIn (evalAll (R.setting src) v (st.applyAll pre)) d.capture = some c) :
    ReferentThere (R.setting src) a2.store ty c := by
  have know := runsKnown covered acceptedCodeFormed h.static
  have listed : (p, some st, pre ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    exact (call_transfer h.accepts h.reads into state).1
  have there := alive_there h covered types trace name state listed taken given cover used before formal type content
  obtain ⟨own, kept, plain, holds, places, t, declared, referent⟩ :=
    fixed_held know h name state listed cover used formal type content
  have binding := DescribeProof.HeldReferences.call_binding h.reads ended into taken ⟨v, given, cover⟩ own
  have stored := (DescribeProof.HeldReferences.ordinary_held cover kept plain binding).1.trans holds
  have next : a2.place d.parameter = some (Place.binding act d.parameter) := by
    rw [(returned v given cover).1.1.2.1]
    exact binding
  unfold Unended at before after
  rw [binding] at before
  rw [next] at after
  exact (ways.returns s act p q a a1 a2 inputs args trace ended pre info post st into state taken params result view returned
    v given cover d.parameter _ c kept binding stored before after holds).2.1 places t ty declared referent there

/-- **At each edge into a loop header the store holds values of their types** at what the
parameters refer to that the header lists and the run follows. -/
theorem headersStored_at (covered : RunsCovered) (roots : SourceRootsTyped) (ways : EveryDescribed KeepsWays)
    (selects : ReferencesSelect) (refs : ReferentsTyped) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (filled : FilledAtSource R src env start received) (s : StrandId) (id : ActId) {g : SourceFn}
    (hg : g ∈ (R.source src).fns) {body : Body R.BodyTy} (row : FnRow R w src g body) :
    HeadersStored R src s id g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior) := by
  intro L ms p a inputs within over name st state acts mid out taken q e eacts hd est into enter edge
    alive lasting _ v given cover r d listedAt _ ty c type content tracked
  have trace := over.traced
  have own : e.fn = q.fn := ReferencesSelect.incoming_fn h.reads (by rw [into]; exact List.mem_cons_self)
  have same : p.fn = q.fn := by
    rcases edge with eq | next
    · cases eq
      exact own
    exact ReferencesSelect.next_fn h.reads next
  have here : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) := by
    rcases edge with eq | next
    · cases eq
      exact goes_listed (a := mid) (out := out) h.reads state (.headerEnter hd into)
    · exact goes_listed (a := mid) (out := out) h.reads state (.headerNext e eacts hd est into next enter)
  have entering : (e, some est, eacts) ∈ (R.symbolic src).transfers (R.derives src) :=
    goes_listed (a := mid) (out := out) h.reads enter (q := q) (.headerEnter hd into)
  have listed : (p, some st, acts ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    exact here
  have formal : (st.applyAll acts).formal? r = some d := by
    obtain ⟨wf, known⟩ := known_along (post := []) h hg (by rw [List.append_nil]; exact entering)
      (own.trans (same.symm.trans name))
    obtain ⟨wf', known'⟩ := known_along h hg listed name
    rw [KnownReferents.formal_known wf, known] at listedAt
    rw [KnownReferents.formal_known wf', known']
    exact listedAt
  obtain ⟨foundBody, other, begins⟩ := traced_start h covered free so trace within hg name
  have sameBody := row.unique other
  subst foundBody
  have initial := begins st state
  have S := initial.acts h.laws (transfers_formed R src h.accepts h.reads _ _ _ here)
    (known_along h hg listed name).2 taken ⟨v, given⟩
  obtain ⟨n, later, rfl⟩ := traced_some trace
  rcases tracked with live | written
  · obtain ⟨used, valid⟩ := lasting r d live (S.formal formal)
    exact alive_there h covered (refs covered acceptedCodeFormed roots ways selects R w permits src env start received h free n later
      (so_at so within)) trace name state listed taken given cover used valid formal type content
  have spots := spots_prefix h row initial hg name listed taken
    (fills_at (filled n later (so_at so within)) h.accepts h.reads h.laws hg name
      (.standing s id state ⟨a, trace, .inl rfl⟩) here)
    (traced_spots h covered free so filled (ways R w permits src env start received h free m prior so) row hg trace
      within name) v given cover
  exact spots.there rfl h.laws S cover (transfer_params h.accepts h.reads h.laws listed)
    (fun _ _ formal => transfer_versions h.accepts h.reads h.laws listed formal)
    (referent_of h hg listed name S) formal type content written

/-- What a loop header lists of a referent is under the cuts of the row, for one source
program whose writes through references find what they replace. -/
theorem headersUnderCuts_at (covered : RunsCovered) (roots : SourceRootsTyped) (ways : EveryDescribed KeepsWays)
    (selects : ReferencesSelect) (refs : ReferentsTyped) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (filled : FilledAtSource R src env start received) (s : StrandId) (id : ActId) {g : SourceFn}
    (hg : g ∈ (R.source src).fns) {body : Body R.BodyTy} (row : FnRow R w src g body) :
    HeadersUnderCuts R src s id g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior) :=
  headers_of_stored covered acceptedCodeFormed roots ways selects refs R w permits src env start received h free m prior
    so s id g hg body row (headersStored_at covered roots ways selects refs h free so filled s id hg row)

/-- The same for every source program. -/
theorem loopHeadersUnderCuts : LoopHeadersUnderCuts :=
  fun written covered formed roots ways selects refs R w permits src env start received h free _ _ so s id _ hg _ row =>
    headersUnderCuts_at covered roots ways selects refs h free so
      (written covered formed roots ways selects refs R w permits src env start received h free) s id hg row

end Kernel.ReferentVersions
