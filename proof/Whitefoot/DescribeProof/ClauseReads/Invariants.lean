module

public import Whitefoot.DescribeProof.Executed
public import Whitefoot.DescribeProof.ClauseReads.AtHeader
public import Whitefoot.DescribeProof.Runs
public import Whitefoot.DescribeProof.Transfers

/-!
# What the invariants read is there (part L8): `InvariantsReadThere` (#2029)

At a loop's header and at an invariant statement each read of the invariants
has a value, and each reference they read through points where the state they
are read in records.

- Acceptance judged each relation formed over the names of that state
  (`formationRejections`), which says where its reads begin (`uses_at`).
- The header's transfer is formed (`header_formed`): each next-header input
  keeps the references the loop does not bind again (`HeaderInfo.keptBy`), and
  the counter's root is its own (`HeaderInfo.binderOwn`).
- The named constants stand in the arrival's store: they did in the machine the
  activation entered in (`traced_entry`), and nothing changes one.
- `InvariantRootsLive` says that the roots read are live, `JoinsAndHeaders`
  what the counter and the summaries hold, and `ReferencesSelect` that each
  reference selects its target in the state the edge leads from.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open ClauseReads
open StateProof.HeaderInvariants (clauseNames binder_cases withBinder_name withBinder_names base_covers
  withBinder_covers)
open StateProof.HeaderBinder (CountedOk)

/-! ## The code at a point -/

section Code

variable {σ : StateSetting}

/-- A point whose transfer is no bare step is one the table lists. -/
theorem into_mem {c : SrcCode σ} {q : SPt} {i : Into σ SPt} (into : SymCode.into c q = i)
    (other : ∀ p acts, i ≠ .step p acts) : (q, i) ∈ c.table := by
  have h : ((c.table.find? (·.1 == q)).map (·.2)).getD (.step q []) = i := into
  cases hf : c.table.find? (·.1 == q) with
  | none =>
    rw [hf] at h
    exact absurd h.symm (other q [])
  | some x =>
    rw [hf] at h
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : x.1 = q := by simpa using List.find?_some hf
    obtain ⟨y, j⟩ := x
    have h3 : j = i := h
    have h4 : y = q := h2
    subst h3
    subst h4
    exact h1

/-- The acts before a header, and before an invariant statement, are a
transfer's. -/
theorem transfer_into {c : SrcCode σ} {derives : State σ → Obligation → Bool} {q p : SPt} {acts : List (Act σ)}
    {i : Into σ SPt} (mem : (q, i) ∈ c.table)
    (one : (∃ h, i = .header p acts h) ∨ ∃ inv site, i = .invariant p acts inv site) :
    (p, stateAt c derives p, acts) ∈ c.transfers derives := by
  unfold SrcCode.transfers
  dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, mem, ?_⟩))
  rcases one with ⟨h, rfl⟩ | ⟨inv, site, rfl⟩ <;> exact List.mem_singleton.2 rfl

/-- The acts of a next-header input are a transfer's. -/
theorem transfer_next {c : SrcCode σ} {derives : State σ → Obligation → Bool} {q p : SPt} {acts : List (Act σ)}
    (mem : (p, acts) ∈ SymCode.nextInputs c q) : (p, stateAt c derives p, acts) ∈ c.transfers derives := by
  have h : (p, acts) ∈ (c.nexts.lookup q).getD [] := mem
  cases hl : c.nexts.lookup q with
  | none =>
    rw [hl] at h
    cases h
  | some inputs =>
    rw [hl] at h
    unfold SrcCode.transfers
    dsimp only
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨(q, inputs), Formed.mem_of_lookup q inputs _ hl, List.mem_map.2 ⟨(p, acts), h, rfl⟩⟩))

theorem table_listed (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src) :
    ∀ x ∈ (R.symbolic src).table, x.1 ∈ SymCode.order (R.symbolic src) := by
  have nodup := Formed.table_nodup R src reads
  have fed := Formed.table_fed R src accepts reads
  have order : (R.symbolic src).order = topo (R.symbolic src).table := rfl
  generalize R.symbolic src = c at nodup fed order ⊢
  intro x hx
  show x.1 ∈ c.order
  rw [order]
  exact (Formed.topo_spec c.table nodup).2.2.2 x hx fun d hd => order ▸ fed x hx d hd

/-- What the formed transfer into a header says of its states: those of the
entering edge's acts and of each next-header input. -/
theorem header_formed {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    (listed : ∀ x ∈ c.table, x.1 ∈ SymCode.order c) (code : CodeFormed σ c derives) {q e : SPt}
    {eacts : List (Act σ)} {h : HeaderInfo} {est : State σ} (into : SymCode.into c q = .header e eacts h)
    (state : stateAt c derives e = some est) :
    ∃ nexts : List (State σ),
      (∀ p acts st, (p, acts) ∈ SymCode.nextInputs c q → stateAt c derives p = some st → st.applyAll acts ∈ nexts) ∧
      est.actsFormed eacts = true ∧ h.formedIn (est.applyAll eacts) nexts = true ∧
      (∀ s ∈ headerValues σ derives (est.applyAll eacts) h :: est.applyAll eacts :: nexts,
        s.namedPlacesKnown (h.stated.flatMap Stated.readNames) = true) ∧
      h.binderOwn (est.applyAll eacts) (clauseNames h) = true ∧
      (∀ s ∈ nexts, h.keptBy (est.applyAll eacts) s = true) ∧ h.keptByNexts (est.applyAll eacts) nexts = true := by
  have here := code.2 q (listed _ (into_mem into fun p acts e => by cases e))
  unfold SymCode.formedAt at here
  dsimp only at here
  rw [into, Bool.and_eq_true] at here
  have formed := here.2
  simp only [Into.formedIn, state, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨acts', formedIn⟩, _⟩, ⟨⟨known, _⟩, own, kept, _⟩, stay⟩ := formed
  refine ⟨_, ?_, acts', formedIn, List.all_eq_true.1 known, own, List.all_eq_true.1 kept, stay⟩
  intro p acts st hm hs
  refine List.mem_filterMap.2 ⟨(p, acts), hm, ?_⟩
  simp only [hs, Option.map_some]

/-- What the formed transfer into an invariant statement says of the state it is
read in. -/
theorem invariant_formed {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    (listed : ∀ x ∈ c.table, x.1 ∈ SymCode.order c) (code : CodeFormed σ c derives) {q p : SPt}
    {acts : List (Act σ)} {inv : LocalInvariant} {site : String} {st : State σ}
    (into : SymCode.into c q = .invariant p acts inv site) (state : stateAt c derives p = some st) :
    (st.applyAll acts).namedPlacesKnown (([.rel inv.rel] : List Stated).flatMap Stated.readNames) = true := by
  have here := code.2 q (listed _ (into_mem into fun p acts e => by cases e))
  unfold SymCode.formedAt at here
  dsimp only at here
  rw [into, Bool.and_eq_true] at here
  have formed := here.2
  simp only [Into.formedIn, state, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
  rw [List.flatMap_singleton]
  exact formed.2

/-! ## The relations judged formed -/

theorem formed_at {sites : List (SPt × PlaceKind × Option (State σ) × List Stated)} {scope : SPt → List String}
    (passed : unformedAt sites scope = []) {q : SPt} {k : PlaceKind} {st : State σ} {ss : List Stated}
    (mem : (q, k, some st, ss) ∈ sites) :
    ∀ s ∈ ss, statedFailure σ.toRelSetting (st.placeCtx s) k s = none ∧
      st.shadowed s (scope q) = [] := by
  intro s hs
  unfold unformedAt at passed
  have h1 := List.flatMap_eq_nil_iff.1 passed _ mem
  dsimp only at h1
  unfold refusedAt at h1
  have h3 := List.append_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 (List.map_eq_nil_iff.1 h1) s hs)
  refine ⟨?_, List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 h3.2).1⟩
  cases hf : statedFailure σ.toRelSetting (st.placeCtx s) k s with
  | none => rfl
  | some f =>
    have h4 := h3.1
    rw [hf] at h4
    cases h4

/-- The uses of the relations acceptance judged formed at a place begin at the
names of the state there. -/
theorem uses_at (laws : StateLaws σ) (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none)
    {sites : List (SPt × PlaceKind × Option (State σ) × List Stated)} {scope : SPt → List String}
    (passed : unformedAt sites scope = []) {q : SPt} {k : PlaceKind} (at' : InvariantPlace k)
    {st : State σ} {ss : List Stated} (mem : (q, k, some st, ss) ∈ sites) : UsesIn st ss := fun s hs =>
  judged_uses laws plain at' (formed_at passed mem s hs).1 (formed_at passed mem s hs).2

theorem header_site {c : SrcCode σ} {derives : State σ → Obligation → Bool} {q e : SPt} {eacts : List (Act σ)}
    {h : HeaderInfo} {est : State σ} (mem : (q, .header e eacts h) ∈ c.table)
    (state : stateAt c derives e = some est) {s : Stated} (hs : s ∈ h.stated) :
    (q, .headerInvariant, some (headerValues σ derives (est.applyAll eacts) h), h.stated) ∈
      c.invariantSites derives (stateAt c derives) := by
  unfold SrcCode.invariantSites
  refine List.mem_filterMap.2 ⟨_, mem, ?_⟩
  have some' : h.stated.isEmpty = false := by
    cases hh : h.stated with
    | nil =>
      rw [hh] at hs
      cases hs
    | cons _ _ => rfl
  dsimp only
  rw [some', state, Option.map_some]
  rfl

theorem invariant_site {c : SrcCode σ} {derives : State σ → Obligation → Bool} {q p : SPt} {acts : List (Act σ)}
    {inv : LocalInvariant} {site : String} {st : State σ} (mem : (q, .invariant p acts inv site) ∈ c.table)
    (state : stateAt c derives p = some st) :
    (q, .localInvariant, some (st.applyAll acts), [.rel inv.rel]) ∈ c.invariantSites derives (stateAt c derives) := by
  unfold SrcCode.invariantSites
  refine List.mem_filterMap.2 ⟨_, mem, ?_⟩
  exact congrArg (fun x : Option (State σ) => some (q, PlaceKind.localInvariant,
    x.map (fun st => st.applyAll acts), ([.rel inv.rel] : List Stated))) state

theorem judged_formed {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) :
    unformedAt ((R.symbolic src).invariantSites (R.derives src) (stateAt (R.symbolic src) (R.derives src)))
      (R.source src).namesAt = [] := by
  have h := accepts.states
  unfold stateRejections at h
  exact (List.append_eq_nil_iff.1 h).2

/-! ## The store a run was entered with -/

theorem step_entry {C P : Type} [BEq P] [SymCode C P σ] {c : C} {derives : State σ → Obligation → Bool} {p q : P}
    {a b : ArrivalAt σ} {before after : SValuation → Prop} (step : SymStep c derives p a before q b after) :
    (∃ v, after v) → (∃ v, before v) ∧ b.entry = a.entry := by
  cases step with
  | step _ _ _ _ _ _ _ _ _ _ taken =>
    rintro ⟨w, hw⟩
    obtain ⟨hv, he, _⟩ := StateProof.acts_keepConstants taken hw
    exact ⟨hv, he⟩
  | join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ taken =>
    rintro ⟨_, w, hw, _⟩
    obtain ⟨hv, he, _⟩ := StateProof.acts_keepConstants taken hw
    exact ⟨hv, he⟩
  | headerEnter _ _ _ _ _ _ _ _ _ _ _ taken =>
    rintro ⟨_, w, hw, _⟩
    obtain ⟨hv, he, _⟩ := StateProof.acts_keepConstants taken hw
    exact ⟨hv, he⟩
  | headerNext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ taken =>
    rintro ⟨_, w, hw, _⟩
    obtain ⟨hv, he, _⟩ := StateProof.acts_keepConstants taken hw
    exact ⟨hv, he⟩
  | invariant _ _ _ _ _ _ _ _ _ _ _ _ taken =>
    rintro ⟨_, w, hw, _⟩
    obtain ⟨hv, he, _⟩ := StateProof.acts_keepConstants taken hw
    exact ⟨hv, he⟩

theorem return_entry {C P : Type} [BEq P] [SymCode C P σ] {c : C} {derives : State σ → Obligation → Bool} {p q : P}
    {a b a1 a2 : ArrivalAt σ} {before after args : SValuation → Prop}
    (back : SymReturn c derives p a before a1 args a2 q b after) :
    (∃ v, after v) → (∃ v, before v) ∧ b.entry = a.entry := by
  cases back with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ acts returned _ _ _ rest =>
    rintro ⟨w, hw⟩
    obtain ⟨⟨_, ⟨v, hv, hc, _⟩, _⟩, he, _⟩ := StateProof.acts_keepConstants rest hw
    obtain ⟨same, _⟩ := (returned v hv hc).1
    obtain ⟨hu, he', _⟩ := StateProof.acts_keepConstants acts hv
    exact ⟨hu, he.trans (same.1.trans he')⟩

end Code

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The store at the entry of a run that reads an execution is the one of a
machine of it. -/
theorem traced_entry {s : StrandId} {act : ActId} {ms : List (Machine SourcePt)} {p : SPt}
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (h : R.Traced src s act ms p a inputs) :
    (∃ v, inputs v) → ∃ n ∈ ms, a.entry = n.store := by
  induction h with
  | entry ms p sig a _ arrival here =>
    intro _
    obtain ⟨n, hn, store, _⟩ := here
    exact ⟨n, hn, arrival.2.1.trans store⟩
  | along ms p q a b before after _ step _ ih =>
    intro hv
    obtain ⟨hb, he⟩ := step_entry step hv
    obtain ⟨n, hn, e⟩ := ih hb
    exact ⟨n, hn, he.trans e⟩
  | returned ms p q a b before after a1 args a2 _ back _ ih =>
    intro hv
    obtain ⟨hb, he⟩ := return_entry back hv
    obtain ⟨n, hn, e⟩ := ih hb
    exact ⟨n, hn, he.trans e⟩
  | later m ms p a inputs _ ih =>
    intro hv
    obtain ⟨n, hn, e⟩ := ih hv
    exact ⟨n, List.mem_cons_of_mem _ hn, e⟩
  | settles m prior f a inputs _ _ _ keeps _ _ ih =>
    intro hv
    obtain ⟨n, hn, e⟩ := ih hv
    exact ⟨n, hn, keeps.1.trans e⟩

/-! ## The arrival of an edge -/

/-- What the proof takes of the arrival an edge leads to: the state there is
well formed, the named constants stand in its store as they did at the entry,
and each valid reference selects its target there. -/
structure EdgeArrival (R : Reader) (src : SourceProgram) (st : State (R.setting src)) (a : ArrivalAt (R.setting src))
    (out : SValuation → Prop) : Prop where
  wf : st.WellFormed = true
  stand : ∀ x, ((R.setting src).constant x).isSome = true → (a.store.get? ⟨.constant x, []⟩).isSome = true
  kept : ConstantsKept (R.setting src).toRelSetting a.entry a.store
  selecting : ∀ v, out v → CoversUnder (R.setting src) st a v → Selecting st a v

theorem edge_arrival (covered : StepStaysCovered) {w : Witness R} {permits : HostPermits}
    (h : StaticPremises w permits src env start received)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (select : SelectsReferences R src env start m prior) {s : StrandId} {act : ActId} {p : SPt}
    {st : State (R.setting src)} {acts : List (Act (R.setting src))} {a a' : ArrivalAt (R.setting src)}
    {inputs out : SValuation → Prop}
    (transfer : (p, stateAt (R.symbolic src) (R.derives src) p, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (state : R.stateAt src p = some st) (traced : R.Traced src s act (m :: prior) p a inputs)
    (taken : ActsTaken (R.setting src) st acts a a' inputs out) : EdgeArrival R src (st.applyAll acts) a' out := by
  have state' : stateAt (R.symbolic src) (R.derives src) p = some st := state
  rw [state'] at transfer
  obtain ⟨wf, folds, v, hv, _⟩ := transfer_covers (post := []) covered R src h.accepts h.reads h.laws h.sound
    (by rw [List.append_nil]; exact transfer) state (traced_run traced) taken
  refine ⟨wf, fun x hx => ?_, fun x ty k hx => (folds x ty k hx).1, fun v hv hc => ?_⟩
  · obtain ⟨ran, he, _⟩ := StateProof.acts_keepConstants taken hv
    obtain ⟨n, hn, e⟩ := traced_entry traced ran
    obtain ⟨⟨ty, k⟩, hk⟩ := Option.isSome_iff_exists.1 hx
    obtain ⟨z, hz, _⟩ := (h.reads.constants x ty k hk).2
    have same : a'.entry.get? ⟨.constant x, []⟩ = a'.store.get? ⟨.constant x, []⟩ := (folds x ty k hk).1
    rw [← same, he, e, constants_stand (reaches_of_mem so.execution hn) hz]
    rfl
  · intro r ver q hd ty rty hr formal hq valid hg ht referent _ known
    obtain ⟨q', hq', hcon, _⟩ := StateProof.HeaderBinder.plain_agrees hc formal hr
    have e : q = q' := Option.some.inj (hq.symm.trans hq')
    subst e
    exact ((select s act p a inputs ⟨a, traced, Or.inl rfl⟩ st acts acts [] transfer state (List.append_nil _).symm a'
      out taken v hv hc).2.1 r ver q hd ty rty (StateProof.mem_of_lookup _ hr) hq valid (hcon.symm.trans hg) ht referent
        known).1

/-- The counter's place holds an owned value where it holds what a live root of
no reference's type does. -/
theorem counter_held {σ : StateSetting} {st : State σ} {a : ArrivalAt σ} {r k : String} {ty : σ.Ty}
    (live : RootLive σ st a r false) (hk : st.rootVer r = some k) (ht : st.tyOf k = some ty)
    (noRef : σ.referent ty = none) {p q : Place} (hq : a.place r = some q)
    (same : a.store.get? p = a.store.get? q) : ∃ o, a.store.get? p = some (.owned o) := by
  obtain ⟨q', hd, hq', hg, owned, _⟩ := live
  have e : q = q' := Option.some.inj (hq.symm.trans hq')
  subst e
  obtain ⟨o, ho⟩ := owned k ty hk ht noRef
  exact ⟨o, by rw [same, hg, ho]⟩

/-! ## The three places -/

/-- What the invariants of a loop read is there on entering it. -/
theorem reads_entering (covered : StepStaysCovered) {w : Witness R} {permits : HostPermits}
    (h : StaticPremises w permits src env start received)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (joins : JoinsTake R src m prior) (select : SelectsReferences R src env start m prior)
    (live : InvariantRoots R src m prior) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {q p : SPt} {acts : List (Act (R.setting src))} {hd : HeaderInfo}
    {st : State (R.setting src)} {a a' : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (into : SymCode.into (R.symbolic src) q = .header p acts hd) (state : R.stateAt src p = some st)
    (taken : ActsTaken (R.setting src) st acts a a' inputs out)
    (way : R.OnTheWay src m prior s f p a inputs q a'
      (FromHeader (st.applyAll acts) (st.applyAll acts) hd a' out)) :
    ReadsAvailable (R.setting src) (headerValues (R.setting src) (R.derives src) (st.applyAll acts) hd) a' hd.stated
        (FromHeader (st.applyAll acts) (st.applyAll acts) hd a' out) ∧
      ReadsHeld (R.setting src) (st.applyAll acts) a' ((st.applyAll acts).valueReads hd.endpoints) ∧
      ReadsHeld (R.setting src) (baseBatchState (st.applyAll acts) hd) a'
        ((baseBatchState (st.applyAll acts) hd).readsFor hd.stated) ∧
      ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a' v →
        ReadSources (R.setting src) (baseBatchState (st.applyAll acts) hd) v a'
          (hd.stated.flatMap Stated.readUses) := by
  have state' : stateAt (R.symbolic src) (R.derives src) p = some st := state
  have mem := into_mem into fun p acts e => by cases e
  obtain ⟨wf, stand, kept, selecting⟩ :=
    edge_arrival covered h so select (transfer_into mem (Or.inl ⟨hd, rfl⟩)) state way.1 taken
  obtain ⟨nexts, _, _, formed, known, own, _⟩ :=
    header_formed (table_listed R src h.accepts h.reads) (acceptedCodeFormed R src h.accepts h.reads) into state'
  obtain ⟨uses, ends⟩ := live.enters s f ready arrives q p acts hd st a a' inputs out into state taken way
  obtain ⟨binder, _⟩ := joins.enters s f ready arrives q p acts hd st a a' inputs out into state taken way
  have knownE := known _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have counts := h.reads.counts
  have plain : ∀ x ty k, (R.setting src).constant x = some (ty, k) → (R.setting src).referent ty = none :=
    fun x ty k hk => (h.reads.constants x ty k hk).1
  have site := fun s (hs : s ∈ hd.stated) => header_site mem state' hs
  have passed := judged_formed h.accepts
  have S := headerReads h.laws (R.derives src) wf formed
  have A := Arrived.self wf hd
  have usesH : UsesIn (headerValues (R.setting src) (R.derives src) (st.applyAll acts) hd) hd.stated :=
    fun s hs => uses_at h.laws plain passed (Or.inl rfl) (site s hs) s hs
  have lower : ∀ b, hd.counted = some b → b.lower ∈ hd.endpoints := by
    intro b hc
    unfold HeaderInfo.endpoints
    rw [hc]
    show b.lower ∈ [b.lower, b.upper]
    exact List.mem_cons_self
  have root : ∀ b, hd.counted = some b → ∀ rl ru vl vu tl, CountedOk (st.applyAll acts) nexts hd b rl ru vl vu tl →
      (hd.counted.bind fun b => (st.applyAll acts).names.lookup b.lower) = some rl := by
    intro b hc rl ru vl vu tl cok
    rw [hc]
    exact cok.nameLower
  have counter : CounterRoot (st.applyAll acts) a' hd
      (hd.counted.bind fun b => (st.applyAll acts).names.lookup b.lower) := by
    intro b hc
    obtain ⟨tl, _, rl, ru, vl, vu, cok⟩ := S.counter b hc
    exact ⟨rl, vl, tl, root b hc rl ru vl vu tl cok, cok.verLower, cok.tyLower, counter_plain wf own hc cok,
      ends b.lower (lower b hc) rl cok.nameLower⟩
  have usesB := batch_uses h.laws A formed S own usesH
    (root := hd.counted.bind fun b => (st.applyAll acts).names.lookup b.lower)
    fun b hc rl ru vl vu tl cok => ⟨rl, vl, root b hc rl ru vl vu tl cok, cok.verLower, cok.tyLower⟩
  have formal : ∀ r, (hd.counted.bind fun b => (st.applyAll acts).names.lookup b.lower) = some r →
      (st.applyAll acts).formal? r = none := by
    intro r hr
    obtain ⟨b, _, hx⟩ := Option.bind_eq_some_iff.1 hr
    exact StateProof.formal?_of_name hx
  have wB := withBinder_wf wf hd formal
  refine ⟨⟨fun s hs => ⟨_, _, (formed_at passed (site s hs) s hs).1⟩, fun w hw hcw => ?_⟩,
    fun v hc => names_held wf hc fun x hx r hr => ends x hx r hr,
    fun v hc => reads_held h.laws counts wB hc stand usesB (batch_live uses usesB counter), fun v hv hc => ?_⟩
  · obtain ⟨v, hv, hc, keeps, summary, _⟩ := hw
    refine (sources_at h.laws counts S.wf hcw stand kept usesH (header_ready h.laws A formed S own
      (selecting v hv hc) knownE uses usesH (fun b hb => ?_) hc hcw keeps summary.1)).1
    obtain ⟨x, y, hx, hy, same⟩ := binder b hb
    obtain ⟨tl, _, rl, ru, vl, vu, cok⟩ := S.counter b hb
    have hy' : a'.place rl = some y := by simpa [cok.nameLower] using hy
    obtain ⟨o, ho⟩ := counter_held (ends b.lower (lower b hb) rl cok.nameLower) cok.verLower cok.tyLower
      (counter_plain wf own hb cok) hy' same
    exact ⟨x, o, hx, ho⟩
  · exact (sources_at h.laws counts wB (base_covers wf hd hc) stand kept usesB
      (batch_ready wf formal (selecting v hv hc) knownE uses usesB counter)).1

/-- What the invariants of a loop read is there for a further iteration. -/
theorem reads_again (covered : StepStaysCovered) {w : Witness R} {permits : HostPermits}
    (h : StaticPremises w permits src env start received)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (joins : JoinsTake R src m prior) (select : SelectsReferences R src env start m prior)
    (live : InvariantRoots R src m prior) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (arrives : Reader.Arrives (m :: prior) s f) {q p e : SPt} {acts eacts : List (Act (R.setting src))}
    {hd : HeaderInfo} {st est : State (R.setting src)} {a a' : ArrivalAt (R.setting src)}
    {inputs out : SValuation → Prop} (into : SymCode.into (R.symbolic src) q = .header e eacts hd)
    (next : (p, acts) ∈ SymCode.nextInputs (R.symbolic src) q) (entering : R.stateAt src e = some est)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st acts a a' inputs out)
    (way : R.OnTheWay src m prior s f p a inputs q a'
      (FromHeader (est.applyAll eacts) (st.applyAll acts) hd a' out)) :
    ReadsAvailable (R.setting src) (headerValues (R.setting src) (R.derives src) (est.applyAll eacts) hd) a' hd.stated
        (FromHeader (est.applyAll eacts) (st.applyAll acts) hd a' out) ∧
      ReadsHeld (R.setting src) (nextBatchState (st.applyAll acts) hd) a'
        ((nextBatchState (st.applyAll acts) hd).readsFor hd.stated ++
          (nextBatchState (st.applyAll acts) hd).valueReads hd.endpoints) ∧
      ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a' v →
        ReadSources (R.setting src) (nextBatchState (st.applyAll acts) hd) v a'
          (hd.stated.flatMap Stated.readUses) := by
  have entering' : stateAt (R.symbolic src) (R.derives src) e = some est := entering
  have state' : stateAt (R.symbolic src) (R.derives src) p = some st := state
  have mem := into_mem into fun p acts e => by cases e
  obtain ⟨wf, stand, kept, selecting⟩ := edge_arrival covered h so select (transfer_next next) state way.1 taken
  obtain ⟨nexts, listed, actsFormed, formed, known, own, keptBy, stay⟩ :=
    header_formed (table_listed R src h.accepts h.reads) (acceptedCodeFormed R src h.accepts h.reads) into entering'
  have here := listed p acts st next state'
  have wfE : (est.applyAll eacts).WellFormed = true :=
    Formed.applyAll_wellFormed (transfersExtend (R.setting src) (R.derives src) h.laws).2.1 eacts est
      (Formed.accepted_wellFormed R src h.accepts h.reads h.laws e est entering') actsFormed
  obtain ⟨uses, ends, counterLive⟩ :=
    live.goesOn s f ready arrives q p e acts eacts hd st est a a' inputs out into next entering state taken way
  obtain ⟨_, _, _, _, binder, _⟩ :=
    joins.goesOn s f ready arrives q p e acts eacts hd st est a a' inputs out into next entering state taken way
  have knownI := known _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ here))
  have counts := h.reads.counts
  have plain : ∀ x ty k, (R.setting src).constant x = some (ty, k) → (R.setting src).referent ty = none :=
    fun x ty k hk => (h.reads.constants x ty k hk).1
  have site := fun s (hs : s ∈ hd.stated) => header_site mem entering' hs
  have passed := judged_formed h.accepts
  have S := headerReads h.laws (R.derives src) wfE formed
  have A := Arrived.next h.laws wfE wf formed here (keptBy _ here) stay
  have usesH : UsesIn (headerValues (R.setting src) (R.derives src) (est.applyAll eacts) hd) hd.stated :=
    fun s hs => uses_at h.laws plain passed (Or.inl rfl) (site s hs) s hs
  have root : ∀ b, hd.counted = some b → hd.counted.map (·.next) = some b.next := by
    intro b hc
    rw [hc]
    rfl
  have counter : CounterRoot (st.applyAll acts) a' hd (hd.counted.map (·.next)) := by
    intro b hc
    obtain ⟨tl, _, rl, ru, vl, vu, cok⟩ := S.counter b hc
    obtain ⟨_, k, hk, ht⟩ := cok.next (st.applyAll acts) here
    exact ⟨b.next, k, tl, root b hc, hk, ht, counter_plain wfE own hc cok, counterLive b hc⟩
  have usesB := batch_uses h.laws A formed S own usesH (root := hd.counted.map (·.next))
    fun b hc rl ru vl vu tl cok => by
      obtain ⟨_, k, hk, ht⟩ := cok.next (st.applyAll acts) here
      exact ⟨b.next, k, root b hc, hk, ht⟩
  have formal : ∀ r, hd.counted.map (·.next) = some r → (st.applyAll acts).formal? r = none := by
    intro r hr
    obtain ⟨b, hc, hx⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨_, _, _, _, _, _, cok⟩ := S.counter b hc
    rw [← hx]
    exact (cok.next (st.applyAll acts) here).1
  have wB := withBinder_wf wf hd formal
  refine ⟨⟨fun s hs => ⟨_, _, (formed_at passed (site s hs) s hs).1⟩, fun w hw hcw => ?_⟩, fun v hc => ?_,
    fun v hv hc => ?_⟩
  · obtain ⟨v, hv, hc, keeps, summary, _⟩ := hw
    refine (sources_at h.laws counts S.wf hcw stand kept usesH (header_ready h.laws A formed S own
      (selecting v hv hc) knownI uses usesH (fun b hb => ?_) hc hcw keeps summary.1)).1
    obtain ⟨x, y, hx, hy, same⟩ := binder b hb
    obtain ⟨tl, _, rl, ru, vl, vu, cok⟩ := S.counter b hb
    obtain ⟨_, k, hk, ht⟩ := cok.next (st.applyAll acts) here
    have hy' : a'.place b.next = some y := by simpa using hy
    obtain ⟨o, ho⟩ := counter_held (counterLive b hb) hk ht (counter_plain wfE own hb cok) hy' same
    exact ⟨x, o, hx, ho⟩
  · have first : frameReads (R.setting src) (pointFrame (R.setting src) (nextBatchState (st.applyAll acts) hd) v a')
        ((nextBatchState (st.applyAll acts) hd).readsFor hd.stated) = true :=
      reads_held h.laws counts wB hc stand usesB (batch_live uses usesB counter)
    have second : frameReads (R.setting src) (pointFrame (R.setting src) (nextBatchState (st.applyAll acts) hd) v a')
        ((nextBatchState (st.applyAll acts) hd).valueReads hd.endpoints) = true := by
      refine names_held wB hc fun x hx r hr => ?_
      rcases binder_cases hd x with hb | ⟨b, hb, e⟩
      · have hr' := (withBinder_names (st.applyAll acts) (hd.counted.map (·.next)) hb).symm.trans hr
        exact withBinder_live _ (ends x hx r hr')
      · subst e
        have hr' : ((st.applyAll acts).withBinder hd (hd.counted.map (·.next))).names.lookup b.name = some r := hr
        rw [root b hb, withBinder_name (st.applyAll acts) hb] at hr'
        rw [← Option.some.inj hr']
        exact withBinder_live _ (counterLive b hb)
    unfold frameReads at first second ⊢
    rw [List.all_append, first, second]
    rfl
  · exact (sources_at h.laws counts wB (withBinder_covers wf hc hd formal) stand kept usesB
      (batch_ready wf formal (selecting v hv hc) knownI uses usesB counter)).1

/-- What an invariant statement reads is there. -/
theorem reads_stated (covered : StepStaysCovered) {w : Witness R} {permits : HostPermits}
    (h : StaticPremises w permits src env start received)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (select : SelectsReferences R src env start m prior) (live : InvariantRoots R src m prior) {s : StrandId}
    {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f) {q p : SPt}
    {acts : List (Act (R.setting src))} {inv : LocalInvariant} {site : String} {st : State (R.setting src)}
    {a a' : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (into : SymCode.into (R.symbolic src) q = .invariant p acts inv site) (state : R.stateAt src p = some st)
    (taken : ActsTaken (R.setting src) st acts a a' inputs out)
    (way : R.OnTheWay src m prior s f p a inputs q a' (FromInput (st.applyAll acts) a' out)) :
    ReadsAvailable (R.setting src) (st.applyAll acts) a' [.rel inv.rel] out ∧
      ReadsHeld (R.setting src) (st.applyAll acts) a' ((st.applyAll acts).readsFor [.rel inv.rel]) := by
  have state' : stateAt (R.symbolic src) (R.derives src) p = some st := state
  have mem := into_mem into fun p acts e => by cases e
  obtain ⟨wf, stand, kept, selecting⟩ :=
    edge_arrival covered h so select (transfer_into mem (Or.inr ⟨inv, site, rfl⟩)) state way.1 taken
  have known :=
    invariant_formed (table_listed R src h.accepts h.reads) (acceptedCodeFormed R src h.accepts h.reads) into state'
  have there := invariant_site mem state'
  have passed := judged_formed h.accepts
  have counts := h.reads.counts
  have uses := uses_at h.laws (fun x ty k hk => (h.reads.constants x ty k hk).1) passed (Or.inr rfl) there
  have alive := live.invariants s f ready arrives q p acts inv site st a a' inputs out into state taken way
  refine ⟨⟨fun s hs => ⟨_, _, (formed_at passed there s hs).1⟩, fun v hv hc => ?_⟩, fun v hc => ?_⟩
  · exact (sources_at h.laws counts wf hc stand kept uses (state_ready (selecting v hv hc) uses known alive)).1
  · exact reads_held h.laws counts wf hc stand uses fun s hs u hu r hn =>
      alive s hs u hu ((uses s hs).1 u hu).1.1 (fun e => by cases e) r hn

end DescribeProof

theorem invariantsReadThere : InvariantsReadThere := by
  intro covered formed typed others rows joins ways select referents calls live R w permits src env start received h free m prior so
  have roots := live covered formed typed others rows ways select referents calls R w permits src env start received h free m prior so
  have joined := joins covered formed typed others rows R w permits src env start received h free m prior so
  have selected := select covered formed ways R w permits src env start received h free m prior so
  exact {
    enters := fun _ _ ready arrives _ _ _ _ _ _ _ _ _ into state taken way =>
      DescribeProof.reads_entering covered h.static so joined selected roots ready arrives into state taken way
    goesOn := fun _ _ ready arrives _ _ _ _ _ _ _ _ _ _ _ _ into next entering state taken way =>
      DescribeProof.reads_again covered h.static so joined selected roots ready arrives into next entering state taken way
    invariants := fun _ _ ready arrives _ _ _ _ _ _ _ _ _ _ into state taken way =>
      DescribeProof.reads_stated covered h.static so selected roots ready arrives into state taken way }

end Kernel
