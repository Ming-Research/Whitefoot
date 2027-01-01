module

public import Whitefoot.DescribeProof.HeldReferences.NumberStanding

/-! # Write paths from a prefix that may have borrowed a count -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences.WithNumbers

open StateProof StateProof.Extend StateProof.Growing ReferencesSelect

variable {σ : StateSetting}

theorem alive_history {S : State σ} {v : SValuation} {a : ArrivalAt σ} {A : Place → σ.Ty → Prop}
    (al : AliveNumbers S v a A) (history : σ.History)
    (valid : ∀ r ver p, (r, ver) ∈ S.roots → referentBinding r = none → a.place r = some p →
      σ.refValid history p.root = true → σ.refValid a.history p.root = true) :
    AliveNumbers S v { a with history } A := by
  refine ⟨al.aligned, al.inside, al.root, ?_, ?_, al.refers, al.clean, al.plain, al.own, al.apart, al.filled, al.constants⟩
  · intro r ver d p h ty mem formal entered at_ still
    have was := valid d.parameter _ p (mem_of_lookup _ entered) (al.own r d formal).2 at_ still
    exact al.passed r ver d p h ty mem formal entered at_ was
  · intro r ver p mem at_ still
    cases own : referentBinding r with
    | none => exact al.held r ver p mem at_ (valid r ver p mem own at_ still)
    | some x =>
      apply Inactive.either
      intro h t ty _ typed ref known
      rw [al.clean r ver t mem (.inr (by rw [own]; rfl)) typed (by rw [ref]; rfl)] at known
      cases known

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt}

theorem transfer_alive (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoEntrySelections src)
    {p : SPt} {S : State (R.setting src)} {pre post : List (Act (R.setting src))}
    {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (mem : (p, some S, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : S.WellFormed = true) (taken : ActsTaken (R.setting src) S pre a b inputs out)
    (start : ∀ v, inputs v → CoversUnder (R.setting src) S a v → ∃ A, AliveNumbers S v a A)
    {w : SValuation} (holds : out w) (cover : CoversUnder (R.setting src) (S.applyAll pre) b w) :
    ∃ A, AliveNumbers (S.applyAll pre) w b A := by
  obtain ⟨A, al, _⟩ := number_transfer_tracked know accepts plain mem wf taken (fun _ act _ _ => number_act know.laws act) start holds cover
  exact ⟨A, al⟩

theorem in_place_with (P : Prop) (laws : StateLaws σ) {S : State σ} (wf : S.WellFormed = true) {info : CallInfo σ}
    (formed : info.formedIn S = true) (unchanged : callValued σ S info = S)
    {a : ArrivalAt σ} {hist : Array Event → σ.History} (trace : ReadsTrace σ hist)
    {events : List RowEvent} {act : ActId} (same : ValidAs m s act events S a)
    (place : ∀ r, referentBinding r = none → a.place r = some (Place.binding act r))
    {args : SValuation → Prop} {result : Owned} {w : SValuation}
    (fromCall : FromCall S info a { a with history := hist (m.afterRow s a.store events).trace }
      (.owned result) args w)
    (after : CoversUnder σ (callContinuation σ S info)
      { a with history := hist (m.afterRow s a.store events).trace } w)
    (before : ∀ v, args v → CoversUnder σ S a v → (∃ A, AliveNumbers S v a A) ∧ (P → TypedAt S v a)) :
    let T := callContinuation σ S info
    let b := { a with history := hist (m.afterRow s a.store events).trace }
    NumberLasts T w b [T.canon info.result] ∧ (P → TypedAt T w b) := by
  intro T b
  obtain ⟨⟨v, hv, cov, keeps⟩, _⟩ := fromCall
  obtain ⟨⟨A, al⟩, typed⟩ := before v hv cov
  have quiet := callContinuation_quiet laws (wellFormed_iff.1 wf) formed
  rw [unchanged] at quiet
  have wt := quiet.2.wellFormed
  have roots : T.roots = S.roots := quiet.1.roots
  have valid : ∀ r ver p, (r, ver) ∈ T.roots → referentBinding r = none → a.place r = some p →
      σ.refValid b.history p.root = true → σ.refValid a.history p.root = true := by
    intro r ver p mem
    exact valid_before_in_place trace same place r ver p (roots ▸ mem)
  have old : AliveNumbers T w a A := aliveWith_same wf wt quiet.1.adds.nodes quiet.1.roots quiet.1.formal? keeps
    (after.1.trans cov.1.symm) (after.2.1.trans cov.2.1.symm) cov al
    (fun _ => Inactive.either) (fun _ has was => was.same (a := a) wf wt quiet.1.adds.nodes quiet.1.roots
      quiet.1.formal? keeps (after.1.trans cov.1.symm) (after.2.1.trans cov.2.1.symm) has)
  refine ⟨⟨A, alive_history old b.history valid, ?_⟩, ?_⟩
  · intro x mem
    obtain rfl := List.mem_singleton.1 mem
    exact ⟨(result_follows laws wf formed w a.store A).1, (inactive_unknown (result_unknown laws wf formed).2).either⟩
  · intro hp r ver p h t ty mem at_ still content type ref known
    have own : referentBinding r = none := by
      cases eq : referentBinding r with
      | none => rfl
      | some x =>
        rw [old.clean r ver t mem (.inr (by rw [eq]; rfl)) type (by rw [ref]; rfl)] at known
        cases known
    have root : (r, ver) ∈ S.roots := roots ▸ mem
    have has := has_of_isVer (wf_rootVer wf (r, ver) root)
    rw [content_kept wf wt quiet.1.adds.nodes keeps has] at content
    rw [tyOf_cases wf wt quiet.1.adds.nodes (.inl has)] at type
    rw [known_in wf wt quiet.1.adds.nodes has] at known
    exact typed hp r ver p h t ty root at_ (valid r ver p mem own at_ still) content type ref known

def TypedPrefixes (R : Reader) (src : SourceProgram) : Prop :=
  ∀ (p : SPt) (S : State (R.setting src)) (pre post : List (Act (R.setting src))),
    (p, some S, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src) →
    S.WellFormed = true → ∀ a b inputs out, ActsTaken (R.setting src) S pre a b inputs out →
    (∀ v, inputs v → CoversUnder (R.setting src) S a v → (∃ A, AliveNumbers S v a A) ∧ TypedAt S v a) →
    ∀ w, out w → CoversUnder (R.setting src) (S.applyAll pre) b w → TypedAt (S.applyAll pre) w b

theorem typed_prefixes (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoEntrySelections src) (step : TypesStep R src) : TypedPrefixes R src := by
  intro p S pre post mem wf a b inputs out taken start w hw cov
  obtain ⟨_, _, _, here⟩ := prefix_points (P := True) know accepts plain (fun _ => step) mem wf taken
    (fun v hv cv => ⟨(start v hv cv).1, fun _ => (start v hv cv).2⟩)
  exact (here w hw cov).2 trivial

theorem selected_name (laws : StateLaws σ) {st : State σ} {v : SValuation} {s : Store}
    {A : Place → σ.Ty → Prop} {ref : String} (canon : st.canon (st.canon ref) = st.canon ref)
    (tracked : TracksEither st v s A (st.canon ref))
    {h : Held} {tr ty : σ.Ty} (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (typed : st.tyOf (st.canon ref) = some tr) (refers : σ.referent tr = some ty) (known : st.placesKnown ref = true) :
    ∃ tg, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [tg] ∧
      targetAt σ st v s tg h ty = true := by
  rw [← targetsOf_canon _ canon]
  exact (tracked.selected laws content typed refers (by
    unfold State.placesKnown
    rw [known_canon st _ canon]
    exact known)).1

/-- A transfer starts with the join records of the standing point.
After a call the valuation is recovered from the argument evaluation.
Typing is passed on when available and is not needed for selection. -/
theorem edge_origin (env : Env) (start : EntryStart)
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoEntrySelections src)
    (trace : ReadsTrace (R.setting src) (R.history src))
    (point : ∀ s (f : Frame SourcePt) inputs,
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      HoldsInState R src (fun S v a => ∃ A, AliveNumbers S v a A)
        (SPt.of f.point) (R.reading src m prior s f) inputs)
    {T : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    {acts : List (Act (R.setting src))}
    (listed : (SPt.of f.point, some T, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (origin : EdgeFrom R src m prior s f T a held) :
    T.WellFormed = true ∧ ∃ S inputs, R.stateAt src (SPt.of f.point) = some S ∧
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs ∧ T.joins = S.joins ∧
      ∀ u, held u → CoversUnder (R.setting src) T a u →
        a.took = (R.reading src m prior s f).took ∧ (∃ A, AliveNumbers T u a A) ∧
          (TypesReferents R src env start m prior → TypedAt T u a) := by
  cases origin with
  | point _ _ state stands =>
    refine ⟨know.states _ _ state, T, held, state, stands, rfl, fun u hu cov =>
      ⟨rfl, point s f held stands T state u hu cov, fun types => ?_⟩⟩
    exact types _ _ _ _ _ stands T acts [] acts listed state rfl _ _ (.nil _ _ _) u hu cov
  | called q before after info S inputs args a1 targs own r into state stands first _ same refs =>
    obtain ⟨edge, formed, call⟩ := call_transfer accepts know.reads into state
    have wf := know.states _ _ state
    obtain ⟨joins, well⟩ := ReferencesSelect.acts_joins know.laws before S wf formed
    have quiet := callContinuation_quiet know.laws (wellFormed_iff.1 well) call
    rw [callValued_values refs] at quiet
    refine ⟨quiet.2.wellFormed, S, inputs, state, stands, quiet.1.adds.joins.trans joins, ?_⟩
    intro u hu cov
    have possible : ∃ v, args v ∧ CoversUnder (R.setting src) (S.applyAll before) a1 v := by
      obtain ⟨⟨v, hv, cv, _⟩, _⟩ := hu
      exact ⟨v, hv, cv⟩
    have init := in_place_with (TypesReferents R src env start m prior) know.laws well call
      (callValued_values refs) trace same (fun _ h => before_place know.reads into first possible h) hu cov (by
        intro v hv cv
        have listed' := edge
        rw [← List.append_nil before] at listed'
        exact ⟨transfer_alive know accepts plain (pre := before) (post := []) listed' wf first
          (point s f inputs stands S state) hv cv, fun types =>
          types _ _ _ _ _ stands S before before [] edge state (List.append_nil _).symm a1 args first v hv cv⟩)
    obtain ⟨⟨A, al, _⟩, typed⟩ := init
    exact ⟨(FormsProof.acts_back first possible).2.2.1, ⟨A, al⟩, typed⟩

/-- At the second transfer the frame still names the source point, but
the valuation and history come from the operation's continuation. -/
theorem types_on_edge {env : Env} {start : EntryStart}
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoEntrySelections src)
    (trace : ReadsTrace (R.setting src) (R.history src))
    (point : ∀ s (f : Frame SourcePt) inputs,
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      HoldsInState R src (fun S v a => ∃ A, AliveNumbers S v a A)
        (SPt.of f.point) (R.reading src m prior s f) inputs)
    (types : TypesReferents R src env start m prior) (along : TypedPrefixes R src) :
    TypesReferentsOnEdge R src env start m prior := by
  rintro s f acts _ b out ⟨T, a, pre, post, held, listed, rfl, origin, taken⟩ w given cover
  rw [List.append_assoc] at listed
  obtain ⟨wf, _, _, _, _, _, initial⟩ := edge_origin env start know accepts plain trace point listed origin
  refine along _ _ pre _ listed wf _ _ _ _ taken ?_ w given cover
  intro u hu cov
  obtain ⟨_, al, typed⟩ := initial u hu cov
  exact ⟨al, typed types⟩

/-- The held case needed when a later operand reads through a binding.
No suffix of the transfer has to have run. -/
theorem selects_on_edge {env : Env} {start : EntryStart} {received : start.Formed}
    (ex : Execution (R.started src start received) env (m :: prior))
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoEntrySelections src)
    (trace : ReadsTrace (R.setting src) (R.history src))
    (point : ∀ s (f : Frame SourcePt) inputs,
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      HoldsInState R src (fun S v a => ∃ A, AliveNumbers S v a A)
        (SPt.of f.point) (R.reading src m prior s f) inputs)
    : SelectsReferencesOnEdge R src env start m prior := by
  rintro s f acts _ b out ⟨T, a, pre, post, held, listed, rfl, origin, taken⟩ w given cover
    ref h t ty content typed refers known valid holders
  rw [List.append_assoc] at listed
  obtain ⟨wf, S, inputs, state, stands, joins, initial⟩ := edge_origin env start know accepts plain trace point listed origin
  have formed := transfers_formed R src accepts know.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨same, well⟩ := ReferencesSelect.acts_joins know.laws pre T wf formed.1
  constructor
  · obtain ⟨A, al⟩ := transfer_alive know accepts plain (pre := pre) (post := acts ++ post) listed wf taken
      (fun u hu cv => (initial u hu cv).2.1) given cover
    have tracked := numbers_ref know.laws well cover al valid holders
    obtain ⟨tg, only, settled⟩ := selected_name know.laws (canon_of_has well (has_of_tyOf typed)) tracked content typed refers known
    exact ⟨tg, only, settled⟩
  · obtain ⟨⟨u, hu, cv⟩, _, took, _⟩ := FormsProof.acts_back taken ⟨w, given, cover⟩
    have records : ReferencesSelect.RunsKnown R src :=
      ⟨know.reads, know.laws, know.formed, know.states, know.covered⟩
    exact ReferencesSelect.targets_at records ex stands state (same.trans joins)
      (cover.1.trans (took.trans (initial u hu cv).1)) ref

theorem write_target {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    {A : Place → σ.Ty → Prop} (al : AliveNumbers S v a A) {ref : String}
    (valid : referenceValid S a v ref = true) (resolves : TemporaryResolves σ S v a ref)
    (known : S.placesKnown ref = true) {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    {h : Held} {ty : σ.Ty} (content : contentIn (evalAll σ v S) (S.canon ref) = some h)
    (typed : (S.tyOf (S.canon ref)).bind σ.referent = some ty) (noLength : t.entriesLength = false) :
    targetAt σ S v a.store t h ty = true ∧
      ∀ x ∈ h.typedPlaces ty, Reached σ a.store A x.1 x.2 ∨ (Wordlike σ a.store A x.1 ∧ Barred S t.root x.1) := by
  obtain ⟨tr, ht, refers⟩ := Option.bind_eq_some_iff.1 typed
  have has := has_of_tyOf ht
  refine ⟨?_, number_reference_spots laws wf cover al has valid resolves known one content ht refers noLength⟩
  by_cases empty : S.holdersOf ref = []
  · obtain ⟨tg, selected, at_, _⟩ := resolves empty h tr ty content ht refers
    obtain rfl : t = tg := (List.cons.inj (one.symm.trans selected)).1
    exact at_
  have tracked := numbers_ref laws wf cover al (referenceValid_held valid empty) empty
  obtain ⟨tg, selected, settled⟩ := selected_name laws (canon_of_has wf has) tracked content ht refers known
  obtain rfl : t = tg := (List.cons.inj (one.symm.trans selected)).1
  exact settled

theorem ordinary_write_paths {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    {A : Place → σ.Ty → Prop} (al : AliveNumbers S v a A) {ref : String}
    (valid : referenceValid S a v ref = true) (resolves : TemporaryResolves σ S v a ref)
    (known : S.placesKnown ref = true) {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    {h : Held} {ty : σ.Ty} (content : contentIn (evalAll σ v S) (S.canon ref) = some h)
    (typed : (S.tyOf (S.canon ref)).bind σ.referent = some ty) (ordinary : S.formal? t.root = none)
    (noLength : t.entriesLength = false) :
    ∀ x ∈ h.typedPlaces ty, x.1.root.isConstant = false → ∃ u ∈ rootPlaces S a t.root, LedFrom σ a.store u.1 u.2 x.1 x.2 := by
  obtain ⟨target, spots⟩ := write_target laws wf cover al valid resolves known one content typed noLength
  obtain ⟨p, ver, base, parent, hp, hr, _, ht, hb, way⟩ := targetAt_open target noLength
  have stand := stand_of cover hp hr ht hb
  have place : a.place t.root = some p := by rw [← cover.2.1, hp]
  have spot := (al.root t.root ver p base (mem_of_lookup _ hr) ordinary place ht).2
  intro x hx plain
  refine ⟨(p, base), by simp [rootPlaces, hr, ht, ordinary, place], ?_⟩
  rcases spots x hx with reached | ⟨_, ⟨d, formal, _⟩ | constant⟩
  · have inside : Inside S t p parent x.1 := by
      cases h with
      | owned _ => cases hx
      | ref q ks =>
        rw [List.mem_singleton.1 hx]
        exact way_inside stand way
      | range b es ks => exact (way.2.each x.1 (places_held hx)).2
    obtain ⟨y, mem, above⟩ := (inside_iff stand).1 inside
    have proj : S.projectionOf t.root = none := by unfold State.projectionOf; rw [ordinary]; rfl
    rw [proj] at hb
    obtain rfl : Held.ref p = parent := Option.some.inj hb
    rw [List.mem_singleton.1 mem] at above
    have spot := spot.resolve_right (Bool.eq_false_iff.1 (by rw [← (covers_iff.1 above).1]; exact plain))
    exact aligned_leads laws al.aligned spot reached above
  · rw [ordinary] at formal
    cases formal
  · exact absurd constant (Bool.eq_false_iff.1 plain)

/-- A captured range has an element type even when it names no places. -/
theorem formal_write_paths {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    {A : Place → σ.Ty → Prop} (al : AliveNumbers S v a A) (params : FormalTypes S) (was : TypedAt S v a)
    {ref : String} (valid : referenceValid S a v ref = true) (resolves : TemporaryResolves σ S v a ref)
    (known : S.placesKnown ref = true) {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    {h : Held} {ty : σ.Ty} (content : contentIn (evalAll σ v S) (S.canon ref) = some h)
    (typed : (S.tyOf (S.canon ref)).bind σ.referent = some ty)
    {d : FormalReads} (formal : S.formal? t.root = some d) (writes : d.writes ≠ [])
    (live : formalValid S a t.root = true) (kept : S.passedKept t.root = true)
    (noLength : t.entriesLength = false) :
    (∀ x ∈ h.typedPlaces ty, x.1.root.isConstant = false → ∃ u ∈ rootPlaces S a t.root, LedFrom σ a.store u.1 u.2 x.1 x.2) ∧
    ∀ cap base, a.capture d = some cap → (S.rootVer t.root).bind S.tyOf = some base →
      ReferentThere σ a.store base cap := by
  obtain ⟨target, spots⟩ := write_target laws wf cover al valid resolves known one content typed noLength
  obtain ⟨p, ver, base, parent, hp, hr, _, ht, hb, way⟩ := targetAt_open target noLength
  have stand := stand_of cover hp hr ht hb
  obtain ⟨cap, captured, there⟩ := typed_capture wf cover al params was hr formal ht live kept
  unfold State.passedKept at kept
  rw [formal] at kept
  have entered : S.rootVer d.parameter = some (entryVerName d.parameter) := beq_iff_eq.1 kept
  unfold formalValid at live
  rw [formal] at live
  obtain ⟨q, place, still⟩ := (Option.any_eq_true _ _).1 live
  have same := capture_places wf cover al hr formal hp hb entered place captured
  constructor
  · intro x hx plain
    have inside : Inside S t p parent x.1 := by
      cases h with
      | owned _ => cases hx
      | ref z ks =>
        rw [List.mem_singleton.1 hx]
        exact way_inside stand way
      | range b es ks => exact (way.2.each x.1 (places_held hx)).2
    obtain ⟨y, mem, above⟩ := (inside_iff stand).1 inside
    rw [same] at mem
    obtain ⟨el, hy⟩ := held_place_type there mem
    have roots : rootPlaces S a t.root = cap.typedPlaces base := by
      simp [rootPlaces, hr, ht, formal, captured]
    refine ⟨(y, el), by rw [roots]; exact hy, ?_⟩
    obtain ⟨placed, word⟩ := al.passed _ _ _ _ _ _ (mem_of_lookup _ hr) formal entered place still captured ht _ hy
    rcases placed with spot | off
    · rcases spots x hx with reached | ⟨_, ⟨d', other, empty⟩ | constant⟩
      · exact aligned_leads laws al.aligned spot reached above
      · obtain rfl := Option.some.inj (formal.symm.trans other)
        exact False.elim (writes empty)
      · exact absurd constant (Bool.eq_false_iff.1 plain)
    rcases word off.beside with empty | constant
    · exact False.elim (writes empty)
    · refine absurd ?_ (Bool.eq_false_iff.1 plain)
      rw [(covers_iff.1 above).1]
      exact constant
  · intro g b hg hty
    obtain rfl := Option.some.inj (captured.symm.trans hg)
    obtain rfl := Option.some.inj (stand.typed.symm.trans hty)
    exact there

/-- A write through a reference goes to no length of selected entries. -/
theorem ordinary_paths_on_edge {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (env : Env) (start : EntryStart)
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoEntrySelections src)
    (trace : ReadsTrace (R.setting src) (R.history src))
    (point : ∀ s (f : Frame SourcePt) inputs,
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      HoldsInState R src (fun S v a => ∃ A, AliveNumbers S v a A)
        (SPt.of f.point) (R.reading src m prior s f) inputs)
    {s : StrandId} {f : Frame SourcePt} {ref ver : String} {path : SPath} {what : WriteKind}
    {S : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (edge : OnEdge R src m prior s f [.through ref path what ver] S a held)
    {v : SValuation} (given : held v) (cover : CoversUnder (R.setting src) S a v)
    (valid : referenceValid S a v ref = true) (resolves : TemporaryResolves (R.setting src) S v a ref)
    {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v S)) = [t])
    {h : Held} {ty : (R.setting src).Ty} (content : contentIn (evalAll (R.setting src) v S) (S.canon ref) = some h)
    (typed : (S.tyOf (S.canon ref)).bind (R.setting src).referent = some ty) (ordinary : S.formal? t.root = none) :
    ∀ x ∈ h.typedPlaces ty, x.1.root.isConstant = false → ∃ u ∈ rootPlaces S a t.root, LedFrom (R.setting src) a.store u.1 u.2 x.1 x.2 := by
  obtain ⟨T, b, pre, post, inputs, listed, rfl, origin, taken⟩ := edge
  rw [List.append_assoc] at listed
  obtain ⟨wf, _, _, _, _, _, initial⟩ := edge_origin env start know accepts plain trace point listed origin
  obtain ⟨made, kept, _⟩ := number_transfer know accepts plain listed
  obtain ⟨ok, tail⟩ := actsKept_append (xs := pre) kept
  have formed : (Act.through ref path what ver).formedIn (T.applyAll pre) = true := tail.1
  have noLength := through_ordinary formed one
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨A, al⟩ := transfer_alive know accepts plain (pre := pre) (post := [.through ref path what ver] ++ post)
    listed wf taken (fun u hu cv => (initial u hu cv).2.1) given cover
  exact ordinary_write_paths know.laws (kept_wf know.laws wf ok) cover al valid resolves formed.2 one
    content typed ordinary noLength

variable {env : Env} {start : EntryStart} {received : start.Formed}

/-- Selection uses the run without asking for the type of any written
value. The continuation case recovers its origin from the same point. -/
theorem edge_selection {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (know : FormalsApart.RunsKnown R src) (waits : ActiveCallTables R src (m :: prior))
    (plain : R.NoEntrySelections src)
    (returns : ReturnPoints R src (m :: prior) False) :
    SelectsReferencesOnEdge R src env start m prior := by
  apply selects_on_edge so.execution know h.accepts plain h.validity
  intro s f inputs standing S state v hv cv
  exact (standing_points h free so know waits plain (fun no => False.elim no)
    returns standing S state v hv cv).1

end Kernel.DescribeProof.HeldReferences.WithNumbers

namespace Kernel.DescribeProof.HeldReferences

export WithNumbers (run_points standing_points prefix_points return_points transfer_points incoming_points
  step_points transfer_alive edge_origin types_on_edge selects_on_edge edge_selection typed_prefixes ordinary_paths_on_edge)

end Kernel.DescribeProof.HeldReferences
