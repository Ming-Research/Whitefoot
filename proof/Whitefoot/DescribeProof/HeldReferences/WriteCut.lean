module

public import Whitefoot.DescribeProof.ReferentVersions.RunCases
public import Whitefoot.DescribeProof.Returns.Contribution
public import Whitefoot.DescribeProof.HeldReferences.Proved
public import Whitefoot.DescribeProof.HeldReferences.WritePaths

/-!
# The typed reference just before a write through it
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {w : Witness R} {permits : HostPermits}
  {S : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
  {v : SValuation} {ref ver : String} {path : SPath} {what : WriteKind}

open ReferentVersions in
/-- Use the same activation and transfer for the ownership cut and
the version at the end of the prefix. The next act need not run. -/
theorem edge_selected_values (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (filled : FilledAtSource R src env start received)
    (cuts : ∀ g ∈ (R.source src).fns, ∀ body : Body R.BodyTy, FnRow R w src g body →
      RunCuts R src s f.readAct g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior))
    {acts : List (Act (R.setting src))} (edge : OnEdge R src m prior s f acts S a held) :
    ∃ body : Body R.BodyTy, RowsSelected (R.setting src) S body.row ∧
      ValuesUnder body.row (fun r => UsedIn R src (SPt.of f.point).fn r ∧ formalValid S a r = true) S a held := by
  obtain ⟨st, initial, pre, post, inputs, listed, rfl, from_, taken⟩ := edge
  rw [List.append_assoc] at listed
  have origin : Origin R src m prior s f.readAct (SPt.of f.point) st initial inputs :=
    .inr ⟨f, rfl, rfl, from_⟩
  obtain ⟨g, hg, name, body, row⟩ := origin_row h covered free so origin
  refine ⟨body, row.selected h hg listed name, ?_⟩
  have cases_ := cases_for_row h covered free so filled hg row (cuts g hg body row)
  rw [← name] at cases_
  exact cases_.values (FormalsApart.runsKnown covered acceptedCodeFormed h.static) h.accepts
    origin listed taken (cases_.lasts listed a)

/-- Standing points and in-place continuations both have typed
live references before the first act of the transfer. -/
theorem version_start_point (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (ways : EveryDescribed KeepsWays) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (waits : ActiveCallTables R src (m :: prior)) (plain : R.NoEntrySelections src)
    {p : SPt} {acts : List (Act (R.setting src))}
    (listed : (p, some S, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (origin : VersionStart R src m prior p S a held) :
    S.WellFormed = true ∧ ∀ u, held u → CoversUnder (R.setting src) S a u → NumberPoint True S u a := by
  have know := FormalsApart.runsKnown covered formed h.static
  have keeps := ways R w permits src env start received h free m prior so
  have types : True → WithNumbers.TypesStep R src := fun _ => WithNumbers.typed_steps know h.accepts
  have returns := WithNumbers.return_points h covered formed free so.execution (.of_ways keeps)
    (arguments_held h covered formed free so.execution) plain types
    (returning_validity h covered formed free so.execution)
  have typed := typesReferents_of covered formed ways R w permits src env start received h free m prior so
    waits plain
  rcases origin with ⟨state, strand, act, stands⟩ | ⟨strand, frame, rfl, edge⟩
  · exact ⟨know.states _ _ state, WithNumbers.standing_points h covered free so know waits plain types returns stands S state⟩
  · obtain ⟨wf, _, _, _, _, _, initial⟩ := WithNumbers.edge_origin env start know h.accepts plain h.validity
      (fun _ _ _ stands U state u hu cv =>
        (WithNumbers.standing_points h covered free so know waits plain types returns stands U state u hu cv).1)
      listed edge
    refine ⟨wf, ?_⟩
    intro u hu cv
    exact ⟨(initial u hu cv).2.1, fun _ => (initial u hu cv).2.2 typed⟩

/-- A point and an in-place continuation both supply a typed
origin. Propagate it only through the prefix preceding the write. -/
theorem edge_write_cut (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (ways : EveryDescribed KeepsWays) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (waits : ActiveCallTables R src (m :: prior)) (plain : R.NoEntrySelections src)
    (edge : OnEdge R src m prior s f [.through ref path what ver] S a held)
    (given : held v) (cover : CoversUnder (R.setting src) S a v) :
    HasEntry S ∧ (Act.through ref path what ver).formedIn S = true ∧
      (∃ A, AliveNumbers S v a A) ∧ TypedAt S v a := by
  have know := FormalsApart.runsKnown covered formed h.static
  have types : True → WithNumbers.TypesStep R src := fun _ => WithNumbers.typed_steps know h.accepts
  obtain ⟨T, b, pre, post, inputs, listed, rfl, origin, taken⟩ := edge
  rw [List.append_assoc] at listed
  obtain ⟨wf, initial⟩ := version_start_point covered formed ways h free so waits plain listed
    (.inr ⟨s, f, rfl, origin⟩)
  have entry := transfer_entry know h.accepts (pre := pre) listed
  have ok := transfers_formed R src h.accepts h.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at ok
  have write := ok.2
  rw [List.cons_append, State.actsFormed, Bool.and_eq_true] at write
  obtain ⟨_, _, _, here⟩ := WithNumbers.prefix_points know h.accepts plain types (pre := pre) listed wf taken initial
  obtain ⟨alive, was⟩ := here v given cover
  exact ⟨entry, write.1, alive, was trivial⟩

open StateProof in
/-- The selected place depends on the reference and its suffix.
Even a different target witnessing throughPlace selects that same
typed content. The type of the old value rules out a reference result. -/
theorem through_filled_at_cut {σ : StateSetting} {T : State σ} {b c : ArrivalAt σ}
    (laws : StateLaws σ) (wf : T.WellFormed = true)
    (formed : (Act.through ref path what ver).formedIn T = true)
    (coded : Coded T (.through ref path what ver)) (cover : CoversUnder σ T b v)
    {A : Place → σ.Ty → Prop} {track : String → Prop} (al : AliveWith σ T v b A track) (was : TypedAt T v b)
    (taken : ActTaken σ T v b c (.through ref path what ver)) :
    ThroughFilled T v b ref path what := by
  intro t p h under gives
  obtain ⟨_, _, actual, _, _, _, valid, _, wrote, _, _, _, _, _, _, resolves, leaves⟩ := taken
  have supply : actual = h ∧ h.isSome = true := by
    cases what with
    | value => exact ⟨wrote.1.trans gives.1.symm, gives.2⟩
    | effect => exact absurd rfl coded.1
    | consumed => exact absurd rfl coded.2
  obtain ⟨rfl, present⟩ := supply
  obtain ⟨new, found⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨g, tr, ty, content, typed, refers, sel⟩ := through_parts under
  have known : T.placesKnown ref = true := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.2
  have there := used_there laws wf cover al was valid resolves known content typed refers
  obtain ⟨_, _, _, tp, _, _, atPath, old, occupied, ok⟩ := OwnWriteTyped.selected_led laws sel there
  obtain ⟨ty', type, fits⟩ := leaves new found
  rw [typed, Option.bind_some, refers, Option.bind_some] at type
  have eq := Option.some.inj (type.symm.trans ((ValueActs.pathTy_canonical T.canon path ty).symm.trans atPath))
  subst ty'
  have nonref : (σ.referent tp).isSome ≠ true := by
    intro hr
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hr
    have no := laws.referent_no_value tp u old hu
    rw [typed_of_typedHeld ok] at no
    cases no
  refine ⟨?_, by rw [occupied]; rfl⟩
  cases new with
  | owned x => exact ⟨x, found⟩
  | ref | range => exact False.elim (nonref (Bool.and_eq_true_iff.mp fits).2)

open StateProof in
/-- The batch supplies the next write. Its fresh names cannot change
the prefix's references or the valuation of any of its facts. -/
theorem filled_after_prefix (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoEntrySelections src)
    {p : SPt} {pre post : List (Act (R.setting src))}
    (listed : (p, some S, pre ++ .through ref path what ver :: post) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : S.WellFormed = true) {b c : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) S pre a b held out)
    (initial : ∀ u, held u → CoversUnder (R.setting src) S a u → NumberPoint True S u a)
    {batch : List (String × Option Held)} (given : out v)
    (fresh : ∀ n ∈ (S.applyAll pre).nodes, batch.lookup n.name = none)
    (cover : CoversUnder (R.setting src) (S.applyAll pre) b (v.supply batch))
    (write : ActTaken (R.setting src) (S.applyAll pre) (v.supply batch) b c (.through ref path what ver)) :
    ThroughFilled (S.applyAll pre) (v.supply batch) b ref path what := by
  have before : CoversUnder (R.setting src) (S.applyAll pre) b v := by
    have same := evalAll_supply v (S.applyAll pre) batch fresh
    obtain ⟨ht, hp, hc, hr, hf⟩ := cover
    refine ⟨ht, hp, hc, ?_, ?_⟩
    · rw [same] at hr
      exact hr
    · intro fact mem active
      have valid := hf fact mem active
      rw [same] at valid
      exact valid
  have ok := transfers_formed R src accepts know.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at ok
  have well := (Identities.acts_ok know.laws pre S wf ok.1).2
  obtain ⟨_, _, _, here⟩ := WithNumbers.prefix_with_names know accepts plain
    (fun (_ : True) => WithNumbers.typed_steps know accepts) (pre := pre) listed wf taken initial
  obtain ⟨lasts, was⟩ := here v given before
  obtain ⟨⟨A, al, _⟩, typed⟩ := WithNumbers.typed_supply well before lasts (was trivial) fresh
  obtain ⟨_, kept, _⟩ := number_transfer know accepts plain listed
  have remaining := (actsKept_append (xs := pre) kept).2
  exact through_filled_at_cut know.laws well remaining.1 remaining.2.1 cover al typed.1 write

open StateProof StateProof.Extend StateProof.Growing in
/-- A return supplies its own starting point even if the prefix stops
before the continuation finishes. -/
theorem filled_of_return_points (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (ways : EveryDescribed KeepsWays) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (waits : ActiveCallTables R src (m :: prior)) (plain : R.NoEntrySelections src) :
    ThroughWritesFilled R src env start m prior := by
  intro p T b inputs origin pre r suffix kind name post listed z out taken x batch given fresh cov c write
  have know := FormalsApart.runsKnown covered formed h.static
  have wf : T.WellFormed = true := by
    rcases (transfers_start R src h.accepts h.reads _ _ _ listed).2 with
      ⟨state, _⟩ | ⟨U, before, info, state, ok, call, rfl, _⟩
    · exact know.states _ _ state
    · have grown := (Identities.acts_ok h.laws before U (know.states _ _ state) ok).2
      exact ((transfersExtend _ (R.derives src) h.laws).2.2.2.2.1 _ info grown call).2
  refine filled_after_prefix know h.accepts plain listed wf taken ?_ given fresh cov write
  by_cases from_ : VersionStart R src m prior p T b inputs
  · exact (version_start_point covered formed ways h free so waits plain listed from_).2
  · cases origin with
    | standing s act state stands => exact (from_ (.inl ⟨state, s, act, stands⟩)).elim
    | inPlace s f edge => exact (from_ (.inr ⟨s, f, rfl, edge⟩)).elim
    | returned s act state trace ended into args back entry _ _ _ =>
      have keep := NumberReturns.of_ways (ways R w permits src env start received h free m prior so)
      have sources := arguments_held h covered formed free so.execution
      have valid := returning_validity h covered formed free so.execution
      have types : True → WithNumbers.TypesStep R src := fun _ => WithNumbers.typed_steps know h.accepts
      have returns := WithNumbers.return_points h covered formed free so.execution keep sources plain types valid
      have run := WithNumbers.run_points h free
        (EntryRows.noTransfer_before (h.lands free so.execution) covered so) so.execution
        know waits plain types returns s act
      exact WithNumbers.continuation_points know h.accepts plain types keep sources valid
        (returning_empty_tags h covered formed free so.execution) trace ended into state args back entry
        (fun U at_ v hv cv => (traced_keeps run trace (List.suffix_refl _) U at_ v hv cv).2)

theorem filled_at_source (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (ways : EveryDescribed KeepsWays) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (waits : ∀ n earlier, DescribedSoFar (R := R) src env start received n earlier →
      ActiveCallTables R src (n :: earlier)) (plain : R.NoEntrySelections src) :
    ReferentVersions.FilledAtSource R src env start received :=
  fun n earlier so => filled_of_return_points covered formed ways h free so (waits n earlier so) plain

/-- A surviving binding of the original capture, possibly distinct
from the parameter that supplied it. -/
def CaptureHolder {σ : StateSetting} (T : State σ) (u : SValuation) (b : ArrivalAt σ) (d : FormalReads) : Prop :=
  ∃ r ver p, (r, ver) ∈ T.roots ∧ b.place r = some p ∧ σ.refValid b.history p.root = true ∧
    T.placesKnown ver = true ∧ T.tyOf ver = T.tyOf (entryVerName d.parameter) ∧
    contentIn (evalAll σ u T) ver = contentIn (evalAll σ u T) d.capture

/-- A tracked reference refers to places of the set or to words beside it, also
where it holds the length of a run. -/
theorem TracksEither.spots {σ : StateSetting} {T : State σ} {u : SValuation} {s : Store}
    {A : Place → σ.Ty → Prop} {x : String} (track : TracksEither T u s A x) (laws : StateLaws σ)
    {h : Held} {t ty : σ.Ty} (content : contentIn (evalAll σ u T) x = some h) (typed : T.tyOf x = some t)
    (refers : σ.referent t = some ty) (known : T.placesKnown x = true) :
    ∀ y ∈ h.typedPlaces ty, A y.1 y.2 ∨ Wordlike σ s A y.1 := by
  intro y hy
  rcases track with ⟨ordinary, _⟩ | ⟨q, ks, value, number⟩
  · obtain ⟨_, _, settled⟩ := ordinary h t ty content typed refers known
    rcases settled.places y hy with spot | word
    · exact .inl spot
    · exact .inr word.beside
  · obtain rfl := Option.some.inj (content.symm.trans value)
    obtain ⟨⟨tg, one, mark, other, hit⟩, each⟩ := number t ty typed refers known
    obtain ⟨_, n, eq, _⟩ := length_word laws mark other hit
    have word := (each tg (by rw [one]; exact List.mem_cons_self)).2 n eq
    have place : n.place = q := (Held.ref.inj eq).1
    right
    rw [List.mem_singleton.1 hy]
    show Wordlike σ s A q
    rw [← place]
    exact wordlike_below word (StateProof.covers_iff.2 ⟨rfl, (List.prefix_append_right_inj n.map.path).2 ⟨[n.count], rfl⟩⟩)

theorem capture_from_holder {σ : StateSetting} {T : State σ} {u : SValuation} {b : ArrivalAt σ}
    (laws : StateLaws σ) (entry : HasEntry T) (cover : CoversUnder σ T b u)
    {A : Place → σ.Ty → Prop} (al : AliveNumbers T u b A) (was : TypedAt T u b) (rooted : T.formalsRooted = true)
    {root : String} {d : FormalReads} (formal : T.formal? root = some d)
    (holder : CaptureHolder T u b d) {c : Held} {base : σ.Ty} (cap : b.capture d = some c)
    (type : (T.rootVer root).bind T.tyOf = some base) :
    ReferentThere σ b.store base c ∧ ∀ x ∈ c.typedPlaces base,
      A x.1 x.2 ∨ Wordlike σ b.store A x.1 := by
  obtain ⟨ver, hr, ht⟩ := Option.bind_eq_some_iff.mp type
  obtain ⟨wf, sig, hf, nodes, known⟩ := entry
  have ref := (capture_types_of_entry laws hf wf cover nodes known root ver d base hr formal ht).2
  obtain ⟨tr, typed, refers⟩ := Option.bind_eq_some_iff.mp ref
  obtain ⟨r, k, p, mem, place, valid, places, same, content⟩ := holder
  have actual := capture_held cover rooted (StateProof.mem_of_lookup _ hr) formal
  have value := content.trans (actual.trans cap)
  have version := same.trans typed
  exact ⟨was r k p c tr base mem place valid value version refers places,
    (al.held r k p mem place valid).spots laws value version refers places⟩

/-- A binding of the parent supplies its typed places even when the
child is temporary. The selected child need only be reached, so this
also works for a saved target with an empty symbolic path. -/
theorem holder_paths {σ : StateSetting} {T : State σ} {u : SValuation} {b : ArrivalAt σ}
    {A : Place → σ.Ty → Prop} {t : RefTarget} {g : Held} {ty : σ.Ty}
    (laws : StateLaws σ) (entry : HasEntry T) (cover : CoversUnder σ T b u)
    (al : AliveNumbers T u b A) (was : TypedAt T u b) (target : targetAt σ T u b.store t g ty = true)
    (spots : ∀ x ∈ g.typedPlaces ty, Reached σ b.store A x.1 x.2 ∨
      (Wordlike σ b.store A x.1 ∧ ReadOnly T t.root))
    (ordinary : t.entriesLength = false) (rooted : T.formalsRooted = true)
    {d : FormalReads} (formal : T.formal? t.root = some d) (writes : d.writes ≠ [])
    (holder : CaptureHolder T u b d) :
    (∀ x ∈ g.typedPlaces ty, ∃ y ∈ rootPlaces T b t.root, LedFrom σ b.store y.1 y.2 x.1 x.2) ∧
    ∀ c base, b.capture d = some c → (T.rootVer t.root).bind T.tyOf = some base →
      ReferentThere σ b.store base c := by
  obtain ⟨p, ver, base, parent, hp, hr, _, ht, hb, way⟩ := targetAt_open target ordinary
  have stand := stand_of cover hp hr ht hb
  obtain ⟨_, c, _, cap, _⟩ := entry_capture_typed laws cover rooted formal hr ht
  obtain ⟨there, placed⟩ := capture_from_holder laws entry cover al was rooted formal holder cap stand.typed
  constructor
  · obtain ⟨roots, types⟩ := parent_places laws cover rooted formal hp hr ht hb
    have same : parent.typedPlaces base = c.typedPlaces base := by
      rw [← roots]
      simp [rootPlaces, hr, ht, formal, cap]
    intro x hx
    have inside : Inside T t p parent x.1 := by
      cases g with
      | owned _ => cases hx
      | ref q ks =>
        rw [List.mem_singleton.1 hx]
        exact way_inside stand way
      | range _ _ _ => exact (way.2.each x.1 (places_held hx)).2
    obtain ⟨z, mem, above⟩ := (inside_iff stand).1 inside
    obtain ⟨el, hz⟩ := types z mem
    refine ⟨(z, el), by rw [roots]; exact hz, ?_⟩
    rcases spots x hx with reached | ⟨_, other, found, empty⟩
    · rw [same] at hz
      rcases placed _ hz with spot | word
      · exact aligned_leads laws al.aligned spot reached above
      · exact False.elim (Bool.eq_false_iff.1 (word _ _ reached) above)
    · obtain rfl := Option.some.inj (formal.symm.trans found)
      exact False.elim (writes empty)
  · intro other t' found typed
    obtain rfl := Option.some.inj (cap.symm.trans found)
    obtain rfl := Option.some.inj (stand.typed.symm.trans typed)
    exact there

/-- For a projection through a copy, the path to the selected part
can be recovered before proving occupancy of the complete parent. -/
def ProjectedPaths {σ : StateSetting} (T : State σ) (u : SValuation) (b : ArrivalAt σ) (t : RefTarget)
    (g : Held) (ty : σ.Ty) : Prop :=
  ∀ d, T.formal? t.root = some d → t.path ≠ [] →
    (∀ x ∈ g.typedPlaces ty, ∃ y ∈ rootPlaces T b t.root, LedFrom σ b.store y.1 y.2 x.1 x.2) ∧
    (CaptureHolder T u b d → ∀ c base, b.capture d = some c →
      (T.rootVer t.root).bind T.tyOf = some base → ReferentThere σ b.store base c)

/-- Use agreement only at paths named by the write. For a projected
range these are the individual saved elements, in capture order. -/
theorem capture_from_whole_write {σ : StateSetting} {row : List RowEntry} {alive : String → Prop}
    {entry now : Store} {root : String} {d : FormalReads} {ty : σ.Ty} {p : Place}
    {c : Held} {x : Option Owned} (laws : StateLaws σ)
    (entered : captureTyped σ ty d.mode entry p c = true)
    (value : ReferentVersions.ValueAt σ row alive now root d ty c x)
    {e : RowEntry} (mem : e ∈ row) (cat : e.cat = .writes) (param : e.path.param = d.parameter)
    (whole : e.path.steps = []) : ReferentThere σ now ty c := by
  have tracked : ReferentVersions.Tracked row alive root d :=
    ReferentVersions.tracked_row mem cat param
  have base := value.base tracked
  have agrees := value.agrees e mem cat param
  cases c with
  | owned => cases entered
  | ref q ks =>
    have current := agrees [] q ⟨by simp [RowPath.below, whole], (StateProof.PlacesSeen.below_nil q).symm⟩
    rw [StateProof.Writes.bind_at_nil] at current
    obtain ⟨w, found⟩ := Option.isSome_iff_exists.mp (value.present tracked)
    cases mode : d.mode with
    | some => simp [captureTyped, mode] at entered
    | none =>
      rw [mode] at base
      exact ⟨w, current.symm.trans found, StateProof.typedHeld_of_typed laws (base w found)⟩
  | range b es ks =>
    simp only [captureTyped, Bool.and_eq_true] at entered
    rw [entered.1.1.1.1] at base
    obtain ⟨el, w, element, found, typed⟩ := base
    obtain ⟨_, _, each⟩ := (Option.any_eq_true _ _).1 entered.2
    refine ⟨projectRange now es, rfl, StateProof.placesApart_nodup entered.1.1.2,
      fun q hq => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp each q hq)).1, el, element, ?_⟩
    intro q hq
    obtain ⟨i, slot⟩ := List.getElem?_of_mem hq
    obtain ⟨z, atSlot⟩ := Option.isSome_iff_exists.mp (value.filled tracked b es ks rfl i q slot w found)
    have current := agrees [i] q ⟨whole, i, rfl, slot⟩
    rw [found, Option.bind_some] at current
    exact ⟨z, current.symm.trans atSlot, StateProof.typedHeld_of_typed laws (typed i z atSlot)⟩

/-- A child may outlive every holder of the parent. A whole write
entry compares the original capture with the current version even
when the original parameter binding has changed. -/
theorem ProjectedPaths.of_whole_write {σ : StateSetting} {T : State σ} {u : SValuation}
    {b : ArrivalAt σ} {t : RefTarget} {g : Held} {ty : σ.Ty}
    (paths : ProjectedPaths T u b t g ty) (laws : StateLaws σ) (cover : CoversUnder σ T b u)
    (rooted : T.formalsRooted = true) {row : List RowEntry} {alive : String → Prop}
    (values : ReferentVersions.AtFormals T u (ReferentVersions.ValueAt σ row alive b.store))
    {d : FormalReads} (formal : T.formal? t.root = some d) (child : t.path ≠ [])
    {e : RowEntry} (mem : e ∈ row) (cat : e.cat = .writes) (param : e.path.param = d.parameter)
    (whole : e.path.steps = []) :
    (∀ x ∈ g.typedPlaces ty, ∃ y ∈ rootPlaces T b t.root, LedFrom σ b.store y.1 y.2 x.1 x.2) ∧
    ∀ c base, b.capture d = some c → (T.rootVer t.root).bind T.tyOf = some base →
      ReferentThere σ b.store base c := by
  refine ⟨(paths d formal child).1, ?_⟩
  intro c base cap type
  obtain ⟨ver, ty0, saved, hr, entryTy, content, atCut⟩ := values _ _ formal
  have member := StateProof.mem_of_lookup _ hr
  obtain rfl := Option.some.inj (content.symm.trans ((capture_held cover rooted member formal).trans cap))
  obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (t.root, ver) member
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  dsimp only at agree
  obtain ⟨h0, ty1, parts⟩ := StateProof.Iterations.formalParts_of laws agree
  rw [hr, Option.bind_some] at type
  cases Option.some.inj (parts.verTy.symm.trans type)
  cases Option.some.inj (parts.entryTy.symm.trans entryTy)
  cases Option.some.inj (parts.capture.symm.trans content)
  exact capture_from_whole_write laws parts.held atCut mem cat param whole

private theorem plain_region_head {r : RowRegion} (plain : r.measured = false)
    (m : String) (rest : ObservationPath) : r.region (fun _ => none) ≠ .measure m :: rest := by
  cases r with
  | mk path selection suffix =>
    cases path with
    | cons step tail => cases step <;> simp [RowRegion.region]
    | nil =>
      cases selection with
      | measure => cases plain
      | whole =>
        cases suffix with
        | nil => simp [RowRegion.region]
        | cons step tail => cases step <;> simp [RowRegion.region]
      | _ => simp [RowRegion.region]

private theorem whole_of_selected_write {σ : StateSetting} {ty : σ.Ty} {c : Held}
    {path : RowPath} {r : RowRegion} (plain : r.measured = false)
    (cut : ReferentVersions.CutSelects σ ty c (r.region (fun _ => none)) path)
    (front : ∀ q ks, c = .ref q ks → match r.region (fun _ => none) with
      | .field _ :: _ | .payload _ _ :: _ => False
      | _ => True) : path.steps = [] := by
  have noMeasure := plain_region_head plain
  cases c with
  | owned => exact False.elim cut
  | range =>
    rcases cut with whole | ⟨m, rest, eq⟩
    · exact whole
    · exact (noMeasure m rest eq).elim
  | ref q ks =>
    specialize front q ks rfl
    change ReferentVersions.CutAt σ ty (r.region (fun _ => none)) path.steps at cut
    generalize r.region (fun _ => none) = obs at cut front noMeasure
    generalize path.steps = steps at cut ⊢
    cases cut with
    | stop => rfl
    | field => exact False.elim front
    | payload => exact False.elim front
    | measure => exact (noMeasure _ _ rfl).elim

/-- A projected run needs only a non-measure declaration. For a
single reference the dynamic selection must precede any field or
payload to force a cut at the root. -/
theorem ProjectedPaths.of_selected_write {σ : StateSetting} {T : State σ} {u : SValuation}
    {b : ArrivalAt σ} {t : RefTarget} {g : Held} {ty : σ.Ty}
    (paths : ProjectedPaths T u b t g ty) (laws : StateLaws σ) (cover : CoversUnder σ T b u)
    (rooted : T.formalsRooted = true) {row : List RowEntry} {alive : String → Prop}
    (values : ReferentVersions.AtFormals T u (ReferentVersions.ValueAt σ row alive b.store))
    (selected : ReferentVersions.RowsSelected σ T row)
    {d : FormalReads} (formal : T.formal? t.root = some d) (child : t.path ≠ [])
    {r : RowRegion} (member : r ∈ d.writes) (plain : r.measured = false)
    {c : Held} (cap : b.capture d = some c)
    (front : ∀ q ks, c = .ref q ks → match r.region (fun _ => none) with
      | .field _ :: _ | .payload _ _ :: _ => False
      | _ => True)
    {base : σ.Ty} (type : (T.rootVer t.root).bind T.tyOf = some base) :
    (∀ x ∈ g.typedPlaces ty, ∃ y ∈ rootPlaces T b t.root, LedFrom σ b.store y.1 y.2 x.1 x.2) ∧
    ReferentThere σ b.store base c := by
  obtain ⟨ver, hr, ht⟩ := Option.bind_eq_some_iff.mp type
  obtain ⟨p, original, _, actual, entered⟩ := entry_capture_typed laws cover rooted formal hr ht
  obtain rfl := Option.some.inj (actual.symm.trans cap)
  obtain ⟨e, mem, cat, param, direct, _⟩ :=
    selected _ _ _ _ formal hr ht r member _ p _ entered (fun _ => none)
  have whole := whole_of_selected_write plain direct front
  have result := paths.of_whole_write laws cover rooted values formal child mem cat param whole
  exact ⟨result.1, result.2 _ _ cap type⟩

open ReferentVersions in
/-- Specialize both parts of the copy proof at the valuation actually
used by the transfer, including a continuation after an operation. -/
theorem ProjectedPaths.on_edge {t : RefTarget} {g : Held} {ty : (R.setting src).Ty}
    (paths : ProjectedPaths S v a t g ty)
    (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (filled : FilledAtSource R src env start received)
    (cuts : ∀ g ∈ (R.source src).fns, ∀ body : Body R.BodyTy, FnRow R w src g body →
      RunCuts R src s f.readAct g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior))
    {acts : List (Act (R.setting src))} (edge : OnEdge R src m prior s f acts S a held)
    (given : held v) (cover : CoversUnder (R.setting src) S a v) (rooted : S.formalsRooted = true)
    {d : FormalReads} (formal : S.formal? t.root = some d) (child : t.path ≠ [])
    {r : RowRegion} (member : r ∈ d.writes) (plain : r.measured = false)
    {c : Held} (cap : a.capture d = some c)
    (front : ∀ p ks, c = .ref p ks → match r.region (fun _ => none) with
      | .field _ :: _ | .payload _ _ :: _ => False
      | _ => True)
    {base : (R.setting src).Ty} (type : (S.rootVer t.root).bind S.tyOf = some base) :
    (∀ x ∈ g.typedPlaces ty, ∃ y ∈ rootPlaces S a t.root,
      LedFrom (R.setting src) a.store y.1 y.2 x.1 x.2) ∧
    ReferentThere (R.setting src) a.store base c := by
  obtain ⟨body, selected, values⟩ := edge_selected_values h covered free so filled cuts edge
  exact paths.of_selected_write h.laws cover rooted (values v given cover) selected formal child
    member plain cap front type

theorem projected_at_cut {σ : StateSetting} {T : State σ} {u : SValuation} {b : ArrivalAt σ}
    {A : Place → σ.Ty → Prop} {t : RefTarget} {g : Held} {ty : σ.Ty}
    (laws : StateLaws σ) (cover : CoversUnder σ T b u) (al : AliveNumbers T u b A)
    (settled : Settled σ T u b.store A t g ty) (rooted : T.formalsRooted = true) :
    HasEntry T → TypedAt T u b → (∀ d, T.formal? t.root = some d → d.writes ≠ []) →
      ProjectedPaths T u b t g ty := by
  intro entry was authority d formal _
  have writes := authority d formal
  exact ⟨projected_copy_paths laws cover al settled formal rooted writes,
    fun holder _ _ cap type => (capture_from_holder laws entry cover al was rooted formal holder cap type).1⟩

/-- The target uses the whole original cell. Its holder may now have
another version and its current binding need not be valid. -/
def WholeCopy {σ : StateSetting} (T : State σ) (b : ArrivalAt σ) (d : FormalReads)
    (t : RefTarget) (g : Held) (ty : σ.Ty) : Prop :=
  t.path = [] ∧ ((d.mode = none ∧ t.capture = .plain) ∨ CopiedRun T b d t.root g ty)

/-- Both kinds of write supply a selected target and the physical
places it reaches. The proof below uses neither result values nor
any evidence of a successful store update. -/
theorem paths_from_target {σ : StateSetting} {T : State σ} {u : SValuation} {b : ArrivalAt σ}
    {A : Place → σ.Ty → Prop} {t : RefTarget} {g : Held} {ty : σ.Ty}
    (laws : StateLaws σ) (entry : HasEntry T) (cover : CoversUnder σ T b u)
    (al : AliveNumbers T u b A) (was : TypedAt T u b) (target : targetAt σ T u b.store t g ty = true)
    (spots : ∀ x ∈ g.typedPlaces ty, Reached σ b.store A x.1 x.2 ∨
      (Wordlike σ b.store A x.1 ∧ ReadOnly T t.root))
    (ordinary : t.entriesLength = false) (rooted : T.formalsRooted = true)
    (casesAt : ∀ d, T.formal? t.root = some d → ¬ EmptyCapture b d →
      (d.writes ≠ [] ∧ formalValid T b t.root = true ∧ T.passedKept t.root = true) ∨
      (WholeCopy T b d t g ty ∧ ReferentThere σ b.store ty g) ∨
      (d.writes ≠ [] ∧ CaptureHolder T u b d)) :
    (∀ x ∈ g.typedPlaces ty, ∃ y ∈ rootPlaces T b t.root, LedFrom σ b.store y.1 y.2 x.1 x.2) ∧
    ∀ d c base, T.formal? t.root = some d → b.capture d = some c →
      (T.rootVer t.root).bind T.tyOf = some base → ReferentThere σ b.store base c := by
  by_cases formal : T.formal? t.root = none
  · refine ⟨ordinary_from_target laws cover al target spots formal ordinary, ?_⟩
    intro d c base found
    rw [formal] at found
    cases found
  · obtain ⟨d, formal⟩ := Option.ne_none_iff_exists'.mp formal
    suffices localPaths :
        (∀ x ∈ g.typedPlaces ty, ∃ y ∈ rootPlaces T b t.root, LedFrom σ b.store y.1 y.2 x.1 x.2) ∧
        ∀ c base, b.capture d = some c → (T.rootVer t.root).bind T.tyOf = some base →
          ReferentThere σ b.store base c by
      refine ⟨localPaths.1, ?_⟩
      intro other c base found
      obtain rfl := Option.some.inj (formal.symm.trans found)
      exact localPaths.2 c base
    by_cases vacant : EmptyCapture b d
    · exact empty_capture_paths laws cover rooted target ordinary formal vacant
    rcases casesAt d formal vacant with ⟨writes, live, kept⟩ | ⟨⟨empty, copy⟩, there⟩ |
        ⟨writes, holder⟩
    · exact formal_from_target laws entry.1 cover al (entry.params laws cover) was
        target spots formal writes live kept ordinary
    · rcases copy with ⟨mode, plain⟩ | run
      · exact whole_copy_paths laws cover rooted target formal mode ordinary empty plain there
      · exact copied_run_paths laws cover rooted formal run there
    · exact holder_paths laws entry cover al was target spots ordinary rooted formal writes holder

/-- The selected reference starts at an ordinary root or below a
written parameter. A temporary uses the path of its live source. -/
theorem through_paths {σ : StateSetting} (laws : StateLaws σ)
    {T : State σ} (wf : T.WellFormed = true) {u : SValuation} {b : ArrivalAt σ}
    (cover : CoversUnder σ T b u) {A : Place → σ.Ty → Prop} (al : AliveNumbers T u b A)
    {ref ver : String} {path : SPath} {what : WriteKind}
    (write : (Act.through ref path what ver).formedIn T = true)
    (valid : referenceValid T b u ref = true) (resolves : TemporaryResolves σ T u b ref)
    {t : RefTarget} (one : (T.targetsOf T.nodes.length ref).filter (RefTarget.selected u (evalAll σ u T)) = [t])
    {g : Held} {ty : σ.Ty} (content : contentIn (evalAll σ u T) (T.canon ref) = some g)
    (typed : (T.tyOf (T.canon ref)).bind σ.referent = some ty)
    (authority : ∀ d, T.formal? t.root = some d → d.writes ≠ []) :
    ∀ x ∈ g.typedPlaces ty, ∃ z ∈ rootPlaces T b t.root, LedFrom σ b.store z.1 z.2 x.1 x.2 := by
  have ordinary := through_ordinary write one
  simp only [Act.formedIn, Bool.and_eq_true] at write
  cases formal : T.formal? t.root with
  | none => exact WithNumbers.ordinary_write_paths laws wf cover al valid resolves write.2 one content typed formal ordinary
  | some d =>
    have writes := authority d formal
    obtain ⟨tr, type, refers⟩ := Option.bind_eq_some_iff.mp typed
    intro x hx
    rcases number_reference_paths laws wf cover al (StateProof.has_of_tyOf type)
        valid resolves write.2 one content type refers ordinary x hx with ⟨_, leads⟩ | ⟨_, other, found, empty⟩
    · exact leads d formal write.1.2 writes
    obtain rfl := Option.some.inj (formal.symm.trans found)
    exact (writes empty).elim

/-- The referent is typed independently of the current parameter binding.
A whole copy uses that referent directly. A projection can use a
surviving binding of its parent before the write executes. -/
theorem edge_write_paths (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (ways : EveryDescribed KeepsWays) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ready : Ready m s f)
    (waits : ActiveCallTables R src (m :: prior)) (plain : R.NoEntrySelections src)
    (edge : OnEdge R src m prior s f [.through ref path what ver] S a held)
    (given : held v) (cover : CoversUnder (R.setting src) S a v)
    (valid : referenceValid S a v ref = true) (resolves : TemporaryResolves (R.setting src) S v a ref)
    {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v S)) = [t])
    {g : Held} {ty : (R.setting src).Ty}
    (content : contentIn (evalAll (R.setting src) v S) (S.canon ref) = some g)
    (typed : (S.tyOf (S.canon ref)).bind (R.setting src).referent = some ty) :
    ReferentThere (R.setting src) a.store ty g ∧
    (∀ x ∈ g.typedPlaces ty, ∃ u ∈ rootPlaces S a t.root,
      LedFrom (R.setting src) a.store u.1 u.2 x.1 x.2) ∧
    (∀ d, S.formal? t.root = some d → d.writes ≠ []) ∧
    (S.holdersOf ref ≠ [] → ProjectedPaths S v a t g ty) ∧
    ((∀ d, S.formal? t.root = some d → ¬ EmptyCapture a d →
        (formalValid S a t.root = true ∧ S.passedKept t.root = true) ∨ WholeCopy S a d t g ty ∨
        CaptureHolder S v a d) →
      (∀ x ∈ g.typedPlaces ty, ∃ u ∈ rootPlaces S a t.root,
        LedFrom (R.setting src) a.store u.1 u.2 x.1 x.2) ∧
      ∀ d c base, S.formal? t.root = some d → a.capture d = some c →
        (S.rootVer t.root).bind S.tyOf = some base → ReferentThere (R.setting src) a.store base c) := by
  obtain ⟨entry, write, ⟨A, al⟩, was⟩ := edge_write_cut covered formed ways h free so waits plain edge given cover
  have formedWrite := write
  have ordinary := through_ordinary write one
  simp only [Act.formedIn, Bool.and_eq_true] at write
  obtain ⟨tr, type, refers⟩ := Option.bind_eq_some_iff.mp typed
  have there := used_there h.laws entry.1 cover al was valid resolves write.2 content type refers
  obtain ⟨target, spots⟩ := WithNumbers.write_target h.laws entry.1 cover al valid resolves write.2 one content typed ordinary
  obtain ⟨_, _, _, _, _, hr, _, ht, _⟩ := targetAt_open target ordinary
  obtain ⟨_, _, _, _, _, _, _, node⟩ :=
    OwnWriteApart.nodeRow_of (h.runsAt free (newest_reached so.execution)) (h.rowsApart free so.inOrder) ready
  have authority : ∀ d, S.formal? t.root = some d → d.writes ≠ [] := fun _ formal =>
    Returns.edge_authority_at h node edge one formal (StateProof.mem_of_lookup _ hr) ht
  have projected : S.holdersOf ref ≠ [] → ProjectedPaths S v a t g ty := by
    intro heldRef
    have canon := StateProof.Growing.canon_of_has entry.1 (StateProof.has_of_tyOf type)
    have tracked := (numbers_ref h.laws entry.1 cover al (referenceValid_held valid heldRef) heldRef).ordinary
      (fun tg eq => by
        rw [targetsOf_canon _ canon, one] at eq
        cases eq
        exact ordinary)
    obtain ⟨tg, only, settled⟩ := tracked_name canon tracked content type refers write.2
    obtain rfl := (List.cons.inj (only.symm.trans one)).1
    exact projected_at_cut h.laws cover al settled write.1.2 entry was authority
  refine ⟨there, ?_, authority, projected, ?_⟩
  · exact through_paths h.laws entry.1 cover al formedWrite valid resolves one content typed authority
  intro casesAt
  apply paths_from_target h.laws entry cover al was target spots ordinary write.1.2
  intro d formal nonempty
  have writes := authority d formal
  rcases casesAt d formal nonempty with retained | whole | holder
  · exact .inl ⟨writes, retained⟩
  · exact .inr (.inl ⟨whole, there⟩)
  · exact .inr (.inr ⟨writes, holder⟩)

end Kernel.DescribeProof.HeldReferences
