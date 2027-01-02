module

public import Whitefoot.DescribeProof.CallWriteApart
public import Whitefoot.DescribeProof.HeldReferences.WriteCut
public import Whitefoot.DescribeProof.Returns.Written

/-!
# Paths of references passed to a writing parameter
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing

/-- A written parameter contributes a writable target even when its
substituted region contains no physical places. -/
theorem call_target_row {σ : StateSetting} {S : State σ} {info : CallInfo σ}
    {y ref : String} {region : RowRegion} {v : SValuation} {t : RefTarget}
    (formed : info.formedIn S = true) (mem : (y, region) ∈ σ.rowWrites info.callee)
    (passed : info.refs.lookup y = some ref) (canon : S.canon (S.canon ref) = S.canon ref)
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t]) :
    t.writable = true ∧ ∃ row, (S.canon ref, row) ∈ callWrites σ info S.canon := by
  have args := (Bool.and_eq_true_iff.mp formed).1
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at args
  obtain ⟨⟨⟨⟨⟨⟨⟨_, writes⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := args
  obtain ⟨x, actual, _⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp writes _ mem)
  obtain ⟨r, lookup, eq⟩ := Returns.actual_ref (st := S) actual
  obtain rfl := Option.some.inj (lookup.symm.trans passed)
  have listed : x ∈ callWrites σ info S.canon := List.mem_filterMap.mpr ⟨_, mem, actual⟩
  refine ⟨?_, x.2, ?_⟩
  · apply Returns.written_writable (v := v) formed listed
    unfold StateProof.CallWrites.chosenTargets
    rw [eq, targetsOf_canon _ canon]
    exact one
  · rw [← eq]
    exact listed

open StateProof.Extend ReferencesSelect

/-- A later operand may remove a whole ordinary binding. A surviving
reference has no selected place in that root, even for a captured run. -/
private theorem consumed_typed {σ : StateSetting} {S : State σ} {v : SValuation}
    {a b : ArrivalAt σ} {A : Place → σ.Ty → Prop} {r ver : String} {g : Held} {ty : σ.Ty}
    (wf : S.WellFormed = true) {track : String → Prop} (al : AliveWith σ S v a A track)
    (formed : (Act.write r [] .consumed ver).formedIn S = true) (plain : S.formal? r = none)
    {u : SValuation} (same : u.place = a.place)
    (taken : ActTaken σ S u a b (.write r [] .consumed ver))
    (spare : ∀ p, a.place r = some p → g.endedBy (.consume p) = false)
    (was : ReferentThere σ a.store ty g) : ReferentThere σ b.store ty g := by
  obtain ⟨p, y, _, under, _, put, _⟩ := taken
  have noProjection : S.projectionOf r = none := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have both : S.projectionOf r = none ∧ S.passedKept r = true := by simpa using formed.1.2
    exact both.1
  change placeAtPath σ S u r [] = some p at under
  unfold placeAtPath at under
  rw [same] at under
  split at under
  · next q old at_ hr =>
    rw [noProjection] at under
    have eq : q = p := by simpa using under
    subst p
    obtain ⟨t, ht⟩ := Writes.version_typed (wellFormed_iff.1 wf) hr
    have empty := (al.root r old q t (mem_of_lookup _ hr) plain at_ ht).1
    have off : Spares q none (some g) :=
      spares_of_event (w := .consumed) (fun _ => rfl) (spare q at_)
    refine referent_move was ?_
    intro x mem z read typed
    have outside := off.out rfl g rfl x.1 (.inr (places_held mem))
    have other : x.1.covers q = false := Bool.eq_false_iff.mpr fun over => by
      have reverse : q.covers x.1 = true :=
        covers_iff.mpr ⟨(covers_iff.mp over).1.symm, by rw [empty]; exact List.nil_prefix⟩
      exact Bool.noConfusion (outside.symm.trans reverse)
    have apart : q.overlaps x.1 = false := by simp [Place.overlaps, outside, other]
    exact ⟨z, (ownedAt_put put apart).trans read, typed⟩
  · cases under

/-- A name that a forming act adds is the one it gives the reference, or holds no
reference whose places the state knows. -/
private theorem new_reference {σ : StateSetting} (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true)
    {act : Act σ} (formed : act.formedIn S = true) (gives : act.givesReference = true) {u w : SValuation}
    {a b : ArrivalAt σ} (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} {track : String → Prop}
    (al : AliveWith σ S u a A track) (taken : ActTaken σ S u a b act) (output : ActOutput S act u w) {x : String}
    (old : S.has x = false) (new : (S.perform act).has x = true) :
    (∃ name, act.makesReference? = some name ∧ x = (S.perform act).canon name) ∨ Inactive (S.perform act) w x :=
  new_trackedWith laws wS formed gives cover al taken output
    (out := fun x => (∃ name, act.makesReference? = some name ∧ x = (S.perform act).canon name) ∨
      Inactive (S.perform act) w x)
    (fun _ => .inr) (fun name makes => .inl ⟨name, makes, rfl⟩) old new

/-- Follow a named operand past the point where madeNext may forget it.
Only the value used at the call needs to survive the intervening events. -/
theorem typed_operands {σ : StateSetting} (laws : StateLaws σ) {S : State σ}
    {acts : List (Act σ)} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    {made : List String} {x : String} {g : Held}
    (taken : ActsTaken σ S acts a b prior out) (wf : S.WellFormed = true)
    (ok : NumberList S made acts)
    (start : ∀ v, prior v → CoversUnder σ S a v → NumberLasts S v a made)
    (here : ∀ v, prior v → CoversUnder σ S a v → S.has x = true ∧
      (v.place = b.place → contentIn (evalAll σ v S) x = some g → TypedName S v a.store x))
    (operands : ∀ z ∈ acts, z.quiet = true ∨ ∃ r ver, z = .write r [] .consumed ver)
    (spare : ∀ r ver p, Act.write r [] .consumed ver ∈ acts → b.place r = some p →
      g.endedBy (.consume p) = false) :
    ∀ w, out w → CoversUnder σ (S.applyAll acts) b w →
      contentIn (evalAll σ w (S.applyAll acts)) x = some g → TypedName (S.applyAll acts) w b.store x := by
  induction acts generalizing S a prior made with
  | nil =>
    cases taken
    intro w hw cw
    exact (here w hw cw).2 cw.2.1
  | cons act acts ih =>
    obtain ⟨a', _, origin, rest⟩ := FormsProof.taken_cons taken
    obtain ⟨formed, coded, kept, tail⟩ := ok
    obtain ⟨adds, well⟩ := perform_addsWF laws (wellFormed_iff.1 wf) act formed
    refine ih rest well.wellFormed tail ?_ ?_
      (fun z hz => operands z (List.mem_cons_of_mem _ hz))
      (fun r ver p mem => spare r ver p (List.mem_cons_of_mem _ mem))
    · intro w hw cw
      obtain ⟨u, hu, cu, _, step⟩ := number_follows laws (number_act laws _) wf formed coded kept (origin w hw) cw
      obtain ⟨A, al, follows⟩ := start u hu cu
      obtain ⟨B, after, stay, makes, _⟩ := step A al follows
      exact ⟨B, after, number_next follows stay makes⟩
    intro w hw cw
    obtain ⟨v, batch, hv, cv, fresh, step, output⟩ := origin w hw
    obtain ⟨has, before⟩ := here v hv cv
    refine ⟨adds.kept.has has, fun same content => ?_⟩
    have supply : KeepsInputs S v (v.supply batch) := fun _ _ => by rw [evalAll_supply v S batch fresh]
    have keeps : KeepsInputs S v w := fun n mem => (supply n mem).trans (output.1 n mem)
    have old := (content_kept wf well.wellFormed adds.nodes keeps has).symm.trans content
    apply typed_name_move wf well.wellFormed adds.nodes keeps has
    rcases operands act List.mem_cons_self with quiet | ⟨r, ver, rfl⟩
    · have eq := quiet_same quiet step
      subst a'
      exact before (cv.2.1.trans (cw.2.1.symm.trans same)) old
    have places : a.place = b.place := by
      obtain ⟨_, _, _, _, _, _, equal, _⟩ := step
      rw [← same, cw.2.1, equal.2.1]
    obtain ⟨A, al, _⟩ := start v hv cv
    intro h t ty value type ref known
    have eq : g = h := Option.some.inj (old.symm.trans value)
    subst h
    exact consumed_typed (u := v.supply batch) wf al formed (coded.2 rfl).2 cv.2.1 step
      (fun p hp => spare r ver p List.mem_cons_self (by rw [← places]; exact hp))
      (before (cv.2.1.trans places) old _ t ty old type ref known)

/-- Read the sparing events at the final argument placement. The
inhabited output selects a covered predecessor at each earlier act. -/
private theorem spared_at_cut {σ : StateSetting} {S : State σ} {acts : List (Act σ)}
    {a b : ArrivalAt σ} {prior out : SValuation → Prop} {g : Held} {made : List String}
    (taken : TakenSparing g S acts a b prior out) (ok : NumberList S made acts)
    (evals : Formed.ArgumentActs acts) (some_ : ∃ v, out v) :
    (∃ v, prior v) ∧ b.place = a.place ∧ PassedLive.Spared g b acts := by
  induction taken generalizing made with
  | nil => exact ⟨some_, rfl, fun _ _ _ mem => nomatch mem⟩
  | cons S act acts a c b prior mid out spares first _ ih =>
    obtain ⟨formed, _, _, rest⟩ := ok
    obtain ⟨there, places, tail⟩ := ih rest (fun x hx => evals x (List.mem_cons_of_mem _ hx)) some_
    obtain ⟨v, batch, hv, cv, unused, step⟩ := PassedLive.one_covered first there
    have same := places.trans (PassedLive.operand_act_place (evals act List.mem_cons_self) formed step cv.2.1)
    refine ⟨⟨v, hv⟩, same, ?_⟩
    intro r ver p mem hp
    rcases List.mem_cons.mp mem with eq | later
    · subst act
      obtain ⟨q, _, _, under, _⟩ := step
      have event : (Act.write r [] .consumed ver : Act σ).ends S v a = some (.consume q) := by
        rw [← ends_supply (v := v) unused a (.write r [] .consumed ver)]
        change (placeUnder σ S (v.supply batch) r []).map (WriteKind.consumed.event ·) = _
        rw [under]
        rfl
      obtain ⟨z, at_, eq⟩ := PassedLive.move_ends formed event
      rw [cv.2.1, ← same, hp] at at_
      obtain rfl := Option.some.inj at_
      exact spares v hv cv _ (event.trans (congrArg some eq))
    · exact tail r ver p later hp

theorem live_argument_source {σ : StateSetting} {S : State σ} {pre : List (Act σ)}
    {a b : ArrivalAt σ} {prior out : SValuation → Prop} {v : SValuation} {ref : String}
    {g : Held} {made : List String} (evals : Formed.ArgumentActs pre) (ok : NumberList S made pre)
    (live : LiveReference S a prior pre b out v ref) (given : out v)
    (content : contentIn (evalAll σ v (S.applyAll pre)) ((S.applyAll pre).canon ref) = some g) :
    ArgumentSource S pre b v ref g := by
  cases live with
  | held _ _ _ _ _ valid held => exact .inl ⟨valid, held⟩
  | made before since act b c a there after out v ref h _ _ gives old new _ value sparing =>
    have eq : h = g := Option.some.inj (value.symm.trans content)
    subst h
    have later : Formed.ArgumentActs since := fun z hz =>
      evals z (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hz)))
    obtain ⟨_, _, _, _, rest⟩ := actsKept_append (xs := before) ok
    refine .inr (.inr ⟨before, act, since, rfl, gives, old, new, ?_,
      (spared_at_cut sparing rest later ⟨v, given⟩).2.2⟩)
    intro z hz
    rcases PassedLive.argument_act_cases (later z hz) with moved | quiet
    · exact .inr moved
    · exact .inl quiet.1

/-- The argument evidence is obtained before the return. In particular
the live reference need not still have a holder at this cut. -/
theorem call_write_cut {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {w : Witness R} {permits : HostPermits}
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (ways : EveryDescribed KeepsWays)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ready : Ready m s f)
    (waits : ActiveCallTables R src (m :: prior))
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {S : State (R.setting src)} {a : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop}
    (at_ : ArgumentsAt R src m prior s f q pre info post S inputs a args)
    {v : SValuation} (given : args v) (cover : CoversUnder (R.setting src) (S.applyAll pre) a v)
    {y ref : String} {region : RowRegion} (mem : (y, region) ∈ (R.setting src).rowWrites info.callee)
    (passed : info.refs.lookup y = some ref)
    (live : LiveReference S (R.reading src m prior s f) inputs pre a args v ref)
    {t : RefTarget} (one : ((S.applyAll pre).targetsOf (S.applyAll pre).nodes.length ref).filter
      (RefTarget.selected v (evalAll (R.setting src) v (S.applyAll pre))) = [t])
    {g : Held} {ty : (R.setting src).Ty}
    (content : contentIn (evalAll (R.setting src) v (S.applyAll pre)) ((S.applyAll pre).canon ref) = some g)
    (typed : ((S.applyAll pre).tyOf ((S.applyAll pre).canon ref)).bind (R.setting src).referent = some ty) :
    let T := S.applyAll pre
    (∀ x ∈ g.typedPlaces ty, ∃ u ∈ rootPlaces T a t.root, LedFrom (R.setting src) a.store u.1 u.2 x.1 x.2) ∧
    (∀ d, T.formal? t.root = some d → d.writes ≠ []) ∧
    HasEntry T ∧ TypedAt T v a ∧ t.entriesLength = false ∧ ProjectedPaths T v a t g ty ∧
      ((∀ d, T.formal? t.root = some d → ¬ EmptyCapture a d →
        (formalValid T a t.root = true ∧ T.passedKept t.root = true) ∨
        WholeCopy T a d t g ty ∨
        CaptureHolder T v a d) →
      (∀ x ∈ g.typedPlaces ty, ∃ u ∈ rootPlaces T a t.root,
        LedFrom (R.setting src) a.store u.1 u.2 x.1 x.2) ∧
      ∀ d c base, T.formal? t.root = some d → a.capture d = some c →
        (T.rootVer t.root).bind T.tyOf = some base → ReferentThere (R.setting src) a.store base c) := by
  have know := FormalsApart.runsKnown covered formed h.static
  have keeps := ways R w permits src env start received h free m prior so
  have types : True → WithNumbers.TypesStep R src := fun _ => WithNumbers.typed_steps know h.accepts
  have returns := WithNumbers.return_points h covered formed free so.execution (.of_ways keeps)
    (arguments_held h covered formed free so.execution) types
    (returning_validity h covered formed free so.execution)
  have stands : R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs :=
    ⟨_, at_.traced, .inl rfl⟩
  have points := WithNumbers.standing_points h free so know waits types returns stands
  obtain ⟨called, transfer⟩ := CallWriteApart.call_formed h.accepts h.reads at_.into at_.state
  have wf := know.states _ _ at_.state
  have listed : (SPt.of f.point, some S, pre ++ []) ∈ (R.symbolic src).transfers (R.derives src) := by
    rw [List.append_nil]
    exact transfer
  obtain ⟨made, ok, init, here⟩ := WithNumbers.prefix_with_names know h.accepts types (pre := pre) (post := [])
    listed wf at_.taken (points S at_.state)
  obtain ⟨A, al, tracked⟩ := WithNumbers.live_tracked h.laws wf ok init at_.taken given cover live
  have entry := transfer_entry know h.accepts (pre := pre) (post := []) listed
  have known := EntryRows.references_known (Bool.and_eq_true_iff.mp called).1 passed
  obtain ⟨tr, type, refers⟩ := Option.bind_eq_some_iff.mp typed
  have canon := canon_of_has entry.1 (has_of_tyOf type)
  obtain ⟨unmarked, row, actual⟩ := call_target_row called mem passed canon one
  have ordinary := writable_ordinary unmarked
  obtain ⟨tg, only, settled⟩ := tracked_name canon (tracked.ordinary fun tg eq => by
    rw [targetsOf_canon _ canon, one] at eq
    cases eq
    exact ordinary) content type refers known
  have targetEq := (List.cons.inj (only.symm.trans one)).1
  subst tg
  have canonical : ((S.applyAll pre).targetsOf (S.applyAll pre).nodes.length ((S.applyAll pre).canon ref)).filter
      (RefTarget.selected v (evalAll (R.setting src) v (S.applyAll pre))) = [t] := by
    rw [targetsOf_canon _ canon]
    exact one
  have names := (here v given cover).2 trivial
  have was := names.1
  have rooted := StateProof.CallWrites.call_rooted called
  obtain ⟨_, _, _, _, _, hr, _, ht, _⟩ := targetAt_open settled.at_ ordinary
  obtain ⟨_, _, _, _, _, _, _, node⟩ :=
    OwnWriteApart.nodeRow_of (h.runsAt free (newest_reached so.execution)) (h.rowsApart free so.inOrder) ready
  have authority : ∀ d, (S.applyAll pre).formal? t.root = some d → d.writes ≠ [] := fun _ formal =>
    Returns.call_authority_at h node at_ actual canonical formal (mem_of_lookup _ hr) ht
  have projected := projected_at_cut h.laws cover al settled unmarked rooted entry was authority
  refine ⟨?_, authority, entry, was, ordinary, projected, ?_⟩
  · cases formal : (S.applyAll pre).formal? t.root with
    | some d => exact projected_copy_paths h.laws cover al settled formal rooted (authority d formal) unmarked
    | none =>
      refine ordinary_from_target h.laws cover al settled.at_ ?_ formal ordinary
      intro x hx
      rcases settled.places x hx with place | word
      · exact .inl (reached_mem place)
      · exact .inr ⟨word.beside, (settled.word x hx word.beside).readOnly unmarked⟩
  intro casesAt
  refine paths_from_target h.laws entry cover al was settled.at_ ?_ ordinary rooted ?_
  · intro x hx
    rcases settled.places x hx with place | word
    · exact .inl (reached_mem place)
    · exact .inr ⟨word.beside, (settled.word x hx word.beside).readOnly unmarked⟩
  · intro d formal nonempty
    have writes := authority d formal
    rcases casesAt d formal nonempty with retained | whole | holder
    · exact .inl ⟨writes, retained⟩
    · have typedName : TypedName (S.applyAll pre) v a.store ((S.applyAll pre).canon ref) := by
        have source := live_argument_source (WaysKept.call_operands h.reads at_.into) ok live given content
        rcases source with ⟨valid, held⟩ | new | ⟨before, act, since, eq, gives, old, fresh, operands, spare⟩
        · exact typed_holder h.laws entry.1 cover al was valid held
        · exact names.2 _ (madeAfter_mono pre S (List.nil_subset made) new)
        · have taken := at_.taken
          have listedEarly := transfer
          have cut := cover
          have value := content
          generalize (S.applyAll pre).canon ref = x at old fresh value ⊢
          rw [eq] at taken listedEarly
          have split : S.applyAll pre = ((S.applyAll before).perform act).applyAll since := by
            rw [eq]
            exact List.foldl_append
          rw [split] at cut value ⊢
          obtain ⟨mid, _, first, rest⟩ := FormsProof.taken_split before taken
          obtain ⟨nextArrival, _, origin, tail⟩ := FormsProof.taken_cons rest
          obtain ⟨initial, allKept, unknown, begin_⟩ := number_transfer know h.accepts listedEarly
          obtain ⟨left, formedAct, coded, kept, right⟩ := actsKept_append (xs := before) allKept
          have well := kept_wf h.laws wf left
          have after := (perform_addsWF h.laws (wellFormed_iff.1 well) act formedAct).2.wellFormed
          have typedEarly := number_acts h.laws TypedWith first wf left (by
            intro xs action ys splitAt
            apply types trivial (SPt.of f.point) S xs action (ys ++ act :: since)
            rw [splitAt, List.append_assoc, List.cons_append] at listedEarly
            exact listedEarly) (by
              intro z hz cz
              obtain ⟨⟨B, alive⟩, typed⟩ := points S at_.state z hz cz
              refine ⟨begin_ z _ B alive, typed trivial, ?_⟩
              intro y hy _ _ _ _ _ _ known
              rw [unknown y hy] at known
              cases known)
          refine typed_operands h.laws tail after right ?_ ?_ operands spare v given cut value
          · intro u hu cu
            obtain ⟨z, hz, cz, _, step⟩ := number_follows h.laws (number_act h.laws _) well formedAct coded kept (origin u hu) cu
            obtain ⟨B, alive, follows⟩ := (typedEarly z hz cz).1
            obtain ⟨C, next, stay, makes, _⟩ := step B alive follows
            exact ⟨C, next, number_next follows stay makes⟩
          intro u hu cu
          refine ⟨fresh, fun _ _ => ?_⟩
          obtain ⟨z, batch, hz, cz, unused, step, output⟩ := origin u hu
          obtain ⟨lasts, named⟩ := typedEarly z hz cz
          have typedNext := types trivial (SPt.of f.point) S before act since listedEarly (madeAfter S initial before)
            well formedAct coded kept
            mid nextArrival z u cz lasts named ⟨z, batch, rfl, cz, unused, step, output⟩ cu
          obtain ⟨B, alive, _⟩ := lasts
          have supply : KeepsInputs (S.applyAll before) z (z.supply batch) :=
            fun _ _ => by rw [evalAll_supply z _ batch unused]
          have alive' := aliveWith_same well well (fun _ h => h) rfl (fun _ => rfl) supply rfl rfl cz alive
            (fun _ => Inactive.either) (fun _ has was => was.same (a := mid) well well (fun _ h => h) rfl
              (fun _ => rfl) supply rfl rfl has)
          rcases new_reference h.laws well formedAct gives (coversUnder_supply batch unused cz)
              alive' step output old fresh with ⟨name, makes, rfl⟩ | impossible
          · apply typedNext.2
            have quiet : act.mayEnd = false := by cases act <;> first | rfl | cases makes
            simp [madeNext, quiet, makes]
          · intro g ty el content type ref known
            exact (impossible g ty el content type ref known).elim
      refine .inr (.inl ⟨whole, typedName g tr ty content type refers ?_⟩)
      unfold State.placesKnown
      rw [known_canon _ _ canon]
      exact known
    · exact .inr (.inr ⟨writes, holder⟩)

open ReferentVersions in
/-- Recover the parent of a projected copy from the chosen argument
prefix, before any callee step or result write. -/
theorem ProjectedPaths.at_arguments {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (filled : FilledAtSource R src env start received)
    (cuts : ∀ g ∈ (R.source src).fns, ∀ body : Body R.BodyTy, FnRow R w src g body →
      RunCuts R src s f.readAct g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior))
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {S : State (R.setting src)} {a : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop}
    (at_ : ArgumentsAt R src m prior s f q pre info post S inputs a args)
    {v : SValuation} (given : args v) (cover : CoversUnder (R.setting src) (S.applyAll pre) a v)
    {t : RefTarget} {g : Held} {ty : (R.setting src).Ty}
    (paths : ProjectedPaths (S.applyAll pre) v a t g ty)
    {d : FormalReads} (formal : (S.applyAll pre).formal? t.root = some d) (child : t.path ≠ [])
    {r : RowRegion} (member : r ∈ d.writes) (plain : r.measured = false)
    {c : Held} (cap : a.capture d = some c)
    (front : ∀ p ks, c = .ref p ks → match r.region (fun _ => none) with
      | .field _ :: _ | .payload _ _ :: _ => False
      | _ => True)
    {base : (R.setting src).Ty} (type : ((S.applyAll pre).rootVer t.root).bind (S.applyAll pre).tyOf = some base) :
    (∀ x ∈ g.typedPlaces ty, ∃ y ∈ rootPlaces (S.applyAll pre) a t.root,
      LedFrom (R.setting src) a.store y.1 y.2 x.1 x.2) ∧
    ReferentThere (R.setting src) a.store base c := by
  obtain ⟨formed, listed⟩ := CallWriteApart.call_formed h.accepts h.reads at_.into at_.state
  have edge : OnEdge R src m prior s f [] (S.applyAll pre) a args :=
    ⟨S, R.reading src m prior s f, pre, [], inputs, by simpa using listed, rfl,
      .point S inputs at_.state ⟨_, at_.traced, .inl rfl⟩, at_.taken⟩
  exact paths.on_edge h covered free so filled cuts edge given cover (CallWriteApart.formed_roots formed)
    formal child member plain cap front type

end Kernel.DescribeProof.HeldReferences
