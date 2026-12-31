module

public import Whitefoot.DescribeProof.HeldReferences.ActiveTables
public import Whitefoot.DescribeProof.HeldReferences.NumberPoints

/-! # Selection of live references in the mixed run induction -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect

variable {σ : StateSetting}

namespace WithNumbers

theorem acts_alive (laws : StateLaws σ) {S : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ S acts a b prior out) {made : List String}
    (wS : S.WellFormed = true) (ok : NumberList S made acts)
    (here : ∀ v, prior v → CoversUnder σ S a v → NumberLasts S v a made) :
    ∀ w, out w → CoversUnder σ (S.applyAll acts) b w → NumberLasts (S.applyAll acts) w b (madeAfter S made acts) := by
  intro w hw cov
  exact (number_acts laws (fun _ _ _ _ => True) taken wS ok (by intro _ _ _ _; unfold NumberStepAt; intros; trivial)
    (fun v hv cv => ⟨here v hv cv, trivial⟩) w hw cov).1

/-- A reference keeps its target along acts that do not end it. -/
theorem spared_alive (laws : StateLaws σ) {h : Held} {S : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : TakenSparing h S acts a b prior out) {made : List String} {x : String}
    (wS : S.WellFormed = true) (ok : NumberList S made acts) (has : S.has x = true)
    (here : ∀ v, prior v → CoversUnder σ S a v → contentIn (evalAll σ v S) x = some h →
      ∃ A, AliveNumbers S v a A ∧ (∀ y ∈ made, NumberFollows S v a.store A y) ∧ TracksEither S v a.store A x) :
    ∀ w, out w → CoversUnder σ (S.applyAll acts) b w → contentIn (evalAll σ w (S.applyAll acts)) x = some h →
      ∃ A, AliveNumbers (S.applyAll acts) w b A ∧ TracksEither (S.applyAll acts) w b.store A x := by
  induction taken generalizing made with
  | nil =>
    intro w holds cover content
    obtain ⟨A, al, _, one⟩ := here w holds cover content
    exact ⟨A, al, one⟩
  | cons S act acts a a' b prior mid out spares step _ ih =>
    obtain ⟨formed, coded, kept, ok⟩ := ok
    obtain ⟨adds, wT⟩ := perform_addsWF laws (wellFormed_iff.1 wS) act formed
    refine ih wT.wellFormed ok (adds.kept.has has) fun w from_ coverT content => ?_
    have from_ : FromAct S act a a' prior w := FormsProof.from_one step w from_
    obtain ⟨v, holds, cover, contents, step⟩ := number_follows laws (number_act laws _) wS formed coded kept from_ coverT
    have contentS := (contents x has).symm.trans content
    obtain ⟨A, al, follows, one⟩ := here v holds cover contentS
    obtain ⟨B, alT, stay, makes, _⟩ := step A al follows
    refine ⟨B, alT, number_next follows stay makes, (stay x (.inl fun g is ev ends => ?_)
      ⟨⟨has, fun _ _ _ _ => by rw [contentS]; rfl⟩, one⟩).2⟩
    obtain rfl := Option.some.inj (contentS.symm.trans is)
    exact spares v holds cover ev ends

theorem live_tracked (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {acts : List (Act σ)}
    {a0 a : ArrivalAt σ} {inputs out : SValuation → Prop} {made : List String} (ok : NumberList S made acts)
    (start : ∀ v, inputs v → CoversUnder σ S a0 v → NumberLasts S v a0 made)
    (taken : ActsTaken σ S acts a0 a inputs out) {v : SValuation} (holds : out v)
    (cover : CoversUnder σ (S.applyAll acts) a v) {ref : String} (live : LiveReference S a0 inputs acts a out v ref) :
    ∃ A, AliveNumbers (S.applyAll acts) v a A ∧ TracksEither (S.applyAll acts) v a.store A ((S.applyAll acts).canon ref) := by
  cases live with
  | held acts a out v ref valid held =>
    obtain ⟨A, al, _⟩ := acts_alive laws taken wS ok start v holds cover
    exact ⟨A, al, numbers_ref laws (kept_wf laws wS ok) cover al valid held⟩
  | made before since act b c a there after out v ref h first one gives old new _ content sparing =>
    obtain ⟨okBefore, formed, coded, kept, okSince⟩ := actsKept_append ok
    have wB := kept_wf laws wS okBefore
    have split : S.applyAll (before ++ act :: since) = ((S.applyAll before).perform act).applyAll since :=
      List.foldl_append
    rw [split] at cover content old new ⊢
    refine spared_alive laws sparing (perform_addsWF laws (wellFormed_iff.1 wB) act formed).2.wellFormed okSince new
      (fun w from_ coverT _ => ?_) v holds cover content
    have from_ : FromAct (S.applyAll before) act b c there w := FormsProof.from_one one w from_
    obtain ⟨u, holdsU, coverU, _, step⟩ := number_follows laws (number_act laws _) wB formed coded kept from_ coverT
    obtain ⟨A, al, follows⟩ := acts_alive laws first wS okBefore start u holdsU coverU
    obtain ⟨B, alT, stay, makes, others⟩ := step A al follows
    exact ⟨B, alT, number_next follows stay makes, others gives _ old new⟩

/-- The live-reference clause of selection after any prefix of a formed edge. -/
theorem live_selected (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {acts : List (Act σ)}
    {a0 a : ArrivalAt σ} {inputs out : SValuation → Prop} {made : List String} (ok : NumberList S made acts)
    (start : ∀ v, inputs v → CoversUnder σ S a0 v → NumberLasts S v a0 made)
    (taken : ActsTaken σ S acts a0 a inputs out) {v : SValuation} (holds : out v)
    (cover : CoversUnder σ (S.applyAll acts) a v) {ref : String} {h : Held} {tr ty : σ.Ty}
    (content : contentIn (evalAll σ v (S.applyAll acts)) ((S.applyAll acts).canon ref) = some h)
    (typed : (S.applyAll acts).tyOf ((S.applyAll acts).canon ref) = some tr) (refers : σ.referent tr = some ty)
    (known : (S.applyAll acts).placesKnown ref = true) (live : LiveReference S a0 inputs acts a out v ref) :
    SelectedSource σ (S.applyAll acts) v a.store ref h ty := by
  obtain ⟨_, _, tracked⟩ := live_tracked laws wS ok start taken holds cover live
  have canon := canon_of_has (kept_wf laws wS ok) (has_of_tyOf typed)
  have known' : (S.applyAll acts).placesKnown ((S.applyAll acts).canon ref) = true := by
    unfold State.placesKnown
    rw [known_canon _ _ canon]
    exact known
  obtain ⟨tg, one, hit⟩ := (tracked.selected laws content typed refers known').1
  rw [targetsOf_canon _ canon] at one
  exact ⟨tg, one, hit⟩

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {env : Env} {start : EntryStart} {received : start.Formed} {P : Prop}

def AtActivation {σ : StateSetting} (act : ActId) (P : Prop) (S : State σ) (v : SValuation)
    (a : ArrivalAt σ) : Prop :=
  EntryRecords.OutsideRefs a.entry act ∧ NumberPoint P S v a

theorem run_points {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (noTail : EntryRecords.NoTransfer R src start received prior)
    (ex : Execution (R.started src start received) env (m :: prior))
    (know : FormalsApart.RunsKnown R src) (waits : ActiveCallTables R src (m :: prior))
    (plain : R.NoEntrySelections src)
    (types : P → TypesStep R src)
    (returns : ReturnPoints R src (m :: prior) P) (s : StrandId) (act : ActId) :
    RunKeeps R src s act (m :: prior) (fun _ => AtActivation act P) := by
  constructor
  · intro p sig a into arrival begins S state v hv cv
    exact ⟨(begins_outside h free noTail ex begins).2,
      entry_points h free noTail ex know into arrival begins S state v hv cv⟩
  · intro p q a b before after trace step _ ih S state v hv cv
    obtain ⟨T, u, at_, hu, cu⟩ := know.covered p a before (traced_run trace)
    have outside := (ih T at_ u hu cu).1
    have same := (step_entry step ⟨v, hv⟩).2
    exact ⟨by rw [same]; exact outside,
      step_points know h.accepts plain types step (FormalsApart.traced_apart know trace outside)
        (fun st hs x hx cx => (ih st hs x hx cx).2) S state v hv cv⟩
  · intro p q a b a1 a2 before args after trace back ended ih S state v hv cv
    obtain ⟨T, u, at_, hu, cu⟩ := know.covered p a before (traced_run trace)
    have same := (return_entry back ⟨v, hv⟩).2
    exact ⟨by rw [same]; exact (ih T at_ u hu cu).1,
      returns s act p q a b a1 a2 before args after trace back ended
        (fun st hs x hx cx => (ih st hs x hx cx).2) S state v hv cv⟩
  · intro p a b inputs trace settled valid took read ih S state v hv cv
    obtain ⟨T, u, at_, hu, cu⟩ := know.covered p a inputs (traced_run trace)
    exact ⟨by rw [settled.1]; exact (ih T at_ u hu cu).1,
      numberPoint_wait know trace settled valid took read (active_tables know waits settled valid read) (fun st hs x hx cx => (ih st hs x hx cx).2)
        S state v hv cv⟩

theorem standing_points {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (know : FormalsApart.RunsKnown R src) (waits : ActiveCallTables R src (m :: prior))
    (plain : R.NoEntrySelections src)
    (types : P → TypesStep R src)
    (returns : ReturnPoints R src (m :: prior) P)
    {s : StrandId} {act : ActId} {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (standing : R.Standing src m prior s act p a inputs) : HoldsInState R src (NumberPoint P) p a inputs := by
  have keeps := run_points h free (EntryRows.noTransfer_before (h.lands free so.execution) covered so) so.execution
    know waits plain types returns s act
  exact fun S state v hv cv => (standing_keeps_state keeps standing S state v hv cv).2

/-- What holds at the start of a transfer holds after some of its acts, of the
references those acts made too. -/
theorem prefix_with_names (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoEntrySelections src)
    (step : P → TypesStep R src) {p : SPt} {S : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (mem : (p, some S, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : S.WellFormed = true) {a b : ArrivalAt (R.setting src)} {prior out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) S pre a b prior out)
    (start : ∀ v, prior v → CoversUnder (R.setting src) S a v → NumberPoint P S v a) :
    ∃ made, NumberList S made pre ∧
      (∀ v, prior v → CoversUnder (R.setting src) S a v → NumberLasts S v a made) ∧
      ∀ w, out w → CoversUnder (R.setting src) (S.applyAll pre) b w →
        NumberLasts (S.applyAll pre) w b (madeAfter S made pre) ∧
        (P → TypedWith (S.applyAll pre) w b (madeAfter S made pre)) := by
  obtain ⟨made, kept, unknown, init⟩ := number_transfer know accepts plain mem
  have kept := (actsKept_append kept).1
  have begin_ : ∀ v, prior v → CoversUnder (R.setting src) S a v →
      NumberLasts S v a made ∧ (P → TypedWith S v a made) := by
    intro v hv cv
    obtain ⟨⟨A, al⟩, typed⟩ := start v hv cv
    refine ⟨init v a A al, fun hp => ⟨typed hp, ?_⟩⟩
    intro x hx _ _ _ _ _ _ known
    rw [unknown x hx] at known
    cases known
  have each : ∀ before act after, pre = before ++ act :: after →
      NumberStepAt (fun T u c xs => P → TypedWith T u c xs) (S.applyAll before) act := by
    intro before act after eq xs well formed coded ok c d v w cover lasts was from_ cw hp
    have split : pre ++ post = before ++ act :: (after ++ post) := by
      rw [eq, List.append_assoc, List.cons_append]
    rw [split] at mem
    exact step hp p S before act (after ++ post) mem xs well formed coded ok c d v w cover lasts (was hp) from_ cw
  refine ⟨made, kept, fun v hv cv => (begin_ v hv cv).1, fun w hw cw => ?_⟩
  exact number_acts know.laws (fun T u c xs => P → TypedWith T u c xs)
    taken wf kept each begin_ w hw cw

theorem prefix_points (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoEntrySelections src)
    (step : P → TypesStep R src) {p : SPt} {S : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (mem : (p, some S, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : S.WellFormed = true) {a b : ArrivalAt (R.setting src)} {prior out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) S pre a b prior out)
    (start : ∀ v, prior v → CoversUnder (R.setting src) S a v → NumberPoint P S v a) :
    ∃ made, NumberList S made pre ∧
      (∀ v, prior v → CoversUnder (R.setting src) S a v → NumberLasts S v a made) ∧
      ∀ w, out w → CoversUnder (R.setting src) (S.applyAll pre) b w → NumberPoint P (S.applyAll pre) w b := by
  obtain ⟨made, kept, init, here⟩ := prefix_with_names know accepts plain step mem wf taken start
  refine ⟨made, kept, init, fun w hw cw => ?_⟩
  obtain ⟨⟨A, al, _⟩, typed⟩ := here w hw cw
  exact ⟨⟨A, al⟩, fun hp => (typed hp).1⟩

end WithNumbers
end Kernel.DescribeProof.HeldReferences
