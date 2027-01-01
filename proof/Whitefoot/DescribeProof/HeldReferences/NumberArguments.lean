module

public import Whitefoot.DescribeProof.HeldReferences.NumberQuiet
public import Whitefoot.DescribeProof.HeldReferences.Returns

/-! # A call can write only through an ordinary target -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Extend StateProof.Growing

variable {σ : StateSetting} {S : State σ} {info : CallInfo σ} {ref : String} {row : RowRegion}

theorem call_writable (formed : info.formedIn S = true) (mem : (ref, row) ∈ callWrites σ info S.canon)
    {tg : RefTarget} (listed : tg ∈ S.targetsOf S.nodes.length ref) : tg.entriesLength = false := by
  obtain ⟨w, hw, actual⟩ := List.mem_filterMap.mp mem
  unfold CallInfo.formedIn at formed
  have h := (Bool.and_eq_true_iff.mp formed).1
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, each⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  have ok := List.all_eq_true.mp each w hw
  rw [actual] at ok
  simp only [Option.any_some, Bool.and_eq_true] at ok
  obtain ⟨_, _, valid⟩ := (Option.any_eq_true _ _).mp ok.2
  have write := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 tg listed)).1
  exact writable_ordinary (RefTarget.written_writable write)

theorem number_written_argument {v : SValuation} {a b : ArrivalAt σ}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {A : Place → σ.Ty → Prop} {arg : Held} {t ty : σ.Ty}
    (formed : info.formedIn S = true) (back : CallReturned σ S info v a b params result)
    (mem : (ref, row) ∈ callWrites σ info S.canon)
    (tracked : TracksEither S v a.store A ref) (content : contentIn (evalAll σ v S) ref = some arg)
    (typed : S.tyOf ref = some t) (refers : σ.referent t = some ty) (known : S.placesKnown ref = true)
    (canon : S.canon ref = ref) :
    ∃ tg qs, (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [tg] ∧
      Settled σ S v a.store A tg arg ty ∧ rowPlaces σ S v a.store ref tg row = some qs ∧
      ∀ d ∈ qs, ∀ x ∈ arg.typedPlaces ty, A x.1 x.2 := by
  refine written_argument back mem (tracked.ordinary ?_) content typed refers known canon
  intro tg one
  exact call_writable formed mem (List.mem_filter.mp (show tg ∈
    (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) by
      rw [one]; exact List.mem_cons_self)).1

variable {R : Reader} {src : SourceProgram}

theorem number_transfer_tracked (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (noEntries : R.NoEntrySelections src)
    {p : SPt} {S : State (R.setting src)} {pre post : List (Act (R.setting src))}
    {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (mem : (p, some S, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : S.WellFormed = true) (taken : ActsTaken (R.setting src) S pre a b inputs out)
    (step : ∀ before act after, pre = before ++ act :: after → NumberAct (S.applyAll before) act)
    (start : ∀ v, inputs v → CoversUnder (R.setting src) S a v → ∃ A, AliveNumbers S v a A)
    {w : SValuation} (holds : out w) (cover : CoversUnder (R.setting src) (S.applyAll pre) b w) :
    let T := S.applyAll pre
    ∃ A, AliveNumbers T w b A ∧
      ∀ ref, (heldReferenceValid T b w ref = true ∧ T.holdersOf ref ≠ [] ∨
        T.canon ref ∈ madeAfter S [] pre ∨
        (∃ h, savedAfter S (fun _ _ _ => False) pre w (T.canon ref) h ∧
          contentIn (evalAll (R.setting src) w T) (T.canon ref) = some h)) →
        TracksEither T w b.store A (T.canon ref) := by
  obtain ⟨made, kept, _, init⟩ := number_transfer know accepts noEntries mem
  have lasts : ∀ v, inputs v → CoversUnder (R.setting src) S a v → NumberLasts S v a made := by
    intro v hv cov
    obtain ⟨A, al⟩ := start v hv cov
    exact init v a A al
  have ok := (actsKept_append (xs := pre) kept).1
  obtain ⟨⟨A, al, follows, extra⟩, _⟩ := numbers_carry know.laws (fun _ _ _ _ => True) taken wf ok step
    (by intro _ _ _ _; unfold NumberStepAt; intros; trivial) (fun _ _ _ => False) (fun v hv cv => by
      obtain ⟨A, al, follows⟩ := lasts v hv cv
      exact ⟨⟨A, al, follows, fun _ _ no => no.elim⟩, trivial⟩) w holds cover
  refine ⟨A, al, ?_⟩
  intro ref source
  rcases source with ⟨valid, held⟩ | madeHere | ⟨h, saved, content⟩
  · exact numbers_ref know.laws (kept_wf know.laws wf ok) cover al valid held
  · exact (follows _ (madeAfter_mono pre S (List.nil_subset made) madeHere)).2
  exact (extra _ h saved content).2

theorem number_call_arguments (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (noEntries : R.NoEntrySelections src)
    {p q : SPt} {pre post : List (Act (R.setting src))} {S : State (R.setting src)}
    {info : CallInfo (R.setting src)} {a b c : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop}
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post) (state : R.stateAt src p = some S)
    (taken : ActsTaken (R.setting src) S pre a b inputs args)
    (step : ∀ before act after, pre = before ++ act :: after → NumberAct (S.applyAll before) act)
    (here : ∀ u, inputs u → CoversUnder (R.setting src) S a u → ∃ A, AliveNumbers S u a A)
    {v : SValuation} (holds : args v) (cover : CoversUnder (R.setting src) (S.applyAll pre) b v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (back : CallReturned (R.setting src) (S.applyAll pre) info v b c params result) :
    let T := S.applyAll pre
    ∃ A, AliveNumbers T v b A ∧
      ∀ ref row h t ty, (T.canon ref, row) ∈ callWrites (R.setting src) info T.canon →
        ArgumentSource S pre b v ref h → contentIn (evalAll (R.setting src) v T) (T.canon ref) = some h →
        T.tyOf (T.canon ref) = some t → (R.setting src).referent t = some ty →
        T.placesKnown (T.canon ref) = true →
        ∃ tg qs, (T.targetsOf T.nodes.length (T.canon ref)).filter
            (RefTarget.selected v (evalAll (R.setting src) v T)) = [tg] ∧
          Settled (R.setting src) T v b.store A tg h ty ∧
          rowPlaces (R.setting src) T v b.store (T.canon ref) tg row = some qs ∧
          ∀ d ∈ qs, ∀ x ∈ h.typedPlaces ty, A x.1 x.2 := by
  have listed := (call_transfer accepts know.reads into state).1
  have wf := know.states p S state
  obtain ⟨A, al, tracked⟩ := number_transfer_tracked know accepts noEntries (p := p) (pre := pre) (post := [])
    (by rw [List.append_nil]; exact listed) wf taken step here holds cover
  refine ⟨A, al, ?_⟩
  intro ref row h t ty mem source content typed refers known
  refine number_written_argument (call_transfer accepts know.reads into state).2.2 back mem (tracked ref ?_) content typed refers known
    (canon_of_has (call_continues know accepts into state).2.2.1 (has_of_tyOf typed))
  rcases source with held | made | ⟨before, act, since, eq, gives, old, new, operands, spare⟩
  · exact .inl held
  · exact .inr (.inl made)
  refine .inr (.inr ⟨h, ?_, content⟩)
  subst pre
  obtain ⟨_, ok, _⟩ := number_transfer know accepts noEntries listed
  exact saved_argument know.laws (before := before) (since := since) (act := act) wf ok gives old new operands
    (fun r ver x hx place => spare r ver x hx (by rw [← cover.2.1]; exact place))

theorem number_call_written (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (noEntries : R.NoEntrySelections src)
    {p q : SPt} {pre post : List (Act (R.setting src))} {S : State (R.setting src)}
    {info : CallInfo (R.setting src)} {a b c : ArrivalAt (R.setting src)} {inputs args : SValuation → Prop}
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post) (state : R.stateAt src p = some S)
    (taken : ActsTaken (R.setting src) S pre a b inputs args)
    (step : ∀ before act after, pre = before ++ act :: after → NumberAct (S.applyAll before) act)
    (here : ∀ u, inputs u → CoversUnder (R.setting src) S a u → ∃ A, AliveNumbers S u a A)
    {v : SValuation} (holds : args v) (cover : CoversUnder (R.setting src) (S.applyAll pre) b v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (back : CallReturned (R.setting src) (S.applyAll pre) info v b c params result)
    (sources : ∀ ref row h, (ref, row) ∈ callWrites (R.setting src) info (S.applyAll pre).canon →
      contentIn (evalAll (R.setting src) v (S.applyAll pre)) ref = some h →
      (∃ tg ∈ ((S.applyAll pre).targetsOf (S.applyAll pre).nodes.length ref).filter
          (RefTarget.selected v (evalAll (R.setting src) v (S.applyAll pre))),
        ∃ qs, rowPlaces (R.setting src) (S.applyAll pre) v b.store ref tg row = some qs ∧ qs ≠ []) →
      ArgumentSource S pre b v ref h) :
    ∃ A, AliveNumbers (S.applyAll pre) v b A ∧
      ∀ arg t rty, (R.setting src).referent t = some rty →
        ∀ d, WaysKept.WritesPlace (R.setting src) (S.applyAll pre) info v b.store arg t d →
        ∀ x tx, (x, tx) ∈ arg.typedPlaces rty → A x tx := by
  obtain ⟨A, al, each⟩ := number_call_arguments know accepts noEntries into state taken step here holds cover back
  have wf := (call_continues know accepts into state).2.2.1
  have formed := (call_transfer accepts know.reads into state).2.2
  refine ⟨A, al, ?_⟩
  rintro arg t rty refers d ⟨ref, row, mem, content, typed, tg, chosen, qs, places, hd⟩ x tx hx
  obtain ⟨canon, known⟩ := written_known wf formed mem
  have source := sources ref row arg mem content ⟨tg, chosen, qs, places, List.ne_nil_of_mem hd⟩
  obtain ⟨other, ps, one, _, found, all⟩ := each ref row arg t rty (by rw [canon]; exact mem) source
    (by rw [canon]; exact content) (by rw [canon]; exact typed) refers (by rw [canon]; exact known)
  rw [canon] at one found
  rw [one] at chosen
  obtain rfl := List.mem_singleton.mp chosen
  obtain rfl := Option.some.inj (places.symm.trans found)
  exact all d hd (x, tx) hx

end Kernel.DescribeProof.HeldReferences
