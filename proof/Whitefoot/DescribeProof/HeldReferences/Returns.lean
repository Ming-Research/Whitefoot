import Whitefoot.DescribeProof.HeldReferences.CallVersions
import Whitefoot.DescribeProof.HeldReferences.Standing

/-!
# References that survive a call

Only bindings cross the call. Both lists of acts are transfers of the
program, but the second starts with the result name alone. The store
and the valuation for that transfer come from the actual return.
-/

namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Extend

variable {σ : StateSetting} {P : Prop}

/-- The selected target of the old version resolves in the returned
store. Its original witness is available for comparing the paths. -/
def Survives (P : Prop) (S : State σ) (v : SValuation) (a b : ArrivalAt σ)
    (A : Place → σ.Ty → Prop) : Prop :=
  ∀ r ver p h t ty, (r, ver) ∈ S.roots → a.place r = some p →
    σ.refValid a.history p.root = true → σ.refValid b.history p.root = true →
    contentIn (evalAll σ v S) ver = some h → S.tyOf ver = some t → σ.referent t = some ty →
    S.placesKnown ver = true →
    (∃ tg, (S.targetsOf S.nodes.length ver).filter (RefTarget.selected v (evalAll σ v S)) = [tg] ∧
      Settled σ S v a.store A tg h ty ∧ targetAt σ S v b.store tg h ty = true) ∧
    (P → ReferentThere σ b.store ty h) ∧
    ∀ x ∈ heldPlaces h, ∀ d : Place, d.covers x = true → d ≠ x → tagAt b.store d = tagAt a.store d

/-- A binding of the caller that still holds a valid reference was
valid at the end of argument evaluation. -/
def ValidBefore (S : State σ) (a b : ArrivalAt σ) : Prop :=
  ∀ r ver p, (r, ver) ∈ S.roots → referentBinding r = none → a.place r = some p →
    σ.refValid b.history p.root = true → σ.refValid a.history p.root = true

/-- The argument valuation still describes the types of surviving
bindings in the returned store, before changing version names. -/
theorem Survives.typed {S : State σ} {v : SValuation} {a b : ArrivalAt σ} {A : Place → σ.Ty → Prop}
    (kept : Survives P S v a b A) (al : Alive σ S v a A) (place : b.place = a.place)
    (prior : ValidBefore S a b) (hp : P) : TypedAt S v b := by
  intro r ver p g t ty mem at_ valid content typed ref known
  rw [place] at at_
  cases own : referentBinding r with
  | some x =>
    rw [al.clean r ver t mem (.inr (by rw [own]; rfl)) typed (by rw [ref]; rfl)] at known
    cases known
  | none =>
    have before := prior r ver p mem own at_ valid
    exact (kept r ver p g t ty mem at_ before valid content typed ref known).2.1 hp

/-- A call's new versions cannot provide a known target. Every binding
that needs a referent type therefore has its old name and content. -/
theorem typed_call (laws : StateLaws σ) {S : State σ} {info : CallInfo σ} {v w : SValuation}
    {b : ArrivalAt σ} (wf : S.WellFormed = true) (formed : info.formedIn S = true)
    (inputs : KeepsInputs S v w) (was : TypedAt S v b) :
    TypedAt (callContinuation σ S info) w b := by
  have more := callContinuation_wf laws (wellFormed_iff.1 wf) formed
  intro r x p h t ty mem at_ valid content typed ref known
  rcases call_root_version laws wf formed mem with old | ⟨_, unknown, _⟩
  · have name : TypedName S v b.store x := fun g tr el => was r x p g tr el old at_ valid
    exact typed_name_move wf more.2.wellFormed more.1.nodes inputs (has_of_isVer (Growing.wf_rootVer wf _ old))
      name h t ty content typed ref known
  rw [unknown] at known
  cases known

/-- The choice of a witness for the returned store uses only targets
and tags. It is independent of the proof of referent types. -/
theorem Survives.selection {S : State σ} {v : SValuation} {a b : ArrivalAt σ} {A : Place → σ.Ty → Prop}
    (kept : Survives P S v a b A) : Survives False S v a b A := by
  intro r ver p h t ty mem at_ before still content typed ref known
  obtain ⟨target, _, tags⟩ := kept r ver p h t ty mem at_ before still content typed ref known
  exact ⟨target, False.elim, tags⟩

/-- Calls with no reference arguments preserve the caller's places.
The return may nevertheless have a different history. -/
theorem resume_values (laws : StateLaws σ) {S : State σ} {info : CallInfo σ} {v w : SValuation}
    {a b : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {A : Place → σ.Ty → Prop} (wf : S.WellFormed = true) (formed : info.formedIn S = true)
    (refs : info.refs = []) (back : CallReturned σ S info v a b params result)
    (cover : CoversUnder σ S a v) (al : Alive σ S v a A)
    (valid : ValidBefore S a b) (inputs : KeepsInputs S v w)
    (after : CoversUnder σ (callContinuation σ S info) b w) :
    Alive σ (callContinuation σ S info) w b A := by
  have quiet := callContinuation_quiet laws (wellFormed_iff.1 wf) formed
  rw [callValued_values refs] at quiet
  have well := quiet.2.wellFormed
  obtain ⟨⟨entry, place, took, _⟩, _, unchanged, _⟩ := back
  have old := alive_same wf well quiet.1.adds.nodes quiet.1.roots quiet.1.formal? inputs
    (after.1.trans (took.trans cover.1.symm)) (after.2.1.trans (place.trans cover.2.1.symm)) cover al
  refine alive_settled after entry place (shared_of_get ?_) ?_ old
  · intro y _
    exact (unchanged y (by rw [InPlaceCalls.writes_none refs]; intro x hx; cases hx)).symm
  · intro r ver p mem
    rw [quiet.1.roots] at mem
    exact valid r ver p mem

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {env : Env} {start : EntryStart}

theorem survives_call (ways : KeepsWays R src env start m prior)
    {s : StrandId} {act : ActId} {p q : SPt} {a b a1 a2 : ArrivalAt (R.setting src)}
    {inputs args out : SValuation → Prop} (trace : R.Traced src s act (m :: prior) p a inputs)
    (back : SymReturn (R.symbolic src) (R.derives src) p a inputs a1 args a2 q b out)
    (ended : R.CallEnded src s act (m :: prior) p q a a1 args a2)
    {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {S : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post) (state : R.stateAt src p = some S)
    {v : SValuation} (hv : args v) (cv : CoversUnder (R.setting src) (S.applyAll pre) a1 v)
    (point : AtPoint P (S.applyAll pre) v a1) :
    ∃ A, Alive (R.setting src) (S.applyAll pre) v a1 A ∧ Survives P (S.applyAll pre) v a1 a2 A := by
  obtain ⟨⟨A, al⟩, typed⟩ := point
  refine ⟨A, al, ?_⟩
  intro r ver x g t ty root place valid still content type ref known
  obtain ⟨target, there, tags⟩ := ways.returns s act p q a a1 a2 b inputs args out trace back ended
    pre info post S into state v hv cv r ver x g root place valid still content
  obtain ⟨tg, one, settled⟩ := al.held r ver x root place valid g t ty content type ref known
  have mem := List.mem_filter.1 (show tg ∈ ((S.applyAll pre).targetsOf (S.applyAll pre).nodes.length ver).filter
    (RefTarget.selected v (evalAll (R.setting src) v (S.applyAll pre))) by rw [one]; exact List.mem_cons_self)
  exact ⟨⟨tg, one, settled, target tg mem.1 mem.2 ty settled.at_⟩,
    fun hp => there t ty type ref (typed hp r ver x g t ty root place valid content type ref known), tags⟩

theorem continuation_listed {p q : SPt} {pre post : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {S : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post) (state : R.stateAt src p = some S) :
    (p, some (callContinuation (R.setting src) (S.applyAll pre) info), post) ∈
      (R.symbolic src).transfers (R.derives src) := by
  have mem := HeaderCounters.into_mem into (by intro is; cases is)
  have found : (statesOf (R.symbolic src) (R.derives src)).lookup p = some S := state
  unfold SrcCode.transfers
  dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, mem, ?_⟩))
  dsimp only
  rw [found]
  exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Validity goes back to argument evaluation at this call site. -/
def ReturningValidity (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) : Prop :=
  ∀ s act p q a a1 args a2, R.CallEnded src s act ms p q a a1 args a2 →
    ∀ pre info post S, SymCode.into (R.symbolic src) q = .continuation p pre info post →
    R.stateAt src p = some S → ∀ inputs, R.Traced src s act ms p a inputs →
    ActsTaken (R.setting src) S pre a a1 inputs args →
    ∀ v, args v → CoversUnder (R.setting src) (S.applyAll pre) a1 v → ValidBefore (S.applyAll pre) a1 a2

/-- The part between the two transfers. The continuation can change
versions of written roots, so its bindings are judged in the new state. -/
def ResumeReferences (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) : Prop :=
  ∀ s act p q a a1 args a2, R.CallEnded src s act ms p q a a1 args a2 →
    ∀ pre info post S, SymCode.into (R.symbolic src) q = .continuation p pre info post →
    R.stateAt src p = some S → ∀ inputs, R.Traced src s act ms p a inputs →
    ActsTaken (R.setting src) S pre a a1 inputs args →
    let T := S.applyAll pre
    info.refs ≠ [] → ValidBefore T a1 a2 →
    ∀ params result v w A, args v → CallReturned (R.setting src) T info v a1 a2 params result →
    ReturnArgs (R.setting src) T info v params → ResultEntry (R.setting src) info result →
    CoversUnder (R.setting src) T a1 v → Alive (R.setting src) T v a1 A → Survives False T v a1 a2 A →
    KeepsInputs T v w → FromCall T info a1 a2 result.held args w →
    CoversUnder (R.setting src) (callContinuation (R.setting src) T info) a2 w →
    ∃ B, Alive (R.setting src) (callContinuation (R.setting src) T info) w a2 B

theorem return_points (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (ways : KeepsWays R src env start m prior) (types : P → TypesStep R src)
    (validity : ReturningValidity R src (m :: prior))
    (resume : ResumeReferences R src (m :: prior)) : ReturnPoints R src (m :: prior) P := by
  intro s act p q a b a1 a2 inputs args out trace back ended ih T state w hw cw
  have laws := know.laws
  have actual := back
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made know.formed.1 state)
  have formed := FormalsApart.formed_nexts know.formed state
  subst eq
  cases back with
  | mk _ _ pre post info S _ _ _ _ _ _ _ params result into at_ taken returned entry _ _ rest =>
    rw [into] at made formed
    simp only [transferRule, at_, Option.map_some, Option.some.injEq] at made
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
    subst made
    obtain ⟨⟨ok, call⟩, after⟩ := formed
    have wf := know.states p S at_
    have grown := (Identities.acts_ok laws pre S wf ok).2
    have called := ((transfersExtend _ (R.derives src) laws).2.2.2.2.1 _ info grown call).2
    have well := (Identities.acts_ok laws post _ called after).2
    have more := readMeasures_more laws (wellFormed_iff.1 well)
    have before := FormsProof.covers_down laws well cw
    refine AtPoint.quiet well more.wf.wellFormed more.quiet (fun _ _ => rfl) before cw
      (transfer_points know accepts types (continuation_listed into at_) called rest ?_ w hw before)
    intro u hu cu
    obtain ⟨v, hv, cv, keeps⟩ := hu.1
    have startAt := transfer_points know accepts types (call_transfer know accepts into at_).1 wf taken
      (ih S at_) v hv cv
    obtain ⟨A, al, kept⟩ := survives_call ways trace actual ended into at_ hv cv startAt
    obtain ⟨callBack, given⟩ := returned v hv cv
    have valid := validity s act p q a a1 args a2 ended pre info post S into at_ inputs trace taken v hv cv
    refine ⟨?_, fun hp => typed_call laws grown call keeps (kept.typed al callBack.1.2.1 valid hp)⟩
    by_cases refs : info.refs = []
    · exact ⟨A, resume_values laws grown call refs callBack cv al valid keeps cu⟩
    exact resume s act p q a a1 args a2 ended pre info post S into at_ inputs trace taken refs valid
      params result v u A hv callBack given entry cv al kept.selection keeps hu cu

end Kernel.DescribeProof.HeldReferences
