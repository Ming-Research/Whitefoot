module

public import Whitefoot.DescribeProof.HeldReferences.NumberTyped

/-! # Referent types at the next act -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences.WithNumbers

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs ReferencesSelect

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {made : List String} {A : Place → σ.Ty → Prop} {root ver : String}

theorem opened (op : Opening S a T b root ver) (cover : CoversUnder σ S a v)
    {tg : RefTarget} {h : Held} {ty : σ.Ty} (hit : targetAt σ S v a.store tg h ty = true)
    (there : ReferentThere σ a.store ty h) : ReferentThere σ b.store ty h := by
  obtain ⟨_, away, agree⟩ := op.off
  refine referent_move there ?_
  intro x mem y old typed
  have off := away_held cover away hit x.1 (.inr (places_held mem))
  exact ⟨y, by unfold ownedAt; rw [agree _ off]; exact old, typed⟩

theorem typed_quiet_act (laws : StateLaws σ) (wf : S.WellFormed = true) (params : FormalTypes S)
    {act : Act σ} (formed : act.formedIn S = true) (coded : NumberCode S act) (quiet : act.quiet = true)
    (kept : ActKept S made act) (cover : CoversUnder σ S a v) (lasts : NumberLasts S v a made) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b act) (output : ActOutput S act v w)
    (coverT : CoversUnder σ (S.perform act) b w) :
    TypedWith (S.perform act) w b (madeNext S made act) := by
  cases act with
  | read => exact typed_read laws wf formed cover lasts was taken output
  | form => exact typed_form laws wf params formed cover lasts was taken output coverT
  | refPart => exact typed_refPart laws wf formed kept cover lasts was taken output coverT
  | slice => exact typed_slice laws wf formed lasts was taken output
  | formRange => exact typed_formRange laws wf formed lasts was taken output
  | entries name len map set t e =>
    have ok := formed
    simp only [Act.formedIn, Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := ok
    obtain ⟨_, _, _, _, _, _, refers, _, _, _, _, _, captured, own, _⟩ := mapEntriesAt_parts taken.2.2
    have node : (S.perform (.entries name len map set t e)).node? name = some ⟨name, .val (.ref
        ((S.targetsOf S.nodes.length map).filterMap (S.entriesTarget (S.canon map) (S.canon set)))), t⟩ :=
      RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
    refine typed_run laws wf formed rfl lasts was taken output rfl node ?_ own refers
      (EntryArguments.there_of_captured captured)
    intro tg mem
    obtain ⟨_, _, eq⟩ := List.mem_filterMap.1 mem
    unfold State.entriesTarget at eq
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eq
    rfl
  | _ =>
    refine typed_quiet laws wf formed quiet lasts was taken output ?_
    intro _ eq
    cases eq

theorem typed_open (laws : StateLaws σ) (wf : S.WellFormed = true) (well : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S v w) (cover : CoversUnder σ S a v)
    (al : AliveNumbers S v a A) (was : TypedAt S v a) (op : Opening S a T b root ver)
    (fresh : TypedName T w b.store ver) : TypedAt T w b := by
  intro r k p h t ty mem at_ valid
  rw [op.roots] at mem
  rcases List.mem_cons.1 mem with eq | old
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact fresh h t ty
  obtain ⟨before, ne⟩ := List.mem_filter.1 old
  rw [op.places r (by simpa using ne)] at at_
  refine typed_old wf well sub keeps cover al was before at_ valid ?_ h t ty
  intro _ g held refers still
  refine ⟨op.valid (r, k) before p g at_ held refers still, fun _ _ content typed ref known track => ?_⟩
  obtain ⟨_, _, hit⟩ := (track.selected laws content typed ref known).1
  exact opened op cover hit

theorem typed_atomic (laws : StateLaws σ) (wf : S.WellFormed = true) {site : String} {ty : σ.Ty}
    (formed : (Act.atomic root ver ty site).formedIn S = true)
    (cover : CoversUnder σ S a v) (lasts : NumberLasts S v a made) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b (.atomic root ver ty site)) (output : ActOutput S (.atomic root ver ty site) v w)
    (coverT : CoversUnder σ (S.perform (.atomic root ver ty site)) b w) :
    TypedWith (S.perform (.atomic root ver ty site)) w b (madeNext S made (.atomic root ver ty site)) := by
  obtain ⟨_, al, _⟩ := lasts
  obtain ⟨adds, well⟩ := perform_addsWF laws (wellFormed_iff.1 wf) _ formed
  obtain ⟨op, unknown⟩ := (aliveWith_atomic (opening_numbers laws) laws wf formed cover al taken output coverT).2
  refine ⟨typed_open laws wf well.wellFormed adds.nodes output.1 cover al was.1 op ?_, fun _ h => nomatch h⟩
  intro _ _ _ _ _ _ known
  rw [unknown] at known
  cases known

theorem typed_declare (laws : StateLaws σ) (wf : S.WellFormed = true) {x y : String}
    (formed : (Act.declare x root y ver).formedIn S = true) (plain : referentBinding root = none)
    (kept : ActKept S made (.declare x root y ver)) (cover : CoversUnder σ S a v)
    (lasts : NumberLasts S v a made) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b (.declare x root y ver)) (output : ActOutput S (.declare x root y ver) v w)
    (coverT : CoversUnder σ (S.perform (.declare x root y ver)) b w) :
    TypedWith (S.perform (.declare x root y ver)) w b (madeNext S made (.declare x root y ver)) := by
  obtain ⟨_, al, follows⟩ := lasts
  obtain ⟨adds, well⟩ := perform_addsWF laws (wellFormed_iff.1 wf) _ formed
  obtain ⟨op, ty, ht, node⟩ := (aliveWith_declare (opening_numbers laws) laws wf formed cover al taken output coverT
    (fun _ typed refers => (follows _ (kept.binds y rfl (by rw [typed]; exact refers))).2)
    (fun t typed refers => (follows _ (kept.binds y rfl (by rw [typed]; exact refers))).1.2 t typed refers) plain).2
  have move : ∀ z ∈ made, TypedName (S.perform (.declare x root y ver)) w b.store z := by
    intro z mem
    refine typed_name_move wf well.wellFormed adds.nodes output.1 (follows z mem).1.1 ?_
    intro h t el content typed ref known
    obtain ⟨_, _, hit⟩ := ((follows z mem).2.selected laws content typed ref known).1
    exact opened op cover hit (was.2 z mem h t el content typed ref known)
  refine ⟨typed_open laws wf well.wellFormed adds.nodes output.1 cover al was.1 op ?_, move⟩
  intro h t el content typed ref known
  obtain rfl := Option.some.inj ((tyOf_of_node? node).symm.trans typed)
  have mem := kept.binds y rfl (by rw [ht, Option.bind_some, ref]; rfl)
  rw [Writes.content_node well w node rfl] at content
  rw [(passes_on well.wellFormed (node?_mem node).1 (.inr (.inl rfl))).2] at known
  exact move _ mem h _ el content ((tyOf_cases wf well.wellFormed adds.nodes (.inl (follows _ mem).1.1)).trans ht) ref known

/-- Fresh inputs for the next act do not change the references already
held, or the values of temporaries from the preceding acts. -/
theorem typed_supply (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    (lasts : NumberLasts S v a made) (was : TypedWith S v a made)
    {batch : List (String × Option Held)} (fresh : ∀ n ∈ S.nodes, batch.lookup n.name = none) :
    NumberLasts S (v.supply batch) a made ∧ TypedWith S (v.supply batch) a made := by
  obtain ⟨A, al, follows⟩ := lasts
  have contents := evalAll_supply v S batch fresh
  have keeps : KeepsInputs S v (v.supply batch) := fun n _ => by rw [contents]
  have move : ∀ x, S.has x = true → TracksEither S v a.store A x → TracksEither S (v.supply batch) a.store A x :=
    fun _ has was => was.same (a := a) wf wf (fun _ h => h) rfl (fun _ => rfl) keeps rfl rfl has
  refine ⟨⟨A, aliveWith_same wf wf (fun _ h => h) rfl (fun _ => rfl) keeps rfl rfl cover al (fun _ => Inactive.either) move, ?_⟩, ?_, ?_⟩
  · intro x mem
    obtain ⟨⟨has, there⟩, tracked⟩ := follows x mem
    exact ⟨⟨has, present_move wf wf (fun _ h => h) keeps has there⟩, move x has tracked⟩
  · unfold TypedAt
    rw [contents]
    exact was.1
  · intro x mem
    unfold TypedName
    rw [contents]
    exact was.2 x mem

theorem typed_step (laws : StateLaws σ)
    (params : ∀ {a v}, CoversUnder σ S a v → FormalTypes S) (act : Act σ) : NumberStepAt TypedWith S act := by
  intro made wf formed coded kept a b v w cover lasts was from_ coverT
  obtain ⟨u, batch, eq, _, fresh, taken, output⟩ := from_
  change u = v at eq
  subst u
  obtain ⟨lasts', was'⟩ := typed_supply wf cover lasts was fresh
  have cv := coversUnder_supply batch fresh cover
  cases act with
  | constant => exact typed_constant laws wf formed lasts' was' taken output
  | write => exact write_typed laws wf (params cv) formed coded kept cv lasts' was' taken output
  | through => exact through_typed laws wf formed coded cv lasts' was' taken output
  | declare => exact typed_declare laws wf formed coded kept cv lasts' was' taken output coverT
  | atomic => exact typed_atomic laws wf formed cv lasts' was' taken output coverT
  | leave => exact typed_leave laws wf formed cv lasts' was' taken output
  | _ => exact typed_quiet_act laws wf (params cv) formed coded rfl kept cv lasts' was' taken output coverT


def TypesStep (R : Reader) (src : SourceProgram) : Prop :=
  ∀ p S pre act post, (p, some S, pre ++ act :: post) ∈ (R.symbolic src).transfers (R.derives src) →
    NumberStepAt TypedWith (S.applyAll pre) act

theorem typed_steps {R : Reader} {src : SourceProgram} (know : FormalsApart.RunsKnown R src)
    (accepts : R.Accepts src) : TypesStep R src := by
  intro p S pre act post mem
  have h := transfer_entry know accepts (pre := pre) mem
  exact typed_step know.laws (fun cover => h.params know.laws cover) act

end Kernel.DescribeProof.HeldReferences.WithNumbers
