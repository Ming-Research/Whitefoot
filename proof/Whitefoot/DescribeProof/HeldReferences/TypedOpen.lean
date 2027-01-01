module

public import Whitefoot.DescribeProof.HeldReferences.Entry
public import Whitefoot.DescribeProof.HeldReferences.TypedRuns
public import Whitefoot.DescribeProof.HeldReferences.WriteTyped

/-!
# Referent types at entry, after waiting and when a root comes into scope

A declaration can bind a reference supplied by an earlier act. Its
referent, like those of old bindings, lies outside the new root.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {made : List String} {A : Place → σ.Ty → Prop} {root ver : String}

/-- The entry nodes give the parameter its target and the type of its
capture. Coverage relates that type to the current referent version. -/
theorem capture_types_of_entry (laws : StateLaws σ) {sig : EntrySig σ} (hf : sig.formed = true)
    (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    (sub : ∀ n ∈ (entryRoots σ sig).nodes, n ∈ S.nodes)
    (known : ∀ e ∈ S.known, e ∈ (entryRoots σ sig).known) :
    ∀ r ver d ty, S.rootVer r = some ver → S.formal? r = some d → S.tyOf ver = some ty →
      S.placesKnown (entryVerName d.parameter) = true ∧
        (S.tyOf (entryVerName d.parameter)).bind σ.referent = some ty := by
  intro r k d ty hv hd ht
  obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (r, k) (mem_of_lookup _ hv)
  dsimp only at agree
  unfold RootAgreement at agree
  rw [hd] at agree
  dsimp only at agree
  obtain ⟨_, _, parts⟩ := Iterations.formalParts_of laws agree
  have entryTy := parts.entryTy.trans (parts.verTy.symm.trans ht)
  obtain ⟨x, t, hp, rfl, rfl⟩ := entry_observed_of_mem hf (known _ (known_of_formal hd))
  obtain ⟨u, ref⟩ := Option.isSome_iff_exists.1 (show (σ.referent t).isSome = true from
    ((params_apart hf).2.2 _ hp).2)
  have param : (⟨entryVerName x, .ver (.value ("&" ++ x)), t⟩ : SNode σ) ∈ S.nodes :=
    sub _ (entryRoots_node_of hf hp (by simp [paramNodes, ref]))
  have base : (⟨entryVerName (referentName x), .ver .base, u⟩ : SNode σ) ∈ S.nodes :=
    sub _ (entryRoots_node_of hf hp (by simp [paramNodes, ref]))
  have val : (⟨"&" ++ x, .val (paramRef σ sig x), t⟩ : SNode σ) ∈ S.nodes :=
    sub _ (entryRoots_node_of hf hp (by simp [paramNodes, ref]))
  have nodup := (wellFormed_iff.1 wf).nodup
  constructor
  · refine (passes_on wf param (.inr (.inl rfl))).2.trans ?_
    have pos : 0 < S.nodes.length := List.length_pos_of_mem val
    have canon : S.canon ("&" ++ x) = "&" ++ x := canon_of_has wf (has_of_mem val)
    have found : S.node? ("&" ++ x) = some ⟨"&" ++ x, .val (paramRef σ sig x), t⟩ :=
      node?_of_mem nodup val
    unfold State.placesKnown
    rw [show S.nodes.length = S.nodes.length - 1 + 1 by omega, State.targetsKnown, canon, found]
    rfl
  · have typeP : S.tyOf (entryVerName x) = some t := tyOf_of_mem nodup param
    change (S.tyOf (entryVerName x)).bind σ.referent = some ty
    rw [typeP]
    exact ref.trans ((tyOf_of_mem nodup base).symm.trans entryTy)

/-- Specialization for uses that also retain the entry binding. -/
theorem formal_types_of_entry (laws : StateLaws σ) {sig : EntrySig σ} (hf : sig.formed = true)
    (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    (sub : ∀ n ∈ (entryRoots σ sig).nodes, n ∈ S.nodes)
    (known : ∀ e ∈ S.known, e ∈ (entryRoots σ sig).known) : FormalTypes S := by
  intro r k d ty hv hd ht _
  exact capture_types_of_entry laws hf wf cover sub known r k d ty hv hd ht

/-- Entry versions with known places are exactly the case for which
the entry arrival gives a typed capture. Reading measures preserves
both the original version and its content. -/
theorem typed_entry (laws : StateLaws σ) {sig : EntrySig σ} (ha : EntryArrival σ sig a)
    (cover : CoversUnder σ (stateAtEntry σ sig).readMeasures a v) :
    TypedAt (stateAtEntry σ sig).readMeasures v a := by
  have like := entry_state laws ha.1
  have initial := entry_cover laws ha.1 like cover
  intro r k p h t ty mem _ _
  rw [like.1.roots] at mem
  obtain ⟨rfl, isVer⟩ := entryRoots_root_mem ha.1 mem
  refine typed_name_move (entryRoots_wellFormed laws ha.1) like.2.wellFormed like.1.adds.nodes
    (v := v) (fun _ _ => rfl) (has_of_isVer isVer) ?_ h t ty
  intro g tr el content typed refers known
  obtain ⟨tx, hp⟩ := entry_known ha.1 mem known
  obtain ⟨q, arg, at_, held, _, _, isRef⟩ := ha.2.2.2.1 r tx true hp
  obtain ⟨_, _, _, _, ref, captured⟩ := isRef rfl
  obtain rfl := Option.some.inj (content.symm.trans (entryRoots_root_content ha v initial hp at_ held))
  have node : (⟨entryVerName r, .ver (.value ("&" ++ r)), tx⟩ : SNode σ) ∈ (entryRoots σ sig).nodes :=
    entryRoots_node_of ha.1 hp (by simp [paramNodes, ref])
  have eq : (entryRoots σ sig).tyOf (entryVerName r) = some tx := entry_tyOf laws ha.1 node
  obtain rfl := Option.some.inj (typed.symm.trans eq)
  obtain rfl := Option.some.inj (refers.symm.trans ref)
  rw [ha.2.1] at captured
  exact EntryArguments.there_of_captured captured

theorem typed_entry_holds {R : Reader} {src : SourceProgram}
    (know : FormalsApart.RunsKnown R src) {p : SPt} {sig : EntrySig (R.setting src)}
    {a : ArrivalAt (R.setting src)} (into : SymCode.into (R.symbolic src) p = .entry sig)
    (arrival : EntryArrival (R.setting src) sig a) :
    HoldsInState R src TypedAt p a (fun _ => True) := by
  intro st state v _ cover
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (FormsProof.state_made know.formed.1 state)
  rw [into] at made
  simp only [transferRule, Option.some.injEq] at made
  subst made
  subst eq
  exact typed_entry know.laws arrival cover

/-- A selected place or each element of a selected run is below
a place whose contents are shared. This includes read-only measures. -/
theorem referent_shared (cover : CoversUnder σ S a v)
    (same : Shared (coverPlaces σ S v a) a.store b.store) {tg : RefTarget} {h : Held} {ty : σ.Ty}
    (at_ : targetAt σ S v a.store tg h ty = true) (noLength : tg.entriesLength = false)
    (there : ReferentThere σ a.store ty h) :
    ReferentThere σ b.store ty h := by
  obtain ⟨p, k, base, parent, hp, hr, _, ht, hb, way⟩ := targetAt_open at_ noLength
  have stand := stand_of cover hp hr ht hb
  refine referent_move there ?_
  intro x mem y old typed
  have held := places_held mem
  have inside : Inside S tg p parent x.1 := by
    cases h with
    | owned => cases held
    | ref q ks =>
      rw [List.mem_singleton.1 held]
      exact way_inside stand way
    | range => exact (way.2.each x.1 held).2
  obtain ⟨z, hz, over⟩ := inside_covered hb inside
  exact ⟨y, (same z (parent_inside cover hr hp hb z hz) x.1 over).trans old, typed⟩

theorem typed_settled {R : Reader} {src : SourceProgram} (know : FormalsApart.RunsKnown R src)
    {s : StrandId} {act : ActId} {ms : List (Machine SourcePt)} {p : SPt}
    {a b : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (trace : R.Traced src s act ms p a inputs)
    (settled : Settles (R.symbolic src) (R.derives src) p inputs a b) (valid : R.ValidFrom src act p a b)
    (took : b.took = a.took) (read : ∃ m prior f, f.readAct = act ∧ b = R.reading src m prior s f)
    (alive : HoldsInState R src (fun st v a => ∃ A, Alive (R.setting src) st v a A) p a inputs)
    (was : HoldsInState R src TypedAt p a inputs) : HoldsInState R src TypedAt p b inputs := by
  intro st state u holds cover r k q h t ty mem at_ still content typed ref known
  obtain ⟨before, same, prior⟩ := settled_from know trace settled valid took read state cover
  obtain ⟨A, al⟩ := alive st state u holds before
  rw [settled.2.1] at at_
  cases own : referentBinding r with
  | some x =>
    rw [al.clean r k t mem (.inr (by rw [own]; rfl)) typed (by rw [ref]; rfl)] at known
    cases known
  | none =>
    have earlier := prior r k q mem own at_ still
    obtain ⟨_, _, target⟩ := al.held r k q mem at_ earlier h t ty content typed ref known
    exact referent_shared (b := b) before same target.at_ target.fixed.noLength
      (was st state u holds before r k q h t ty mem at_ earlier content typed ref known)

theorem Opening.there (op : Opening S a T b root ver) (cover : CoversUnder σ S a v)
    {tg : RefTarget} {h : Held} {ty : σ.Ty} (settled : Settled σ S v a.store A tg h ty)
    (there : ReferentThere σ a.store ty h) : ReferentThere σ b.store ty h := by
  obtain ⟨_, away, agree⟩ := op.off
  refine referent_move there ?_
  intro x mem y old typed
  have off := away_held cover away settled.at_ x.1 (.inr (places_held mem))
  exact ⟨y, by unfold ownedAt; rw [agree _ off]; exact old, typed⟩

theorem typed_open (wf : S.WellFormed = true) (well : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (keeps : KeepsInputs S v w) (cover : CoversUnder σ S a v)
    (al : Alive σ S v a A) (was : TypedAt S v a) (op : Opening S a T b root ver)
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
  exact ⟨op.valid (r, k) before p g at_ held refers still, fun _ _ settled => op.there cover settled⟩

theorem typed_atomic (laws : StateLaws σ) (wf : S.WellFormed = true) {site : String} {ty : σ.Ty}
    (formed : (Act.atomic root ver ty site).formedIn S = true)
    (cover : CoversUnder σ S a v) (lasts : Lasts σ S v a made) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b (.atomic root ver ty site)) (output : ActOutput S (.atomic root ver ty site) v w)
    (coverT : CoversUnder σ (S.perform (.atomic root ver ty site)) b w) :
    TypedWith (S.perform (.atomic root ver ty site)) w b (madeNext S made (.atomic root ver ty site)) := by
  obtain ⟨_, al, _⟩ := lasts
  obtain ⟨adds, well⟩ := perform_addsWF laws (wellFormed_iff.1 wf) _ formed
  obtain ⟨op, unknown⟩ := (alive_atomic laws wf formed cover al taken output coverT).2
  refine ⟨typed_open wf well.wellFormed adds.nodes output.1 cover al was.1 op ?_, fun _ h => nomatch h⟩
  intro _ _ _ _ _ _ known
  rw [unknown] at known
  cases known

theorem typed_declare (laws : StateLaws σ) (wf : S.WellFormed = true) {x y : String}
    (formed : (Act.declare x root y ver).formedIn S = true) (plain : referentBinding root = none)
    (kept : ActKept S made (.declare x root y ver)) (cover : CoversUnder σ S a v)
    (lasts : Lasts σ S v a made) (was : TypedWith S v a made)
    (taken : ActTaken σ S v a b (.declare x root y ver)) (output : ActOutput S (.declare x root y ver) v w)
    (coverT : CoversUnder σ (S.perform (.declare x root y ver)) b w) :
    TypedWith (S.perform (.declare x root y ver)) w b (madeNext S made (.declare x root y ver)) := by
  obtain ⟨_, al, follows⟩ := lasts
  obtain ⟨adds, well⟩ := perform_addsWF laws (wellFormed_iff.1 wf) _ formed
  obtain ⟨op, ty, ht, node⟩ := (alive_declare laws wf formed cover al taken output coverT
    (fun _ typed refers => (follows _ (kept.binds y rfl (by rw [typed]; exact refers))).2)
    (fun t typed refers => (follows _ (kept.binds y rfl (by rw [typed]; exact refers))).1.2 t typed refers) plain).2
  have move : ∀ z ∈ made, TypedName (S.perform (.declare x root y ver)) w b.store z := by
    intro z mem
    refine typed_name_move wf well.wellFormed adds.nodes output.1 (follows z mem).1.1 ?_
    intro h t el content typed ref known
    obtain ⟨_, _, settled⟩ := (follows z mem).2 h t el content typed ref known
    exact op.there cover settled (was.2 z mem h t el content typed ref known)
  refine ⟨typed_open wf well.wellFormed adds.nodes output.1 cover al was.1 op ?_, move⟩
  intro h t el content typed ref known
  obtain rfl := Option.some.inj ((tyOf_of_node? node).symm.trans typed)
  have mem := kept.binds y rfl (by rw [ht, Option.bind_some, ref]; rfl)
  rw [Writes.content_node well w node rfl] at content
  rw [(passes_on well.wellFormed (node?_mem node).1 (.inr (.inl rfl))).2] at known
  exact move _ mem h _ el content ((tyOf_cases wf well.wellFormed adds.nodes (.inl (follows _ mem).1.1)).trans ht) ref known

/-- Fresh inputs for the next act do not change the references already
held, or the values of temporaries from the preceding acts. -/
theorem typed_supply (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    (lasts : Lasts σ S v a made) (was : TypedWith S v a made)
    {batch : List (String × Option Held)} (fresh : ∀ n ∈ S.nodes, batch.lookup n.name = none) :
    Lasts σ S (v.supply batch) a made ∧ TypedWith S (v.supply batch) a made := by
  obtain ⟨A, al, follows⟩ := lasts
  have contents := evalAll_supply v S batch fresh
  have keeps : KeepsInputs S v (v.supply batch) := fun n _ => by rw [contents]
  have move := carried_same wf wf (fun _ h => h) rfl (fun _ => rfl) keeps rfl rfl a A
  refine ⟨⟨A, alive_same wf wf (fun _ h => h) rfl (fun _ => rfl) keeps rfl rfl cover al, ?_⟩, ?_, ?_⟩
  · intro x mem
    obtain ⟨⟨has, there⟩, tracked⟩ := follows x mem
    exact ⟨⟨has, present_move wf wf (fun _ h => h) keeps has there⟩, move.tracked x has (fun _ _ => trivial) tracked⟩
  · unfold TypedAt
    rw [contents]
    exact was.1
  · intro x mem
    unfold TypedName
    rw [contents]
    exact was.2 x mem

theorem typed_step (laws : StateLaws σ)
    (params : ∀ {a v}, CoversUnder σ S a v → FormalTypes S) (act : Act σ) : StepAt TypedWith S act := by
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

end Kernel.DescribeProof.HeldReferences
