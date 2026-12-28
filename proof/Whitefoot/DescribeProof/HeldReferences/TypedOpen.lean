import Whitefoot.DescribeProof.HeldReferences.TypedRuns

/-!
# Typing when a new root comes into scope

A declaration can bind a reference supplied by an earlier act. Its
referent, like those of old bindings, lies outside the new root.
-/

namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {S T : State σ} {v w : SValuation} {a b : ArrivalAt σ}
  {made : List String} {A : Place → σ.Ty → Prop} {root ver : String}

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
    (fun _ typed refers => (follows _ (kept.binds y rfl (by rw [typed]; exact refers))).2) plain).2
  have move : ∀ z ∈ made, TypedName (S.perform (.declare x root y ver)) w b.store z := by
    intro z mem
    refine typed_name_move wf well.wellFormed adds.nodes output.1 (follows z mem).1 ?_
    intro h t el content typed ref known
    obtain ⟨_, _, settled⟩ := (follows z mem).2 h t el content typed ref known
    exact op.there cover settled (was.2 z mem h t el content typed ref known)
  refine ⟨typed_open wf well.wellFormed adds.nodes output.1 cover al was.1 op ?_, move⟩
  intro h t el content typed ref known
  obtain rfl := Option.some.inj ((tyOf_of_node? node).symm.trans typed)
  have mem := kept.binds y rfl (by rw [ht, Option.bind_some, ref]; rfl)
  rw [Writes.content_node well w node rfl] at content
  rw [(passes_on well.wellFormed (node?_mem node).1 (.inr (.inl rfl))).2] at known
  exact move _ mem h _ el content ((tyOf_cases wf well.wellFormed adds.nodes (.inl (follows _ mem).1)).trans ht) ref known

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
    obtain ⟨has, tracked⟩ := follows x mem
    exact ⟨has, move.tracked x has (fun _ _ => trivial) tracked⟩
  · unfold TypedAt
    rw [contents]
    exact was.1
  · intro x mem
    unfold TypedName
    rw [contents]
    exact was.2 x mem

/-- For writes the act changes the store and may end older references. -/
def TypesWrite (S : State σ) (act : Act σ) : Prop :=
  ∀ made, S.WellFormed = true → act.formedIn S = true → Coded S act → ActKept S made act →
    ∀ a b v w, CoversUnder σ S a v → Lasts σ S v a made → TypedWith S v a made →
      ActTaken σ S v a b act → ActOutput S act v w → CoversUnder σ (S.perform act) b w →
      TypedWith (S.perform act) w b (madeNext S made act)

theorem typed_step (laws : StateLaws σ) (params : FormalTypes S) (act : Act σ)
    (writes : match act with
      | .write .. | .through .. => TypesWrite S act
      | _ => True) : StepAt TypedWith S act := by
  intro made wf formed coded kept a b v w cover lasts was from_ coverT
  obtain ⟨u, batch, eq, _, fresh, taken, output⟩ := from_
  change u = v at eq
  subst u
  obtain ⟨lasts', was'⟩ := typed_supply wf cover lasts was fresh
  have cv := coversUnder_supply batch fresh cover
  cases act with
  | constant => exact False.elim coded
  | write | through => exact writes made wf formed coded kept a b _ w cv lasts' was' taken output coverT
  | declare => exact typed_declare laws wf formed coded kept cv lasts' was' taken output coverT
  | atomic => exact typed_atomic laws wf formed cv lasts' was' taken output coverT
  | leave => exact typed_leave laws wf formed cv lasts' was' taken output
  | _ => exact typed_quiet_act laws wf params formed rfl kept cv lasts' was' taken output coverT

end Kernel.DescribeProof.HeldReferences
