import Whitefoot.DescribeProof.SavedPlaces.Acts

/-!
# Reading a reference and taking its parts [REF-1]

A read can produce a new node or an alias. In either case the whole
binding supplies both the held value and the list of targets. A later
part can use that name even when no binding holds it.
-/

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend HeldReferences

variable {σ : StateSetting} {S : State σ} {a b : ArrivalAt σ} {v w : SValuation}
  {made : List String} {act : Act σ}

theorem NamedWith.divided (laws : StateLaws σ) (wf : S.WellFormed = true)
    (kept : ActKept S made act) (lasts : Lasts σ S v a made) (was : NamedWith S v a made)
    {ref : String} (source : act.divides? = some ref) (valid : referenceValid S a v ref = true) :
    NamedValue S v a (S.canon ref) := by
  intro known refer
  rcases kept.divides ref source refer with held | mem
  · obtain ⟨_, al, _⟩ := lasts
    exact was.1.held laws wf al (referenceValid_held valid held) held known refer
  · exact was.2 _ mem known refer

theorem NamedWith.read (laws : StateLaws σ) (wf : S.WellFormed = true)
    {name root : String} {path : SPath} (formed : (Act.read name root path : Act σ).formedIn S = true)
    (cover : CoversUnder σ S a v) (lasts : Lasts σ S v a made) (was : NamedWith S v a made)
    (taken : ActTaken σ S v a b (.read name root path)) (output : ActOutput S (.read name root path) v w)
    (after : CoversUnder σ (S.perform (.read name root path)) b w) :
    NamedWith (S.perform (.read name root path)) w b (madeNext S made (.read name root path)) := by
  have same := quiet_same (by rfl) taken
  subst b
  refine was.quiet laws wf formed rfl cover lasts taken output after ?_
  intro x hx
  obtain rfl : name = x := Option.some.inj hx
  obtain ⟨_, al, _⟩ := lasts
  obtain ⟨has, origin⟩ := read_origin laws wf formed cover al taken output
  intro known refer t one g content
  obtain ⟨ty, some_⟩ := Option.isSome_iff_exists.1 refer
  obtain ⟨tr, typed, refers⟩ := Option.bind_eq_some_iff.1 some_
  obtain ⟨ver, p, hr, pos, live, value, typeV, knownV, targets⟩ :=
    origin g tr ty content typed refers known
  obtain ⟨formal, _⟩ := version_held cover al hr typeV refers knownV value
  have mem := mem_of_lookup _ hr
  have held := (ordinary_held cover mem formal pos).1.trans value
  obtain ⟨q, well⟩ := perform_quiet laws (wellFormed_iff.1 wf) _ formed rfl
  have hv := has_of_isVer (wf_rootVer wf (root, ver) mem)
  have ht := has_of_sub q.adds.nodes hv
  have type := (tyOf_cases wf well.wellFormed q.adds.nodes (.inl hv)).trans typeV
  have named := was.1.quiet wf well.wellFormed q output.1 (after.1.trans cover.1.symm)
    (after.2.1.trans cover.2.1.symm)
  rw [targets] at one
  exact (named root ver (by rw [q.roots]; exact mem)
    (by rw [known_in wf well.wellFormed q.adds.nodes hv]; exact knownV)
    (by rw [type, Option.bind_some, refers]; rfl) p pos live t one g held).copied
    well.wellFormed ht has (typed.trans type.symm) targets

/-- Supplying the inputs for this act leaves every earlier witness
unchanged. The act itself can therefore use the supplied valuation. -/
theorem step_of_taken (step : ∀ made, S.WellFormed = true → act.formedIn S = true →
    Coded S act → ActKept S made act → ∀ a b v w, CoversUnder σ S a v → Lasts σ S v a made →
    NamedWith S v a made → ActTaken σ S v a b act → ActOutput S act v w →
    CoversUnder σ (S.perform act) b w → NamedWith (S.perform act) w b (madeNext S made act)) :
    StepAt NamedWith S act := by
  intro made wf formed coded kept a b v w cover lasts was from_ after
  obtain ⟨u, batch, same, _, fresh, taken, output⟩ := from_
  subst u
  have keeps : KeepsInputs S v (v.supply batch) := fun _ _ => by rw [evalAll_supply v S batch fresh]
  obtain ⟨A, al, follows⟩ := lasts
  refine step made wf formed coded kept a b _ w (coversUnder_supply batch fresh cover) ?_ ?_ taken output after
  · refine ⟨A, alive_same wf wf (fun _ h => h) rfl (fun _ => rfl) keeps rfl rfl cover al, ?_⟩
    intro x mem
    obtain ⟨has, tracked⟩ := follows x mem
    exact ⟨has, (carried_same wf wf (fun _ h => h) rfl (fun _ => rfl) keeps rfl rfl a A).tracked
      x has (fun _ _ => trivial) tracked⟩
  · exact ⟨was.1.quiet wf wf (.refl S) keeps rfl rfl, fun x mem =>
      (was.2 x mem).quiet wf wf (.refl S) keeps rfl rfl (follows x mem).1⟩

/-- A quiet act that creates no reference has no new location to
supply. It still has to preserve every earlier temporary. -/
theorem quiet_step (laws : StateLaws σ) (quiet : act.quiet = true) (none_ : act.makesReference? = none) :
    StepAt NamedWith S act := by
  apply step_of_taken
  intro made wf formed _ _ a b v w cover lasts was taken output after
  refine was.quiet laws wf formed quiet cover lasts taken output after ?_
  intro name eq
  rw [none_] at eq
  cases eq

theorem read_step (laws : StateLaws σ) (name root : String) (path : SPath) :
    StepAt NamedWith S (.read name root path) := by
  apply step_of_taken
  intro made wf formed _ _ a b v w cover lasts was taken output after
  exact was.read laws wf formed cover lasts taken output after

end Kernel.DescribeProof.SavedPlaces
