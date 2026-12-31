module

public import Whitefoot.SiteRuns

/-! # The states members of one launch enter with [PAR-1, PAR-2]

Every statement of a run is entered with the state before the first, each in
its own code. The run before the launch is judged once, and the valuation it
ends with covers the entry of each statement. -/

@[expose] public section


namespace Kernel.SiteSteps

open StateProof StateProof.Extend QuotientProof

variable {src : Source}

/-! ## Two codes that agree up to a point -/

/-- The second code computes each of the points `ps` as the first does, from
the states of the first. -/
def TransfersAgree (c₁ : SrcCode (siteStateSetting src)) (derive₁ : SiteState src → Obligation → Bool)
    (c₂ : SrcCode (siteStateSetting src)) (derive₂ : SiteState src → Obligation → Bool) (ps : List SPt) : Prop :=
  ∀ q ∈ ps, q ∈ c₂.order ∧ (∀ d ∈ (SymCode.into c₂ q).deps, d ∈ (SymCode.into c₁ q).deps) ∧
    siteTransfer derive₁ (fun d => siteAt c₁ derive₁ d) (SymCode.into c₁ q) =
      siteTransfer derive₂ (fun d => siteAt c₁ derive₁ d) (SymCode.into c₂ q)

/-- Codes that agree up to a point have one state there, whatever they hold
after it. -/
theorem states_agree {c₁ c₂ : SrcCode (siteStateSetting src)} {derive₁ derive₂ : SiteState src → Obligation → Bool}
    (o₁ : SymCode.Ordered c₁) (o₂ : SymCode.Ordered c₂) {pre post : List SPt} {p : SPt}
    (cut : c₁.order = pre ++ p :: post) (agree : TransfersAgree c₁ derive₁ c₂ derive₂ (pre ++ [p])) :
    siteAt c₁ derive₁ p = siteAt c₂ derive₂ p := by
  generalize len : pre.length = n
  induction n using Nat.strongRecOn generalizing pre post p with
  | ind n ih =>
    have mem : p ∈ c₁.order := by
      rw [cut]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨there, deps, same⟩ := agree p (List.mem_append_right _ List.mem_cons_self)
    refine (SoloTable.at_point c₁ derive₁ o₁ mem).trans
      (same.trans ((SoloTable.transfer_eq derive₂ ?_).trans (SoloTable.at_point c₂ derive₂ o₂ there).symm))
    intro d hd
    have early : d ∈ pre := o₁.2.1 pre p post cut d (deps d hd)
    obtain ⟨before, after, eq⟩ := List.append_of_mem early
    refine ih before.length ?_ (pre := before) (post := after ++ p :: post) (p := d) ?_ ?_ rfl
    · rw [← len, eq, List.length_append, List.length_cons]
      omega
    · rw [cut, eq, List.append_assoc, List.cons_append]
    · intro q hq
      refine agree q (List.mem_append_left _ ?_)
      rw [eq]
      rcases List.mem_append.mp hq with first | last
      · exact List.mem_append_left _ first
      · obtain rfl := List.mem_singleton.mp last
        exact List.mem_append_right _ List.mem_cons_self

/-! ## The entries of the statements of a run -/

/-- One valuation covers the arrival at a launch in the entry state of every
statement launched there, each in the code it is judged on. `base` is a code
in which the run before the launch is known, such as that of the first. -/
theorem statement_entries (rules : SiteRules src) {base : SrcCode (siteStateSetting src)}
    {derive : SiteState src → Obligation → Bool} (ordered : SymCode.Ordered base)
    (sound : DerivesSound (siteStateSetting src) derive) {row : List RowEntry} {alive : String → Prop} {id : ActId}
    (prm : RowParams) (f : SourceFn) (outer : List SoloMember) (first : SPos) {a : ArrivalAt (siteStateSetting src)}
    {prior : SValuation → Prop} {loops : List (OpenLoop src)}
    (run : SiteRun base derive row alive id { fn := f.name, pos := first } a prior loops) :
    ∃ v, ∀ (here : SPos) (w : Withheld),
      let code := withheldCode prm src f (outer ++ [.statement first here]) w
      SymCode.Ordered code →
      siteAt base derive { fn := f.name, pos := first } =
        siteAt code (siteDerivationFor src code) { fn := f.name, pos := first } →
      (first ≠ here → ({ fn := f.name, pos := here } : SPt) ∈ (soloCode prm src f outer).order ∧
        ∃ i, (soloCode prm src f outer).table.find? (·.1 == ({ fn := f.name, pos := here } : SPt)) =
          some ({ fn := f.name, pos := here }, i)) →
      ∃ start, siteAt code (siteDerivationFor src code) { fn := f.name, pos := here } = some start ∧
        CoversUnder (siteStateSetting src) start a v ∧ StoresFold a ∧ SitePoint row alive start a prior v := by
  obtain ⟨s, v, look, point, _⟩ := run_covered rules ordered sound run
  refine ⟨v, fun here w code formed same edge => ?_⟩
  have found : siteAt code (siteDerivationFor src code) { fn := f.name, pos := first } = some s :=
    same.symm.trans look
  by_cases eq : first = here
  · subst eq
    exact ⟨s, found, point.measured.covered, point.measured.stores, point⟩
  · obtain ⟨present, made⟩ := edge eq
    have next := SoloTable.later prm src f outer w first here eq formed present made
    have closed := point.close rules
    refine ⟨s.readMeasures, next.trans ?_, closed.measured.covered, closed.measured.stores, closed⟩
    exact congrArg (Option.map State.readMeasures) found

end Kernel.SiteSteps
