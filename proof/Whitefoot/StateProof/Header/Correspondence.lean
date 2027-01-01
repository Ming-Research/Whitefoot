module

public import Whitefoot.StateProof.Header.Roots

/-! # The ownership location of each live rebound holder (REF-1, STATE-5) -/

@[expose] public section


namespace Kernel.HeaderPaths
open StateProof StateProof.HeaderArrived StateProof.HeaderSummary StateProof.SavedPaths

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a : ArrivalAt σ} {v w w₀ : SValuation} {T : Type} [DecidableEq T] {tc : TypeCells T}
  {own : σ.Ty → Option T} {b : Body T} {pr : Nat → Query T → Bool} {j : Nat}
  {heads : Nat → Option String} {input : AState T} {act : ActId} {rt : Root → Option T}

/-- Transport the incoming offsets through the counter and invariant steps.
The contents at the header, not all choices on untaken arms, are kept. -/
theorem recorded_kept (ha : ArrivesAtHeader σ E h nexts I a v)
    (from_ : SummaryFrom σ E I h v w₀ a) (ht : w.took = w₀.took) (hp : w.place = w₀.place)
    (keep : KeepsHeaderValues σ E h w₀ w) :
    SummaryFrom σ E I h v w a ∧ ∀ t u, Recorded I (headerSummaries E h) v w₀ t u →
      Recorded I (headerSummaries E h) v w t u := by
  refine ⟨summaryFrom_of_values ht hp keep (summariesShape (headerFormed_of ha.2.2.2.1)).inputs from_, ?_⟩
  intro t u old
  unfold Recorded
  rw [keep.2.1]
  exact old

/-- The published path uses every recorded subscript of the incoming
prefix. An omitted suffix does not produce any new endpoint identities. -/
theorem recorded_prefix {d : HeaderLoc} {r : String} {t : RefTarget}
    (desc : d.describes t = true)
    (rec_ : Recorded I (headerSummaries E h) v w₀ t (h.target (headerBases E h) r d)) :
    ∃ pre tail, t.path = pre ++ tail ∧
      SamePath (contentIndex (evalAll σ w₀ (headerSummaries E h))) (contentIndex (evalAll σ v I))
        (h.indexPath r d.root d.path) pre ∧ (d.plain = true → tail = []) := by
  rw [indexPath_named]
  obtain ⟨_, pre, tail, eq, same, all, _⟩ :=
    described_path (i := contentIndex (evalAll σ w₀ (headerSummaries E h)))
      (j := contentIndex (evalAll σ v I)) desc (nameBase h r d.root) (by
        intro x y pair
        rw [← indexPath_named] at pair
        obtain ⟨z, hy, _, hx⟩ := rec_ x y pair
        simp [contentIndex, contentValue, hx, hy])
  exact ⟨pre, tail, eq, same, fun plain => (all plain).2⟩

/-- The placement and storage facts are local to the actual plain choice.
For a saved path the state retains the reference itself. -/
def LocalFacts (tc : TypeCells T) (own : σ.Ty → Option T) (rt : Root → Option T)
    (E : State σ) (h : HeaderInfo) (j : Nat) (a : ArrivalAt σ) (w : SValuation)
    (act : ActId) (g : Holder T) : Prop :=
  let S := headerSummaries E h
  ∀ ls, (g.name, ls) ∈ h.summaries → ∀ d ∈ ls, d.plain = true →
    ∀ loc ∈ g.targets, Matches tc own S j g.name d loc →
      let t := h.target (headerBases E h) g.name d
      (S.targetsOf S.nodes.length (h.summaryName g.name)).filter (RefTarget.selected w (evalAll σ w S)) = [t] →
      Placed S a w act t.root loc.known.root ∧ FitsRoot tc own rt S a w act loc.known.root t

/-- The state valuation w selects the target. The particular valuation
w₀ additionally records the incoming offsets, even above a saved tail. -/
def Corresponds (tc : TypeCells T) (own : σ.Ty → Option T) (rt : Root → Option T)
    (b : Body T) (j : Nat) (heads : Nat → Option String) (input : AState T)
    (E I : State σ) (h : HeaderInfo) (a : ArrivalAt σ) (act : ActId) (v w w₀ : SValuation) : Prop :=
  let S := headerSummaries E h
  ∀ g ∈ input.holders, required (reboundAt b j) g = true →
    a.place g.name = some (Place.binding act g.name) →
    σ.refValid a.history (Place.binding act g.name).root = true →
    LocalFacts tc own rt E h j a w act g →
    ∃ ls d t x ty loc, (g.name, ls) ∈ h.summaries ∧ d ∈ ls ∧
      incomingTargets I v g.name = [t] ∧ d.describes t = true ∧ d.root = t.root ∧
      loc ∈ g.targets ∧ Matches tc own S j g.name d loc ∧
      a.store.get? (Place.binding act g.name) = some x ∧
      contentIn (evalAll σ w S) (h.choiceName g.name d.root d.numbered) = some x ∧
      (let u := h.target (headerBases E h) g.name d
       (S.targetsOf S.nodes.length (h.summaryName g.name)).filter (RefTarget.selected w (evalAll σ w S)) = [u] ∧
       targetAt σ S w a.store u x ty = true ∧ Recorded I S v w₀ t u ∧
       (∃ pre tail, t.path = pre ++ tail ∧
         SamePath (contentIndex (evalAll σ w₀ S)) (contentIndex (evalAll σ v I)) u.path pre ∧
         (d.plain = true → tail = [])) ∧
       (∃ base ps, S.versionType d.root [] = some base ∧ ps <+: loc.known.steps ∧
         Spine σ tc own base u.path ps ∧ (d.plain = true → ps = loc.known.steps) ∧
         (ps.flatMap StepR.syms).length = u.path.subscripts.length ∧
         ∀ e ∈ (ps.flatMap StepR.syms).zip u.path.subscripts, identityIn heads S e.1 = some e.2) ∧
       (d.plain = false → u.capture = .saved d) ∧
       (d.plain = true → DescribesTarget tc heads S w a.store act u loc ∧
         ∀ rest, loc.knownTyped tc (identityVal heads S w rest) a.store rt act = true ∧
           ∃ ts, x.targets = some ts ∧ locHolds tc (identityVal heads S w rest) a.store act loc ts x.base = true))

theorem correspondence (read : Reading tc own b pr j heads E I h input) (slots : Slots σ tc own)
    (ha : ArrivesAtHeader σ E h nexts I a v) (hd : h.describesInput I = true) (K : InputSelects I a v)
    (cover : CoversUnder σ (headerSummaries E h) a w) (from_ : SummaryFrom σ E I h v w a) :
    Corresponds tc own rt b j heads input E I h a act v w (h.atArrival E I a v (h.indexValues I v)) := by
  obtain ⟨_, _, A⟩ := arrived ha hd
  intro g mem req hp valid facts
  obtain ⟨ls, d, t, x, ty, loc, hr, hl, one, desc, root, member, m, stored, key, pick, hat, rec_⟩ :=
    selected read A K from_ mem req hp valid
  have paired := alignment read A mem req hr hl m
  refine ⟨ls, d, t, x, ty, loc, hr, hl, one, desc, root, member, m, stored, key, pick, hat, rec_,
    recorded_prefix desc rec_, paired, ?_, ?_⟩
  · intro saved
    simp [HeaderInfo.target, saved]
  intro plain
  let u := h.target (headerBases E h) g.name d
  have cap : u.capture = .plain := by simp [u, HeaderInfo.target, plain]
  obtain ⟨placed, fit⟩ := facts ls hr d hl plain loc member m pick
  obtain ⟨base, ps, ht, _, sp, full, _, names⟩ := paired
  rw [full plain] at sp names
  have exactPath := m.form.resolve_right fun x => by
    rw [numbered_nonplain x.1] at plain
    cases plain
  have noCover : d.cover = false := by
    simp only [HeaderLoc.plain, Bool.and_eq_true, Bool.not_eq_true'] at plain
    exact plain.1.1
  rw [noCover] at exactPath
  obtain ⟨describes, typed⟩ := describe (path := loc.known) (t := u) A.laws slots cover m.root placed fit
    ht sp cap hat names
  have eq : loc = .path loc.known := exactPath
  have result : DescribesTarget tc heads (headerSummaries E h) w a.store act u loc := by
    rw [eq]
    exact describes
  refine ⟨result, fun rest => ⟨?_, Identities.target_held (a := a) rest result hat⟩⟩
  exact typed rest

/-- One witness outside the holder quantifier, on entry or on a backedge. -/
theorem atHeader (read : Reading tc own b pr j heads E I h input) (slots : Slots σ tc own)
    (ha : ArrivesAtHeader σ E h nexts I a v) (hd : h.describesInput I = true) (K : InputSelects I a v)
    (led : HeaderLed σ E I h v a) (named : HeaderPlaced σ E I h v a) :
    ∃ w, CoversUnder σ (headerSummaries E h) a w ∧ HeaderInputs σ E h a v w ∧
      SummaryFrom σ E I h v w a ∧ Corresponds tc own rt b j heads input E I h a act v w w := by
  obtain ⟨_, _, A⟩ := arrived ha hd
  obtain ⟨cover, inputs, from_⟩ := covered ha A K led named
  exact ⟨_, cover, inputs, from_, correspondence read slots ha hd K cover from_⟩

end Kernel.HeaderPaths
