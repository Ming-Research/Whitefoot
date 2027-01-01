module

public import Whitefoot.DescribeProof.Expressions.ElementsKnown
public import Whitefoot.DescribeProof.Expressions.LengthsCounted
public import Whitefoot.DescribeProof.Expressions.PlaceMeasures
public import Whitefoot.DescribeProof.Expressions.PlaceThrough
public import Whitefoot.DescribeProof.Expressions.RunFormalRoots
public import Whitefoot.DescribeProof.Expressions.RunKnownRoots
public import Whitefoot.DescribeProof.Expressions.RunProjected
public import Whitefoot.DescribeProof.Expressions.RunRanges
public import Whitefoot.DescribeProof.Expressions.RunRoots
public import Whitefoot.DescribeProof.Expressions.RunSlices
public import Whitefoot.DescribeProof.Expressions.RunSpots

/-!
# The step for places from its named premises (part L8, #2200)

`cut_facts` and `measure_facts` derive what the walks of places, runs and measures take at
their cuts from `PlacesPremises`, and `places_next` is the step. `placesStep_of` says that
`PlacesStep` follows once the premises hold wherever the step is taken (#2471).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

private theorem measures_of_reading (given : OperandPremises env start received m prior s f K fn rd q written) :
    MeasuredSteps (R.params src) (R.source src) := by
  obtain ⟨_, _, h⟩ := given.premises
  exact h.reads.places.measures

/-- What the walks of places and runs take at their cuts. -/
theorem cut_facts (given : OperandPremises env start received m prior s f K fn rd q written)
    (P : PlacesPremises R src m prior s f fn rd q written) : CutFacts R src m prior s f fn rd q written where
  own := fun cut direct r root use v holds covers kp reached w here =>
    own_base given (measures_of_reading given) P.settles cut direct r root use v holds covers kp reached w here
  through := fun cut _ _ goes use _ holds covers ordinary _ reached content =>
    ref_base given P.held (measures_of_reading given) P.settles P.through cut goes use holds covers ordinary reached content
  number := fun cut _ _ goes empty use _ holds covers n =>
    number_read_of P.through (cut.whole goes use empty) empty holds covers n
  formal := by
    intro p at_ later st c out cut ref r d goes root formal to use v holds covers kp reached _ _
    obtain ⟨_, _, prem⟩ := given.premises
    obtain ⟨h, content⟩ : ∃ h, contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h := by
      rcases reached with ⟨_, none_, _⟩ | ⟨ref', goes', ⟨p, ks, content, _⟩ | ⟨b, es, ks, content, _⟩⟩
      · rw [goes] at none_
        cases none_
      all_goals
        rw [goes] at goes'
        cases goes'
        exact ⟨_, content⟩
    obtain ⟨refTy, ty, base⟩ :=
      ref_base given P.held (measures_of_reading given) P.settles P.through cut goes use holds covers (fun empty w n => by
        have none_ := (number_read_of P.through (cut.whole goes use empty) empty holds covers n).1.1
        rw [root] at none_
        cases none_) reached content
    exact formal_base P.through prem.laws cut goes use holds covers reached content base root formal to
  runs := by
    intro name fuel run e bs at1 ls lo us hi ty made form later st b c0 c held out0 out above h z u
      parts borrowed mem origin is edge placed base of_ below says rowBase ends row stand input
    by_cases direct : at1.through = none
    · exact parts.of_root given (measures_of_reading given) P.settles P.divided is borrowed mem origin edge placed base of_
        says ends row stand input direct
    obtain ⟨ref, goes⟩ := Option.ne_none_iff_exists'.1 direct
    by_cases held : ∃ rb es ks, h = .range rb es ks
    · obtain ⟨rb, es, ks, rfl⟩ := held
      exact parts.of_run given P.held P.through.live P.through.captures P.through.parameters is borrowed mem origin edge
        placed base of_ says ends row stand input
    have single : ∀ rb es ks, h ≠ .range rb es ks := fun rb es ks same => held ⟨rb, es, ks, same⟩
    by_cases known : made.parent = none ∧ ∃ r, at1.root = some r
    · obtain ⟨none_, r, root⟩ := known
      cases formal : ((st.applyAll bs).applyAll (ls ++ us)).formal? r with
      | none =>
        exact parts.of_known given (measures_of_reading given) P.settles P.held P.through P.divided is borrowed mem origin
          edge placed base of_ says rowBase ends row stand input none_ goes root formal
      | some d =>
        exact parts.of_formal given (measures_of_reading given) P.settles P.held P.through P.versions is borrowed mem origin
          edge placed base of_ says rowBase ends row stand input single none_ goes root formal
    cases place : made.place with
    | none =>
      -- The acts slice the reference, or what they project of it.
      obtain ⟨parent, from_, shape⟩ : ∃ parent, made.parent = some parent ∧
          ((at1.path = [] ∧ form = [.slice name (name ++ " length") parent made.mode lo hi ty (.sub (.name hi) (.name lo))]) ∨
            (at1.path ≠ [] ∧ at1.root = none ∧ ∃ tr, form = [.refPart ("%" ++ name ++ " base") parent at1.path tr,
              .slice name (name ++ " length") ("%" ++ name ++ " base") made.mode lo hi ty (.sub (.name hi) (.name lo))])) :=
        parts.sliced place
      rcases shape with ⟨empty, shape⟩ | ⟨steps, unknown, _, shape⟩
      · exact parts.of_bare given P.held P.through P.versions P.slotted is borrowed mem origin edge placed base says ends
          row from_ empty shape single stand input
      · exact parts.of_projected given (measures_of_reading given) P.settles P.held P.through P.versions P.tagged P.slotted
          is borrowed mem origin edge placed base below says rowBase ends row from_ steps unknown shape stand input
    | some named =>
      -- The source fixes one place, which the acts name below its root.
      have none_ := parts.undivided given P.through.live is borrowed mem origin edge placed base says ends row input single
        place
      have nowhere : at1.root = none := Option.eq_none_iff_forall_ne_some.2 fun r root => known ⟨none_, r, root⟩
      exact parts.of_spot given (measures_of_reading given) P.settles P.held P.through P.divided P.versions is borrowed mem
        origin edge placed base of_ says rowBase ends row stand input none_ nowhere place
  elements := fun is walked found goes makes edge placed taken content _ =>
    elements_known given P.held is walked found goes makes edge placed taken content

/-- A cut where a place was found is the row's own. -/
theorem FoundCut.stand {p : Tree} {at_ : PlaceAt} {later : List (Act (R.setting src))} {st : State (R.setting src)}
    {c : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (cut : FoundCut R src m prior s f fn rd q written p at_ later st c out) :
    StandCut R src m prior s f rd [] later st c out := by
  obtain ⟨name, fuel, acts, st0, b, held, _, edge, _, taken, rfl⟩ := cut.acts
  obtain ⟨recorded, row⟩ := cut.row
  exact ⟨onEdge_after edge taken, fun _ mem => (by cases mem), c, out, recorded, .nil _ _ _, row⟩

/-- The version a measure is read of holds a value of its type. -/
theorem measure_based (parameters : ParametersHeld R src m prior s f rd)
    (targets : TargetsTyped R src m prior s f fn rd q written) {p : Tree} {at_ : PlaceAt} {name k : String}
    {act : Act (R.setting src)} {later : List (Act (R.setting src))} {st : State (R.setting src)}
    {c : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (cut : FoundCut R src m prior s f fn rd q written p at_ (act :: later) st c out)
    (measuring : at_.measuring name k = some act) (use : at_.InUse st (act :: later)) {v : SValuation} (holds : out v)
    (covers : CoversUnder (R.setting src) st c v) : at_.Based st v := by
  refine ⟨fun r root formal => ?_, fun none_ ref t goes one => ?_⟩
  · exact (parameters cut.stand List.mem_cons_self (measuring_root measuring root) (Option.isSome_iff_ne_none.2 formal) v
      holds covers).2
  · have goes_to : ∃ path, act.place? = some ⟨.through ref, path⟩ := by
      simp only [PlaceAt.measuring, none_, goes, Option.map_some, Option.some.injEq] at measuring
      subst measuring
      exact ⟨_, rfl⟩
    exact read_version_typed covers fun _ formal => targets (cut.through goes use) ⟨act, List.mem_cons_self, goes_to⟩ v holds
      covers t one (by rw [formal]; rfl)

/-- The base of a constant measure is there. -/
theorem constant_present (given : OperandPremises env start received m prior s f K fn rd q written)
    (P : PlacesPremises R src m prior s f fn rd q written) {p b : Tree} {z : Nat} {at_ : PlaceAt}
    {later : List (Act (R.setting src))} {st : State (R.setting src)} {c : ArrivalAt (R.setting src)}
    {out : SValuation → Prop} (measure : measured? (R.params src) (R.source src) p = some (b, .constant z))
    (mem : (q, written (placeExpr p)) ∈ typedExprs fn)
    (cut : FoundCut R src m prior s f fn rd q written b at_ later st c out) (use : at_.InUse st later) {v : SValuation}
    (holds : out v) (covers : CoversUnder (R.setting src) st c v) {kp : KeyedPlace}
    (reached : Reached (R.params src) (R.source src) f.readAct at_ (reachedSteps (b.kids.drop 1)) st c v kp) :
    ∃ u, c.store.get? kp.place = some (.owned u) := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨u, here⟩ : ∃ u, ownedAt c.store kp.place = some u := by
    have by_ref : ∀ ref h, at_.through = some ref →
        contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h →
        ((∃ p ks, h = .ref p ks ∧ StepsSay (R.params src) (R.source src) { place := p, keys := ks }
            (reachedSteps (b.kids.drop 1)) at_.path st c v kp) ∨
          ∃ b' es ks, h = .range b' es ks ∧ ElementSays (R.params src) (R.source src) es ks
            (reachedSteps (b.kids.drop 1)) at_.path st c v kp) → ∃ u, ownedAt c.store kp.place = some u := by
      intro ref h goes content says
      by_cases number : at_.path = [] ∧ ∃ w, NumberRef (R.setting src) st v c.store ref w
      · obtain ⟨empty, w, n⟩ := number
        exact ⟨w.value, by rw [(reached.number goes empty n).1]; exact number_stored n.table⟩
      obtain ⟨_, _, base⟩ :=
        ref_base given P.held (measures_of_reading given) P.settles P.through cut goes use holds covers
          (fun empty w n => number ⟨empty, w, n⟩) reached content
      exact (base.found prem.laws says).2
    rcases reached with ⟨r, none_, root, says⟩ | ⟨ref, goes, ⟨p, ks, content, says⟩ | ⟨b', es, ks, content, says⟩⟩
    · obtain ⟨w, here⟩ := P.there measure mem cut none_ root use v holds covers
      obtain ⟨_, _, own⟩ := own_base given (measures_of_reading given) P.settles cut none_ r root use v holds covers kp
        (.inl ⟨r, none_, root, says⟩) w here
      exact (steps_select prem.laws (ks := []) says own.here own.typed own.selects own.leads own.holds).2
    · exact by_ref ref _ goes content (.inl ⟨p, ks, rfl, says⟩)
    · exact by_ref ref _ goes content (.inr ⟨b', es, ks, rfl, says⟩)
  exact ⟨u, ownedAt_get here⟩

/-- The operand walk supplies the count independently of the other
premises of the place step, including validity and the entries word. -/
theorem OperandPremises.lengths (given : OperandPremises env start received m prior s f K fn rd q written) :
    LengthsCounted R src m prior s f := by
  obtain ⟨_, _, prem⟩ := given.premises
  exact lengths_counted (FormalsApart.runsKnown given.covered given.formed prem) prem.accepts given.storeCounts

/-- What the walks of measures take at their cuts. -/
theorem measure_facts (given : OperandPremises env start received m prior s f K fn rd q written)
    (P : PlacesPremises R src m prior s f fn rd q written) : MeasureFacts R src m prior s f fn rd q written where
  present := fun measure mem cut use _ holds covers _ reached =>
    constant_present given P measure mem cut use holds covers reached
  based := fun cut measuring use _ holds covers =>
    measure_based P.through.parameters P.through.targets cut measuring use holds covers
  counted := by
    intro recorded name ref later st c out row v holds covers rb es ks content
    obtain ⟨_, _, prem⟩ := given.premises
    refine ⟨P.valid row v holds covers rb es ks content, prem.laws.count_words.whole _ ?_, fun p base u got => ?_⟩
    · have few : es.length < 2 ^ 64 := given.lengths row v holds covers rb es ks content
      have within : (0 : Int) ≤ (es.length : Int) ∧ (es.length : Int) < (2 : Int) ^ 64 := by omega
      simp only [inRange, Bool.false_eq_true, ite_false, decide_eq_true_eq]
      exact within
    · subst base
      exact P.entries row v holds covers p es ks content u got

/-- The step for places from its named premises. -/
theorem places_next (given : OperandPremises env start received m prior s f K fn rd q written)
    (P : PlacesPremises R src m prior s f fn rd q written) {n : Nat} (atoms : AtomsTo K fn rd q written n) :
    PlacesTo K fn rd q written (n + 1) :=
  places_of_facts given (cut_facts given P) (measure_facts given P) (P.descriptors given atoms) atoms

/-- The step holds wherever its premises do. -/
theorem placesStep_of
    (premises : ∀ (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
      (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt)
      (Q : Type) (E : Prop) (K : Walking (R.setting src) Q f.readAct E)
      (fn : SourceFn) (rd : ActReads (R.setting src)) (q : SPos) (written : Tree → Tree),
      OperandPremises env start received m prior s f K fn rd q written →
        PlacesPremises R src m prior s f fn rd q written) : PlacesStep :=
  fun R src env start received m prior s f Q E K fn rd q written given _ atoms =>
    places_next given (premises R src env start received m prior s f Q E K fn rd q written given) atoms

end DescribeProof
end Kernel
