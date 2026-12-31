module

public import Whitefoot.DescribeProof.HeldReferences.WriteCut
public import Whitefoot.DescribeProof.PassedGiven
public import Whitefoot.DescribeProof.Expressions.EdgeTypes

/-!
# The references at any act of an edge

A point or an in-place continuation supplies the start of the transfer.
The acts already taken keep what it gives. A reference one of these acts
made keeps its target too, where no later act ends it.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
  {w : Witness R} {permits : HostPermits}
  {S : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop} {v : SValuation}

/-- Every live reference selects its target before the next act of an
edge, and the store has values of its type. The act need not run. -/
theorem edge_points (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (ways : EveryDescribed KeepsWays) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (waits : ActiveCallTables R src (m :: prior)) (plain : R.NoEntrySelections src)
    {acts : List (Act (R.setting src))} (edge : OnEdge R src m prior s f acts S a held)
    (given : held v) (cover : CoversUnder (R.setting src) S a v) :
    (∃ A, AliveNumbers S v a A) ∧ TypedAt S v a := by
  have know := FormalsApart.runsKnown covered formed h.static
  have types : True → WithNumbers.TypesStep R src := fun _ => WithNumbers.typed_steps know h.accepts
  obtain ⟨T, b, pre, post, inputs, listed, rfl, origin, taken⟩ := edge
  rw [List.append_assoc] at listed
  obtain ⟨wf, initial⟩ := version_start_point covered formed ways h free so waits plain listed
    (.inr ⟨s, f, rfl, origin⟩)
  obtain ⟨_, _, _, here⟩ :=
    WithNumbers.prefix_points know h.accepts plain types (pre := pre) listed wf taken initial
  obtain ⟨alive, was⟩ := here v given cover
  exact ⟨alive, was trivial⟩

/-- A reference one act made keeps its target over the evaluation after
it. The binding of a consumed subscript must not be one the reference
depends on. No binding needs to hold the reference. -/
theorem act_tracked {σ : StateSetting} (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true)
    {before since : List (Act σ)} {act : Act σ} {name : String} {made : List String}
    (ok : NumberList S made (before ++ act :: since)) (formed : S.actsFormed (before ++ act :: since) = true)
    (makes : act.makesReference? = some name) (evals : Formed.ArgumentActs since)
    {a b : ArrivalAt σ} {held out : SValuation → Prop}
    (begins : ∀ u, held u → CoversUnder σ S a u → NumberLasts S u a made)
    (taken : ActsTaken σ S (before ++ act :: since) a b held out) {v : SValuation}
    (given : out v) (cover : CoversUnder σ (S.applyAll (before ++ act :: since)) b v)
    {g : Held} (content : contentIn (evalAll σ v (S.applyAll (before ++ act :: since)))
      ((S.applyAll (before ++ act :: since)).canon name) = some g)
    (spare : PassedLive.Spared g b since) :
    ∃ A, AliveNumbers (S.applyAll (before ++ act :: since)) v b A ∧
      TracksEither (S.applyAll (before ++ act :: since)) v b.store A
        ((S.applyAll (before ++ act :: since)).canon name) := by
  obtain ⟨okBefore, one, coded, kept, okSince⟩ := actsKept_append ok
  have wB := kept_wf laws wS okBefore
  have wU := (perform_addsWF laws (wellFormed_iff.1 wB) act one).2
  have formedSince : ((S.applyAll before).perform act).actsFormed since = true :=
    (RootTypes.formed_cons (RootTypes.formed_append formed).2).2
  obtain ⟨c, mid, taken1, tail⟩ := FormsProof.taken_split before taken
  obtain ⟨d, after, step, later⟩ := FormsProof.taken_split [act] (ys := since) tail
  have split : S.applyAll (before ++ act :: since) = ((S.applyAll before).perform act).applyAll since :=
    List.foldl_append
  rw [split] at cover content ⊢
  have begin_ : ∀ u, after u → CoversUnder σ ((S.applyAll before).perform act) d u →
      ∃ A, AliveNumbers ((S.applyAll before).perform act) u d A ∧
        (∀ y ∈ madeNext (S.applyAll before) (madeAfter S made before) act,
          NumberFollows ((S.applyAll before).perform act) u d.store A y) ∧
        NumberFollows ((S.applyAll before).perform act) u d.store A (((S.applyAll before).perform act).canon name) := by
    intro u hu cu
    have from_ : FromAct (S.applyAll before) act c d mid u := FormsProof.from_one step u hu
    obtain ⟨z, hz, cz, _, move⟩ := number_follows laws (number_act laws _) wB one coded kept from_ cu
    obtain ⟨A, al, follows⟩ := WithNumbers.acts_alive laws taken1 wS okBefore begins z hz cz
    obtain ⟨B, alT, stay, gives, _⟩ := move A al follows
    exact ⟨B, alT, number_next follows stay gives, gives name makes⟩
  obtain ⟨⟨u, hu, cu⟩, _⟩ := FormsProof.acts_back later ⟨v, given, cover⟩
  have has : ((S.applyAll before).perform act).has (((S.applyAll before).perform act).canon name) = true := by
    obtain ⟨_, _, _, there⟩ := begin_ u hu cu
    exact there.1.1
  have known : FormsProof.Known ((S.applyAll before).perform act) name := by
    cases alias_ : ((S.applyAll before).perform act).aliases.lookup name with
    | some _ => exact .inr (by rw [alias_]; rfl)
    | none =>
      rw [ValueActs.canon_unaliased alias_] at has
      exact .inl has
  have same := (PassedLive.operands_keep laws wU formedSince evals).2.2.2 name known
  have places := PassedLive.operands_place evals formedSince later ⟨v, given⟩
  have sparing := PassedLive.taken_sparing (h := g) evals formedSince
    (fun _ _ _ root ver p mem at_ => spare root ver p mem (by rw [places]; exact at_)) later
  rw [same] at content ⊢
  exact WithNumbers.spared_alive laws sparing wU.wellFormed okSince has (fun u hu cu _ => by
    obtain ⟨A, al, follows, one⟩ := begin_ u hu cu
    exact ⟨A, al, follows, one.2⟩) v given cover content

/-- The same of an act of an edge, whatever acts follow the evaluation. -/
theorem edge_tracked (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (ways : EveryDescribed KeepsWays) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (waits : ActiveCallTables R src (m :: prior)) (plain : R.NoEntrySelections src)
    {before since rest : List (Act (R.setting src))} {act : Act (R.setting src)} {name : String}
    (edge : OnEdge R src m prior s f ((before ++ act :: since) ++ rest) S a held)
    (makes : act.makesReference? = some name) (evals : Formed.ArgumentActs since)
    {b : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) S (before ++ act :: since) a b held out)
    (given : out v) (cover : CoversUnder (R.setting src) (S.applyAll (before ++ act :: since)) b v)
    {g : Held} (content : contentIn (evalAll (R.setting src) v (S.applyAll (before ++ act :: since)))
      ((S.applyAll (before ++ act :: since)).canon name) = some g)
    (spare : PassedLive.Spared g b since) :
    ∃ A, AliveNumbers (S.applyAll (before ++ act :: since)) v b A ∧
      TracksEither (S.applyAll (before ++ act :: since)) v b.store A
        ((S.applyAll (before ++ act :: since)).canon name) := by
  have know := FormalsApart.runsKnown covered formed h.static
  have formedActs := (RootTypes.formed_append (edge.formed h.accepts h.reads h.laws).2).1
  obtain ⟨T, a0, pre, post, inputs, listed, rfl, origin, first⟩ := edge
  rw [List.append_assoc] at listed
  obtain ⟨wf, initial⟩ := version_start_point covered formed ways h free so waits plain listed
    (.inr ⟨s, f, rfl, origin⟩)
  obtain ⟨made, ok, _, init⟩ := number_transfer know h.accepts plain listed
  obtain ⟨okPre, okActs⟩ := actsKept_append (xs := pre) ok
  rw [List.append_assoc] at okActs
  exact act_tracked know.laws (kept_wf know.laws wf okPre) (actsKept_append okActs).1 formedActs makes evals
    (WithNumbers.acts_alive know.laws first wf okPre (fun u hu cu => by
      obtain ⟨⟨A, al⟩, _⟩ := initial u hu cu
      exact init u a0 A al)) taken given cover content spare

end Kernel.DescribeProof.HeldReferences
