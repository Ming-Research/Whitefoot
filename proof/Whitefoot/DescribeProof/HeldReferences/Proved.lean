import Whitefoot.DescribeProof.HeldReferences.ReturnedValid
import Whitefoot.DescribeProof.ReferencesSelect.Halves
import Whitefoot.DescribeProof.ReferencesSelect.InputsKept

/-!
# Each live reference selects one target, to a value of its type

One induction over a run gives what holds at a point (`standing_points`), and the
acts of an edge keep it up to any of them (`prefix_points`). `ReferencesSelectSources`
takes it without the types of the values. `ReferentsTyped` takes it with them. Each is
proved of a program with `Reader.NoLengthReferences` and `Reader.NoEntrySelections`.
-/

namespace Kernel

namespace DescribeProof.HeldReferences

variable {R : Reader} {src : SourceProgram} {P : Prop}

/-- What holds at the start of a transfer holds after some of its acts. The references
made since are those of a list the code of the transfer gives. -/
theorem prefix_with_names (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    (step : P → TypesStep R src) {p : SPt} {S : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (mem : (p, some S, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : S.WellFormed = true) {a b : ArrivalAt (R.setting src)} {prior out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) S pre a b prior out)
    (start : ∀ v, prior v → CoversUnder (R.setting src) S a v → AtPoint P S v a) :
    ∃ made, ActsKept S made pre ∧
      (∀ v, prior v → CoversUnder (R.setting src) S a v → Lasts (R.setting src) S v a made) ∧
      ∀ w, out w → CoversUnder (R.setting src) (S.applyAll pre) b w →
        Lasts (R.setting src) (S.applyAll pre) w b (madeAfter S made pre) ∧
        (P → TypedWith (S.applyAll pre) w b (madeAfter S made pre)) := by
  obtain ⟨made, kept, unknown, init⟩ := transfer_kept know accepts plain mem
  have kept := (actsKept_append kept).1
  have begin_ : ∀ v, prior v → CoversUnder (R.setting src) S a v →
      Lasts (R.setting src) S v a made ∧ (P → TypedWith S v a made) := by
    intro v hv cv
    obtain ⟨⟨A, al⟩, typed⟩ := start v hv cv
    refine ⟨init v a A al, fun hp => ⟨typed hp, ?_⟩⟩
    intro x hx _ _ _ _ _ _ known
    rw [unknown x hx] at known
    cases known
  have each : ∀ before act after, pre = before ++ act :: after →
      StepAt (fun T u c xs => P → TypedWith T u c xs) (S.applyAll before) act := by
    intro before act after eq xs well formed coded ok c d v w cover lasts was from_ cw hp
    have split : pre ++ post = before ++ act :: (after ++ post) := by
      rw [eq, List.append_assoc, List.cons_append]
    rw [split] at mem
    exact step hp p S before act (after ++ post) mem xs well formed coded ok c d v w cover lasts (was hp) from_ cw
  refine ⟨made, kept, fun v hv cv => (begin_ v hv cv).1, fun w hw cw => ?_⟩
  exact acts_with know.laws (fun T u c xs => P → TypedWith T u c xs)
    taken wf kept each begin_ w hw cw

/-- Project the facts about bindings when the remaining names are unused. -/
theorem prefix_points (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (plain : R.NoLengthReferences src ∧ R.NoEntrySelections src)
    (step : P → TypesStep R src) {p : SPt} {S : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (mem : (p, some S, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (wf : S.WellFormed = true) {a b : ArrivalAt (R.setting src)} {prior out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) S pre a b prior out)
    (start : ∀ v, prior v → CoversUnder (R.setting src) S a v → AtPoint P S v a) :
    ∃ made, ActsKept S made pre ∧
      (∀ v, prior v → CoversUnder (R.setting src) S a v → Lasts (R.setting src) S v a made) ∧
      ∀ w, out w → CoversUnder (R.setting src) (S.applyAll pre) b w → AtPoint P (S.applyAll pre) w b := by
  obtain ⟨made, kept, init, here⟩ := prefix_with_names know accepts plain step
    (pre := pre) (post := post) mem wf taken start
  refine ⟨made, kept, init, fun w hw cw => ?_⟩
  obtain ⟨⟨A, al, _⟩, typed⟩ := here w hw cw
  exact ⟨⟨A, al⟩, fun hp => (typed hp).1⟩

end DescribeProof.HeldReferences

open DescribeProof DescribeProof.HeldReferences

/-- A live reference whose places the state knows selects one target, which resolves to
the place it holds: `ReferencesSelectSources` of a program that neither forms a selection
nor refers to a length of selected entries. -/
theorem selectsSources_of (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (ways : EveryDescribed KeepsWays) :
    EveryDescribed fun R src env start m prior => R.NoLengthReferences src → R.NoEntrySelections src → SelectsSources R src env start m prior := by
  intro R w permits src env start received h free m prior so lengths entries
  have plain := And.intro lengths entries
  have know := FormalsApart.runsKnown covered formed h.static
  have keeps := ways R w permits src env start received h free m prior so
  have none_ : False → TypesStep R src := fun no => no.elim
  have returns := return_points h covered formed free so keeps plain none_
    (returning_validity h covered formed free so.execution)
  intro s act p a inputs stands st acts pre post transfer state split a1 out taken v hv cover
  subst split
  have points := standing_points h covered free so know keeps plain none_ returns stands
  have wf := know.states p st state
  obtain ⟨made, kept, init, here⟩ := prefix_points know h.accepts plain none_ transfer wf taken (points st state)
  obtain ⟨⟨A, al⟩, _⟩ := here v hv cover
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ref g t ty content typed refers known live
    exact live_selected know.laws wf kept init taken hv cover content typed refers known live
  · intro root ver q g t ty mem at_ valid content typed refers known
    exact ((al.held root ver q mem at_ valid).selected content typed refers known).1
  · intro root ver q g t ty mem at_ valid content typed refers known
    exact ((al.held root ver q mem at_ valid).selected content typed refers known).2
  · intro root ver q g t ty mem at_ valid content typed refers known tg among _ x sub
    obtain ⟨only, one, settled⟩ := al.held root ver q mem at_ valid g t ty content typed refers known
    rw [one, List.mem_singleton] at among
    subst among
    exact settled.fixed.counted x sub
  · intro root ver t mem typed refers known
    exact Option.isSome_iff_exists.1 (al.filled root ver mem t typed refers known)

/-- `ReferencesSelect` of such a program. -/
theorem selectsReferences_of (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (ways : EveryDescribed KeepsWays) :
    EveryDescribed fun R src env start m prior =>
      R.NoLengthReferences src → R.NoEntrySelections src → SelectsReferences R src env start m prior := by
  intro R w permits src env start received h free m prior so lengths entries
  exact selects_of_halves (selectedTargetsKept covered formed R w permits src env start received h free m prior so)
    (selectsSources_of covered formed ways R w permits src env start received h free m prior so lengths entries)

/-- Where a root's valid reference refers to, the store has values of the referent's type:
`ReferentsTyped` of such a program.
The run that gives the targets gives the types, so it takes neither `ReferencesSelect`
nor `SourceRootsTyped`. -/
theorem typesReferents_of (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (ways : EveryDescribed KeepsWays) :
    EveryDescribed fun R src env start m prior => R.NoLengthReferences src → R.NoEntrySelections src → TypesReferents R src env start m prior := by
  intro R w permits src env start received h free m prior so lengths entries
  have plain := And.intro lengths entries
  have know := FormalsApart.runsKnown covered formed h.static
  have keeps := ways R w permits src env start received h free m prior so
  have types : True → TypesStep R src := fun _ => typed_steps know h.accepts
  have returns := return_points h covered formed free so keeps plain types
    (returning_validity h covered formed free so.execution)
  intro s act p a inputs stands st acts pre post transfer state split a1 out taken v hv cover
  subst split
  have points := standing_points h covered free so know keeps plain types returns stands
  obtain ⟨_, _, _, here⟩ := prefix_points know h.accepts plain types transfer (know.states p st state) taken (points st state)
  exact (here v hv cover).2 trivial

end Kernel
