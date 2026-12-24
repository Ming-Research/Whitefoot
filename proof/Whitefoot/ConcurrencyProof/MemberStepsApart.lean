import Whitefoot.ConcurrencyProof.MemberTogether

/-!
# A taken member's step and one outside it are apart (#1958)

`MemberStepsApart` from the statements about every machine that it rests on.
Where one step follows the other, `memberStepsApart_inTurn` gives it, and
where both are from one machine, `MemberTogether`.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

namespace Kernel

open MemberObjects MemberTogether

/-- The step of a taken member and the step outside it use storage and objects
apart, and where both are from one machine they leave a handle of each shared
object whose handles both end. -/
theorem memberStepsApart_of (atomic : AtomicExclusive) (moves : HandlesMove) (defined : TakenMemberStepsDefined)
    (match' : MemberPrefixesMatch)
    (receives : ∀ (C P : Type) [Code C P] (c : C) (env : Env) (u : Machine P),
      Reaches c env (Machine.start c) u → Receives u) : MemberStepsApart := by
  intro C P Q _ c env J R m a b facts handles pair
  obtain ⟨L, H⟩ := MemberLastEnds.law atomic moves facts handles (receives C P c env.unordered)
  obtain ⟨_, z, k, B⟩ := MemberLastEnds.beside L pair
  have together {m₁ m₂ : Machine P} (first : TakesStep c env m m₁ a) (second : TakesStep c env m m₂ b) :
      Together c env J R m z k a.source b.source m₁ m₂ :=
    ⟨L, B, first.step, first.strand, first.own, second.step, second.strand, second.own⟩
  constructor
  · rcases pair.placed with ⟨m₁, m₂, first, second⟩ | turn
    · have done := (together first second).apart match' defined
      rwa [← first.label, ← second.label] at done
    · exact memberStepsApart_inTurn L H pair turn
  · rintro ⟨m₁, m₂, first, second⟩
    have done := (together first second).leavesShared match' defined
    rwa [← first.label, ← second.label] at done

end Kernel
