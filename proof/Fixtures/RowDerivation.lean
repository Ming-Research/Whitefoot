import Fixtures.SiteStates
import Whitefoot.CoverCheck
import Whitefoot.StateStatements

/-! # A member's derivation is not sound in every state [DER-1, STATE-1]

`rowProblem` takes instances of a stored quotient family at the indices a
question's literals give. It reads the shape of the family and not the range of
its binder, so the instances are true only where the range is the whole of
`[0, 2^64)`, as the operation table publishes it (`QuotientProof.Published`).

`DerivesSound` speaks of every state. The state here holds `5 <= q` and the
family `q <= j` for `j` in `[5, 6)`, both true where `q` is 5. The first gives the
index 4, whose instance is false, so the false goal is derived. Hence no member's
derivation meets `DerivesSound`, and a theorem that takes it says nothing of a
member. What holds is soundness in the states whose families are published. -/

namespace RowDerivation

open Kernel

/-- What the site's derivation answers with no certificate is `rowDerives`. -/
theorem plain_entails {src : Source} (c : SrcCode (siteStateSetting src)) (st : SiteState src) (ps : List Stated)
    (g : Stated) : siteDerivationFor src c st (.entails ps g) = rowDerives st (.entails ps g) := rfl

/-- A relation that no frame meets. -/
def never : Stated := .rel (rLe (tK 1) (tK 0))

/-- A fact with no condition and no route that a frame decides to be true. -/
def simple {σ : StateSetting} (f : RelFrame σ.toRelSetting) (g : Fact) : Bool :=
  g.route.isNone && decide (g.source ≠ .type) && decideStated σ.toRelSetting f g.stated

/-- A state with no root and no join whose facts a valuation makes true, and in
which the site derives the relation no frame meets, refutes `DerivesSound`. -/
theorem unsound {src : Source} (c : SrcCode (siteStateSetting src)) {st : SiteState src} (v : SValuation)
    (history : (siteStateSetting src).History) (roots : st.roots = []) (joins : st.joins = [])
    (true_ : st.facts.all (simple (frameOf _ st (evalAll _ v st) {} {} history)) = true)
    (derived : rowDerives st (.entails [] never) = true)
    (false_ : decideStated (siteStateSetting src).toRelSetting
      { entry := {}, now := {}, history, roots := [] } never = false) :
    ¬ DerivesSound (siteStateSetting src) (siteDerivationFor src c) := by
  intro sound
  have model : ModelsUnder (siteStateSetting src) st { entry := {}, now := {}, history, roots := [] } v := by
    refine ⟨fun e mem => ?_, rfl, fun e mem => ?_, fun e mem => ?_, fun x r ver h _ there => ?_, fun r mem => ?_,
      fun g mem _ => ?_⟩
    · rw [joins] at mem
      cases mem
    · cases mem
    · cases mem
    · rw [roots] at there
      cases there
    · rw [roots] at mem
      cases mem
    · have one := List.all_eq_true.mp true_ g mem
      simp only [simple, Bool.and_eq_true, decide_eq_true_eq] at one
      exact ⟨fun _ => decideStated_holds one.2, fun type_ => absurd type_ one.1.2⟩
  let frame : RelFrame (siteStateSetting src).toRelSetting :=
    { entry := {}, now := {}, history, roots := [] }
  have sources : FrameSources (siteStateSetting src) st v frame (Obligation.entails [] never).readUses := by
    constructor
    · intro r mem
      rw [roots] at mem
      cases mem
    · intro u mem
      change u ∈ ([] : List ReadUse) at mem
      cases mem
  have constants : ConstantsInStore (siteStateSetting src).toRelSetting frame := by
    intro x ty k _
    refine ⟨rfl, ?_⟩
    intro z h _ found
    change none = some h at found
    cases found
  have holds := sound st (.entails [] never) frame v ((plain_entails c st [] never).trans derived) model rfl
    sources constants
  have met := holds fun p mem => by cases mem
  have : decideStated (siteStateSetting src).toRelSetting
      { entry := {}, now := {}, history, roots := [] } never = true := by
    simpa [never, decideStated, Holds] using met
  rw [this] at false_
  cases false_

def family (hi : Int) : Fact :=
  ⟨"bound", [], .range ⟨"", [⟨"j", tK 5, tK hi⟩], [], [rLe (.name "q") (.name "j")]⟩, .row, none⟩

/-- `q` is a value of its own, at least 5, and at most each `j` from 5 below `hi`. -/
def holding (src : Source) (facts : List Fact) : SiteState src :=
  { nodes := [⟨"q", .val .own, (siteStateSetting src).int 64 false⟩], facts }

def least : Fact := ⟨"least", [], .rel (rLe (tK 5) (.name "q")), .row, none⟩

def five : SValuation :=
  { base := fun _ => none, own := fun x => if x == "q" then some (.owned (.int 64 false 5)) else none,
    took := fun _ => none, place := fun _ => none }

def source : Source := SiteStates.computed 3

def truths (facts : List Fact) (history : (siteStateSetting source).History) : Bool :=
  facts.all (simple (frameOf _ (holding source facts) (evalAll _ five (holding source facts)) {} {} history))

-- Both facts are true of `q = 5`, and the false relation is derived from them.
#guard truths [least, family 6] ([] : ValidityDigest)
#guard (rowProblem (holding source [least, family 6]) (.entails [] never)).any fun selected =>
  selected.facts.any fun g => g.id == "bound at 4" &&
    !(simple (frameOf _ selected (evalAll _ five selected) {} {} ([] : ValidityDigest)) g)
#guard rowDerives (holding source [least, family 6]) (.entails [] never)
#guard !(decideStated (siteStateSetting source).toRelSetting
  { entry := {}, now := {}, history := ([] : ValidityDigest), roots := [] } never)
-- Without the family nothing false is derived.
#guard !(rowDerives (holding source [least]) (.entails [] never))

#print axioms unsound

end RowDerivation
