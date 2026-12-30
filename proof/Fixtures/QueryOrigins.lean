import Fixtures.HeaderIdentities
import Whitefoot.QuerySites

/-! # Current reads and the origin of value comparisons -/

namespace Kernel.ArrivalValues

section
open HeaderIdentity

-- An identity can compare equal to itself even at a node with no events.
private def idleBody : Body String :=
  { body with nodes := [{ evs := [], succ := [], back := none, counted := none }] }

private def reflexiveQuery : Query String := .le Element.subscript Element.subscript

#guard prOfStates ObligationProblem.derives HeaderIdentity.heads [idleBody] (fun _ _ => some Element.head) 0 0 reflexiveQuery
#guard !generated OwnFixture.cells (fun _ _ => true) idleBody 0 reflexiveQuery
end

-- The current frame has physical observations but no proof of its answers.
example {σ : StateSetting} {T P : Type} [DecidableEq T] {tc : TypeCells T}
    {prog : OwnProgram T} {pr : Nat → Nat → Query T → Bool} {heads : Nat → Nat → Option String}
    {derive : State σ → Obligation → Bool} {fn j : Nat} {st : State σ} {a : ArrivalAt σ}
    {m : Machine P} {f : Frame P} {u : SValuation} {val : Valuation}
    (store : a.store = m.store) (pt : AtPoint st a u) (sound : DerivesSound σ derive)
    (questions : Questions tc prog pr fn j st)
    (rows : ∀ b h, RowReads (questions.sites b h) a f.act val)
    (asked : QueryOrigins.Coverage tc prog heads pr fn j st)
    (paths : QueryOrigins.Paths tc prog (heads fn) fn j st a u f.act val) :
    AnswerLaws tc prog derive heads pr m f fn j st a u val := by
  apply lawsAt store pt sound questions rows
  exact QueryOrigins.inputs pt asked paths (fun b h => (rows b h).formation)

end Kernel.ArrivalValues
