import Fixtures.QueryAnswers
import Whitefoot.ViewsAgree
import Whitefoot.QueryOrigins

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
    (paths : QueryOrigins.Paths asked a u f.act val) :
    AnswerLaws tc prog derive heads pr m f fn j st a u val := by
  apply lawsAt store pt sound questions rows
  exact QueryOrigins.inputs pt asked paths (fun b h => (rows b h).formation)

end Kernel.ArrivalValues

namespace Kernel.ArrivalValues.QueryOrigins

open PageProbe

private def written : Position String :=
  ⟨⟨.binding "xs", [.range "small" 0 1]⟩, 0, .range "small" 0 1, rfl⟩

private def asking : Site rangeBody 0 :=
  { node := { evs := [.formRef "r" written.place], succ := [], back := none, counted := none }
    before := [], event := .formRef "r" written.place, after := [], lookup := rfl, split := rfl
    operands := .bound written, op := .range base 0 1, source := rfl }

example : usedAt rangeCells yes rangeBody 0 asking.before asking.event (.leLen 1 base) = true ∧
    asking.op.tests (.leLen 1 base) = true := by decide +kernel

example {p : RPlace String} (test : asking.op.tests (.leLen 1 p) = true) : p = base :=
  boundBase (x := written) (q := .leLen 1 p) asking.source test rfl

#guard !(asking.op.tests (.leLen 0 base)) && !(asking.op.tests (.leLen 1 other))
#guard (Operation.distinct 1 2 : Operation String).tests (.ne 2 1)
#guard (Operation.outside 1 2 3 : Operation String).tests (.lt 1 2)
#guard (Operation.disjoint 1 2 3 4 : Operation String).tests (.le 4 1)
#guard (Operation.index base 2).tests (.ltLen 2 base)

-- Equal step kinds alone would allow the wrong storage.
private def nested (field : Nat) : Position String :=
  ⟨⟨.binding "xs", [.field field, .index "small" 1]⟩, 1, .index "small" 1, rfl⟩

private def under (field : Nat) : RPlace String := ⟨.binding "xs", [.field field]⟩

example {p : RPlace String} (test : (Operation.index (under 0) 1).tests (.ltLen 1 p) = true) :
    p ≠ under 1 := by
  have eq := boundBase (x := nested 0) (q := .ltLen 1 p) (p := p) rfl test rfl
  rw [eq]
  decide

-- A read of 1 cannot supply a later offset of 2.
example : ¬ OffsetReads PageProbe.body 0 a contents (fun _ => 2) := by
  intro reads
  obtain ⟨_, _, h⟩ := reads _ _ rfl rfl 0 rfl (by decide) (0, "i") rfl
  cases h

private def ends : List (StepR String) := [.range "Array<u64>" 0 1]

private def together (r s : Nat) : Valuation
  | .header 2 "r" _ _ _ => r
  | .header 2 "s" _ _ _ => s
  | _ => 0

private def arrives (v : Valuation) :=
  Joins.HeaderAgree v (emptyAt 0) 2 "r" (.binding "xs") [] ends ∧
  Joins.HeaderAgree v (emptyAt 1) 2 "s" (.binding "xs") [] ends

example : arrives (together 0 1) := by
  constructor <;> exact ⟨fun _ _ _ => rfl, trivial⟩

example : ¬ arrives (together 1 0) := by
  intro swapped
  have first := swapped.1
  simp only [ends, Joins.HeaderAgree] at first
  have bad : (1 : Nat) = 0 := first.1 0 0 rfl
  contradiction

example (v : Valuation) (ok : arrives v) :
    v (HeaderIdentity.identity 1) = 0 ∧ v (.header 2 "s" (.binding "xs") [.range] 0) = 1 :=
  ⟨atStep [] (.range "Array<u64>" 0 1) [] [] ok.1 (i := 1) (e := 1) rfl,
   atStep [] (.range "Array<u64>" 0 1) [] [] ok.2 (i := 0) (e := 0) rfl⟩

-- The two empty selections and lengths cannot distinguish the exchange.
private def rangeAt (g : String) : RPlace String :=
  (⟨.binding "xs", ends⟩ : RPlace String).atHeader 2 g

#guard [together 0 1, together 1 0].all fun v =>
  ["r", "s"].all fun g =>
    match concretize OwnFixture.cells v emptyStore a (rangeAt g) with
    | some (.elems b []) => b == xs.run && lenOf OwnFixture.cells v emptyStore a (rangeAt g) == some 0
    | _ => false

#guard lenOf OwnFixture.cells (changeKeys (values 0)) (store 0) a (rangeAt "r") == some 1

-- Only the known index survives the shortening. The suffix was read
-- under the old valuation and the lemma uses the retained prefix.
example {v old : Valuation}
    (ok : Joins.HeaderAgree v old 2 "c" (.binding "xs") []
      [.index "Array<u64>" 0, .field 1]) :
    v (.header 2 "c" (.binding "xs") [.index] 0) = old 0 :=
  atStep [] (.index "Array<u64>" 0) [] []
    (Joins.HeaderAgree.take [] [.index "Array<u64>" 0, .field 1] 1 ok) (i := 0) (e := 0) rfl

-- Installation uses the whole valuation function, including off-prefix frames.
example {T P : Type} (vm : ViewMap) (node : P → Option (Nat × Nat))
    (r : Realization T P) (val : Machine P → Frame P → Valuation)
    (forward : ∀ pt fn j, node pt = some (fn, j) → r.site pt = some (vm.name fn, vm.node fn j))
    (back : ∀ pt name i, r.site pt = some (name, i) → ∃ fn j, node pt = some (fn, j)) :
    RunsAgree vm node { r with val := val } val :=
  ⟨forward, back, fun _ _ => rfl⟩

end Kernel.ArrivalValues.QueryOrigins
