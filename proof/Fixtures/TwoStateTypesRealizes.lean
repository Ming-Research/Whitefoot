import Fixtures.OwnershipAtomicRealizes
import Fixtures.TwoStateTypesWalk1
import Fixtures.TwoStateTypesWalk2

/-!
# The programs that create objects of two state types realize (#1943)

`TwoStateTypes.lean` gives the programs and the split of the second one's walk.
-/

namespace OwnFixture

open Kernel

/-! ## The first program realizes -/

theorem bothTypes_walk :
    walk bothTypes ({} : Env).unordered (realizedTest bothTypes) (createdAlong bothTypes) typedEnd 19
      (createdStart bothTypes) (Machine.start bothTypes) = true := by
  decide +kernel

/-- The program that creates objects of two types realizes its program under
every environment. -/
theorem bothTypes_realizes (env : Env) :
    RealizesProgram bothTypes env cells bothTypes.pr bothTypes.prog { node := fun p => some p }
      (fun _ _ => Sym.own) := by
  refine realizes_of_walk (by decide +kernel) rfl (.empty rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel))
    (lowering_creationsWalkTheirType bothTypes rfl) cells_lawful (by decide +kernel) (insOf_eq bothTypes (by decide +kernel)) bothTypes_walk
    (realizedTest_parts bothTypes) ?_ env
  intro m _ _ _ _ _ _ fn j _ p q h
  change false = true at h
  contradiction

/-- Every machine it reaches meets the premises of the statements about
runs. -/
theorem bothTypes_premises (env : Env) (m : Machine Pt)
    (hr : Reaches bothTypes env (Machine.start bothTypes) m) :
    RunPremises bothTypes env cells bothTypes.pr bothTypes.prog { node := fun p => some p }
      (fun _ _ => Sym.own) m :=
  runPremises_of_walk bothTypes_realizes (insOf_eq bothTypes (by decide +kernel)) bothTypes_walk
    (realizedTest_parts bothTypes) (realizedTest_live bothTypes) typedEnd_ok typedEnd_raceFree (fun _ _ _ => rfl)
    (by decide +kernel) (fun _ _ _ => FrozenContentsFit.of_no_handles fun _ => rfl)
    (realizedTest_words bothTypes) env m hr

/-! ## The second program realizes -/

theorem branchTypes_parts : ∀ k, k < 20 → branchPart k = true
  | 0, _ => branchTypes_part0
  | 1, _ => branchTypes_part1
  | 2, _ => branchTypes_part2
  | 3, _ => branchTypes_part3
  | 4, _ => branchTypes_part4
  | 5, _ => branchTypes_part5
  | 6, _ => branchTypes_part6
  | 7, _ => branchTypes_part7
  | 8, _ => branchTypes_part8
  | 9, _ => branchTypes_part9
  | 10, _ => branchTypes_part10
  | 11, _ => branchTypes_part11
  | 12, _ => branchTypes_part12
  | 13, _ => branchTypes_part13
  | 14, _ => branchTypes_part14
  | 15, _ => branchTypes_part15
  | 16, _ => branchTypes_part16
  | 17, _ => branchTypes_part17
  | 18, _ => branchTypes_part18
  | 19, _ => branchTypes_part19
  | _ + 20, h => absurd h (by omega)

theorem branchTypes_top :
    walkTopWith branchTypes ({} : Env).unordered (realizedTest branchTypes) (createdAlong branchTypes) typedEnd
      branchFrontier 10 (createdStart branchTypes) (Machine.start branchTypes) = true := by
  decide +kernel

theorem branchTypes_walk :
    walk branchTypes ({} : Env).unordered (realizedTest branchTypes) (createdAlong branchTypes) typedEnd 60
      (createdStart branchTypes) (Machine.start branchTypes) = true :=
  walk_of_split_at (n := 50) (d := 10) branchTypes_top (walkAt_of_parts (n := 20) (by decide) branchTypes_parts)

/-- The program whose branches create one object at different types realizes
its program under every environment. -/
theorem branchTypes_realizes (env : Env) :
    RealizesProgram branchTypes env cells branchTypes.pr branchTypes.prog { node := fun p => some p }
      (fun _ _ => Sym.own) := by
  refine realizes_of_walk (by decide +kernel) rfl (.empty rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel))
    (lowering_creationsWalkTheirType branchTypes rfl) cells_lawful (by decide +kernel) (insOf_eq branchTypes (by decide +kernel)) branchTypes_walk
    (realizedTest_parts branchTypes) ?_ env
  intro m _ _ _ _ _ _ fn j _ p q h
  change false = true at h
  contradiction

/-- Every machine it reaches meets the premises of the statements about
runs. -/
theorem branchTypes_premises (env : Env) (m : Machine Pt)
    (hr : Reaches branchTypes env (Machine.start branchTypes) m) :
    RunPremises branchTypes env cells branchTypes.pr branchTypes.prog { node := fun p => some p }
      (fun _ _ => Sym.own) m :=
  runPremises_of_walk branchTypes_realizes (insOf_eq branchTypes (by decide +kernel)) branchTypes_walk
    (realizedTest_parts branchTypes) (realizedTest_live branchTypes) typedEnd_ok typedEnd_raceFree (fun _ _ _ => rfl)
    (by decide +kernel) (fun _ _ _ => FrozenContentsFit.of_no_handles fun _ => rfl)
    (realizedTest_words branchTypes) env m hr

end OwnFixture
