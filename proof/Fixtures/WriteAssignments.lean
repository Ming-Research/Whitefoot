import Whitefoot.CallProof.WriteApplication
import Whitefoot.CallProof.WriteAssignments

/-! # An unresolved assignment must retain its own ordinal [PAR-1] -/

namespace WriteAssignments
open Kernel Kernel.CallProof

example {c : MemberCtx} {p : SPos} {s target : Tree} {rest : List Tree}
    (kind : ownKinds .function (.node "set_stmt" (s :: target :: rest)) = some [.write])
    (unresolved : (c.placesAt p target
      (!callsOut c.prm c.src (.node "set_stmt" (s :: target :: rest))))[0]? = some none) :
    (c.plainAccesses p (.node "set_stmt" (s :: target :: rest)))[0]? =
      some { use := .write, place := none } :=
  set_target_at kind unresolved

example {c : MemberCtx} {p : SPos} {q : ResolvedPlace}
    (cell : c.cellOf q = none) :
    (regionAccess c p .write (some q)).place = some (c.name p q) ∧
    (regionAccess c p .write (some q)).defines = false := by
  exact ⟨by simp [regionAccess, MemberCtx.access, cell], (target_flags c p (some q)).1⟩

end WriteAssignments

open Kernel Kernel.CallProof in
example {T : Type} {tc : TypeCells T} {S : Store} {q : Place} {ty : T}
    {want : Option T} {v : Owned}
    (position : PositionTyped tc S q (some ty) want)
    (occupied : S.root? q.root = some (.owned v)) :
    ConcretePath tc ty v q.path want := position.owned_path occupied
