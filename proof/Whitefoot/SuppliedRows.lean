import Whitefoot.ViewsAgree
import Whitefoot.StateCallLengths

/-! # Declaration and event checks for calls of supplied definitions -/

namespace Kernel

variable {T K : Type} [DecidableEq T]

/-- The resolver for a supplied declaration reads parameter-relative paths.
It has no node index. The ordinary node checks still apply to source code. -/
def suppliedRowsAgree (bodies : OwnProgram T) (prog : Prog T K)
    (states : String → Nat → OverlapAt T) (vm : ViewMap) (decl : String → OverlapAt T) : Bool :=
  functionsAgree bodies prog vm && signaturesAgree bodies prog vm &&
  bodiesAgree bodies prog states vm && rowsAgree bodies prog states vm &&
  functionsAll bodies prog vm fun _ b f =>
    f.body.isSome || f.host || (f.boundary.supplied && (decl f.name).sameRow f.boundary.row b.row)

/-- A call event must actually have the row that argumentsAt compares.
A start has a value vector instead. Require its declaration too. -/
def eventRowPresent (bodies : OwnProgram T) (e : Ev T) : Bool :=
  match e with
  | .start k .. => bodies[k]?.isSome
  | .call .. | .update .. => (e.calledRow bodies).isSome
  | _ => false

/-- Keep the static callee number and the caller node tied to this event.
The selected implementation can have another number. -/
def suppliedEvent [TypeSys T] (tc : TypeCells T) (bodies : OwnProgram T) (prog : Prog T K)
    (states : String → Nat → OverlapAt T) (vm : ViewMap) (fn : Nat)
    (pr : Nat → Query T → Bool) (j : Nat) (st : AState T) : Bool := Id.run do
  let some body := bodies[fn]? | return false
  let some e := (body.nodes[j]?).bind (·.evs.getLast?) | return false
  let c : Ctx T := { tc, pr, body, node := j }
  return eventRowPresent bodies e &&
  (match e with
   | .start k .. => (boundaryOf prog (vm.name k)).any fun b =>
       b.params.all (·.mode == .owned) && (eff1Check b.params b.row).isNone
   | _ => true) &&
  ((viewAt prog states vm fn c.node).any fun (_, v, n, _) => sameNode vm fn (v.node n) e) &&
  argumentsAt tc bodies prog states vm fn c st e && writesFromRows bodies

omit [DecidableEq T] in
/-- WAIT-3 and EFF-1 together leave a start with no row entries.
The reads and moves of the launching expression still belong to the caller. -/
theorem start_row_empty [TypeSys T] {b : Boundary T K}
    (values : ∀ p ∈ b.params, p.mode = .owned) (formed : eff1Check b.params b.row = none) :
    b.row = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨p, hp, _⟩ := List.mem_map.mp (eff1Check_entry formed he).1
  obtain ⟨mem, diff⟩ := List.mem_filter.mp hp
  simp [values p mem] at diff

end Kernel
