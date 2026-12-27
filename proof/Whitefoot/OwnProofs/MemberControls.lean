import Whitefoot.OwnProofs.MemberStack

/-!
# The edges read by the ownership induction

The executable check follows source points. The induction follows the
points of its projected rows. At a launch both follow the edge to the
first member. At a member's call, the machine saves an empty return
where the check uses the point of the frame that will be exposed.
-/

namespace Kernel.InOrder

variable {P Ty : Type} {n : NodeMap P Ty}

/-- A successful check of a member's resume identifies its node without
executing the next member early. -/
theorem resume_node [PointReading P] {f g : Frame P}
    (ok : MemberControl.resumes n f g = true) :
    n.memberEnd f.point = n g.point ∧ n f.point = none ∧ (n.memberEnd g.point) = none := by
  simp only [MemberControl.resumes, Bool.and_eq_true, Option.isNone_iff_eq_none] at ok
  obtain ⟨p, found, after⟩ := (Option.any_eq_true _ _).mp ok.2
  obtain ⟨here, ordinary⟩ := Bool.and_eq_true_iff.mp after
  exact ⟨found.trans (beq_iff_eq.mp here).symm, ok.1.1.1, Option.isNone_iff_eq_none.mp ordinary⟩

section
variable [DecidableEq Ty] (c : Ctx Ty) (fn : Nat) (prog : OwnProgram Ty) (val : Valuation)
  (a : AState Ty) (evs : List (Ev Ty)) (store : Store) (act : ActId)

/-- The continuation of a member call is the following statement's
input state. The point saved by the machine itself still has no row of
the ownership body. -/
theorem call_matches {resume below : P} (entry : P) (args : List (String × Held))
    (x : ActId) (fs : List (Frame P)) (edge : n.memberEnd resume = n below) :
    controlMatches c fn prog (nodes n) val a evs store act
      (.call (.own entry) args [] (.returning resume x fs)) =
    controlMatches c fn prog n val a evs store act (.call entry args [] below) := by
  have next : nodes n (.returning resume x fs) = n below := edge
  have first : nodes n (.own entry) = n entry := rfl
  simp only [controlMatches, next, first]

/-- Every ordinary control uses the same points as before. A launch
must have passed the source chain check before its first edge is used. -/
theorem starter_matches [PointReading P] {f : Frame P} {rest : List (Frame P)} {k : Nat} {node : Node Ty}
    {ctl seen : Control P} (ownAct : f.readAct = f.act)
    (ok : MemberControl.read c.body fn n f rest k node ctl = some seen) :
    controlMatches c fn prog (nodes n) val a evs store act (control none ctl) =
    controlMatches c fn prog n val a evs store act seen := by
  cases ctl with
  | overlap ms cells next =>
    cases ms with
    | nil => cases ok
    | cons p ms =>
      obtain ⟨pt, args⟩ := p
      simp only [MemberControl.read] at ok
      split at ok
      · cases ok
        rfl
      · cases ok
  | create kind _ _ _ _ =>
    simp only [MemberControl.read, ownAct, beq_self_eq_true, ↓reduceIte] at ok
    cases ok
    cases kind <;> rfl
  | _ =>
    simp only [MemberControl.read, ownAct, beq_self_eq_true, ↓reduceIte] at ok
    cases ok
    rfl

/-- At a member the only possible control is a call with no destination.
Its argument names, callee and edge are checked exactly as at the source
point, including when the source check rejects one of them. -/
theorem member_matches [PointReading P] {f : Frame P} {rest : List (Frame P)} {k : Nat} {node : Node Ty}
    {ctl seen : Control P} (member : f.readAct ≠ f.act)
    (ok : MemberControl.read c.body fn n f rest k node ctl = some seen) :
    controlMatches c fn prog (nodes n) val a evs store act (control (some (f.act, rest)) ctl) =
    controlMatches c fn prog n val a evs store act seen := by
  have different : (f.readAct == f.act) = false := beq_eq_false_iff_ne.mpr member
  cases ctl with
  | overlap ms cells next =>
    cases ms with
    | nil => cases ok
    | cons p ms =>
      obtain ⟨pt, args⟩ := p
      simp [MemberControl.read, MemberControl.launch, different] at ok
  | call entry args dests resume =>
    cases dests with
    | cons => simp [MemberControl.read, different] at ok
    | nil =>
      cases rest with
      | nil => simp [MemberControl.read, different] at ok
      | cons g gs =>
        simp only [MemberControl.read, different, Bool.false_eq_true, ↓reduceIte] at ok
        split at ok
        · rename_i valid
          cases ok
          have edge := (resume_node (Bool.and_eq_true_iff.mp valid).2).1
          exact call_matches c fn prog val a evs store act entry args f.act (g :: gs) edge
        · cases ok
  | _ => simp [MemberControl.read, different] at ok

end

section
variable [PointReading P] [DecidableEq Ty]

/-- The continuation of an ordinary call stays in its own frame. A call
made by a member saves the frames the empty return will expose. -/
def saved (f : Frame P) (rest : List (Frame P)) : Option (ActId × List (Frame P)) :=
  if f.readAct == f.act then none else some (f.act, rest)

/-- Check the machine's control before reading the row in the starter.
In particular, a launch cannot become a goto just by naming a valid first
member, and the last call cannot resume at an unrelated point. -/
def checkedRow (c : Ctx Ty) (fn : Nat) (prog : OwnProgram Ty) (n : NodeMap P Ty)
    (val : Valuation) (a : AState Ty) (node : Node Ty) (st : Store) (before : Nat → Option Store)
    (f : Frame P) (rest : List (Frame P)) (started : Nat) (res : RowResult P) : Bool :=
  let allowed := match res with
    | .stuck _ => true
    | .ok _ _ ctl => (MemberControl.read c.body fn n f rest started node ctl).isSome
  allowed && stepRealizesAt (some (c, a, node)) val prog (nodes n) fn st f.readAct before
    (stack n (f :: rest)) (result (control (saved f rest)) res)

/-- At a defined row the control checked in the induction is the one
the source check follows. The two checks also agree on a wrong callee. -/
theorem checked_control {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {val : Valuation}
    {a : AState Ty} {node : Node Ty} {st store : Store} {before : Nat → Option Store}
    {f : Frame P} {rest : List (Frame P)} {started : Nat} {es : List RowEvent} {ctl : Control P}
    (ok : checkedRow c fn prog n val a node st before f rest started (.ok store es ctl) = true) :
    ∃ seen, MemberControl.read c.body fn n f rest started node ctl = some seen ∧
      controlMatches c fn prog n val a node.evs store f.readAct seen = true := by
  obtain ⟨allowed, acts⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨seen, read⟩ := Option.isSome_iff_exists.mp allowed
  refine ⟨seen, read, ?_⟩
  simp only [result, stepRealizesAt, stepActs, Bool.and_eq_true] at acts
  have matched := acts.1.1.2
  by_cases eq : f.readAct = f.act
  · rw [show saved f rest = none by simp [saved, eq],
      starter_matches c fn prog val a node.evs store f.readAct eq read] at matched
    exact matched
  · rw [show saved f rest = some (f.act, rest) by simp [saved, eq],
      member_matches c fn prog val a node.evs store f.readAct eq read] at matched
    exact matched

end

end Kernel.InOrder
