module

public import Whitefoot.OwnProofs.MemberMachines

/-!
# The edges read by the ownership induction

The executable check follows source points. The induction follows the
points of its projected rows. At a launch both follow the edge to the
first member. At a member's call, the machine saves an empty return
where the check uses the point of the frame that will be exposed.
-/

@[expose] public section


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
    {checkedStore : Store} (ok : MemberControl.read checkedStore c.body fn n f rest k node ctl = some seen) :
    controlMatches c fn prog (nodes n) val a evs store act (control f.point none ctl) =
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
theorem member_matches [PointReading P] {f : Frame P} {rest hidden : List (Frame P)} {k : Nat} {node : Node Ty}
    {ctl seen : Control P} (member : f.readAct ≠ f.act)
    {checkedStore : Store} (ok : MemberControl.read checkedStore c.body fn n f rest k node ctl = some seen) :
    controlMatches c fn prog (nodes n) val a evs store act (control f.point (some (f.act, hidden)) ctl) =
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
          exact call_matches c fn prog val a evs store act entry args f.act hidden edge
        · cases ok
  | _ => simp [MemberControl.read, different] at ok

end

section
variable [PointReading P] [DecidableEq Ty]

/-- The continuation of an ordinary call stays in its own frame. A call
made by a member saves the frames the empty return will expose. -/
def saved (n : NodeMap P Ty) (f : Frame P) (rest : List (Frame P)) : Option (ActId × List (Frame P)) :=
  if f.readAct == f.act then none else
    some (f.act, ((stack n rest).head?.map expand).getD [])

/-- Check the machine's control before reading the row in the starter.
In particular, a launch cannot become a goto just by naming a valid first
member, and the last call cannot resume at an unrelated point. -/
def checkedRow (c : Ctx Ty) (fn : Nat) (prog : OwnProgram Ty) (n : NodeMap P Ty)
    (val : Valuation) (a : AState Ty) (node : Node Ty) (st : Store) (before : Nat → Option Store)
    (f : Frame P) (rest : List (Frame P)) (started : Nat) (res : RowResult P) : Bool :=
  let allowed := match res with
    | .stuck _ => true
    | .ok store _ ctl => (MemberControl.read store c.body fn n f rest started node ctl).isSome
  allowed && stepRealizesAt (some (c, a, node)) val prog (nodes n) fn st f.readAct before
    (stack n (f :: rest)) (result (control f.point (saved n f rest)) res)

/-- At a defined row the control checked in the induction is the one
the source check follows. The two checks also agree on a wrong callee. -/
theorem checked_control {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {val : Valuation}
    {a : AState Ty} {node : Node Ty} {st store : Store} {before : Nat → Option Store}
    {f : Frame P} {rest : List (Frame P)} {started : Nat} {es : List RowEvent} {ctl : Control P}
    (ok : checkedRow c fn prog n val a node st before f rest started (.ok store es ctl) = true) :
    ∃ seen, MemberControl.read store c.body fn n f rest started node ctl = some seen ∧
      controlMatches c fn prog n val a node.evs store f.readAct seen = true := by
  obtain ⟨allowed, acts⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨seen, read⟩ := Option.isSome_iff_exists.mp allowed
  refine ⟨seen, read, ?_⟩
  simp only [result, stepRealizesAt, stepActs, Bool.and_eq_true] at acts
  have matched := acts.1.1.2
  by_cases eq : f.readAct = f.act
  · rw [show saved n f rest = none by simp [saved, eq],
      starter_matches c fn prog val a node.evs store f.readAct eq read] at matched
    exact matched
  · rw [show saved n f rest = some (f.act, ((stack n rest).head?.map expand).getD []) by simp [saved, eq],
      member_matches c fn prog val a node.evs store f.readAct eq read] at matched
    exact matched

/-- A statement runs in its own frame or speaks for the frame underneath
it. A member's private activation carries no destination or children. -/
def speaks (n : NodeMap P Ty) (f : Frame P) (rest : List (Frame P)) : Prop :=
  f.readAct = f.act ∨
    f.act ≠ f.readAct ∧ f.dests = [] ∧ f.children = [] ∧ n.memberEnd f.point = none ∧
      ∃ g gs, stack n rest = g :: gs ∧ f.readAct = g.act

omit [DecidableEq Ty] in
/-- The empty return exposes the next statement without changing the
starter's activation, destinations, children or ownership state. Only
the point and origin of the speaking frame change. -/
theorem returning_stack {f below : Frame P} {rest : List (Frame P)} {r : Row P}
    {g : Frame (Point P)} {gs : List (Frame (Point P))}
    (endRow : MemberControl.ends n f below r = true) (ds : f.dests = []) (cs : f.children = [])
    (tail : stack n (below :: rest) = g :: gs) (act : g.act = below.readAct)
    (node : nodes n g.point = n below.point) :
    let pt := Point.returning f.point f.act (expand g)
    stack n (f :: below :: rest) = { g with point := pt, origin := f.origin } :: gs ∧
      nodes n pt = nodes n g.point := by
  obtain ⟨_, absent, diff, same, p, state, after, _⟩ := MemberControl.handover endRow
  have resume : n.memberEnd f.point = some p := by
    simpa [NodeMap.stateNode, absent] using state
  have reads := same.trans act.symm
  constructor
  · change push n f (stack n (below :: rest)) = _
    rw [tail, member_push n f g gs diff reads ds cs]
    simp only [represent, resume, Option.isSome_some, ↓reduceIte, reads]
  · exact resume.trans (node.trans after).symm

variable {C : Type} [Code C P]

omit [DecidableEq Ty] in
/-- The speaking frame is the head used by the induction. It recovers
the executing frame for the valuation and the original activation for
row lookup, even when frames wait below the starter. -/
theorem speaking_head (code : C) {f : Frame P} {rest : List (Frame P)}
    (ok : speaks n f rest) :
    ∃ g gs, stack n (f :: rest) = g :: gs ∧ original g = f ∧ g.act = f.readAct ∧
      nodes n g.point = n f.point ∧
      Code.rowAt (Program.mk code) g.point g.act =
        row (control f.point (saved n f rest)) (Code.rowAt code f.point f.act) := by
  rw [show stack n (f :: rest) = push n f (stack n rest) from rfl]
  rcases ok with same | ⟨different, ds, cs, entry, g, gs, tail, same⟩
  · refine ⟨own f, _, own_push n f _ same, rfl, same.symm, rfl, ?_⟩
    rw [show saved n f rest = none by simp [saved, same]]
    rfl
  · rw [tail, member_push n f g gs different same ds cs]
    refine ⟨represent n f g, gs, rfl, ?_, rfl, ?_, ?_⟩
    · exact (List.cons.inj (expand_represent n f g ds cs)).1
    · simp only [represent, entry, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rfl
    · have keep : saved n f rest = some (f.act, expand g) := by
        simp [saved, different.symm, tail]
      rw [keep]
      simp only [represent, entry, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- The entire row check transfers to the induction, including the stores
before individual accesses and the values assigned to captured indices. -/
theorem projected_row (clock : Numbering) (R : Realized C P Ty) (m : Machine P) (st : Strand P)
    (f : Frame P) (rest : List (Frame P)) (fn j : Nat) (c : Ctx Ty) (a : AState Ty) (node : Node Ty)
    (frames : st.frames = f :: rest) (top : speaks R.nodeOf f rest)
    (atNode : nodeAt? R.tc R.prog R.pr fn j = some (c, a, node))
    (ok : checkedRow c fn R.prog R.nodeOf (R.val m f) a node m.store (rowStoreBefore R.code m st f)
      f rest (m.counts f.origin).started (R.result m st f) = true) :
    let u := project clock R.nodeOf m
    let t := strand Point.own (stack R.nodeOf) clock.number st
    ∃ g gs, t.frames = g :: gs ∧ original g = f ∧ g.act = f.readAct ∧ nodes R.nodeOf g.point = R.nodeOf f.point ∧
      stepRealizes R.tc (valuation clock R.val u g) R.prog (nodes R.nodeOf) R.pr fn j u.store g.act
        (rowStoreBefore (Program.mk R.code) u t g) t.frames
        (execRow t.reach (Code.rowAt (Program.mk R.code) g.point g.act) u.store []) = true := by
  intro u t
  obtain ⟨g, gs, shape, orig, act, pointEq, code⟩ := speaking_head R.code top
  have stackEq : t.frames = stack R.nodeOf (f :: rest) := congrArg (stack R.nodeOf) frames
  refine ⟨g, gs, stackEq.trans shape, orig, act, pointEq, ?_⟩
  have reads := before R.code m u st t f g rfl rfl _ code
  unfold stepRealizes
  have values : valuation clock R.val u g = R.val m (original g) := valuation_project clock R.nodeOf R.val m
    (stack_still R.nodeOf (f :: rest) g (by rw [shape]; exact List.mem_cons_self))
  rw [atNode, reads, code, exec, act, stackEq, values, orig]
  exact (Bool.and_eq_true_iff.mp ok).2

end

end Kernel.InOrder
