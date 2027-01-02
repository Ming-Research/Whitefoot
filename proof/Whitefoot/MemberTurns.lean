module

public import Whitefoot.HandBack
public import Whitefoot.MemberView
public import Whitefoot.Realizes

/-!
# The control of a member that is not a call

`MemberControl` compares the launch of a run of calls and the return of a call
with the edges of the starter's body. It cannot hold of a member that runs
statements of its own. Its launch asks each member's node to be a call. The
last statement of such a member goes to the member's end, a point that no node
has. An iteration that is not the last returns to the next iteration, while
the state at its end is that of the loop's end node.

This file states the control of those members:

- `launches`: the launch, against the edge from its node to the first member;
- `NodeMap.throughEnds`: the node a member's own row goes on at, its end taken
  for the statement that follows the member;
- `returnsTo` and `OrderedReturn`: the end, against the frame it exposes;
- `SiteCode.headerNames` and `savesRange`: what the header of a counted loop
  reads and saves for the iterations, which its node does not list.

For a call each of them is the rule of `MemberControl`.
-/

@[expose] public section


namespace Kernel

/-- The range a point that launches iterations holds. -/
def SourcePt.iterates (pt : SourcePt) : Option (Int × Int) :=
  match pt.caller with
  | some (.launch range _ _) => range
  | _ => none

/-- Whether a row launches a member that is not a call. -/
def RowResult.launchesOthers : RowResult SourcePt → Bool
  | .ok _ _ (.overlap ms _ _) => !ms.all fun x => x.1.callAct?.isSome
  | _ => false

/-- Whether a row goes to the launch of a counted loop's iterations. -/
def RowResult.iterates : RowResult SourcePt → Bool
  | .ok _ _ (.goto q) => q.iterates.isSome
  | _ => false

/-! ## The header of a counted loop that is a site -/

/-- The bindings of a counted loop's binder and upper endpoint. -/
def SiteCode.loopEnds (c : SiteCode) (fn : String) (q : SPos) : Option (String × String) :=
  ((c.base.source.fn? fn).bind fun f => posInfo f q).map fun pi => (loopBinder pi.stmt q, hiddenName "upper" q)

/-- The nonempty range the header of a counted loop that is a site finds in a
store. At any other point, and where the range is empty, there is none. -/
def SiteCode.headerRange (c : SiteCode) (store : Store) (act : ActId) (pt : SourcePt) : Option (Int × Int) :=
  if pt.phase == 2 && c.isLoop pt.fn pt.pos then
    match c.loopEnds pt.fn pt.pos with
    | some (x, u) =>
      match store.root? (.binding act x), store.root? (.binding act u) with
      | some (.owned (.int 64 false lower)), some (.owned (.int 64 false upper)) =>
        if lower < upper then some (lower, upper) else none
      | _, _ => none
    | none => none
  else none

/-- The outer references the header reads after the two endpoints, in the order
it reads them: those the loop names. Where the range is empty it reads none. -/
def SiteCode.headerNames (c : SiteCode) (store : Store) (act : ActId) (pt : SourcePt) : List String :=
  if (c.headerRange store act pt).isSome then
    ((c.base.source.fn? pt.fn).map fun f => usedRefs f [pt.pos]).getD []
  else []

/-- A node whose events are followed by reads of the references `names`. The
header's node lists the reads of the endpoints alone. Each further read is
compared as the read before the launch of a run is (`Ev.prepareRef`). -/
def Node.preparing {Ty : Type} (node : Node Ty) (names : List String) : Node Ty :=
  { node with evs := node.evs ++ names.map .prepareRef }

theorem Node.preparing_nil {Ty : Type} (node : Node Ty) : node.preparing [] = node := by
  obtain ⟨⟩ := node
  simp [Node.preparing]

section
variable {Ty : Type} [DecidableEq Ty]

/-- The header saves the range it read and, under its name, the value of each
reference in `names`, all of them bound on every way to it. -/
def savesRange (c : Ctx Ty) (a : AState Ty) (act : ActId) (range : Option (Int × Int)) (names : List String) :
    RowResult SourcePt → Bool
  | .ok store _ (.goto q) =>
    q.iterates == range && (range.isNone ||
      match q.caller with
      | some (.launch _ refs _) =>
        refs.map Prod.fst == names &&
          (refs.all fun x => (store.root? (.binding act x.1)).any x.2.sameRef) &&
          names.all fun x => (preparationRejection c a x).isNone
      | _ => false)
  | .ok .. => range.isNone
  | .stuck _ => true

/-! ## The nodes a member goes on at -/

/-- The node of each point with a member's end taken for the statement that
follows the member. -/
def NodeMap.throughEnds {P : Type} (nodes : NodeMap P Ty) : NodeMap P Ty := { nodes with node := nodes.stateNode }

/-- The nodes a frame's row goes on at. The last statement of a member that is
not a call goes to the member's end, whose state is the input of the statement
after the member. Any other frame goes on at nodes. -/
def NodeMap.forFrame (nodes : NodeMap SourcePt Ty) (f : Frame SourcePt) : NodeMap SourcePt Ty :=
  if f.point.inside.isSome then nodes.throughEnds else nodes

omit [DecidableEq Ty] in
theorem NodeMap.forFrame_plain {nodes : NodeMap SourcePt Ty} {f : Frame SourcePt} (plain : f.point.inside = none) :
    nodes.forFrame f = nodes := by
  simp only [NodeMap.forFrame, plain, Option.isSome_none, Bool.false_eq_true, ite_false]

namespace MemberControl

/-! ## The launch -/

/-- An edge of the launching body to the first statement of a member. A member
that runs no statement stands at its end. -/
def enters (b : Body Ty) (fn : Nat) (nodes : NodeMap SourcePt Ty) (prev : Node Ty) (pt : SourcePt) : Bool :=
  (nodes.stateNode pt).any fun (g, j) =>
    g == fn && decide (j < b.nodes.length) && (prev.succ.contains j || prev.back == some j)

/-- What member number `k` is given. An iteration's first argument is the
loop's binder, with the value of that iteration. Its other arguments and all
those of any other member follow `arguments`. -/
def given (tc : TypeCells Ty) (c : SiteCode) (store : Store) (b : Body Ty) (starter : Frame SourcePt) (k : Nat)
    (pt : SourcePt) (args : List (String × Held)) : Bool :=
  match starter.point.iterates with
  | none => arguments store b starter.act args
  | some (lower, _) =>
    match (pt.inside.bind fun w => c.loopEnds w.fn w.region.dropLast), args with
    | some (x, _), (y, .owned (.int 64 false v)) :: rest =>
      y == x && v == lower + k && !(rest.map Prod.fst).contains x &&
        (match b.decl? x with
          | some (t, .own) => fitsTy tc t (.int 64 false v)
          | _ => false) &&
        arguments store b starter.act rest
    | _, _ => false

/-- The launch of members that are not all calls. Its node has no event and an
edge to the first member, and for a counted loop to each iteration. The order
in which the members of a run follow one another is checked where each of them
ends (`returnsTo`). A member may begin at a loop head, which the edge from the
launch enters. -/
def launches (tc : TypeCells Ty) (c : SiteCode) (store : Store) (b : Body Ty) (fn : Nat) (nodes : NodeMap SourcePt Ty)
    (starter : Frame SourcePt) (started : Nat) (node : Node Ty) (members : List (SourcePt × List (String × Held)))
    (next : SourcePt) : Bool :=
  starter.readAct == starter.act && ({ starter with point := next } : Frame SourcePt).readAct == starter.act &&
    node.evs.isEmpty && !members.isEmpty &&
    (starter.point.iterates.all fun (lower, upper) => members.length == (upper - lower).toNat) &&
    members.zipIdx.all fun ((pt, args), k) =>
      let child := starter.origin ++ [started + k]
      let member : Frame SourcePt := { point := pt, origin := child, act := (child, 0) }
      member.readAct == starter.act && (pt.inside.any c.iteration == starter.point.iterates.isSome) &&
        given tc c store b starter k pt args &&
        ((k != 0 && starter.point.iterates.isNone) || enters b fn nodes node pt)

/-! ## The end -/

/-- Whether point `pt` is the first of the next iteration of the counted loop
whose end node is `p`. The end node returns to the header, the header goes to
the launch, and the launch goes to the body. -/
def reenters (prog : OwnProgram Ty) (nodes : NodeMap SourcePt Ty) (p : Nat × Nat) (pt : SourcePt) : Bool :=
  (nodes pt).any fun q => q.1 == p.1 && (prog[p.1]?).any fun b =>
    ((b.nodes[p.2]?).bind (·.back)).any fun h => (b.nodes[h]?).any fun header =>
      header.succ.any fun l => (b.nodes[l]?).any fun launch => launch.evs.isEmpty && launch.succ.contains q.2

/-- Whether two points are of iterations of one counted loop. -/
def sameLoop (c : SiteCode) (p q : SourcePt) : Bool :=
  match p.inside, q.inside with
  | some w, some v => c.iteration w && v.fn == w.fn && v.region == w.region
  | _, _ => false

/-- The frame a member exposes where it ends has the state the member leaves.
For a call this is `resumes`. Below a member that is not a call there may also
be a frame that is itself at a member's end with that state, or the next
iteration of the member's loop. -/
def returnsTo (c : SiteCode) (prog : OwnProgram Ty) (nodes : NodeMap SourcePt Ty) (member below : Frame SourcePt) :
    Bool :=
  resumes nodes member below ||
    (member.point.inside.isSome && (nodes member.point).isNone && member.act != member.readAct &&
      member.readAct == below.readAct &&
      (nodes.memberEnd member.point).any fun p =>
        ((nodes below.point).isNone && nodes.memberEnd below.point == some p) ||
          (sameLoop c member.point below.point && reenters prog nodes p below.point))

omit [DecidableEq Ty] in
theorem returnsTo_of_resumes {c : SiteCode} {prog : OwnProgram Ty} {nodes : NodeMap SourcePt Ty}
    {member below : Frame SourcePt} (h : resumes nodes member below = true) :
    returnsTo c prog nodes member below = true := by
  simp only [returnsTo, h, Bool.true_or]

omit [DecidableEq Ty] in
/-- For a frame that is no member's but a call's the two are one. -/
theorem returnsTo_plain {c : SiteCode} {prog : OwnProgram Ty} {nodes : NodeMap SourcePt Ty}
    {member below : Frame SourcePt} (plain : member.point.inside = none) :
    returnsTo c prog nodes member below = resumes nodes member below := by
  simp only [returnsTo, plain, Option.isSome_none, Bool.false_and, Bool.or_false]

omit [DecidableEq Ty] in
/-- The point of a member that returns has no node. -/
theorem returnsTo_noNode {c : SiteCode} {prog : OwnProgram Ty} {nodes : NodeMap SourcePt Ty}
    {member below : Frame SourcePt} (h : returnsTo c prog nodes member below = true) : nodes member.point = none := by
  simp only [returnsTo, resumes, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  rcases h with h | h
  · exact h.1.1.1
  · exact h.1.1.1.2

end MemberControl

/-- A return keeps the lower frame and the actual store at the end point.
Even a skipped write reads a binding. The steps record all those reads. -/
def OrderedReturn (prog : OwnProgram Ty) (nodes : NodeMap SourcePt Ty) (code : Started SiteCode)
    (m : Machine SourcePt) (st : Strand SourcePt) (f below : Frame SourcePt) : Prop :=
  (Code.rowAt code f.point f.act = .finish (.ret []) ∧
      MemberControl.returnsTo code.code prog nodes f below = true) ∨
    ∃ w : MemberAt, f.point.caller = some (.member w) ∧ code.code.hasMember w = true ∧
      f.point.phase = memberReturnPhase ∧ MemberControl.returnsTo code.code prog nodes f below = true ∧
      st.reach.redirect = [] ∧
      ∃ n ns u es, (w.bound.filter fun x => (Place.binding f.act x).outsideCopies) = n :: ns ∧
        HandBack.Steps f.act (w.owner f.act) st.reach (n :: ns) m.store [] u es

omit [DecidableEq Ty] in
/-- For a frame that is no member's but a call's the return is the one
`RowsRealize` asks for. -/
theorem orderedReturn_plain {prog : OwnProgram Ty} {nodes : NodeMap SourcePt Ty} {code : Started SiteCode}
    {m : Machine SourcePt} {st : Strand SourcePt} {f below : Frame SourcePt} (plain : f.point.inside = none) :
    OrderedReturn prog nodes code m st f below ↔
      MemberControl.ends nodes f below (Code.rowAt code f.point f.act) = true := by
  constructor
  · rintro (⟨row, back⟩ | ⟨w, role, _⟩)
    · rw [MemberControl.returnsTo_plain plain] at back
      rw [row]
      exact back
    · simp only [SourcePt.inside, role, reduceCtorEq] at plain
  · intro ends
    left
    rw [MemberControl.returnsTo_plain plain]
    unfold MemberControl.ends at ends
    split at ends
    · rename_i row
      exact ⟨row, ends⟩
    · cases ends

end

end Kernel
