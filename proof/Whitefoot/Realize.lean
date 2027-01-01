module

public import Whitefoot.HandBack
public import Whitefoot.Judge
public import Whitefoot.Host
public import Whitefoot.Realizes

/-!
# Code that realizes a program's calls, and the premises other parts owe

The machine runs code (`Code`); the judgments of chapter 9 read a program's
boundaries and bodies (`Prog`). `RealizesCalls` relates the two: each point
of the code is a node of a function's body, and at the nodes chapter 9
judges the code's row does what the rule says. Every statement of part L6
about executions takes it as a premise, with the premises below. Each names
the part that owes it; the few that no part owes rest on a condition on the
trusted base.
-/

@[expose] public section


namespace Kernel

/-- How code is laid out over a program: the function and node each point
is at; the point each function's activation starts at; what OWN-7's judgment
reads at each node (`states`), the state's answers and each path's resolution
into part L4's places [REF-1], in which a program is judged (`Accepted`);
the values of a frame's captured symbols (`val`), part L4's form; what the
target of each loop-header summary is in a frame (`targets`), by loop head and
reference variable, the selection the variable held as the frame last arrived
at the head [REF-1]; the variant a value of a type is, and the tags of the success-or-failure enum's
two variants. `supplied` gives the function a point belongs to when the build
supplies that function's definition and no host module declares it, a
prelude function [PRE-1]: such a point is at no node, since the function has
no body. `operand` is the evaluation at a match or at the forwarding
construct, of its scrutinee or its operand, as a row built around the
dispatch it is given (`NodeRealized`); at any other point nothing reads it.
It hands on the value and, for a scrutinee reached through a reference, the
place where the value stays, which the references to its payloads name
[OWN-13].
`inMember` gives the function a placed point belongs to when the
members of an overlapped run execute it, and `memberEnd` the function whose
member ends at the point [WAIT-2]: such a point is at no node either, since
where a member ends is no statement of the body (`MembersRealized`). A path's
machine places at a frame are part L4's
(`Realization.placesAt`), so no definition here gives them another way. -/
structure Realization (T P : Type) where
  site : P → Option (String × Nat)
  entry : String → Option P
  supplied : P → Option String := fun _ => none
  inMember : P → Option String := fun _ => none
  memberEnd : P → Option String := fun _ => none
  states : String → Nat → OverlapAt T
  val : Machine P → Frame P → Valuation
  targets : Machine P → Frame P → Nat × String → Option Sel := fun _ _ _ => none
  variantOf : T → Owned → Option String
  okTag : Nat
  errTag : Nat
  operand : P → ActId → (Option Place × Held → Row P) → Row P := fun _ _ k => k (none, .owned .unit)

variable {T K C P : Type}

/-- What path `a` selects at frame `fr` of machine `m`, at node `i` of function
`fn` (`OverlapAt.selected`), a range with the base it starts from. -/
def Realization.selectedAt [PointReading P] [DecidableEq T] (r : Realization T P) (m : Machine P) (fr : Frame P) (fn : String)
    (i : Nat) (a : CodePath) : Option Sel :=
  (r.states fn i).selected (r.val m fr) m.store fr.readAct (r.targets m fr) a

/-- The machine places path `a` names at frame `fr` of machine `m`, at node
`i` of function `fn`: the places of its resolution at the node
(`OverlapAt.places`), none for a path with no resolution. It is read at each
step, so a path whose positions or referent change between two steps of one
activation names each step's places. -/
def Realization.placesAt [PointReading P] [DecidableEq T] (r : Realization T P) (m : Machine P) (fr : Frame P) (fn : String)
    (i : Nat) (a : CodePath) : List Place :=
  (r.states fn i).places (r.val m fr) m.store fr.readAct (r.targets m fr) a

/-- The machine places an access of a step reaches through path `a`
(`OverlapAt.reached`), at frame `fr` of machine `m` and node `i` of function
`fn`: read in the store `now` the step's accesses before it leave [EXEC-5], a
reference parameter's root naming the target the step started with
(`formationStore`), a read of the number of selected entries included
(`Sel.accessed`). -/
def Realization.reachedAt [PointReading P] [DecidableEq T] (r : Realization T P) (m : Machine P) (now : Store) (fr : Frame P)
    (fn : String) (i : Nat) (write : Bool) (a : CodePath) : List Place :=
  ((r.states fn i).reached write a).flatMap fun l =>
    ((l.select (r.states fn i).tc (r.val m fr) (formationStore m.store now fr.readAct l.root) fr.readAct
      (r.targets m fr)).map (Sel.accessed write)).getD []

/-- Whether place `q` lies, for an access in the store `now`, under a place that
each cut of path `a` reaches (`Realization.reachedAt`), the whole path and the
bare root included. An entry of a row states an access by such a cut of its
path [EFF-2]. That the whole path reaches a place over `q` does not give it of
a shorter one: the number of a map's selected entries lies under none of the
entries (`Layout.lengths`). -/
def Realization.underEachCut [PointReading P] [DecidableEq T] (r : Realization T P) (m : Machine P) (now : Store) (fr : Frame P)
    (fn : String) (i : Nat) (write : Bool) (a : CodePath) (q : Place) : Prop :=
  ∀ n ≤ a.steps.length, ∃ z ∈ r.reachedAt m now fr fn i write { a with steps := a.steps.take n }, z.covers q = true

/-- Whether path `a` meets, at frame `fr` of machine `m` and node `i` of
function `fn`, the conditions under which OWN-7's judgment speaks of its
places: it resolves, its subscripts, ranges and shapes are within bounds in
the machine's store (`Loc.heldAt`), and, where it names a loop-header summary,
the summary's current target is one (`Loc.targetHeld`). `comparedTargetsHeld`
(`ViewsProof/Targets.lean`) gives the last of every path a call compares, from
`CoverTargetsHeldAt`. -/
def Realization.standsAt [PointReading P] [DecidableEq T] (r : Realization T P) (m : Machine P) (fr : Frame P) (fn : String)
    (i : Nat) (a : CodePath) : Bool :=
  ((r.states fn i).resolve a).any fun l =>
    l.heldAt (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr) &&
      l.targetHeld (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr)

/-- The reasons a step is not defined that chapter 9's judgments exclude,
each defined once beside the machine's other reasons (`Interpreter.lean`) and
spelled nowhere else, so that part L2's rows and this realization name the
same reason. -/
def l6Reasons : List String :=
  [whyResults, whyNormalExit, whyNoArm, whyForwarded]

/-- A strand stuck for a reason chapter 9's judgments exclude: a return whose
results are not one for each destination, arrival at a body's normal exit, a
match no arm of which selects the value, or a forwarded operand that is no
success-or-failure value. Two reasons the machine also has are other parts'.
A self-tail transfer whose replaced activation still holds a value whose
release does work part L4 excludes (`ReturnsLeaveNoReleaseWork`): FN-10 asks
that each live owned binding admit its scope release, and the checked
program states which releases the transfer runs [DIAG-2]. An overlapped
member at a waiting call (`whyMemberHost`) part L12 excludes: WAIT-1 admits a
waiting call anywhere in a waiting function's body, a member's statements
included, and no overlapped strand contains one by the rules of overlap
permission [PAR-1, PAR-2], a member whose step waits having a view that may
wait (`SitesFaithful`), which has no permission (`Member.barred`). -/
def L6Stuck (why : String) : Prop := why ∈ l6Reasons

/-- Every way a row can end satisfies `ctl` at a control and `out` at a
step that is not defined, whatever values its reads give. -/
inductive RowEnds (ctl : Control P → Prop) (out : String → Prop) : Row P → Prop where
  | read (p : Place) (k : Held → Row P) : (∀ h, RowEnds ctl out (k h)) → RowEnds ctl out (.read p k)
  | consume (p : Place) {mark : Bool} (k : Held → Row P) :
      (∀ h, RowEnds ctl out (k h)) → RowEnds ctl out (.consume p k mark)
  | write (p : Place) (v : Held) (n : Row P) : RowEnds ctl out n → RowEnds ctl out (.write p v n)
  | claim (p : Place) (u : Held → Option Held) (k : Held → Row P) :
      (∀ h, RowEnds ctl out (k h)) → RowEnds ctl out (.claim p u k)
  | outside (why : String) : out why → RowEnds ctl out (.outside why)
  | finish (c : Control P) : ctl c → RowEnds ctl out (.finish c)

/-- The integer an owned value decodes to, if it is one. -/
def Owned.intValue : Owned → Option Int
  | .int _ _ i => some i
  | _ => none

/-- Whether some arm of a match selects a value: a labeled arm that names
it, or the else arm. -/
def armSelects (variant : Option String) (int : Option Int) (arms : List (List Label))
    (hasElse : Bool) : Bool :=
  arms.any (fun ls => ls.any fun l => l.selects variant int) || hasElse

/-- Every way a guard's test can stop at a point where it is not defined
satisfies `out`, whatever values its reads give. -/
inductive TestEnds (out : String → Prop) : Test → Prop where
  | read (p : Place) (k : Held → Test) : (∀ h, TestEnds out (k h)) → TestEnds out (.read p k)
  | result (b : Bool) : TestEnds out (.result b)
  | outside (why : String) : out why → TestEnds out (.outside why)

/-- The controls a node kind of its own owns: a call, a start, a host call
and the end of the execution by a host call, which a call node owns; a
return, which a return node, the forwarding construct's failure continuation
and the return sink own; and a self-tail transfer, which a tail node owns.
`NodeRealized` admits each only at a node of its kind, so the call nodes of
the bodies a call reaches bound every call, start and host call it makes,
and a return or a transfer stands only where FN-1, ERR-3 or FN-10 judges
it. An atomic statement's begin is owned by none, and the guard the statement
evaluates at its point is judged with the row that begins it, since the test
is a part of the same statement that runs at a later step [SHARE-2]: it is
not defined only for a reason chapter 9's judgments do not exclude. -/
def ownedByNoKind : Control P → Prop
  | .call .. => False
  | .start .. => False
  | .host .. => False
  | .endExecution .. => False
  | .ret .. => False
  | .tail .. => False
  | .atomicBegin _ h _ => ∀ seen, TestEnds (fun why => ¬ L6Stuck why) (h.test seen)
  | _ => True

/-- An evaluation that reaches its continuation `k`: every way the row goes,
whatever values its reads give, either reaches `k a` for a value `a` that
satisfies `ok`, or is not defined for a reason `out` admits. On the way it
reads, consumes, writes and claims; it has no case for a control, so it ends
in no control of its own. -/
inductive ReachesWith {α : Type} (ok : α → Prop) (k : α → Row P) (out : String → Prop) : Row P → Prop where
  | here (a : α) : ok a → ReachesWith ok k out (k a)
  | read (p : Place) (j : Held → Row P) :
      (∀ h, ReachesWith ok k out (j h)) → ReachesWith ok k out (.read p j)
  | consume (p : Place) {mark : Bool} (j : Held → Row P) :
      (∀ h, ReachesWith ok k out (j h)) → ReachesWith ok k out (.consume p j mark)
  | write (p : Place) (v : Held) (n : Row P) : ReachesWith ok k out n → ReachesWith ok k out (.write p v n)
  | claim (p : Place) (u : Held → Option Held) (j : Held → Row P) :
      (∀ h, ReachesWith ok k out (j h)) → ReachesWith ok k out (.claim p u j)
  | outside (why : String) : out why → ReachesWith ok k out (.outside why)

/-- The evaluation of an operand, a scrutinee or a returned expression, as a
row built around whatever continuation it is given: for every continuation
`k` it reaches `k` with a value `ok` admits, or is not defined for a reason
chapter 9's judgments do not exclude. Because it is said of every
continuation, an evaluation whose row ends in a control of its own meets it
for none. It fixes no first access: a literal, a read, a consumption, a
referent or subscript step, an operator row over its operands and the
consumption of a call's result each meet it. -/
def Evaluates {α : Type} (ok : α → Prop) (ev : (α → Row P) → Row P) : Prop :=
  ∀ k, ReachesWith ok k (fun why => ¬ L6Stuck why) (ev k)

/-- The evaluation hands `a` to its continuation in this execution.
The store and events at the handoff are the same for every continuation,
including the dispatch the row actually runs [ERR-3]. -/
def Passes {α : Type} (ev : (α → Row P) → Row P) (reach : StrandReach) (store : Store) (a : α) : Prop :=
  ∃ middle events, ∀ k, execRow reach (ev k) store [] = execRow reach (k a) middle events

/-- A row that writes the values `rs` to the places `qs`, one each in order,
and then ends in `ctl`. -/
def WritesThen : List Place → List Held → Row P → Control P → Prop
  | [], [], row, ctl => row = .finish ctl
  | q :: qs, h :: hs, row, ctl => ∃ n, row = .write q h n ∧ WritesThen qs hs n ctl
  | _, _, _, _ => False

/-- The values held values are, where each is an owned value; none where
one is a reference. -/
def ownedValues : List Held → Option (List Owned)
  | [] => some []
  | .owned v :: hs => (ownedValues hs).map (v :: ·)
  | _ :: _ => none

/-- A row that returns the held values `rs`: a return of the values they
are, where each is an owned value; where one is a reference, which a return
does not carry and no function returns [REF-3], a row not defined for a
reason chapter 9's judgments do not exclude. -/
def ReturnsHeld (rs : List Held) (row : Row P) : Prop :=
  match ownedValues rs with
  | some vs => row = .finish (.ret vs)
  | none => ∃ why, row = .outside why ∧ ¬ L6Stuck why

/-- A row that takes the values of the places `qs` in order and returns the
values `got` followed by those it took, in order (`ReturnsHeld`). It consumes
each place; one whose type `copy` says has copy it may read instead, as a
copy value is taken by a read [OWN-16]. -/
def TakesToReturn (copy : T → Bool) : List (Place × T) → List Held → Row P → Prop
  | [], got, row => ReturnsHeld got row
  | (q, t) :: qs, got, row => ∃ j : Held → Row P, (row = .consume q j ∨ copy t = true ∧ row = .read q j) ∧
      ∀ h, TakesToReturn copy qs (got ++ [h]) (j h)

/-- A return continuation of function `f` for activation `act` [FN-1, ERR-3,
STOR-3]: given one value for each declared result, it returns them at once
(`ReturnsHeld`),
or, where bindings in scope owe releases, it writes them to places of their
own, leaves the scopes with those releases queued and goes on at a point the
layout places at the body's return sink, whose row takes the values of
those places in order and returns them (`TakesToReturn`). No release of the scope exit is of a
place that overlaps a result's, and no result's root leaves scope there, so
the releases run before the return and leave the results alone. -/
def ReturnsWith [Code C P] (c : C) (r : Realization T P) (f : Fn T K) (b : BodyView T) (act : ActId)
    (ret : List Held → Row P) : Prop :=
  ∀ rs : List Held, rs.length = f.boundary.results.length →
    ReturnsHeld rs (ret rs) ∨
    ∃ (qs : List Place) (ends : List String) (rel : List (Place × (Owned → List ObjId))) (sink : P),
      WritesThen qs rs (ret rs) (.scopeExit ends rel sink) ∧
      (∀ x ∈ rel, ∀ q ∈ qs, x.1.overlaps q = false) ∧ (∀ q ∈ qs, q.root ∉ ends.map (Root.binding act)) ∧
      r.site sink = some (f.name, b.returnSink) ∧
      TakesToReturn (r.states f.name b.returnSink).tc.copy (qs.zip f.boundary.results) [] (Code.rowAt c sink act)

/-- How a call node of `callee`, a function a host module declares, ends: a
host call of it, waiting as its boundary says; or, only when its boundary
waits, the end of the execution by a call of it, which its permitted
histories decide [HOST-2]. Its destination and the places it writes are
`DestinationsRealized`'s, read at each step. -/
def hostCallEnds (callee : Fn T K) (ctl : Control P) : Prop :=
  (∃ (args : List Owned) (dest : Place) (writes : List Place) (next : P),
    ctl = .host callee.name args callee.boundary.waits dest writes next) ∨
  (callee.boundary.waits = true ∧
    ∃ (args : List Owned) (status : Held) (dest : Option Place),
      ctl = .endExecution callee.name args status dest)

/-- How a call node of `callee`, a function with a definition, ends: a call
of its entry with one destination for each of its results, or, at a
starting call, a start of a strand at its entry. A start that names a
destination, a binding statement's, is of a callee with one result, which the
binding receives; a whole-statement start carries the release derived from
the callee's result types [WAIT-3]. -/
def sourceCallEnds (r : Realization T P) (callee : Fn T K) (site : CallSite) (ctl : Control P) :
    Prop :=
  ∃ (e : P) (args : List (String × Held)), r.entry site.callee = some e ∧
    ((site.starts = false ∧ ∃ (dests : List Place) (resume : P),
        ctl = .call e args dests resume ∧ dests.length = callee.boundary.results.length) ∨
     (site.starts = true ∧ ∃ (dest : Option Place) (next : P) (walk : Option (Owned → List ObjId)),
        ctl = .start e args dest next walk ∧
        (dest.isSome = true → callee.boundary.results.length = 1) ∧
        walk = if dest.isNone then some (resultListWalk (r.states site.callee 0).tc callee.boundary.results)
          else none))

/-- The evaluation and both continuations of one forwarding row [ERR-3].
Keeping the witnesses together lets a statement name the operand handed
to this row's dispatch. -/
def ForwardingRow [Code C P] (c : C) (r : Realization T P) (f : Fn T K) (b : BodyView T)
    (pt : P) (act : ActId) (ev : (Held → Row P) → Row P) (onOk : Owned → Row P)
    (onErr : Held → Row P) : Prop :=
  Code.rowAt c pt act = ev (propagateCont (forwardOutcome r.okTag r.errTag) onOk onErr) ∧
  Evaluates (fun _ => True) ev ∧
  (∃ (dest : Place) (rest : Row P), (∀ x, onOk x = .write dest (.owned x) rest) ∧
    RowEnds ownedByNoKind (fun why => ¬ L6Stuck why) rest) ∧
  ∃ ret : List Held → Row P, (∀ h, onErr h = ret [h]) ∧ ReturnsWith c r f b act ret

/-- What a match's selection of held value `h` may be not defined for: that no
arm selects the value, only where it is an owned value none selects, however
much of the selection ran before, or a reason other parts' judgments exclude [ERR-2]. -/
def NoArmFor (r : Realization T P) (t : T) (arms : List (List Label)) (hasElse : Bool) (h : Held)
    (why : String) : Prop :=
  (why = whyNoArm ∧ ∃ v, h = .owned v ∧ armSelects (r.variantOf t v) v.intValue arms hasElse = false) ∨
    ¬ L6Stuck why

/-- The evaluation of a match's scrutinee, of type `t`, and the selection it
is handed to [ERR-2, GRAM-12], which steps to an arm in a row that ends in no
control a node kind owns, or is not defined as `NoArmFor` admits. -/
def MatchRow [Code C P] (c : C) (r : Realization T P) (pt : P) (act : ActId) (t : T)
    (arms : List (List Label)) (hasElse : Bool) (ev : (Option Place × Held → Row P) → Row P)
    (sel : Option Place × Held → Row P) : Prop :=
  Code.rowAt c pt act = ev sel ∧ Evaluates (fun _ => True) ev ∧
  ∀ x, RowEnds ownedByNoKind (NoArmFor r t arms hasElse x.2) (sel x)

/-- What the row at node `i` of function `f`'s body does, for an activation
`act`. At a call, what `hostCallEnds` or `sourceCallEnds` says for its
callee. At a return, an evaluation of the returned values (`Evaluates`), one
for each declared result, handed to a return continuation (`ReturnsWith`).
At the forwarding construct, the evaluation of its operand
(`Realization.operand`) handed to the construct's one dispatch (`propagateCont`) over `forwardOutcome` with the
enum's tags, whose success continuation writes the payload to a binding and
goes on in a row that ends in no control another node kind owns, and whose
failure continuation returns the failure through a return continuation. At
the body's return sink, the taking of the places a return continuation
wrote, one for each declared result, and their return. At a match, the
evaluation of its scrutinee (`Realization.operand`) handed to a selection that steps to an arm in no
control another node kind owns, or is not defined as `NoArmFor` admits: at a
value no arm selects, or for reasons other parts' judgments exclude
(`MatchRow`).
At a marked self-tail call, a transfer to the function's own entry. At the
body's normal exit, no defined step. Every other row ends in no control
another node kind owns (`ownedByNoKind`) and is not defined only for reasons
other parts' judgments exclude. No case fixes the first access of an
operand, a scrutinee or a returned expression: any evaluation `Evaluates`
admits is taken. A forwarding function has one declared result [ERR-3], so
its failure is a list of the declared length. -/
def NodeRealized [Code C P] (c : C) (prog : Prog T K) (r : Realization T P) (f : Fn T K) (b : BodyView T)
    (pt : P) (act : ActId) (i : Nat) : Prop :=
  let row := Code.rowAt c pt act
  let notL6 := fun (why : String) => ¬ L6Stuck why
  if i = b.normalExit then row = .outside whyNormalExit
  else if i = b.returnSink then
    ∃ qs : List Place, qs.length = f.boundary.results.length ∧
      TakesToReturn (r.states f.name b.returnSink).tc.copy (qs.zip f.boundary.results) [] row
  else
    match b.node i with
    | .call site _ =>
      (match prog.fn? site.callee with
       | some callee =>
         if callee.host then RowEnds (hostCallEnds callee) notL6 row
         else RowEnds (sourceCallEnds r callee site) notL6 row
       | none => False)
    | .ret _ =>
      ∃ (ev : (List Held → Row P) → Row P) (ret : List Held → Row P), row = ev ret ∧
        Evaluates (fun rs => rs.length = f.boundary.results.length) ev ∧ ReturnsWith c r f b act ret
    | .tail _ _ =>
      RowEnds (fun ctl => ∃ (e : P) (args : List (String × Held)) (rel : List (Place × (Owned → List ObjId))),
          ctl = .tail e args rel ∧ r.entry f.name = some e) notL6 row
    | .propagate _ _ =>
      ∃ onOk onErr, ForwardingRow c r f b pt act (fun k => r.operand pt act fun x => k x.2) onOk onErr
    | .matchOn t arms hasElse =>
      ∃ sel : Option Place × Held → Row P, MatchRow c r pt act t arms hasElse (r.operand pt act) sel
    | .other => RowEnds ownedByNoKind notL6 row

/-- Where a call's results go [FN-1, OP-12, WAIT-3]: at a node that
contributes no write of its own, each destination is a binding of the calling
activation; at a node that contributes writes of target paths, an update's
of its resolved target, the destinations are one place of each target, in
order, so a result a callee returns into an update's target is written where
the target's path names, which may be under a reference parameter of the
caller. -/
def ResultsTo (places : CodePath → List Place) (act : ActId) (contrib : List PathAccess)
    (dests : List Place) : Prop :=
  let targets := contrib.filter (·.write)
  if targets = [] then ∀ d ∈ dests, ∃ x, d = Place.binding act x
  else dests.length = targets.length ∧ ∀ x ∈ dests.zip targets, x.1 ∈ places x.2.path

/-- The path that ends after `n` steps of this one. -/
def CodePath.upTo (p : CodePath) (n : Nat) : CodePath := { p with steps := p.steps.take n }

/-- The last step of a location: of its path, or of a loop-header summary's
suffix, which holds the steps after the summary. -/
def Loc.last? : Loc T → Option (StepR T)
  | .path p => p.steps.getLast?
  | .cover _ _ suffix _ => suffix.getLast?

/-- Where a step's position is the value the call names `v`, the resolved
step's symbol stands for `z` [EFF-2]. -/
def PositionIs (val : Valuation) (v : String) (z : Int) : RStep → StepR T → Prop
  | .index p, .index _ s | .index p, .segment _ s | .page p, .page _ s => p = v → (val s : Int) = z
  | .range a b, .range _ lo hi => (a = v → (val lo : Int) = z) ∧ (b = v → (val hi : Int) = z)
  | _, _ => True

/-- The bindings a control passes to the activation it begins, including the
replacement activation of a self-tail transfer [FN-10]. -/
def Control.passed : Control P → Option (List (String × Held))
  | .call _ args _ _ | .start _ args _ _ _ | .tail _ args _ => some args
  | _ => none

/-- The places a call node's control leaves to be written after its row: the
destination of each result of a call, which the callee's return writes; the
binding a start names, which the join of its context writes [WAIT-3]; and a
host call's destination and the places the host writes through the arguments
[HOST-3]. An overlap site's join writes the cells its members accumulate,
which may be places a reference names [PAR-4]; they are not among these, since
the site is no call node (#1890). A creation, a further handle, a close, an
input and the join of one context write a binding of their own activation
(`controlMatches`). A host call that ends the
execution writes nothing at the destination it names. Unlike
`Control.pendingDest`, which part L4 reads of its own nodes, this has the places
of a host call. -/
def Control.callWrites : Control P → List Place
  | .call _ _ dests _ => dests
  | .start _ _ dest _ _ => dest.toList
  | .host _ _ _ dest writes _ => dest :: writes
  | .goto _ | .ret _ | .tail _ _ _ | .join _ | .joinOne _ _ | .overlap _ _ _ | .create _ _ _ _ _
  | .share _ _ _ | .close _ _ _ | .scopeExit _ _ _ | .atomicBegin _ _ _ | .atomicEnd _ | .input _ _
  | .endExecution _ _ _ _ => []

/-- The integer a call, start or transfer passes for a by-value argument is the value
of the name the argument has in the caller's paths [EFF-2, FN-1]: at a running
frame of a reachable machine whose row ends with one, a path of the node whose
last position is that name resolves to a step whose symbol stands for the
integer (`PositionIs`). -/
def ValueArgsRealizedAt [Code C P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K)
    (b : BodyView T) (site : CallSite) (store : Store) (evs : List RowEvent) (ctl : Control P)
    (args : List (String × Held)),
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → prog.fn? fn = some f →
    f.body = some b → (b.node i).callSite? = some site →
    execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl → ctl.passed = some args →
    ∀ (k : Nat) (move : Bool) (place : Option CodePath) (offsets : List CodePath) (v : String) (bits : Nat)
      (signed : Bool) (z : Int), site.args[k]? = some (.byValue move place offsets v) →
      (args.map (·.2))[k]? = some (.owned (.int bits signed z)) →
      ∀ (a : CodePath) (q : RStep) (l : Loc T) (t : StepR T), a.steps.getLast? = some q →
        (r.states fn i).resolve a = some l → l.last? = some t → PositionIs (r.val m fr) v z q t

def ValueArgsRealized [Code C P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) : Prop :=
  ∀ m, ValueArgsRealizedAt c env prog r m

/-- A call's arguments as the call site resolves them [REF-1, FN-1]: the
bindings it makes begin with one value for each argument, in order; each
reference argument's value selects the places its path names at the call
(`places`), and the call binds that value as well to the callee's reference
parameter's entry target (`entryName`), through which a path rooted at the
parameter selects (`rootSel`), so the callee's reference parameter selects
what the caller's argument selected. -/
def RefArgsRealized (prog : Prog T K) (places : CodePath → List Place) (site : CallSite)
    (args : List (String × Held)) : Prop :=
  site.args.length ≤ args.length ∧
  ∀ (k : Nat) (paths : List CodePath) (h : Held), site.args[k]? = some (.ref paths) →
    (args.map (·.2))[k]? = some h →
    (∃ x ∈ paths, h.targets = some (places x)) ∧
    ∀ (g : Fn T K) (p : BoundaryParam T), prog.fn? site.callee = some g → g.boundary.params[k]? = some p →
      (entryName p.name, h) ∈ args

/-- What the control a node's row ends with gives through the node's paths,
`places` naming each path's machine places at the step: at a call node, a
call's or a start's destinations and reference arguments, and a host call's
destination and the places the host may write, those of its substituted
row's write entries (`hostWritePlaces`) [HOST-3], and the destination of one
that ends the execution, which is never written; at a self-tail transfer,
its reference arguments. -/
def CallControlRealized (prog : Prog T K) (places : CodePath → List Place) (act : ActId) (node : NodeView T)
    (contrib : List PathAccess) (ctl : Control P) : Prop :=
  match node, ctl with
  | .call site _, .call _ args dests _ =>
    ResultsTo places act contrib dests ∧ RefArgsRealized prog places site args
  | .call site _, .start _ args dest _ _ =>
    ResultsTo places act contrib dest.toList ∧ RefArgsRealized prog places site args
  | .call site _, .host _ _ _ dest writes _ =>
    ResultsTo places act contrib [dest] ∧
      ∀ g, prog.fn? site.callee = some g →
        writes = hostWritePlaces places ((g.boundary.substRow site.args).map (·.access))
  | .call _ _, .endExecution _ _ _ dest => ResultsTo places act contrib dest.toList
  | .tail site _, .tail _ args _ => RefArgsRealized prog places site args
  | _, _ => True

/-- The places a call node's control names are the node's paths' places at
each step: for every running frame of a reachable machine at a node, the
control its row ends with in the machine's store is `CallControlRealized`
under the frame's places (`Realization.placesAt`). It is read at each step,
as part L4's `stepRealizes` is, so a host call in a loop whose range
endpoints change writes each iteration's places, and a range names the places
its endpoints select there. -/
def DestinationsRealizedAt [DecidableEq T] [Code C P] [PointReading P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K)
    (b : BodyView T) (store : Store) (evs : List RowEvent) (ctl : Control P),
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → prog.fn? fn = some f →
    f.body = some b → execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl →
    CallControlRealized prog (r.placesAt m fr fn i) fr.readAct (b.node i) (b.contributes i) ctl

def DestinationsRealized [DecidableEq T] [Code C P] [PointReading P] (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) : Prop :=
  ∀ m, DestinationsRealizedAt c env prog r m

/-- Static placement and control for every activation, independent of the
history in which the row runs. -/
def CallNodesRealized [Code C P] (c : C) (prog : Prog T K) (r : Realization T P) : Prop :=
  ∀ (pt : P) (act : ActId) (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T),
    r.site pt = some (fn, i) → prog.fn? fn = some f → f.body = some b →
    NodeRealized c prog r f b pt act i

-- spec WAIT-1 0b523a8cf6344faa
/-- Code `c` realizes program `prog`'s calls under layout `r` in executions
under `env`: every point the layout places at a node of a function's body
executes as `NodeRealized` says, the places its calls name are the
node's paths' at each step (`DestinationsRealized`), and the integers they
pass by value are the values of their positions (`ValueArgsRealized`). A waiting function is an
ordinary function here as in every other judgment, and a waiting call
executes as an ordinary call in its caller's context unless it is started
[WAIT-3]. Part L4's `RealizesProgram` states the same of chapter 7's
constructs over chapter 7's view of a body (its `OwnProgram`, by function index
and `nodeOf`). `ViewsAgree` (`ViewsAgree.lean`) says that the two views
describe one program, which the model's reading of a written program from
part L13's record view proves (#762), and `RunsAgree` that the two layouts
place a point at one node. The places and the valuation are part L4's
already.

The end of an overlapped run's member is outside this relation [WAIT-2]. A
member's activation ends only by a return (`Control.ret`), whether the run
is overlapped or executed in order, and a body has no node for it: a
member's last statement is no return node, and `NodeRealized` admits a return
only at a return node, at the return sink and in the forwarding construct's
failure continuation. So a member ends at a point placed at no node
(`Realization.memberEnd`), whose row `MembersRealized` gives. -/
def RealizesCalls [DecidableEq T] [Code C P] [PointReading P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) :
    Prop :=
  CallNodesRealized c prog r ∧
  DestinationsRealized c env prog r ∧ ValueArgsRealized c env prog r

theorem RowEnds.weaken {ctl ctl' : Control P → Prop} {out : String → Prop} {row : Row P}
    (sub : ∀ c, ctl c → ctl' c) (h : RowEnds ctl out row) : RowEnds ctl' out row := by
  induction h with
  | read p k _ ih => exact .read p k ih
  | consume p k _ ih => exact .consume p k ih
  | write p v n _ ih => exact .write p v n ih
  | claim p u k _ ih => exact .claim p u k ih
  | outside why h => exact .outside why h
  | finish c h => exact .finish c (sub c h)

/-- A row each of whose ends satisfies `ctl` ends, wherever it executes,
in a control that satisfies it. -/
theorem RowEnds.exec {ctl : Control P → Prop} {out : String → Prop} {row : Row P} (h : RowEnds ctl out row)
    {reach : StrandReach} {s s' : Store} {acc evs : List RowEvent} {k : Control P}
    (hx : execRow reach row s acc = .ok s' evs k) : ctl k := by
  induction h generalizing s acc with
  | read p f _ ih =>
    simp only [execRow] at hx
    split at hx
    · first | exact ih _ hx | exact ih _ _ _ hx
    · cases hx
  | consume p f _ ih =>
    simp only [execRow] at hx
    split at hx
    · first | exact ih _ hx | exact ih _ _ _ hx
    · cases hx
  | write p v n _ ih =>
    simp only [execRow] at hx
    split at hx
    · first | exact ih hx | exact ih _ _ hx
    · cases hx
  | claim p u f _ ih =>
    simp only [execRow] at hx
    split at hx
    · split at hx
      · first | exact ih _ hx | exact ih _ _ _ hx
      · split at hx
        · first | exact ih _ hx | exact ih _ _ _ hx
        · cases hx
    · cases hx
  | outside why _ =>
    have hx' : (RowResult.stuck why : RowResult P) = .ok s' evs k := hx
    cases hx'
  | finish k' hk =>
    have hx' : (RowResult.ok s acc k' : RowResult P) = .ok s' evs k := hx
    cases hx'
    exact hk

/-- `DestinationsRealized` of code each of whose rows at a placed point ends,
for every places function, in a control `CallControlRealized` admits there. -/
theorem destinationsRealized_of [DecidableEq T] [Code C P] [PointReading P] {c : C} {env : Env} {prog : Prog T K}
    {r : Realization T P}
    (h : ∀ (pt : P) (act : ActId) (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T),
      r.site pt = some (fn, i) → prog.fn? fn = some f → f.body = some b →
      ∀ places : CodePath → List Place,
        RowEnds (CallControlRealized prog places (PointReading.act pt act) (b.node i) (b.contributes i)) (fun _ => True)
          (Code.rowAt c pt act)) :
    DestinationsRealized c env prog r := by
  intro m s st fr fn i f b store evs ctl _ hs hf hb hx
  exact RowEnds.exec (h fr.point fr.act fn i f b hs hf hb _) hx

/-- The entries of an overlapped run's members; no other control has one. -/
def Control.memberEntries : Control P → List P
  | .overlap members _ _ => members.map (·.1)
  | _ => []

/-- Follow the block entry and any leading invariants up to the first
executable node. No choice of branch or execution step is allowed. -/
inductive EntryPath (b : BodyView T) : Nat → Nat → Prop where
  | here {j} : j < b.nodes.length → EntryPath b j j
  | step {v w j} : b.nodes.length ≤ v → v < b.vertices → b.succ v = [w] →
      EntryPath b w j → EntryPath b v j

def firstExecution (b : BodyView T) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, v =>
    if v < b.nodes.length then some v
    else if v < b.vertices then
      match b.succ v with
      | [w] => firstExecution b n w
      | _ => none
    else none

theorem entryPath {b : BodyView T} {j : Nat}
    (found : firstExecution b b.vertices b.entry = some j) : EntryPath b b.entry j := by
  suffices ∀ n v, firstExecution b n v = some j → EntryPath b v j from this _ _ found
  intro n
  induction n with
  | zero => intro v h; cases h
  | succ n ih =>
    intro v h
    rw [firstExecution] at h
    split at h
    · cases h
      exact .here (by assumption)
    · split at h
      · split at h
        · exact .step (by omega) (by assumption) (by assumption) (ih _ h)
        · cases h
      · cases h

/-- Owed by part L2 [GRAM-13, FN-11]: the code's control follows the body's
structural graph. The code's entry is the entry point of a function of the
program with a body. Each function starts at the first executable node
from its structural entry. Each continuation starts at the first executable
node from one of the current node's successors in that function or at a
member end. Each member entry of an overlapped run is at a node of the same
function that the body's entry reaches, since a member is a statement of a run
or an iteration of a counted loop of the body [WAIT-2, PAR-1, PAR-2], which
the body executes in order too, or where such a member ends, since a
member with nothing to execute ends where it starts. `MembersRealized` says
which rows go on at a member's end. A return
continuation that queues releases goes on at a point placed at the body's
return sink (`ReturnsWith`), so the return sink is a successor of a return
node and of the forwarding node, the construct table's failure edge. With
`SuppliedCodeConfined`, every frame an execution reaches is at a point the
layout places, at a member's end or at a point of a supplied definition. Every
body's vertices
are numbered below its count (`BodyView.numbered`), so the search for the
vertices its entry reaches closes within `vertices` rounds (`reachableVertices`): the
count is the structural graph's, which the reading of a body (#762) gives. -/
def ControlCellsStructural [Code C P] (c : C) (prog : Prog T K) (r : Realization T P) : Prop :=
  (∃ (fn : String) (f : Fn T K) (b : BodyView T), prog.fn? fn = some f ∧ f.body = some b ∧
    r.entry fn = some (Code.entry c) ∧ ∃ j, r.site (Code.entry c) = some (fn, j) ∧ EntryPath b b.entry j) ∧
  (∀ (fn : String) (f : Fn T K) (b : BodyView T) (e : P),
    prog.fn? fn = some f → f.body = some b → r.entry fn = some e → ∃ j, r.site e = some (fn, j) ∧ EntryPath b b.entry j) ∧
  (∀ (pt : P) (act : ActId) (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T),
    r.site pt = some (fn, i) → prog.fn? fn = some f → f.body = some b →
    RowEnds (fun ctl =>
        (∀ n ∈ ctl.continuations,
          (∃ j, r.site n = some (fn, j) ∧ ∃ k ∈ b.succ i, EntryPath b k j) ∨ r.memberEnd n = some fn) ∧
        ∀ n ∈ ctl.memberEntries,
          (∃ j, r.site n = some (fn, j) ∧ j ∈ reachableVertices b) ∨ r.memberEnd n = some fn)
      (fun _ => True) (Code.rowAt c pt act)) ∧
  ∀ (fn : String) (f : Fn T K) (b : BodyView T), prog.fn? fn = some f → f.body = some b →
    b.numbered = true

/-- The controls that end a frame's activation without going on in it: a
return and a self-tail transfer. -/
def Control.leaves : Control P → Bool
  | .ret _ => true
  | .tail _ _ _ => true
  | _ => false

/-- Whether point `pt` is one at which an overlapped run's member of function
`fn` is: a point its rows execute at, or the point it ends at. -/
def Realization.memberPoint (r : Realization T P) (fn : String) (pt : P) : Prop :=
  r.inMember pt = some fn ∨ r.memberEnd pt = some fn

/-- A member may read and hand back its references before returning.
The empty list is the immediate return of an ordinary call member. -/
def MemberEndRow (act : ActId) (row : Row P) : Prop :=
  ∃ owner names, row = Row.handBackEach act owner names

theorem MemberEndRow.empty {act : ActId} {row : Row P} (eq : row = .finish (.ret [])) :
    MemberEndRow act row :=
  ⟨fun _ => act, [], eq⟩

theorem MemberEndRow.ends {act : ActId} {row : Row P} (h : MemberEndRow act row) :
    RowEnds (fun ctl => ctl = .ret []) (fun _ => False) row := by
  obtain ⟨owner, names, rfl⟩ := h
  induction names with
  | nil => exact .finish _ rfl
  | cons n ns ih =>
    unfold Row.handBackEach
    refine .read _ _ fun v => ?_
    split
    · exact ih
    · exact .write _ _ _ ih

/-- Owed by part L2 [WAIT-2, GRAM-13]: the members of an overlapped run stay
at their own points and end where the layout says. A member is a statement of
a run or an iteration of a counted loop, in a new activation of the
starter's function whether the run is overlapped or executed in order, so it
ends by a return that gives no value, which no node of the body is.

- A member's end is at no node, in no supplied definition and no point a
  member goes on from. Its row hands back the surviving references and returns no results.
- A point members execute at is a node's of the same function. Its rows go on
  only at such points or at a member's end, and none leaves the activation: a
  statement that can leave its run is no member of one [PAR-1].
- A run's members start at such a point or, where they have nothing to
  execute, at a member's end: a counted loop with an empty body executes no
  statement in an iteration.
- A function's activation begins at neither, and the rows at its other points
  go on at neither. So no activation of a function reaches a member's end,
  where it would return without its results (`whyResults`). -/
def MembersRealized [Code C P] (c : C) (prog : Prog T K) (r : Realization T P) : Prop :=
  (∀ (pt : P) (fn : String), r.memberEnd pt = some fn →
    r.site pt = none ∧ r.supplied pt = none ∧ r.inMember pt = none ∧
      ∀ act : ActId, MemberEndRow act (Code.rowAt c pt act)) ∧
  (∀ (pt : P) (fn : String), r.inMember pt = some fn → ∃ i, r.site pt = some (fn, i)) ∧
  (∀ (fn : String) (e : P), r.entry fn = some e → r.inMember e = none ∧ r.memberEnd e = none) ∧
  ∀ (pt : P) (act : ActId) (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T),
    r.site pt = some (fn, i) → prog.fn? fn = some f → f.body = some b →
    RowEnds (fun ctl =>
        (∀ n ∈ ctl.memberEntries, r.memberPoint fn n) ∧
        (r.inMember pt = some fn → ctl.leaves = false ∧ ∀ n ∈ ctl.continuations, r.memberPoint fn n) ∧
        (r.inMember pt = none → ∀ n ∈ ctl.continuations, r.inMember n = none ∧ r.memberEnd n = none))
      (fun _ => True) (Code.rowAt c pt act)

/-- A condition on the build's implementations of appendix A's definitions
[PRE-1, FN-1]. The model links concrete entries in `Prelude/Supplied.lean`.
The trusted base gives it (`SuppliedConfined`, `Safety.lean`). The code of a function
whose definition the build supplies and no host module declares stays among
its own points, which the layout places at no node: it calls nothing,
starts nothing, makes no host call, ends no execution and transfers
nowhere, and it returns one value for each declared result. Its entry point
is one of its points, and each row at one of its points ends either in a
control no node kind owns (`ownedByNoKind`), that is no overlapped run and
whose continuations are its points, or in such a return; and it is not
defined only for a reason chapter 9's judgments do not exclude. -/
def SuppliedCodeConfined [Code C P] (c : C) (prog : Prog T K) (r : Realization T P) : Prop :=
  (∀ pt : P, r.supplied pt ≠ none → r.site pt = none) ∧
  ∀ (fn : String) (f : Fn T K), prog.fn? fn = some f → f.body = none → f.host = false →
    (∀ e : P, r.entry fn = some e → r.supplied e = some fn) ∧
    ∀ (pt : P) (act : ActId), r.supplied pt = some fn →
      RowEnds (fun ctl =>
          (ownedByNoKind ctl ∧ ctl.memberEntries = [] ∧
            ∀ n ∈ ctl.continuations, r.supplied n = some fn) ∨
          ∃ rs : List Owned, ctl = .ret rs ∧ rs.length = f.boundary.results.length)
        (fun why => ¬ L6Stuck why) (Code.rowAt c pt act)

/-- The type of the value a node's evaluation gives its dispatch: a match's
scrutinee or a forwarded operand. -/
def operandType : NodeView T → Option T
  | .matchOn t _ _ => some t
  | .propagate _ t => some t
  | _ => none

/-- The value an evaluation hands its dispatch in this store is an owned value
of type `t`, or the evaluation does not reach its dispatch, for a reason
chapter 9's judgments do not exclude. Both are said of every dispatch, so
the value is the one the row's own dispatch reads. -/
def HandsTyped [DecidableEq T] (tc : TypeCells T) (t : T) (ev : (Option Place × Held → Row P) → Row P)
    (reach : StrandReach) (store : Store) : Prop :=
  (∃ q v, Passes ev reach store (q, .owned v) ∧ fitsTy tc t v = true) ∨
  ∃ why, ¬ L6Stuck why ∧ ∀ k, execRow reach (ev k) store [] = .stuck why

/-- Owed by part L3 [TYPE rules]: in every execution, where a strand runs its
row next, the value the evaluation at a match or at the forwarding construct
gives its dispatch is a value of its operand's type, as chapter 7 judges a
type's values (`fitsTy`).
The evaluation is the realization's (`Realization.operand`), which
`NodeRealized` ties to the node's row. A premise over every reading of the
row as an evaluation and a dispatch would be false wherever a run reaches
such a node, since one reading ignores the row and hands on a value of its
own (`Fixtures/DispatchValues.lean`). -/
def ValuesWellTyped [DecidableEq T] [Code C P] (tc : TypeCells T) (c : C) (prog : Prog T K) (r : Realization T P)
    (env : Env) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K)
    (b : BodyView T) (t : T),
    Reaches c env (Machine.start c) m → m.ended = none → m.strand? s = some st → st.completed = false →
    st.pending = [] →
    st.mode = .run → st.frames.head? = some fr →
    r.site fr.point = some (fn, i) → prog.fn? fn = some f → f.body = some b →
    i ≠ b.normalExit → i ≠ b.returnSink → operandType (b.node i) = some t →
    HandsTyped tc t (r.operand fr.point fr.act) st.reach m.store

/-- Owed by part L3 [TYPE rules, PRE-1]: a value of an integer type decodes
to an integer in its range, a value of an enum type is one of its variants,
and a value of the success-or-failure enum is its success or its failure
variant with a payload. A type's values are those chapter 7's cells admit
(`fitsTy`). `CellTypes.lean` proves it of cells that match the types. -/
def TypeValuesExact [DecidableEq T] [TypeSys T] (tc : TypeCells T) (r : Realization T P) : Prop :=
  ∀ (t : T) (v : Owned), fitsTy tc t v = true →
    (∀ lo hi, TypeSys.intRange t = some (lo, hi) →
      ∃ i, v.intValue = some i ∧ lo ≤ i ∧ i ≤ hi) ∧
    (∀ vs, TypeSys.variants t = some vs → ∃ n, r.variantOf t v = some n ∧ n ∈ vs) ∧
    (∀ s e, TypeSys.resultParts t = some (s, e) →
      ∃ h tag x, v = .agg h tag (.full x .nil) ∧ (tag = r.okTag ∨ tag = r.errTag))

/-- Owed by part L4 [STOR-3, LIV-1, OWN rules]: no reachable return or
self-tail transfer leaves a value whose release does work in a binding of
its activation, or as a result no destination receives. The releases a
transfer runs are those the checked program states [FN-10, DIAG-2], which
part L4's release rules derive. -/
def ReturnsLeaveNoReleaseWork [Code C P] (c : C) (env : Env) : Prop :=
  ∀ (m : Machine P) (s : StrandId),
    Reaches c env (Machine.start c) m →
    stepStrand c env m s ≠ .stop (.stuck whyReturnReleaseWork) ∧
    stepStrand c env m s ≠ .stop (.stuck whyResultReleaseWork) ∧
    stepStrand c env m s ≠ .stop (.stuck whyTailRelease)

/-- Owed by part L4 [REF-1, OWN rules]: every destination a step writes
exists and admits the write. -/
def DestinationsExist [Code C P] (c : C) (env : Env) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (why : String),
    Reaches c env (Machine.start c) m → stepStrand c env m s = .stop (.stuck why) →
    why ≠ whyWriteUndefined

/-- Owed by part L12 [WAIT-3]: an activation joins every context it started
before it returns or transfers. -/
def ChildrenJoinedBeforeLeave [Code C P] (c : C) (env : Env) : Prop :=
  ∀ (m : Machine P) (s : StrandId),
    Reaches c env (Machine.start c) m →
    stepStrand c env m s ≠ .stop (.stuck whyReturnUnjoined) ∧
    stepStrand c env m s ≠ .stop (.stuck whyTailUnjoined)

/-- OWN-7's judgment read through chapter 9's view, at one machine: where it
proves two paths disjoint at a node over the state's own answers
(`Realization.states`), what one selects at a running frame there is apart
from what the other does, the number of the entries of a map that a path
selects included (`Sel.Apart`), for paths that meet the conditions of part L4's
`OverlapSound` in the machine's store (`Realization.standsAt`). A subscript
past its base's length may select, through a ring's slot map, the slot of
another offset, so the verdict says nothing of a path without them. The
node's whole answer is the state's with the function's row and requirements
answering whether two different roots are apart (`(r.states fn i).withRow`,
`rowApart`). Part L6's `RowApartSound` gives the truth of that addition of
every parameter where no parallel group's permission was taken, and of the
parameters the row names otherwise.

`resolvedOverlapAt` (`ViewsProof/Overlap.lean`) proves it of each machine at
which the type cells are lawful, the state's answers are true
(`AnswersHoldAt`) and the references the running frames' stores hold are well
formed (`ReferencesHeldAt`). The last is a conjunct of part L4's frame
invariant, which is proved by induction over an execution with the answers
true at each machine before it; so the induction that proves the answers of
`rowApart` true takes this statement of one machine, not of all.
L4 supplies the frame invariant through the first taken launch.
For later machines #2118 owes its reference and target facts. -/
def ResolvedOverlapSoundAt [DecidableEq T] [Code C P] [PointReading P] (c : C) (env : Env) (r : Realization T P) (m : Machine P) :
    Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (a b : CodePath),
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → (r.states fn i).disjoint a b = true →
    r.standsAt m fr fn i a = true → r.standsAt m fr fn i b = true →
    ∀ x y, r.selectedAt m fr fn i a = some x → r.selectedAt m fr fn i b = some y → x.Apart y

/-- The state's own answers at a running frame's node are true in the
machine's store (`Query.holds`), parts L8 and L9. -/
def AnswersHoldAt [DecidableEq T] [Code C P] [PointReading P] (c : C) (env : Env) (r : Realization T P) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (q : Query T),
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → (r.states fn i).pr q = true →
    q.holds (r.states fn i).tc (r.val m fr) m.store fr.readAct = true

/-- Owed by part L4's frame invariant (#814): at each running frame, the
references the store holds are well formed for its activation
(`heldWellFormed`). After the first taken launch #2118 owes this fact. -/
def ReferencesHeldAt [Code C P] [PointReading P] (c : C) (env : Env) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P), RunningFrame c env m s st fr →
    heldWellFormed m.store fr.readAct = true

/-- A range's element count is a `u64` [REF-4, MSR-1]. -/
def Held.counted : Held → Prop
  | .range _ es _ => es.length < 2 ^ 64
  | _ => True

/-- Owed by part L4 (#814): every range that a machine of the code's executions
holds has a count that is a `u64`. It is of every machine reached, one that has
ended and one where every strand waits or owes releases among them, at which
`ReferencesHeldAt` says nothing. A range takes its count from the words of a
storage, so it rests on those being values of `u64` (#1879). After the
first taken launch #2118 owes the part that depends on L4's invariant. -/
def RangesCounted [Code C P] (c : C) (env : Env) : Prop :=
  ∀ m : Machine P, Reaches c env (Machine.start c) m → ∀ p h, m.store.get? p = some h → h.counted

/-- Owed by part L4's frame invariant (#814): at machine `m`, each loop-header summary that a
running frame's node names (`BodyView.pathsAt`) has its current target under
its known prefix (`Loc.targetHeld`), as part L4's `targetsShared` says of the
reference variable's own locations. `comparedTargetsHeld`
(`ViewsProof/Targets.lean`) carries it to the paths a call compares, its
callee's row and contract substituted. After the first taken launch
#2118 owes the target facts from L4. -/
def CoverTargetsHeldAt [DecidableEq T] [Code C P] [PointReading P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P)
    (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K)
    (b : BodyView T) (a : CodePath) (l : Loc T),
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → prog.fn? fn = some f → f.body = some b →
    a ∈ b.pathsAt i → (r.states fn i).resolve a = some l →
    l.targetHeld (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr) = true

/-- Whether each access of one kind at machine `m` that the row of a running frame at a node
of a function's body executes (`RowEvent.accesses` of `execRow`), at a place
the activation was passed (`PassedIn`), one of another activation or of the
state of an object no atomic statement of its own names, lies under a machine
place that each cut of a path the body exhibits (`exhibited`) reaches in the store the access is made in
(`Realization.underEachCut`, `rowStoreBefore`), a write under a written path. The
store before the step would not do: a node that takes twice from a window
takes the second element from below the place `last` names there
(`Fixtures/ReadCover.lean`). -/
def RowKindCoveredAt [DecidableEq T] [Code C P] [PointReading P] (write : Bool) (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K)
    (b : BodyView T) (store : Store) (evs : List RowEvent) (ctl : Control P),
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → prog.fn? fn = some f →
    f.body = some b → execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl →
    ∀ (n : Nat) (a : Access) (now : Store), (RowEvent.accesses evs)[n]? = some a →
      rowStoreBefore c m st fr n = some now → a.writes = write →
        PassedIn (r.states fn i).openedNames now fr.readAct a.place →
      ∃ e ∈ exhibited prog f.boundary b, (write = true → e.write = true) ∧
        r.underEachCut m now fr fn i write e.path a.place

/-- The cover at every machine, including those reached after taking a site. -/
def RowKindCovered [DecidableEq T] [Code C P] [PointReading P] (write : Bool) (c : C) (env : Env) (prog : Prog T K)
    (r : Realization T P) : Prop :=
  ∀ m, RowKindCoveredAt write c env prog r m

/-- The write half of the effect-cover lemma [EFF-2] over chapter 9's view. -/
def RowWritesCovered [DecidableEq T] [Code C P] [PointReading P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) :
    Prop :=
  RowKindCovered true c env prog r

/-- The read half. A read of a descriptor word that says which place a position
of the path selects lies under the path (`Loc.positionReads`): no row names it
[EFF-2]. -/
def RowReadsCovered [DecidableEq T] [Code C P] [PointReading P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) :
    Prop :=
  RowKindCovered false c env prog r

/-- The effect-cover lemma [EFF-2] over chapter 9's view: every access of a
running frame's row at a place its activation was passed lies under a place each
cut of a path the body exhibits reaches, a write under a written one. The places
a call's control writes after its row are in neither half:
`WrittenBackCoveredAt` speaks of them. Both halves are needed throughout the
execution. `rowCover_of_views` gives them up to and including the first launch
that takes a site's permission. #2118 owes them after that launch. -/
def RowCoverHyp [DecidableEq T] [Code C P] [PointReading P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P) :
    Prop :=
  RowWritesCovered c env prog r ∧ RowReadsCovered c env prog r

/-- The effect cover of the places a call's control writes after its row
(`Control.callWrites`) [EFF-2, OP-12, HOST-3], at machine `m`: each of them the
calling activation was passed (`PassedIn`) lies under a place that each cut of
a written path the body exhibits names at the calling step
(`Realization.placesAt`). The place is the one the call names: a position that
has another value when the callee returns, or when the host produces its
outcome, names another. `writtenBackCovered` (`CallProof/RowComposes.lean`)
proves it from chapter 9's judgment. -/
def WrittenBackCoveredAt [DecidableEq T] [Code C P] [PointReading P] (c : C) (env : Env) (prog : Prog T K) (r : Realization T P)
    (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K) (b : BodyView T)
    (store : Store) (evs : List RowEvent) (ctl : Control P),
    RunningFrame c env m s st fr → r.site fr.point = some (fn, i) → prog.fn? fn = some f →
    f.body = some b → execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl →
    ∀ d ∈ ctl.callWrites, PassedIn (r.states fn i).openedNames m.store fr.readAct d →
      ∃ e ∈ exhibited prog f.boundary b, e.write = true ∧ ∀ n ≤ e.path.steps.length,
        ∃ q ∈ r.placesAt m fr fn i { e.path with steps := e.path.steps.take n }, q.covers d = true

/-- Whether a call passes a named constant to no reference parameter its
callee's row writes. -/
def constArgsOk (prog : Prog T K) (site : CallSite) : Bool :=
  match boundaryOf prog site.callee with
  | none => true
  | some g =>
    (List.range site.args.length).all fun k =>
      match site.args[k]?, g.params[k]? with
      | some (.ref paths), some p =>
        !(paths.any fun x => match x.root with
            | .constant _ => true
            | _ => false) ||
          !(g.row.any fun e => e.root == p.name && e.cat == .writes)
      | _, _ => true

/-- Whether every call node of every body of the program, a call, a start or
a self-tail transfer, passes a named constant to no reference parameter its
callee's row writes. It is not a judgment of part L6: CONST-2 owns the
rejection ("no declared row may write a path rooted at one", rejected at the
argument that writes a const item), and part L3's judgment of it takes the
const items an argument writes as its input (`ConstProgram.writes`), which
the model's reading of a body (#762) fills from these call nodes
(`constWritesOf`). -/
def constArgsUnwritten (prog : Prog T K) : Bool :=
  prog.all fun f =>
    match f.body with
    | none => true
    | some b =>
      b.nodes.all fun n =>
        match n with
        | .call site _ => constArgsOk prog site
        | .tail site _ => constArgsOk prog site
        | _ => true

/-- Owed by part L3 [CONST-2]: no call of the program passes a named constant
to a reference parameter its callee's row writes (`constArgsUnwritten`).
`RowApartSound` takes it for the case of a reference parameter beside a
constant. `constArgs_of_const2` (`ViewsProof/Constants.lean`) gives it from
CONST-2's judgment of a program that lists `constWritesOf`. -/
def ConstArgsUnwritten (prog : Prog T K) : Prop :=
  constArgsUnwritten prog = true

/-- The const items a call passes to reference parameters its callee's row
writes. -/
def constWritesAt (prog : Prog T K) (site : CallSite) : List String :=
  match boundaryOf prog site.callee with
  | none => []
  | some g =>
    (List.range site.args.length).flatMap fun (k : Nat) =>
      match (site.args[k]? : Option CallArg), g.params[k]? with
      | some (CallArg.ref paths), some p =>
        if g.row.any fun e => e.root == p.name && e.cat == .writes then
          paths.filterMap fun x => match x.root with
            | .constant c => some c
            | _ => none
        else []
      | _, _ => []

/-- The const items the arguments of a program's calls write: the part of
`ConstProgram.writes` CONST-2's judgment reads from its call nodes. -/
def constWritesOf (prog : Prog T K) : List String :=
  prog.flatMap fun f =>
    match f.body with
    | none => []
    | some b =>
      b.nodes.flatMap fun n =>
        match n with
        | .call site _ => constWritesAt prog site
        | .tail site _ => constWritesAt prog site
        | _ => []

/-- The points of the code of the functions a call of `callee` may run
(`fnReach`): those the layout places at a node of one, and those of one whose
definition the build supplies (`Realization.supplied`). A member's end is
none: its row hands back references and returns no results (`MembersRealized`). -/
def CalleePoint (prog : Prog T K) (r : Realization T P) (callee : String) (pt : P) : Prop :=
  ∃ g ∈ fnReach prog callee, (∃ i, r.site pt = some (g, i)) ∨ r.supplied pt = some g

/-- The controls that give a new storage identity: the creation of an object
[EXEC-2]. -/
def createsNone : Control P → Prop
  | .create .. => False
  | _ => True

/-- The controls that read an input of the execution [EXEC-7]: a host call,
whose outcome and writes the host produces, a host call that ends the
execution, and a step a declaration states to give an input. -/
def takesNoInput : Control P → Prop
  | .host .. => False
  | .endExecution .. => False
  | .input .. => False
  | _ => True

/-- EFF-3's condition that executing a licensed call "reads no input of the
execution [EXEC-7]", said of the code: the callee is no host function, whose
every call reads its outcome, and no row at a point of a function the callee
may run (`CalleePoint`) ends in a control that reads an input. The machine
gives an input to a strand at those controls alone, and at the later steps of
a waiting host call one of them began. Parts L2 and L3 owe it from the
program; `PureLicenceSound` takes it as a hypothesis. -/
def LicensedReadsNone [Code C P] (c : C) (prog : Prog T K) (r : Realization T P) (callee : String) :
    Prop :=
  prog.isHost callee = false ∧
    ∀ (pt : P) (act : ActId), CalleePoint prog r callee pt →
      RowEnds takesNoInput (fun _ => True) (Code.rowAt c pt act)

/-- The controls that execute a starting call [WAIT-3]. An overlap site is
none: its members run as strands only by the implementation's choice. -/
def startsNoContext : Control P → Prop
  | .start .. => False
  | _ => True

-- spec EFF-3 646a1863e1fbe99f
/-- EFF-3's condition that executing a licensed call "executes no starting
call [WAIT-3]", said of the code: no row at a point of a function the callee
may run (`CalleePoint`) starts a context. An overlap site is admitted, since
"a member that an implementation overlaps [PAR-1, PAR-2] is no starting call,
so that choice does not change whether a call is licensed". Parts L2 and L3
owe it from the program; `PureLicenceSound` takes it as a hypothesis. -/
def LicensedStartsNone [Code C P] (c : C) (prog : Prog T K) (r : Realization T P) (callee : String) :
    Prop :=
  ∀ (pt : P) (act : ActId), CalleePoint prog r callee pt →
    RowEnds startsNoContext (fun _ => True) (Code.rowAt c pt act)

/-- EFF-3's condition that a licensed call "creates no new storage identity,
neither an allocation nor an object [EXEC-2]", said of the code: no row at a
point of a function the callee may run (`CalleePoint`) ends in a creation.
Of the machine's steps only a row ending in `Control.create` raises an
origin's count of creations (`Counts.creations`), by which an object is
numbered; an allocation is a node of a value (`Owned.agg`) and has no number.
Parts L3 and L4 owe it from the program; `PureLicenceSound` takes it as a
hypothesis. -/
def LicensedCreatesNone [Code C P] (c : C) (prog : Prog T K) (r : Realization T P) (callee : String) :
    Prop :=
  ∀ (pt : P) (act : ActId), CalleePoint prog r callee pt →
    RowEnds createsNone (fun _ => True) (Code.rowAt c pt act)

/-- The controls that make a shared effect [SHARE-3]: the close of a handle,
and an atomic statement, which takes effect at a later step of its strand. -/
def sharesNoneCtl : Control P → Prop
  | .close .. => False
  | .atomicBegin .. => False
  | _ => True

/-- Every way a row can go makes no shared effect: none of the reads and
claims it makes (`execRow`) is a one-word cell's word's (`Access.shared`), and
it ends in no control that makes one (`sharesNoneCtl`). -/
inductive RowSharesNone : Row P → Prop where
  | read (p : Place) (k : Held → Row P) :
      ({ kind := .read, place := p } : Access).shared = false → (∀ h, RowSharesNone (k h)) →
      RowSharesNone (.read p k)
  | consume (p : Place) {mark : Bool} (k : Held → Row P) :
      (∀ h, RowSharesNone (k h)) → RowSharesNone (.consume p k mark)
  | write (p : Place) (v : Held) (n : Row P) : RowSharesNone n → RowSharesNone (.write p v n)
  | claim (p : Place) (u : Held → Option Held) (k : Held → Row P) :
      ({ kind := .write, place := p, claim := true } : Access).shared = false →
      (∀ h, RowSharesNone (k h)) → RowSharesNone (.claim p u k)
  | outside (why : String) : RowSharesNone (.outside why)
  | finish (c : Control P) : sharesNoneCtl c → RowSharesNone (.finish c)

/-- EFF-3's conditions that a licensed call's "boundary reaches no one-word
cell [SHARE-3]" and that "it is not a waiting call [WAIT-1]", said of the code
as no shared effect: no row at a point of a function the callee may run
(`CalleePoint`) reads or claims a one-word cell's word, closes a handle or
begins an atomic statement. A shared effect takes a place in the one total
order of shared effects, which a deduplicated call would shift. EFF-3's
boundary that reaches no one-word cell [SHARE-3] excludes the word's reads
and claims; and a licensed call is not a waiting call, so by WAIT-1 nothing
it may run waits, while a close is a call of `shared_close`, a waiting
function of appendix A [EXEC-2], and an atomic statement is a waiting step
[SHARE-2]. Parts L2, L3 and L4 owe it from the program;
`PureLicenceSound` takes it as a hypothesis. -/
def LicensedSharesNone [Code C P] (c : C) (prog : Prog T K) (r : Realization T P) (callee : String) :
    Prop :=
  ∀ (pt : P) (act : ActId), CalleePoint prog r callee pt → RowSharesNone (Code.rowAt c pt act)

end Kernel
