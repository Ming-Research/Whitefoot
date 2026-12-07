import Whitefoot.Judge
import Whitefoot.Host

/-!
# Code that realizes a program's calls, and the premises other parts owe

The machine runs code (`Code`); the judgments of chapter 9 read a program's
boundaries and bodies (`Prog`). `RealizesCalls` relates the two: each point
of the code is a node of a function's body, and at the nodes chapter 9
judges the code's row does what the rule says. Every statement of part L6
about executions takes it as a premise, with the premises below, each of
which a named part owes and proves.
-/

namespace Kernel

/-- How code is laid out over a program: the function and node each point
is at; the point each function's activation starts at; the place a resolved
path names in an activation, part L4's resolution [REF-1]; the variant a
value of a type is, and the tags of the success-or-failure enum's two
variants. -/
structure Realization (T P : Type) where
  site : P → Option (String × Nat)
  entry : String → Option P
  place : ActId → SPath → Option Place
  variantOf : T → Owned → Option String
  okTag : Nat
  errTag : Nat

variable {T K S C P : Type}

/-- Why a step at a body's normal exit is not defined: the function would
complete with no written return, which FN-11 excludes. -/
def whyNormalExit : String := "arrival at a body's normal exit"

/-- Why a match's step is not defined: no arm selects the scrutinee's value,
which ERR-2 excludes. -/
def whyNoArm : String := "no arm of a match selects the value"

/-- The reasons a step is not defined that chapter 9's judgments exclude. -/
def l6Reasons : List String :=
  [whyResults, whyNormalExit, whyNoArm, whyForwarded, whyTailRelease, whyMemberHost]

/-- A strand stuck for a reason chapter 9's judgments exclude: a return whose
results are not one for each destination, arrival at a body's normal exit, a
match no arm of which selects the value, a forwarded operand that is no
success-or-failure value, a self-tail transfer whose replaced activation
still holds a value whose release does work, or an overlapped strand at a
host call. -/
def L6Stuck (why : String) : Prop := why ∈ l6Reasons

/-- Every way a row can end satisfies `ctl` at a control and `out` at a
step that is not defined, whatever values its reads give. -/
inductive RowEnds (ctl : Control P → Prop) (out : String → Prop) : Row P → Prop where
  | read (p : Place) (k : Held → Row P) : (∀ h, RowEnds ctl out (k h)) → RowEnds ctl out (.read p k)
  | consume (p : Place) (k : Held → Row P) :
      (∀ h, RowEnds ctl out (k h)) → RowEnds ctl out (.consume p k)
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

/-- What the row at node `i` of function `f`'s body does, for an activation
`act`: at a call of a function a host module declares, a host call of it,
waiting as its boundary says, whose writes are the places of its substituted
row's writes; at any other call, a call of the callee's entry with one
destination for each of its results; at a return, a return of one value for
each declared result; at a marked self-tail call, a transfer to the
function's own entry; at the forwarding construct, `propagateRow`; at a
match, a step to an arm, not defined only at a value no arm selects; and at
the body's normal exit, no defined step. Every other row is not defined only
for reasons other parts' judgments exclude. -/
def NodeRealized [Code C P] (c : C) (prog : Prog T K) (r : Realization T P) (f : Fn T K) (b : Body T)
    (pt : P) (act : ActId) (i : Nat) : Prop :=
  let row := Code.rowAt c pt act
  let notL6 := fun (why : String) => ¬ L6Stuck why
  if i = b.normalExit then row = .outside whyNormalExit
  else
    match b.node i with
    | .call site _ =>
      (match prog.fn? site.callee with
       | some callee =>
         if callee.host then
           RowEnds (fun ctl => ∃ (args : List Owned) (dest : Place) (writes : List Place) (next : P),
               ctl = .host callee.name args callee.boundary.waits dest writes next ∧
               writes = hostWritePlaces (r.place act)
                 ((substRow callee.boundary site.args).map (·.access))) notL6 row
         else
           RowEnds (fun ctl => ∃ (e : P) (args : List (String × Held)) (dests : List Place) (resume : P),
               ctl = .call e args dests resume ∧ r.entry site.callee = some e ∧
               dests.length = callee.boundary.results.length) notL6 row
       | none => False)
    | .ret _ =>
      RowEnds (fun ctl => ∃ rs : List Held, ctl = .ret rs ∧ rs.length = f.boundary.results.length) notL6 row
    | .tail _ _ =>
      RowEnds (fun ctl => ∃ (e : P) (args : List (String × Held)) (rel : List Place),
          ctl = .tail e args rel ∧ r.entry f.name = some e) notL6 row
    | .propagate _ _ =>
      ∃ (operand dest : Place) (next : P), row = propagateRow r.okTag r.errTag operand dest next
    | .matchOn t arms hasElse =>
      ∃ (p : Place) (k : Held → Row P), row = .read p k ∧
        ∀ v : Owned, k (.owned v) = .outside whyNoArm → armSelects (r.variantOf t v) v.intValue arms hasElse = false
    | .other => RowEnds (fun _ => True) notL6 row

-- spec WAIT-1 0b523a8cf6344faa
/-- Code `c` realizes program `prog`'s calls under layout `r`: every point
the layout places at a node of a function's body executes as `NodeRealized`
says. A waiting function is an ordinary function here as in every other
judgment, and a waiting call executes as an ordinary call in its caller's
context unless it is started [WAIT-3]. Part L4's `RealizesProgram` (work
492) states the same of every other construct; the part that merges later
makes one a conjunct of the other. -/
def RealizesCalls [Code C P] (c : C) (prog : Prog T K) (r : Realization T P) : Prop :=
  ∀ (pt : P) (act : ActId) (fn : String) (i : Nat) (f : Fn T K) (b : Body T),
    r.site pt = some (fn, i) → prog.fn? fn = some f → f.body = some b →
    NodeRealized c prog r f b pt act i

/-- Owed by part L2 [GRAM-13, FN-11]: the code's control follows the body's
structural graph. A function's entry point is at its body's entry, and a
`goto` at a node's point goes to a point at one of the node's successors. -/
def ControlCellsStructural [Code C P] (c : C) (prog : Prog T K) (r : Realization T P) : Prop :=
  (∀ (fn : String) (f : Fn T K) (b : Body T) (e : P),
    prog.fn? fn = some f → f.body = some b → r.entry fn = some e → r.site e = some (fn, b.entry)) ∧
  ∀ (pt : P) (act : ActId) (fn : String) (i : Nat) (f : Fn T K) (b : Body T),
    r.site pt = some (fn, i) → prog.fn? fn = some f → f.body = some b →
    RowEnds (fun ctl => ∀ n : P, ctl = .goto n → ∃ j, r.site n = some (fn, j) ∧ j ∈ b.succ i)
      (fun _ => True) (Code.rowAt c pt act)

/-- The type of the value a node's row reads first: a match's scrutinee or a
forwarded operand. -/
def operandType : Node T → Option T
  | .matchOn t _ _ => some t
  | .propagate _ t => some t
  | _ => none

/-- The place a row reads or consumes first. -/
def Row.firstPlace : Row P → Option Place
  | .read p _ => some p
  | .consume p _ => some p
  | _ => none

/-- Owed by part L3 [TYPE rules]: in every execution, the value a match or
the forwarding construct reads is a value of its operand's type. -/
def ValuesWellTyped [TypeSys T] [Code C P] (c : C) (prog : Prog T K) (r : Realization T P)
    (env : Env) : Prop :=
  ∀ (m : Machine P) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (f : Fn T K) (b : Body T)
    (t : T) (p : Place) (v : Owned),
    Reaches c env (Machine.start c) m → st ∈ m.strands → st.frames.head? = some fr →
    r.site fr.point = some (fn, i) → prog.fn? fn = some f → f.body = some b →
    operandType (b.node i) = some t → (Code.rowAt c fr.point fr.act).firstPlace = some p →
    m.store.get? p = some (.owned v) → TypeSys.values t v

/-- Owed by part L3 [TYPE rules, PRE-1]: a value of an integer type decodes
to an integer in its range, a value of an enum type is one of its variants,
and a value of the success-or-failure enum is its success or its failure
variant with a payload. -/
def TypeValuesExact [TypeSys T] (r : Realization T P) : Prop :=
  ∀ (t : T) (v : Owned), TypeSys.values t v →
    (∀ lo hi, TypeSys.intRange t = some (lo, hi) →
      ∃ i, v.intValue = some i ∧ lo ≤ i ∧ i ≤ hi) ∧
    (∀ vs, TypeSys.variants t = some vs → ∃ n, r.variantOf t v = some n ∧ n ∈ vs) ∧
    (∀ s e, TypeSys.resultParts t = some (s, e) →
      ∃ h tag x, v = .agg h tag (.full x .nil) ∧ (tag = r.okTag ∨ tag = r.errTag))

/-- Owed by part L4 [STOR-3, LIV-1, OWN rules]: no reachable return or
transfer leaves a value whose release does work in a binding of its
activation, or as a result no destination receives. -/
def ReturnsLeaveNoReleaseWork [Code C P] (c : C) (env : Env) : Prop :=
  ∀ (m : Machine P) (s : StrandId),
    Reaches c env (Machine.start c) m →
    stepStrand c env m s ≠ .stop (.stuck
      "a return while a binding of the activation holds a value whose release does work") ∧
    stepStrand c env m s ≠ .stop (.stuck "a return of a value whose release does work to no destination")

/-- Owed by part L4 [REF-1, OWN rules]: every destination a step writes
exists and admits the write. -/
def DestinationsExist [Code C P] (c : C) (env : Env) : Prop :=
  ∀ (m : Machine P) (s : StrandId) (why : String),
    Reaches c env (Machine.start c) m → stepStrand c env m s = .stop (.stuck why) →
    why ≠ "a write of a place that does not exist or does not admit it"

/-- Owed by part L12 [WAIT-3]: an activation joins every context it started
before it returns or transfers. -/
def ChildrenJoinedBeforeLeave [Code C P] (c : C) (env : Env) : Prop :=
  ∀ (m : Machine P) (s : StrandId),
    Reaches c env (Machine.start c) m →
    stepStrand c env m s ≠ .stop (.stuck "a return before the contexts its activation started are joined") ∧
    stepStrand c env m s ≠ .stop (.stuck
      "a tail transfer before the contexts its activation started are joined")

/-- Owed by part L4 [OWN-7]: a `disjoint` verdict of OWN-7's judgment at a
point is true of the places its two paths name in every activation at that
point. -/
def OverlapSound [PathOverlap S] [Code C P] (c : C) (r : Realization T P) (env : Env)
    (states : String → Nat → S) : Prop :=
  ∀ (m : Machine P) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat) (a b : SPath) (p q : Place),
    Reaches c env (Machine.start c) m → st ∈ m.strands → st.frames.head? = some fr →
    r.site fr.point = some (fn, i) → PathOverlap.judge (states fn i) a b = .disjoint →
    r.place fr.act a = some p → r.place fr.act b = some q → p.overlaps q = false

/-- Owed by part L4, the effect-cover lemma [EFF-2] (work 492's
`EffectCover`): every access a step at a node of a function's body makes
through a reference parameter lies under a path that node exhibits
(`exhibited`), as `place` resolves it in the step's activation. -/
def RowCoverHyp [Code C P] (c : C) (prog : Prog T K) (r : Realization T P) (env : Env) : Prop :=
  ∀ (m m' : Machine P) (s : StrandId) (st : Strand P) (fr : Frame P) (fn : String) (i : Nat)
    (f : Fn T K) (b : Body T) (a : Access),
    Reaches c env (Machine.start c) m → stepBy c env m s = some m' →
    m.strand? s = some st → st.frames.head? = some fr → r.site fr.point = some (fn, i) →
    prog.fn? fn = some f → f.body = some b →
    EvKind.access a ∈ ((m'.trace.toList.drop m.trace.size).filter (·.strand == s)).map (·.kind) →
    (∀ x, a.place.root ≠ .binding fr.act x) →
    ∃ e ∈ exhibited prog f.boundary b, ∃ p, r.place fr.act e.path = some p ∧ p.covers a.place ∧
      (a.writes → e.write)

end Kernel
