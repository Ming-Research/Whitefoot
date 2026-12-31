module

import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Defs
import all Init.Data.Repr
import all Init.Data.ToString.Extra
public import Whitefoot.FirstCaseState
public import Whitefoot.ReadyArrivalsProof
public import Whitefoot.WalkTests

/-!
# The first case's states against the independent prediction

`research/investigations/places-and-progress/PREDICTION.md`, "Facts at each
actual arrival", predicts from the specification alone which facts the first case's
states hold and which they must not. `predictedStates` reads them in the
states of the first case's symbolic code (`firstCaseSym`), and
`predictedPoints` lists the points they name, each of which some execution
reaches with a strand ready there (`FirstCaseStatesAsPredicted`), both
decided by the kernel. That the facts these states hold are true at every
actual arrival is the facts closure's.

A predicted relation is read as a comparison between two sides, each an
integer constant, a value by its name, or the content of a version, the
reads of whole versions that hold a value followed to the value; a fact
states it in either order, and its negation states the negated comparison.
A root's content equal to a constant is stated where the root's version
holds that constant or a fact states the equality.
-/

@[expose] public section


namespace Kernel

/-- A side of a comparison in a state: an integer constant, a value by its
name, or the content of a version by the version's name. -/
inductive Side where
  | const (z : Int)
  | value (x : String)
  | content (ver : String)
  deriving DecidableEq, Repr

/-- The comparison that holds where `op` does not. -/
def Cmp.negated : Cmp → Cmp
  | .eq => .ne
  | .ne => .eq
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt

/-- The comparison with its sides exchanged. -/
def Cmp.swapped : Cmp → Cmp
  | .eq => .eq
  | .ne => .ne
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le

namespace State

variable {σ : StateSetting}

/-- The side a node of a state is: a constant as its integer, a version
that holds a value, or that a write of the whole root gave one, as that
value, a version with no branch or target guard as the chosen one, a whole read
of a version as the version's, any other version as its content, and any
other value by its name; `fuel` bounds the reads followed. -/
def sideOf (st : State σ) : Nat → String → Side
  | 0, x => .value (st.canon x)
  | n + 1, x =>
    let x := st.canon x
    match st.node? x with
    | some ⟨_, .val (.lit (.int _ _ z)), _⟩ => .const z
    | some ⟨_, .val (.read u []), _⟩ => st.sideOf n u
    | some ⟨_, .ver (.value v), _⟩ => st.sideOf n v
    | some ⟨_, .ver (.write _ [] (.value v)), _⟩ => st.sideOf n v
    | some ⟨_, .ver (.cond [] none chosen _), _⟩ => st.sideOf n chosen
    | some ⟨_, .ver _, _⟩ => .content x
    | _ => .value x

/-- The side a term of a fact is, where it is a constant or a name. -/
def termSide (st : State σ) : Term → Option Side
  | .lit _ _ z => some (.const z)
  | .name x => some (st.sideOf st.nodes.length x)
  | _ => none

/-- The side a root's content is. -/
def rootSide (st : State σ) (r : String) : Option Side :=
  (st.rootVer r).map (st.sideOf st.nodes.length)

/-- The comparison a relation states between two sides: a comparison, or
the negation of one. -/
def cmpOf (st : State σ) : Rel → Option (Cmp × Side × Side)
  | .cmp op a b => (st.termSide a).bind fun x => (st.termSide b).map fun y => (op, x, y)
  | .truth1 .bnot (.cmp op a b) =>
    (st.termSide a).bind fun x => (st.termSide b).map fun y => (op.negated, x, y)
  | _ => none

/-- Whether a fact of the state with no condition states `a op b`, in
either order. -/
def states (st : State σ) (op : Cmp) (a b : Side) : Bool :=
  st.facts.any fun f => f.plain &&
    match f.stated with
    | .rel r =>
      match st.cmpOf r with
      | some (o, x, y) => (o == op && x == a && y == b) || (o.swapped == op && x == b && y == a)
      | none => false
    | _ => false

/-- Whether the state says that the content of root `r` compares by `op`
with the constant `z`: its version holds `z` and `op` is true of `z` and
`z`, or a fact states it. -/
def saysRoot (st : State σ) (r : String) (op : Cmp) (z : Int) : Bool :=
  match st.rootSide r with
  | some s => (s == .const z && op.eval z z) || st.states op s (.const z)
  | none => false

/-- Whether a root is a root of the state. -/
def hasRoot (st : State σ) (r : String) : Bool :=
  (st.rootVer r).isSome

end State

/-- The first case's machine point `pos` of function `fn` at `phase`. -/
def casePt (fn : String) (pos : List Nat) (phase : Nat := 0) : SourcePt := { fn, pos, phase }

/-- The loop's binder. -/
def predictedBinder : String := binderName "index" [1, 0]

/-- The state of the object main's atomic statement holds, and the started
context's. -/
def mainObjectRoot : String := referentName (binderName "value" [1, 0, 2, 0])

/-- The state of the object the started context's atomic statement holds. -/
def childObjectRoot : String := referentName (binderName "value" [0, 0])

/-- The binding of the starting call's result. -/
def pendingRoot : String := binderName "pending" [1, 0, 1]

/-- The points of main after the starting call starts and before its join:
the atomic statement's, its block's, and the join's own before it binds. -/
def betweenStartAndJoin : List SourcePt :=
  [casePt "main" [1, 0, 2], casePt "main" [1, 0, 2, 0, 0], casePt "main" [1, 0, 2] 7,
   casePt "main" [1, 0, 2] 8, casePt "main" [1, 0, 1] 5]

/-- The points of main from the end of its atomic statement on. -/
def mainAfterAtomic : List SourcePt :=
  [casePt "main" [1, 0, 2] 8, casePt "main" [1, 0, 1] 5, casePt "main" [1, 0, 1] 6, casePt "main" [1] 3,
   casePt "main" [1] 2, casePt "main" [1] (leavePhase 1), casePt "main" [2], casePt "main" [2] 4]

/-- The points of the started context from the end of its atomic statement
on. -/
def childAfterAtomic : List SourcePt :=
  [casePt "wait_until_set" [0] 8, casePt "wait_until_set" [1], casePt "wait_until_set" [1] 4]

/-- Follow phase 6 back to its delivery. The continuation gives the
starting call's result a value of its own and binds it to `pending`. -/
def resultValues (c : SrcCode firstCaseStateSetting) : List String :=
  match c.table.lookup (SPt.of (casePt "main" [1, 0, 1] 6)) with
  | some (.step delivery _) =>
    match c.table.lookup delivery with
    | some (.continuation p _ info after) =>
      if p == SPt.of (casePt "main" [1, 0, 1] 5) then
        after.filterMap fun
          | .declare _ r v _ => if r == pendingRoot && v == info.result then some v else none
          | _ => none
      else []
    | _ => []
  | _ => []

/-- What the prediction says of the state at each point it names, as a check
of a symbolic code's states: the loop header's bounds, the edges into and out
of the body, each block's write and the started context's guard; and no
object's state as a root from its atomic statement's end on, and no root of
the starting call's result, nor any fact naming one of its values, before the
join. -/
def predictedChecks (c : SrcCode firstCaseStateSetting) : List (String × Bool) :=
  let at_ (p : SourcePt) (k : State firstCaseStateSetting → Bool) : Bool :=
    match stateAt c firstCaseDerives (SPt.of p) with
    | some st => k st
    | none => false
  let headerBinder : Option Side :=
    (stateAt c firstCaseDerives (SPt.of (casePt "main" [1] 2))).bind (·.rootSide predictedBinder)
  [("header 0 <= index", at_ (casePt "main" [1] 2) fun st =>
      match st.rootSide predictedBinder with
      | some b => st.states .le (.const 0) b
      | none => false),
   ("header index <= 1", at_ (casePt "main" [1] 2) fun st =>
      match st.rootSide predictedBinder with
      | some b => st.states .le b (.const 1)
      | none => false),
   ("body entry index < 1", at_ (casePt "main" [1, 0, 0]) fun st =>
      match st.rootSide predictedBinder with
      | some b => st.states .lt b (.const 1)
      | none => false),
   ("exit index >= 1", at_ (casePt "main" [2]) fun st =>
      match headerBinder with
      | some b => st.states .ge b (.const 1)
      | none => false),
   ("main's block value^ == 1", at_ (casePt "main" [1, 0, 2] 7) fun st => st.saysRoot mainObjectRoot .eq 1),
   ("child's entry value^ != 0", at_ (casePt "wait_until_set" [0, 0, 0]) fun st =>
      st.saysRoot childObjectRoot .ne 0),
   ("child's block value^ == 2", at_ (casePt "wait_until_set" [0] 7) fun st => st.saysRoot childObjectRoot .eq 2),
   ("no main object state after its end", mainAfterAtomic.all fun p => at_ p (!·.hasRoot mainObjectRoot)),
   ("no child object state after its end", childAfterAtomic.all fun p => at_ p (!·.hasRoot childObjectRoot)),
   ("no result before the join", !(resultValues c).isEmpty && betweenStartAndJoin.all fun p => at_ p fun st =>
      !st.hasRoot pendingRoot &&
        (resultValues c).all fun v => !st.has v && st.facts.all fun f => !f.stated.names.contains v)]

/-- Whether every check of the prediction holds of a symbolic code's states. -/
def predictedStates (c : SrcCode firstCaseStateSetting) : Bool :=
  (predictedChecks c).all (·.2)

/-- The points the prediction names. -/
def predictedPoints : List SourcePt :=
  [casePt "main" [1] 2, casePt "main" [1, 0, 0], casePt "main" [2], casePt "main" [1, 0, 2] 7,
   casePt "wait_until_set" [0, 0, 0], casePt "wait_until_set" [0] 7] ++
    mainAfterAtomic ++ childAfterAtomic ++ betweenStartAndJoin

/-- Whether a strand of a machine is ready at point `p`. -/
def readyAt (p : SourcePt) (m : Machine SourcePt) : Bool :=
  (readyOf m).any fun (_, f) => f.point == p

/-- The first case's states hold what the prediction says each point it
names holds and must not hold, and at each of those points some execution
of the first case reaches a machine with a strand ready there. -/
def FirstCaseStatesAsPredicted : Prop :=
  predictedStates firstCaseSym = true ∧
    ∀ p ∈ predictedPoints, ∃ (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt),
      Reaches firstCaseCode firstCaseEnv.unordered (Machine.start firstCaseCode) m ∧ Ready m s f ∧ f.point = p

/-- The kernel reads the prediction in the first case's states. -/
theorem firstCase_predictedStates : predictedStates firstCaseSym = true := by
  decide +kernel

/-- The kernel finds, for each point the prediction names, a machine within
40 steps of the start with a strand ready there. -/
theorem firstCase_predictedPoints_reached :
    (predictedPoints.all fun p =>
      anyWithin firstCaseCode firstCaseEnv.unordered (readyAt p) 40 (Machine.start firstCaseCode)) = true := by
  decide +kernel

theorem firstCaseStatesAsPredicted : FirstCaseStatesAsPredicted := by
  refine ⟨firstCase_predictedStates, fun p hp => ?_⟩
  obtain ⟨m, reach, hr⟩ := anyWithin_reaches (List.all_eq_true.mp firstCase_predictedPoints_reached p hp)
  simp only [readyAt, List.any_eq_true] at hr
  obtain ⟨⟨s, f⟩, hmem, hpt⟩ := hr
  exact ⟨m, s, f, reach, (ReadyArrivalsProof.readyOf_iff (strandIds_nodup reach)).mp hmem, by simpa using hpt⟩

end Kernel
