import Fixtures.Examples
import Fixtures.OwnershipCounterexamples
import Whitefoot.MemberKinds
import Whitefoot.OverlapCase
import Whitefoot.OwnProofs.Common
import Whitefoot.OwnProofs.MemberClock
import Whitefoot.OwnProofs.MemberControls
import Whitefoot.WalkTests

/-!
# The controls no node of a realized program ends with

`controlMatches` (`Whitefoot/Realizes.lean`) admits no overlap site and no
close of an object, whatever the node. So code that reaches a step ending with
one of them realizes no ownership body at all, and chapter 7's statements about
runs say nothing of it. Each program below runs to its end on the machine; the
first two reach such a step on the way: the overlap site is the one the
judgment derives for the conformance case
`par1-pos-two-calls-write-two-bindings`, and the close is a script. The rest
are the contrast: the search finds no such step in a program that makes a
self-tail transfer, calls the host, takes an input or ends by a host call.
-/

namespace Probe.RealizationControls

open Kernel Probe

section
variable {C P : Type} [Code C P]

/-- The name of a control this fixture is about. -/
def refusedName : Control P → Option String
  | .overlap .. => some "overlap"
  | .close .. => some "close"
  | _ => none

/-- The control of that kind the root context's row ends with at a machine. -/
def refusedAt (c : C) (m : Machine P) : Option String :=
  if m.ended.isSome then none else
  match m.strand? [] with
  | some st =>
    match st.pending, st.mode, st.frames with
    | [], .run, f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok _ _ ctl => refusedName ctl
      | .stuck _ => none
    | _, _, _ => none
  | none => none

/-- The first such control on the root context's steps from `m`. -/
def firstRefused (c : C) (env : Env) : Nat → Machine P → Option String
  | 0, _ => none
  | k + 1, m =>
    match refusedAt c m with
    | some name => some name
    | none =>
      match stepAt c env m (.strand []) with
      | some m' => firstRefused c env k m'
      | none => none

theorem firstRefused_reaches {c : C} {env : Env} {name : String} :
    ∀ (k : Nat) (m : Machine P), firstRefused c env k m = some name →
      ∃ m', Reaches c env m m' ∧ refusedAt c m' = some name
  | 0, _, h => by simp [firstRefused] at h
  | k + 1, m, h => by
    unfold firstRefused at h
    split at h
    · rename_i n hn
      cases h
      exact ⟨m, .refl m, hn⟩
    · split at h
      · rename_i m' hs
        obtain ⟨n, hr, hn⟩ := firstRefused_reaches k m' h
        exact ⟨n, .step m m' n _ hs hr, hn⟩
      · cases h

/-- Code that reaches such a step realizes no program, under no type cells,
derivation, node map or valuation. -/
theorem realizes_nothing {Ty : Type} [DecidableEq Ty] {c : C} {env : Env} {name : String} {k : Nat}
    (h : firstRefused c env k (Machine.start c) = some name) (tc : TypeCells Ty)
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : NodeMap P Ty)
    (val : Machine P → Frame P → Valuation) : ¬ RealizesProgram c env tc pr prog nodeOf val := by
  intro hreal
  obtain ⟨m, hr, hm⟩ := firstRefused_reaches k _ h
  unfold refusedAt at hm
  split at hm
  · cases hm
  · rename_i hend
    split at hm
    · rename_i st hs
      split at hm
      · rename_i f rest hp hmode hf
        have hrun : RunningFrame c env m [] st f :=
          ⟨hr, by simpa using hend, hs, hp, hmode, rest, hf⟩
        obtain ⟨fn, j, _, hz⟩ := hreal.running hrun
        split at hm
        · rename_i store evs ctl hrow
          rw [hrow] at hz
          have hk := stepRealizes_controls hz
          cases ctl <;> simp [refusedName, Control.realizable, Control.concurrent] at hm hk
        · cases hm
      · cases hm
    · cases hm

end

/-- A loop that transfers to its own entry once, then returns. -/
def tails : Script := ⟨[
  [ fun a => .finish (.call (1, 0) [("n", .owned (u8 1))] [v a "r"] (0, 1)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => .read (v a "n") fun x =>
      match x with
      | .owned (.int _ _ 0) => .finish (.ret [u8 7])
      | _ => .finish (.tail (1, 0) [("n", .owned (u8 0))] []) ]
]⟩

/-- An object is created and its one handle closed, which takes its state. -/
def closes : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 1) (v a "cell") (0, 1)),
    fun a => .finish (.close (v a "cell") (v a "got") (0, 2)),
    fun _ => .finish (.ret [statusOwned 0]) ]
]⟩

/-- A host call, which waits or does not, then a return. -/
def calls (waits : Bool) : Script := ⟨[
  [ fun a => .finish (.host "read" [] waits (v a "x") [] (0, 1)),
    fun _ => .finish (.ret [statusOwned 0]) ]
]⟩

/-- A host input, then a return. -/
def takesInput : Script := ⟨[
  [ fun a => .finish (.input (v a "x") (0, 1)),
    fun _ => .finish (.ret [statusOwned 0]) ]
]⟩

/-- A host call that ends the execution. -/
def ends : Script := ⟨[[ fun _ => .finish (.endExecution "exit_now" [u8 0] (status 0)) ]]⟩

/-- No such control. -/
def plain : Script := ⟨[
  [ fun a => .write (v a "x") (.owned (u8 1)) (.finish (.goto (0, 1))),
    fun _ => .finish (.ret [statusOwned 0]) ]
]⟩

def three : Env := { inputs := { hostOutcome := fun _ _ => .owned (u8 3), inputValue := fun _ _ => .owned (u8 3) } }

-- Each program runs to its end.
#guard [tails, closes, calls true, calls false, takesInput, ends, plain].all fun c => exitOf (run c three) == some 0

section
variable {Ty : Type} [DecidableEq Ty]

/-- The conformance case's site, where no member overlaps and where each
does. -/
theorem overlap_refused (taken : Bool) (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty)
    (nodeOf : NodeMap SourcePt Ty) (val : Machine SourcePt → Frame SourcePt → Valuation) :
    ¬ RealizesProgram overlapCaseCode { overlap := fun _ _ => taken } tc pr prog nodeOf val :=
  realizes_nothing (name := "overlap") (k := 8) (by cases taken <;> decide +kernel) tc pr prog nodeOf val

variable (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty)
  (nodeOf : NodeMap Pt Ty) (val : Machine Pt → Frame Pt → Valuation)

theorem close_refused : ¬ RealizesProgram closes three tc pr prog nodeOf val :=
  realizes_nothing (name := "close") (k := 8) (by decide +kernel) tc pr prog nodeOf val

end

#guard (firstRefused plain three 8 (Machine.start plain)).isNone
#guard [tails, calls true, calls false, takesInput, ends].all fun c => (firstRefused c three 8 (Machine.start c)).isNone

/-! ## The boundary of the in-order ownership statements -/

private def takesFirstSite (m : Machine SourcePt) : Bool :=
  m.members.isEmpty &&
    match stepAt overlapCaseCode overlapTaken m (.strand []) with
    | none => false
    | some n => n.members.any (·.2.taken)

/-- The launch itself is still in the part of the execution that chapter 7
must cover. Its successor under the parallel choice is outside it. -/
theorem firstTaken :
    ∃ m n, Reaches overlapCaseCode overlapTaken (Machine.start overlapCaseCode) m ∧
      NoneTaken m ∧ stepAt overlapCaseCode overlapTaken m (.strand []) = some n ∧ ¬ NoneTaken n := by
  have found : anyWithin overlapCaseCode overlapTaken takesFirstSite 8 (Machine.start overlapCaseCode) = true := by
    decide +kernel
  obtain ⟨m, path, test⟩ := anyWithin_reaches found
  unfold takesFirstSite at test
  obtain ⟨empty, test⟩ := Bool.and_eq_true_iff.mp test
  split at test
  · cases test
  · rename_i n step
    obtain ⟨x, mem, taken⟩ := List.any_eq_true.mp test
    refine ⟨m, n, path, ?_, step, fun all => Bool.false_ne_true ((all x mem).symm.trans taken)⟩
    simp [NoneTaken, List.isEmpty_iff.mp empty]

/-- In order, each call and its empty return read the starter, even while
another member is queued above it. -/
private def readsStarter (pos : SPos) (returning : Bool) (m : Machine SourcePt) : Bool :=
  match (m.strand? []).map (·.frames) with
  | some (f :: rest) =>
    f.point.pos == pos && f.point.returnsMember == returning &&
      rest.getLast?.any fun starter =>
        starter.point.fn == "main" && f.act != starter.act && f.readAct == starter.act &&
          m.members.any (fun x => x.1 == f.origin && !x.2.taken)
  | _ => false

#guard [[2], [3]].all fun pos => [false, true].all fun returning =>
  anyWithin overlapCaseCode {} (readsStarter pos returning) 20 (Machine.start overlapCaseCode)

namespace Group

/-! The control of the conformance case, read at the launch, both calls and
both ends. Only the part of the body the controls inspect is needed here.
The two calls have the same signature, so checking only their arity would
miss a change of order or callee. -/

private def left := binderName "left" [0]
private def right := binderName "right" [1]

private def storeCall (callee : Nat) (x : String) (n : Int) (next : Nat) : Node String :=
  let p : RPlace String := ⟨.binding x, []⟩
  { evs := [.call callee [.ref p, .own (.lit (.int 64 false n))] [p] [] false], succ := [next] }

private def body (callee : Nat) : Body String where
  locals := [(left, "u64", .own), (right, "u64", .own)]
  nodes := [{ succ := [1] }, storeCall callee left 3 2, storeCall 1 right 5 3, {}]

private def signature : Body String where
  params := [("slot", "u64", .ref), ("value", "u64", .own)]
  results := ["unit"]

private def layout : NodeMap SourcePt String where
  node pt :=
    if pt.returnsMember then none else
    match pt.fn, pt.pos with
    | "main", [2] => some (0, if pt.callAct?.isSome then 1 else 0)
    | "main", [3] => some (0, 2)
    | "main", [4] => some (0, 3)
    | "store", [0] => some (1, 0)
    | _, _ => none
  memberEnd pt :=
    if pt.fn == "main" && pt.returnsMember then
      match pt.pos with
      | [2] => some (0, 2)
      | [3] => some (0, 3)
      | _ => none
    else none

/-- Only change the indicated input to the check. -/
private inductive Change where
  | unchanged | reversed | otherBody | otherCallee | wrongNext | ownFrame | valueReturned
  | duplicate | shadow | foreign
  deriving DecidableEq

private def changed (d : Change) (child : ActId) : Control SourcePt → Control SourcePt
  | .overlap ms cells next =>
    match d with
    | .reversed => .overlap ms.reverse cells next
    | .wrongNext => .overlap ms cells { next with pos := [3] }
    | _ =>
      match ms with
      | (p, (x, v) :: args) :: rest =>
        let first := match d with
          | .ownFrame => ({ p with caller := some (.call child) }, (x, v) :: args)
          | .duplicate => (p, (x, v) :: (x, v) :: args)
          | .shadow => (p, (left, v) :: args)
          | .foreign => (p, (x, Held.ref (Place.binding child left)) :: args)
          | _ => (p, (x, v) :: args)
        .overlap (first :: rest) cells next
      | _ => .overlap ms cells next
  | ctl => ctl

/-- A missing frame or a stuck row gives no observation, so cannot pass
either a positive or a negative check. -/
private def check (d : Change) (j : Nat) (ending : Bool) (m : Machine SourcePt) : Option Bool := do
  let st ← m.strand? []
  let f :: rest := st.frames | none
  let some (0, i) := layout.stateNode f.point | none
  guard (i == j && f.point.returnsMember == ending)
  let row := Code.rowAt overlapCaseCode f.point f.act
  if ending then
    let below :: _ := rest | none
    return MemberControl.ends layout f below (if d == .valueReturned then .finish (.ret [u8 0]) else row)
  let .ok store _ ctl := execRow st.reach row m.store [] | none
  let b := body (if d == .otherCallee then 2 else 1)
  let node ← b.nodes[j]?
  let wrongBody := fun (p : SourcePt) => (if p.pos == [3] then (some (1, 2)) else layout p)
  let nodes := if d == .otherBody then { layout with node := wrongBody } else layout
  let c : Ctx String := { tc := firstCaseCells, pr := fun _ _ => false, body := b, node := j }
  let k := (m.counts f.origin).started
  return (MemberControl.read b 0 nodes f rest k node (changed d (f.origin ++ [k], 0) ctl)).any
    (controlMatches c 0 [b, signature, signature] nodes (fun _ => 0) {} node.evs store f.readAct)

private def sees (env : Env) (j : Nat) (ending : Bool) (d : Change) : Bool :=
  anyWithin overlapCaseCode env (fun m => check d j ending m == some (d == .unchanged))
    (if j == 0 then 4 else 20) (Machine.start overlapCaseCode)

#guard [{}, overlapTaken].all fun env =>
  [Change.unchanged, .reversed, .otherBody, .wrongNext, .ownFrame, .duplicate, .shadow, .foreign].all
    (sees env 0 false)
#guard [1, 2].all fun j => sees {} j false .unchanged && sees {} (j + 1) true .unchanged
#guard sees {} 1 false .otherCallee
#guard sees {} 2 true .valueReturned

/-- Check the whole launch and both call rows at the state with the two
initialized locals. A member must pass the starter's slot to the callee.
Changing just the slot in the ownership body must break the match. -/
private def matchesRow (j : Nat) (swap : Bool) (m : Machine SourcePt) : Option Bool := do
  let st ← m.strand? []
  let f :: rest := st.frames | none
  guard (layout f.point == some (0, j) && st.pending.isEmpty)
  let b := body 1
  let node ← b.nodes[j]?
  let node := if swap then storeCall 1 (if j == 1 then right else left) (if j == 1 then 3 else 5) (j + 1) else node
  let c : Ctx String := { tc := firstCaseCells, pr := fun _ _ => false, body := b, node := j }
  let input : AState String := { live := [left, right] }
  let res := execRow st.reach (Code.rowAt overlapCaseCode f.point f.act) m.store []
  let .ok _ _ _ := res | none
  return InOrder.checkedRow c 0 [b, signature] layout (fun _ => 0) input node m.store
    (rowStoreBefore overlapCaseCode m st f) f rest (m.counts f.origin).started res

private def rowSeen (env : Env) (j : Nat) (swap : Bool) : Bool :=
  anyWithin overlapCaseCode env (fun m => matchesRow j swap m == some (!swap))
    (if j == 0 then 4 else 20) (Machine.start overlapCaseCode)

#guard rowSeen {} 0 false
#guard rowSeen overlapTaken 0 false
#guard rowSeen {} 1 false
#guard rowSeen {} 2 false
#guard rowSeen {} 1 true && rowSeen {} 2 true

/-- At both members, the induction sees just the starter. Its point keeps
the member's row and the number of frames hidden behind it. At the empty
return the node is the input of the following statement. -/
private def represented (pos : SPos) (j behind : Nat) (ending : Bool) (m : Machine SourcePt) : Bool :=
  match m.strand? [] with
  | none => false
  | some st =>
    match st.frames, InOrder.stack layout st.frames with
    | f :: rest, [g] =>
      f.point.pos == pos && f.point.returnsMember == ending && f.act != g.act &&
      g.act == f.readAct && g.origin == f.origin && (InOrder.original g).act == f.act &&
      (InOrder.original g).point == f.point && (InOrder.behind g.point).length == behind &&
      rest.length == behind && (InOrder.nodes layout) g.point == some (0, j) &&
      match g.point with
      | .member .. =>
        !ending && match execRow st.reach (Code.rowAt (InOrder.Program.mk overlapCaseCode) g.point g.act) m.store [] with
        | .ok _ _ (.call (.own entry) _ [] (.returning resume a _)) =>
          entry.fn == "store" && resume.returnsMember && a == f.act
        | _ => false
      | .returning .. => ending
      | _ => false
    | _, _ => false

#guard [false, true].all fun ending =>
  let step := if ending then 1 else 0
  anyWithin overlapCaseCode {} (represented [2] (1 + step) 2 ending) 20 (Machine.start overlapCaseCode) &&
    anyWithin overlapCaseCode {} (represented [3] (2 + step) 1 ending) 20 (Machine.start overlapCaseCode)

/-- Put a waiting caller below the starter. The member's resume saves
only the frames that the projection removed, leaving this caller on
the stack exactly once. -/
private def waitingCaller (pos : SPos) (m : Machine SourcePt) : Bool := Id.run do
  let some st := m.strand? [] | return false
  let f :: rest := st.frames | return false
  if f.point.pos != pos || f.point.returnsMember || f.act == f.readAct then return false
  let caller : Frame SourcePt := { point := Code.entry overlapCaseCode, act := ([], 7), origin := [] }
  let below := rest ++ [caller]
  let [g, h] := InOrder.stack layout (f :: below) | return false
  let some (a, hidden) := InOrder.saved layout f below | return false
  return a == f.act && h.act == caller.act && hidden.length == rest.length &&
    hidden.map Frame.act == (InOrder.behind g.point).map Frame.act

#guard anyWithin overlapCaseCode {} (waitingCaller [2]) 20 (Machine.start overlapCaseCode)
#guard anyWithin overlapCaseCode {} (waitingCaller [3]) 20 (Machine.start overlapCaseCode)

/-- The two-member launch needs four extra steps, a call none and
each empty return one. The following statement resumes ordinary counting. -/
private def countsAt (pos : SPos) (member ending : Bool) (extra : Nat) (m : Machine SourcePt) : Bool :=
  match m.strand? [] with
  | none => false
  | some st =>
    st.frames.head?.any fun f =>
      f.point.fn == "main" && f.point.pos == pos && (f.act != f.readAct) == member &&
      f.point.returnsMember == ending && InOrder.extraSteps overlapCaseCode m st == extra

#guard [countsAt [2] false false 4, countsAt [2] true false 0, countsAt [2] true true 1,
    countsAt [3] true false 0, countsAt [3] true true 1, countsAt [4] false false 0].all fun test =>
  anyWithin overlapCaseCode {} test 20 (Machine.start overlapCaseCode)

end Group

/-! ## Host termination and release -/

/-- A shared object is created and a host call then ends the execution: no
scope exit releases the handle, as [EXEC-8] states. -/
def endsHolding : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 1) (v a "cell") (0, 1)),
    fun _ => .finish (.endExecution "exit_now" [u8 0] (status 0)) ] ]⟩

/-- The handles given and ended of the first object, where the execution ended
with a handle-free status, and whether the host ended it. -/
def handlesAtEnd (c : Script) : Option (Nat × Nat × Bool) :=
  match run c three with
  | .ended (.owned v) m =>
    if v.handles.isEmpty then
      some (handlesGiven m.trace ([], 0), handlesEnded m.trace ([], 0), OwnFixture.endsByHost m.trace)
    else none
  | _ => none

-- The host call ends the execution with the handle left, the case
-- `HandlesEndedOrKept` and `AllHandlesEnded` leave out (`EndsByHost`).
#guard handlesAtEnd endsHolding == some (1, 0, true)
#guard handlesAtEnd plain == some (0, 0, false)

end Probe.RealizationControls

namespace OwnCounter

open Kernel OwnFixture

/-- `main` calls a function that has a signature and no node, as a host
module's is, passing `&out`, which its row writes, and binding its result; it
then returns. The call's node says nothing of whether its callee has a body. -/
def callsBodyless (writes : List (RPlace T)) : Lowered := { prog := [
  { locals := [("out", "u64", .own), ("got", "u64", .own)],
    nodes := [
      nd [.init "out" (.leaf (lit (u 0)))] [1],
      nd [.call 1 [.ref (B "out")] writes ["got"] false] [2],
      nd [.scopeExit [["out", "got"]]] [3],
      nd [.ret [.agg false 0 [lit (.int 8 false 0)]] none] []] },
  { params := [("target", "u64", .ref)], row := [rowWrites "target"], results := ["u64"] }] }

-- Chapter 7's judgments of the program alone take such a callee as they take
-- any other: its signature is all they read. They still refuse the call when
-- it leaves out a path the callee's row writes.
#guard premisesHold (callsBodyless [B "out"])
#guard missesOnly (callsBodyless []) ["writesFromRows"]

/-! ## Self-tail boundaries [FN-10, STOR-3] -/

-- Even with nothing to pass or release, a transfer ends the activation.
-- Both proposed edges are legal graph edges on a non-tail node.
private def tailEdges (tail : Bool) : List Bool :=
  let call := Ev.call (Ty := T) 0 [] [] [] true
  let es := (if tail then [call] else []) ++ [.scopeExit []]
  [nd es [], nd es [1], nd es [] (some 0), nd es.dropLast []].map fun node =>
    let b : Body T := { nodes := [node, nd [retUnit] []] }
    b.edgesFormed

#eval expectEq "ordinary edge shapes" (tailEdges false) [true, true, true, true]
#eval expectEq "a tail node needs its exit and has no continuation" (tailEdges true) [true, false, false, false]

-- Run the transfer of selfTransfer directly. The call moves right, then
-- left, into left and right respectively. The two boxes have the same type.
-- The only remaining owners, in release order, are empty, spare and more.
private def exchangeRow (swap : Bool) (order : List String) : Lowered :=
  let place := Place.binding ([], 1)
  let releases := order.map fun x =>
    let t := if x == "empty" then "Token" else if x == "spare" then "Box<u64>" else "bool"
    (place x, releaseWalk cells t)
  { selfTransfer.low with patch := [((1, 4), fun _ =>
      .consume (place "right") fun r => .consume (place "left") fun l =>
        .finish (.tail (1, 0) [("more", .owned (bool false)), ("left", if swap then r else l),
          ("right", if swap then l else r)] releases))] }

private def exchangeStep (l : Lowered) : Option Bool := do
  let (m, f, res@(.ok _ _ (.tail ..))) ← stepAt l (1, 4) | none
  let (st, _) ← rootFrame m
  return stepRealizes cells Sym.own l.prog { node := some } l.pr 1 4 m.store f.act
    (stepStoreBefore l m) st.frames res

private def exchangedResult (l : Lowered) : Option Nat := do
  let (m, _, _) ← stepAt l (0, 3)
  return natOf (← m.store.root? (.binding ([], 0) "seen"))

private def boxes (swap : Bool) := exchangeRow swap ["empty", "spare", "more"]

-- The caller observes the new left payload. Reversing just the two
-- bindings changes it without changing any consumption, type or release.
#eval expectEq "the caller sees right only after the swap"
  ([true, false].map fun swap => exchangedResult (boxes swap)) [some 8, some 2]
#eval expectEq "two moved boxes and reverse declaration order" (exchangeStep (boxes true)) (some true)
#eval expectEq "wrong order within one scope, or the same owner twice"
  ([["spare", "empty", "more"], ["spare", "spare", "more"]].map fun xs => exchangeStep (exchangeRow true xs))
  [some false, some false]
#eval expectEq "a transfer must bind each box to the parameter that takes it"
  (exchangeStep (boxes false)) (some false)

end OwnCounter
