import Fixtures.Examples
import Fixtures.OwnershipCounterexamples
import Whitefoot.OverlapCase
import Whitefoot.OwnProofs.Common
import Whitefoot.SafetyProof.SequentialArrivals

/-!
# The controls no node of a realized program ends with

The overlap site derived for `par1-pos-two-calls-write-two-bindings`
prevents realization under every node map, whether taken or skipped.
The scripts also run to completion and encounter no refused control.
`Fixtures/ObjectControls.lean` proves realization for a close with the
result binding initialized by the row.
-/

namespace Probe.RealizationControls

open Kernel Probe

section
variable {C P : Type} [Code C P]

/-- The name of a control this fixture is about. -/
def refusedName : Control P → Option String
  | .overlap .. => some "overlap"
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
        obtain ⟨fn, j, _, hz⟩ := realizes_at hreal hrun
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

end

#guard (firstRefused plain three 8 (Machine.start plain)).isNone
#guard [tails, closes, calls true, calls false, takesInput, ends].all fun c => (firstRefused c three 8 (Machine.start c)).isNone

-- Follow the actual launch, including the machine just before the choice.
private def launchBoundary (taken : Bool) : Nat → Machine SourcePt → Bool
  | 0, _ => false
  | k + 1, m =>
    match stepBy overlapCaseCode { overlap := fun _ _ => taken } m [] with
    | none => false
    | some n =>
      if refusedAt overlapCaseCode m == some "overlap" then
        m.members.isEmpty && !n.members.isEmpty && n.members.all (·.2.taken == taken)
      else launchBoundary taken k n

example : launchBoundary true 8 (Machine.start overlapCaseCode) = true ∧
    launchBoundary false 8 (Machine.start overlapCaseCode) = true := by
  decide +kernel

private def siteStep (taken : Bool) : Nat → Machine SourcePt
  | 0 => Machine.start overlapCaseCode
  | k + 1 => (stepBy overlapCaseCode { overlap := fun _ _ => taken } (siteStep taken k) []).getD (siteStep taken k)

/-- How many steps the root takes to the launch. -/
private def launchStep : Nat :=
  ((List.range 8).find? fun k => refusedAt overlapCaseCode (siteStep false k) == some "overlap").getD 0

-- The launch in order leaves members with a false record, and its first
-- member then runs: two steps of the machine, both where nothing is taken.
example : refusedAt overlapCaseCode (siteStep false launchStep) = some "overlap" ∧
    ([launchStep, launchStep + 1].all fun k =>
      (stepBy overlapCaseCode { overlap := fun _ _ => false } (siteStep false k) []).isSome) = true ∧
    (siteStep false (launchStep + 1)).members.isEmpty = false ∧
    ((siteStep false (launchStep + 2)).members.all fun x => !x.2.taken) = true := by
  decide +kernel

section
open SequentialArrivals

variable {Ty D Q : Type} [DecidableEq Ty] [Code D Q]

/-- The case's code under a choice, with any program and valuation read of it. -/
private def siteRun (taken : Bool) (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty)
    (nodeOf : NodeMap SourcePt Ty) (val : Machine SourcePt → Frame SourcePt → Valuation) :
    Realized SiteCode SourcePt Ty :=
  { code := overlapCaseCode, env := { overlap := fun _ _ => taken }, tc, pr, prog, nodeOf, val }

-- Across that launch and the step after it, a lawful reading keeps the frames
-- in agreement and counts the machine's handles. It is given what holds before
-- the launch, and nothing of either machine after it.
example {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {nodeOf : NodeMap SourcePt Ty}
    {val : Machine SourcePt → Frame SourcePt → Valuation} {S : Realized D Q Ty}
    (V : Reading (siteRun false tc pr prog nodeOf val) S) (law : V.Lawful (siteStep false (launchStep + 2)))
    (known : V.KnownTo (siteStep false (launchStep + 2))) (before : V.Stands (siteStep false launchStep))
    (launch : V.Taken (siteStep false launchStep) (.strand []) (siteStep false (launchStep + 1)))
    (member : V.Taken (siteStep false (launchStep + 1)) (.strand []) (siteStep false (launchStep + 2))) :
    S.AllAgree (V.view (siteStep false (launchStep + 2))) ∧ S.AllShare (V.view (siteStep false (launchStep + 2))) ∧
      HandlesCountedIn (siteStep false (launchStep + 1)) ∧ HandlesCountedIn (siteStep false (launchStep + 2)) :=
  have after := before.step law known launch (.step _ _ _ _ member (.refl _))
  have there := after.step law known member (.refl _)
  ⟨there.kept.facts.agree, there.kept.facts.share, after.counted law, there.counted law⟩

-- Where the members stand after the launch, the counts there and before it rest
-- on the readings of that machine and of those before it. Nothing is asked of a
-- row that runs there next, nor of a machine after it.
example {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {nodeOf : NodeMap SourcePt Ty}
    {val : Machine SourcePt → Frame SourcePt → Valuation} {S : Realized D Q Ty}
    (V : Reading (siteRun false tc pr prog nodeOf val) S) (law : V.Lawful (siteStep false (launchStep + 1)))
    (checks : S.EntryChecks) (cells : LawfulCells S.tc) (known : V.KnownTo (siteStep false (launchStep + 1)))
    (past : (siteRun false tc pr prog nodeOf val).Before (Supplied D Q (siteRun false tc pr prog nodeOf val))
      (siteStep false (launchStep + 1))) :
    (siteRun false tc pr prog nodeOf val).Before HandlesCountedIn (siteStep false (launchStep + 1)) ∧
      HandlesCountedIn (siteStep false (launchStep + 1)) :=
  counts past ⟨S, V, law, checks, cells, known⟩

-- Where the launch is taken, its source has taken nothing and the machine it
-- leads to is the end of no reading.
example : NoneTaken (siteStep true launchStep) := by
  intro x mem
  have none_ : (siteStep true launchStep).members.isEmpty = true := by decide +kernel
  rw [List.isEmpty_iff.mp none_] at mem
  cases mem

example {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty} {nodeOf : NodeMap SourcePt Ty}
    {val : Machine SourcePt → Frame SourcePt → Valuation} {S : Realized D Q Ty}
    (V : Reading (siteRun true tc pr prog nodeOf val) S) : ¬ V.Lawful (siteStep true (launchStep + 1)) := by
  intro law
  have some_ : ((siteStep true (launchStep + 1)).members.any (·.2.taken)) = true := by decide +kernel
  obtain ⟨x, mem, taken⟩ := List.any_eq_true.mp some_
  exact Bool.false_ne_true ((law.inOrder x mem).symm.trans taken)

end

/-- A shared object is created and a host call then ends the execution: no
scope exit releases the handle, as [EXEC-8] states. -/
def endsHolding : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 1) (v a "cell") (0, 1)),
    fun _ => .finish (.endExecution "exit_now" [u8 0] (status 0)) ] ]⟩

/-- The handles given and ended of the first object, where the execution ended
with a handle-free status, and whether the host ended it. -/
def handlesAtEnd (c : Script) : Option (Nat × Nat × Bool) :=
  match run c three with
  | .ended [(.owned v)] m =>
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

-- A matching signature cannot supply the incoming edge's first-node witness.
example : ¬ ∃ b, (callsBodyless [B "out"]).prog[1]? = some b ∧ 0 < b.nodes.length := by
  rintro ⟨b, body, first⟩
  simp [callsBodyless] at body
  subst b
  exact Nat.lt_irrefl 0 first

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
