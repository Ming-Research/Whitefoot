import Fixtures.Examples
import Fixtures.OwnershipCounterexamples
import Whitefoot.OverlapCase
import Whitefoot.OwnProofs.Common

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
    (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty) (nodeOf : P → Option (Nat × Nat))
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
    (nodeOf : SourcePt → Option (Nat × Nat)) (val : Machine SourcePt → Frame SourcePt → Valuation) :
    ¬ RealizesProgram overlapCaseCode { overlap := fun _ _ => taken } tc pr prog nodeOf val :=
  realizes_nothing (name := "overlap") (k := 8) (by cases taken <;> decide +kernel) tc pr prog nodeOf val

variable (tc : TypeCells Ty) (pr : Nat → Nat → Query Ty → Bool) (prog : OwnProgram Ty)
  (nodeOf : Pt → Option (Nat × Nat)) (val : Machine Pt → Frame Pt → Valuation)

theorem close_refused : ¬ RealizesProgram closes three tc pr prog nodeOf val :=
  realizes_nothing (name := "close") (k := 8) (by decide +kernel) tc pr prog nodeOf val

end

#guard (firstRefused plain three 8 (Machine.start plain)).isNone
#guard [tails, calls true, calls false, takesInput, ends].all fun c => (firstRefused c three 8 (Machine.start c)).isNone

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

end OwnCounter
