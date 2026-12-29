import Fixtures.AppendSite
import Fixtures.JoinHandleProof

namespace Probe.MemberEntryCase
open Kernel Probe.Concurrency Probe.JoinHandleProof

/-- A schedule abbreviation. Each use below proves the step succeeded. -/
def go (c : Script) (env : Env) (s : StrandId) (m : M) : M :=
  (stepBy c env m s).getD m

theorem go_ok {c : Script} {env : Env} {s : StrandId} {m : M}
    (h : (stepBy c env m s).isSome = true) : stepBy c env m s = some (go c env s m) := by
  unfold go
  cases e : stepBy c env m s with
  | none => rw [e] at h; cases h
  | some _ => rfl

theorem rootStep {c : Script} {env : Env} {m : M}
    (h : (stepBy c env m []).isSome = true) :
    stepAt c env m (.strand []) = some (go c env [] m) := go_ok (s := []) h

def before (i : Bool) := go (program i) takeAll [] (Machine.start (program i))
def born (i : Bool) := go (program i) takeAll [] (before i)
def innerBirth := go (program true) takeAll b (born true)
def written (i : Bool) := if i then go (program true) takeAll child innerBirth
  else go (program false) takeAll b (born false)

theorem reached (i : Bool) : Reaches (program i) takeAll (Machine.start (program i)) (before i) :=
  .step _ (before i) _ (.strand []) (rootStep (by cases i <;> decide +kernel)) (.refl _)

theorem launch (i : Bool) : stepBy (program i) takeAll (before i) [] = some (born i) := by
  exact go_ok (by cases i <;> decide +kernel)

theorem birth (i : Bool) : MemberStart (program i) takeAll (born i) b keyB (born i) :=
  ⟨before i, [], reached i, launch i, .refl _, by cases i <;> decide +kernel,
    by cases i <;> decide +kernel, rfl⟩

theorem childBirth : MemberStart (program true) takeAll innerBirth child keyC innerBirth :=
  ⟨born true, b, (reached true).tail (s := .strand []) (launch true), go_ok (by decide +kernel), .refl _,
    by decide +kernel, by decide +kernel, rfl⟩

def writeX : Access := { kind := .write, place := x }

def Wrote (m : M) (s o : StrandId) : Prop :=
  m.store.get? x = some (.owned (u8 9)) ∧
  m.trace.toList.getLast? = some { strand := s, origin := o, kind := .access writeX }

def aloneWrite (i : Bool) := if i then go (program true) takeAll.solo child innerBirth
  else go (program false) takeAll.solo b (born false)

end Probe.MemberEntryCase
