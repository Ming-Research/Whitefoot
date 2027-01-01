module

public import Whitefoot.ThirdCaseProof.Construction
public import Whitefoot.ThirdCaseProof.Turns
public import Whitefoot.SecondCaseWalk

/-! An external termination adds at most one root event. It does not
supply an outcome for exit_status or create an ordinary completion. -/

@[expose] public section

namespace Kernel.HeapCase

variable {l : Linked} {env : Env} {start : EntryStart} {m n : M} {tail : List M}

theorem history_result {out : Held} (reply : expectedReply out ∈ replies m)
    (history : StatusHistory m) : out = .owned (exitStatusValue 12) := by
  obtain ⟨e, mem, found⟩ := List.mem_filterMap.mp reply
  cases kind : e.kind <;> simp [kind, expectedReply] at found
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := found
  exact (history e mem 12 0 _ [] _ kind).1

theorem termination_replies (stop : stepAt l.code env m .terminate = some n) :
    replies n = replies m := by
  obtain ⟨_, _, _, _, v, trace | trace⟩ := terminate_shape stop <;>
    simp [replies, trace]

def RootTrace (m : M) : Prop := m.trace.toList.all (fun e => e.strand == []) = true

theorem Compared.raceFree
    (events : ∀ x xs, Prefix l env start x xs → RootTrace x)
    (p : Compared l env start m tail) : ¬ Race m.trace := by
  apply SecondCaseWalk.rootOnly
  cases p with
  | ordinary pre => exact events _ _ pre
  | terminated pre stop =>
    have prior := events _ _ pre
    unfold RootTrace at prior
    obtain ⟨_, _, _, _, v, trace | trace⟩ := terminate_shape stop <;>
      simpa [trace] using prior

theorem Compared.safe
    (points : ∀ x xs, Prefix l env start x xs → Solo x ∧ Ready l env x)
    (p : Compared l env start m tail) (s : StrandId) (why : String) :
    stepStrand l.code env m s ≠ .stop (.stuck why) := by
  cases p with
  | ordinary pre =>
    obtain ⟨solo, ready⟩ := points _ _ pre
    exact ready.safe solo s why
  | terminated _ stop =>
    have ended := (terminate_shape stop).1
    cases he : m.ended with
    | none => simp [he] at ended
    | some v => simp [stepStrand, he]

/-- A prefix records the computed argument and whatever reply the host
supplied. Only a history satisfying the host contract identifies the two. -/
def Answer (env : Env) (m : M) : Prop :=
  let out := env.inputs.hostOutcome [] 0
  (∀ r ∈ replies m, r = expectedReply out) ∧
    (m.ended.isSome → replies m = [expectedReply out] ∧ m.ended = some [out])

theorem Compared.status
    (answers : ∀ x xs, Prefix l env start x xs → Answer env x)
    (p : Compared l env start m tail) :
    (∀ r ∈ replies m, r = expectedReply (env.inputs.hostOutcome [] 0)) ∧
    (m.ended.isSome → m.endedByHost = false →
      replies m = [expectedReply (env.inputs.hostOutcome [] 0)] ∧
      m.ended = some [env.inputs.hostOutcome [] 0] ∧
      (StatusHistory m → m.ended = some [.owned (exitStatusValue 12)])) := by
  constructor
  · cases p with
    | ordinary pre => exact (answers _ _ pre).1
    | terminated pre stop =>
      rw [termination_replies stop]
      exact (answers _ _ pre).1
  intro ended ordinary
  obtain ⟨called, result⟩ := (answers _ _ (p.normalPrefix ordinary)).2 ended
  refine ⟨called, result, fun history => ?_⟩
  have mem : expectedReply (env.inputs.hostOutcome [] 0) ∈ replies m := by
    rw [called]
    exact List.mem_cons_self
  rw [result, history_result mem history]

end Kernel.HeapCase
