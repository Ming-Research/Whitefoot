import Fixtures.OverlapFacts.Program

/-!
# The execution in order is covered

Each arrival of the execution in order is covered by the state its own run
gives. The second member arrives there with `left` 3, and a state that keeps
`left` as it was before the first call is refused.
-/

namespace Kernel.OverlapFacts

/-- The program, its code and its states, for the checks of a run in order. -/
def subject : OverlapStatesProbe.Subject setting :=
  { code := storedCode
    F := { src := storedSource, sym, derives, hist := ValidityDigest.ofTrace, referent := referentBinding }
    states := statesOf sym derives }

#eval show IO Unit from do
  let bad := OverlapStatesProbe.checkOf "the calls that ensure what they write" subject
      (OverlapStatesProbe.member "main" [2] ++ OverlapStatesProbe.member "main" [3]) ++
    OverlapStatesProbe.controlsOf subject
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

end Kernel.OverlapFacts

namespace Kernel.OverlapFacts

/-- The first call changes left and the second changes right. Read both
bindings before and after each call, on the same walk as the coverage check. -/
def memberStores (read : Frame SourcePt → ActId) : List (SPos × Nat × Int × Int) :=
  (OverlapStatesProbe.inOrder storedCode).flatMap fun m =>
    (readyOf m).filterMap fun (_, f) => do
      guard f.point.callAct?.isSome
      let some (.owned (.int _ _ left)) := m.store.root? (.binding (read f) (binderName "left" [0])) | none
      let some (.owned (.int _ _ right)) := m.store.root? (.binding (read f) (binderName "right" [1])) | none
      return (f.point.pos, f.point.phase, left, right)

def onlyCalls (m : Machine SourcePt) : Bool :=
  m.strands.all fun st => st.frames.all fun f =>
    (f.point.caller.isNone || f.point.callAct?.isSome) && !storedCode.between f.point

theorem callsOnly_of_check {m : Machine SourcePt} (h : onlyCalls m = true) : m.CallsOnly storedCode := by
  intro st mem f held
  have frame := List.all_eq_true.mp (List.all_eq_true.mp h st mem) f held
  obtain ⟨caller, outside⟩ := Bool.and_eq_true_iff.mp frame
  refine ⟨?_, by simpa only [Bool.not_eq_true'] using outside⟩
  simp only [SourcePt.callAct?] at caller
  cases eq : f.point.caller with
  | none => exact .inl rfl
  | some kind =>
    cases kind <;> simp [eq] at caller ⊢

#guard (OverlapStatesProbe.inOrder storedCode).all onlyCalls
#guard (memberStores (·.act)).isEmpty
#eval memberStores (·.readAct)
#eval (OverlapStatesProbe.inOrder storedCode).flatMap fun m =>
  (readyOf m).filterMap fun (_, f) => do
    let a ← f.point.callAct?
    return (f.point.pos, f.point.phase, f.act, f.readAct, a, m.store.roots.map (·.1))
#guard memberStores (·.readAct) == [([2], 0, 0, 0), ([2], 3, 3, 0), ([3], 0, 3, 0), ([3], 3, 3, 5)]

end Kernel.OverlapFacts
