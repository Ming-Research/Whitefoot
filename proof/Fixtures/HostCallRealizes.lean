import Fixtures.OwnershipHostTesting
import Fixtures.OwnershipAtomicRealizes

/-!
# A program with a waiting host call realizes its program (#1876)

`waitingCall` binds `out`, passes `&out` to a host function that waits and
writes it, binds the outcome, and returns. Under the one environment `nine`,
in which the host writes 9 and gives 3, it meets the whole of
`RealizesProgram` (`waitingCall_realizes`), so the relation is not empty of
runs with a host call. A walk under every environment does not serve, since
the row of a host call reads what the environment gives; the kernel's walk
here takes the steps of this environment, the host's production among them
(`realizes_of_walk_under`).
-/

namespace OwnHost

open Kernel OwnFixture

def waitingBodies : OwnProgram T := [
  { result := some "Status",
    locals := [("out", "u64", .own), ("got", "u64", .own)],
    nodes := [
      nd [.init "out" (.leaf (lit (u 0)))] [1],
      nd [.call 1 [.ref (B "out")] [B "out"] (some "got") false] [2],
      nd [.scopeExit [["out", "got"]]] [3],
      nd [retStatus 0] []] },
  reads true]

/-- The program, with the analysis's states as a literal the rows read. -/
def waitingCall : Lowered :=
  { prog := waitingBodies,
    ins := [(0, lit% (analyzeBody cells (noFacts 0) (waitingBodies.getD 0 {})).pass.ins)] }

/-- The test at each machine of the walk. -/
def fitsTest (m : Machine Pt) : Bool :=
  realizedAt waitingCall cells waitingCall.prog waitingCall.pr (fun p => some p) Sym.own waitingCall.insOf m &&
    (m.strands.all (strandValuesFit waitingCall nine cells waitingCall.prog waitingCall.pr (fun p => some p)
      Sym.own m) &&
      statementObjectsLiveB m)

theorem waitingCall_walk :
    walk waitingCall nine fitsTest (fun _ _ => ()) (fun _ m => m.ended.isSome) 12 ()
      (Machine.start waitingCall) = true := by
  decide +kernel

theorem waitingCall_realizes :
    RealizesProgram waitingCall nine cells waitingCall.pr waitingCall.prog (fun p => some p)
      (fun _ _ => Sym.own) := by
  refine realizes_of_walk_under (types := fun _ => waitingCall.prog.creationTypes) (by decide +kernel) rfl
    (lowering_creationsWalkTheirType waitingCall rfl nine) cells_lawful (fun _ _ _ created => created.declared)
    (by decide +kernel) (insOf_eq waitingCall (by decide +kernel)) waitingCall_walk ?_ ?_
  · intro m h
    have parts := Bool.and_eq_true_iff.mp h
    exact ⟨parts.1, Bool.and_eq_true_iff.mp parts.2⟩
  -- The program has no positive answer, at any node.
  · intro m _ _ _ _ _ _ fn j _ p q h
    change false = true at h
    contradiction

/-- The host's production is a step of the walk: a machine it reaches holds
the value the host wrote while the call still waits for its resume. -/
theorem waitingCall_produced : ∃ m : Machine Pt, Reaches waitingCall nine (Machine.start waitingCall) m ∧
    (m.strand? []).any (fun st => st.mode matches .host _ _ _ _ (some _)) = true ∧
      (m.store.root? (.binding ([], 0) "out")).map natOf = some 9 := by
  have steps : ∃ m, ((stepAt waitingCall nine (Machine.start waitingCall) (.strand [])).bind fun a =>
      (stepAt waitingCall nine a (.strand [])).bind fun b => stepAt waitingCall nine b (.host [])) = some m ∧
      (m.strand? []).any (fun st => st.mode matches .host _ _ _ _ (some _)) = true ∧
        (m.store.root? (.binding ([], 0) "out")).map natOf = some 9 :=
    ⟨_, Option.some_get (by decide +kernel) |>.symm, by decide +kernel, by decide +kernel⟩
  obtain ⟨m, taken, facts⟩ := steps
  obtain ⟨a, first, taken⟩ := Option.bind_eq_some_iff.mp taken
  obtain ⟨b, second, third⟩ := Option.bind_eq_some_iff.mp taken
  exact ⟨m, .step _ a _ _ first (.step _ b _ _ second (.step _ m _ _ third (.refl m))), facts⟩

/-- info: 'OwnHost.waitingCall_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms waitingCall_realizes

end OwnHost
