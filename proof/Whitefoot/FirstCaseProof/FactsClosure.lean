module

public import Whitefoot.FirstCaseProof.FactsPart5

/-! # Coverage checks for the first concurrent case

The kernel checks the ready strands of each normalized machine with its
arrival records and witnesses, and all its outgoing edges, in parts
(`FactsParts.lean`) joined here.
-/

@[expose] public section


namespace Kernel

theorem firstCase_factsClosure :
    closedFacts firstCaseFactsSpec ValidityDigest.step firstCaseCode ({} : Env).unordered
      (envFreeNoCopies firstCaseCode) firstCaseFix Machine.sameKeyB firstCaseKeys = true :=
  closedFacts_of_parts (n := factsParts) (by decide) fun
    | 0, _ => firstCaseFacts_part_0
    | 1, _ => firstCaseFacts_part_1
    | 2, _ => firstCaseFacts_part_2
    | 3, _ => firstCaseFacts_part_3
    | 4, _ => firstCaseFacts_part_4
    | 5, _ => firstCaseFacts_part_5
    | n + 6, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 6 n))

/-- The closure checks the machine after restoring the source's functions.
Reachability ensures that this leaves the actual machine unchanged. -/
theorem firstCaseFacts_hold : FirstCaseFacts := by
  have checked := firstCase_factsClosure
  exact factsClosure_covers firstCaseStateSetting SourceCodeK firstCaseFactsSpec ValidityDigest.step firstCaseCode
    _ _ _ firstCaseKeys checked (fun _ h => (Bool.and_eq_true_iff.mp h).1) ValidityDigest.ofTrace_push
    (fun _ _ h => fixUp_of_sameKeyB _ _ h) (fixUp_withTrace _ _) firstCase_codeFixed

theorem firstCaseArrivalsCovered : FirstCaseArrivalsCovered :=
  firstCaseArrivalsCovered_of_facts firstCaseFacts_hold

end Kernel
