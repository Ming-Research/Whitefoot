import Fixtures.OwnershipAtomicRealizesWalk

/-!
# The kernel's walk of the first case's transcription (#1224): subtrees 17 to 33

Each theorem is the kernel's check of one subtree of the walk of
`firstAtomic` (`firstAtomicSubtree`, `OwnershipAtomicRealizesWalk.lean`).
The six files of subtrees import none of each other, so the build checks them
side by side; within a file the checks run one after another, so that no more
than one subtree's walk is in a process's memory at once.
-/

set_option Elab.async false

namespace OwnFixture

theorem firstAtomic_sub_17 : firstAtomicSubtree 17 = true := by decide +kernel
theorem firstAtomic_sub_18 : firstAtomicSubtree 18 = true := by decide +kernel
theorem firstAtomic_sub_19 : firstAtomicSubtree 19 = true := by decide +kernel
theorem firstAtomic_sub_20 : firstAtomicSubtree 20 = true := by decide +kernel
theorem firstAtomic_sub_21 : firstAtomicSubtree 21 = true := by decide +kernel
theorem firstAtomic_sub_22 : firstAtomicSubtree 22 = true := by decide +kernel
theorem firstAtomic_sub_23 : firstAtomicSubtree 23 = true := by decide +kernel
theorem firstAtomic_sub_24 : firstAtomicSubtree 24 = true := by decide +kernel
theorem firstAtomic_sub_25 : firstAtomicSubtree 25 = true := by decide +kernel
theorem firstAtomic_sub_26 : firstAtomicSubtree 26 = true := by decide +kernel
theorem firstAtomic_sub_27 : firstAtomicSubtree 27 = true := by decide +kernel
theorem firstAtomic_sub_28 : firstAtomicSubtree 28 = true := by decide +kernel
theorem firstAtomic_sub_29 : firstAtomicSubtree 29 = true := by decide +kernel
theorem firstAtomic_sub_30 : firstAtomicSubtree 30 = true := by decide +kernel
theorem firstAtomic_sub_31 : firstAtomicSubtree 31 = true := by decide +kernel
theorem firstAtomic_sub_32 : firstAtomicSubtree 32 = true := by decide +kernel
theorem firstAtomic_sub_33 : firstAtomicSubtree 33 = true := by decide +kernel

/-- Subtrees 17 to 33 are true. -/
theorem firstAtomic_subtrees_17 (h : SubtreesFrom 34) : SubtreesFrom 17 :=
  subtreesFrom_step firstAtomic_sub_17 <|
    subtreesFrom_step firstAtomic_sub_18 <|
    subtreesFrom_step firstAtomic_sub_19 <|
    subtreesFrom_step firstAtomic_sub_20 <|
    subtreesFrom_step firstAtomic_sub_21 <|
    subtreesFrom_step firstAtomic_sub_22 <|
    subtreesFrom_step firstAtomic_sub_23 <|
    subtreesFrom_step firstAtomic_sub_24 <|
    subtreesFrom_step firstAtomic_sub_25 <|
    subtreesFrom_step firstAtomic_sub_26 <|
    subtreesFrom_step firstAtomic_sub_27 <|
    subtreesFrom_step firstAtomic_sub_28 <|
    subtreesFrom_step firstAtomic_sub_29 <|
    subtreesFrom_step firstAtomic_sub_30 <|
    subtreesFrom_step firstAtomic_sub_31 <|
    subtreesFrom_step firstAtomic_sub_32 <|
    subtreesFrom_step firstAtomic_sub_33 <|
    h

end OwnFixture
