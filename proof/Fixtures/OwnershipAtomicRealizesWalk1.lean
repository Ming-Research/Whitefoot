import Fixtures.OwnershipAtomicRealizesWalk

/-!
# The kernel's walk of the first case's transcription (#1224): subtrees 0 to 16

Each theorem is the kernel's check of one subtree of the walk of
`firstAtomic` (`firstAtomicSubtree`, `OwnershipAtomicRealizesWalk.lean`).
The six files of subtrees import none of each other, so the build checks them
side by side; within a file the checks run one after another, so that no more
than one subtree's walk is in a process's memory at once.
-/

set_option Elab.async false

namespace OwnFixture

theorem firstAtomic_sub_0 : firstAtomicSubtree 0 = true := by decide +kernel
theorem firstAtomic_sub_1 : firstAtomicSubtree 1 = true := by decide +kernel
theorem firstAtomic_sub_2 : firstAtomicSubtree 2 = true := by decide +kernel
theorem firstAtomic_sub_3 : firstAtomicSubtree 3 = true := by decide +kernel
theorem firstAtomic_sub_4 : firstAtomicSubtree 4 = true := by decide +kernel
theorem firstAtomic_sub_5 : firstAtomicSubtree 5 = true := by decide +kernel
theorem firstAtomic_sub_6 : firstAtomicSubtree 6 = true := by decide +kernel
theorem firstAtomic_sub_7 : firstAtomicSubtree 7 = true := by decide +kernel
theorem firstAtomic_sub_8 : firstAtomicSubtree 8 = true := by decide +kernel
theorem firstAtomic_sub_9 : firstAtomicSubtree 9 = true := by decide +kernel
theorem firstAtomic_sub_10 : firstAtomicSubtree 10 = true := by decide +kernel
theorem firstAtomic_sub_11 : firstAtomicSubtree 11 = true := by decide +kernel
theorem firstAtomic_sub_12 : firstAtomicSubtree 12 = true := by decide +kernel
theorem firstAtomic_sub_13 : firstAtomicSubtree 13 = true := by decide +kernel
theorem firstAtomic_sub_14 : firstAtomicSubtree 14 = true := by decide +kernel
theorem firstAtomic_sub_15 : firstAtomicSubtree 15 = true := by decide +kernel
theorem firstAtomic_sub_16 : firstAtomicSubtree 16 = true := by decide +kernel

/-- Subtrees 0 to 16 are true. -/
theorem firstAtomic_subtrees_0 (h : SubtreesFrom 17) : SubtreesFrom 0 :=
  subtreesFrom_step firstAtomic_sub_0 <|
    subtreesFrom_step firstAtomic_sub_1 <|
    subtreesFrom_step firstAtomic_sub_2 <|
    subtreesFrom_step firstAtomic_sub_3 <|
    subtreesFrom_step firstAtomic_sub_4 <|
    subtreesFrom_step firstAtomic_sub_5 <|
    subtreesFrom_step firstAtomic_sub_6 <|
    subtreesFrom_step firstAtomic_sub_7 <|
    subtreesFrom_step firstAtomic_sub_8 <|
    subtreesFrom_step firstAtomic_sub_9 <|
    subtreesFrom_step firstAtomic_sub_10 <|
    subtreesFrom_step firstAtomic_sub_11 <|
    subtreesFrom_step firstAtomic_sub_12 <|
    subtreesFrom_step firstAtomic_sub_13 <|
    subtreesFrom_step firstAtomic_sub_14 <|
    subtreesFrom_step firstAtomic_sub_15 <|
    subtreesFrom_step firstAtomic_sub_16 <|
    h

end OwnFixture
