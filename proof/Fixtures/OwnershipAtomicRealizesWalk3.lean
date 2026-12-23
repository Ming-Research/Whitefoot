import Fixtures.OwnershipAtomicRealizesWalk

/-!
# The kernel's walk of the first case's transcription (#1224): subtrees 34 to 50

Each theorem is the kernel's check of one subtree of the walk of
`firstAtomic` (`firstAtomicSubtree`, `OwnershipAtomicRealizesWalk.lean`).
The six files of subtrees import none of each other, so the build checks them
side by side; within a file the checks run one after another, so that no more
than one subtree's walk is in a process's memory at once.
-/

set_option Elab.async false

namespace OwnFixture

theorem firstAtomic_sub_34 : firstAtomicSubtree 34 = true := by decide +kernel
theorem firstAtomic_sub_35 : firstAtomicSubtree 35 = true := by decide +kernel
theorem firstAtomic_sub_36 : firstAtomicSubtree 36 = true := by decide +kernel
theorem firstAtomic_sub_37 : firstAtomicSubtree 37 = true := by decide +kernel
theorem firstAtomic_sub_38 : firstAtomicSubtree 38 = true := by decide +kernel
theorem firstAtomic_sub_39 : firstAtomicSubtree 39 = true := by decide +kernel
theorem firstAtomic_sub_40 : firstAtomicSubtree 40 = true := by decide +kernel
theorem firstAtomic_sub_41 : firstAtomicSubtree 41 = true := by decide +kernel
theorem firstAtomic_sub_42 : firstAtomicSubtree 42 = true := by decide +kernel
theorem firstAtomic_sub_43 : firstAtomicSubtree 43 = true := by decide +kernel
theorem firstAtomic_sub_44 : firstAtomicSubtree 44 = true := by decide +kernel
theorem firstAtomic_sub_45 : firstAtomicSubtree 45 = true := by decide +kernel
theorem firstAtomic_sub_46 : firstAtomicSubtree 46 = true := by decide +kernel
theorem firstAtomic_sub_47 : firstAtomicSubtree 47 = true := by decide +kernel
theorem firstAtomic_sub_48 : firstAtomicSubtree 48 = true := by decide +kernel
theorem firstAtomic_sub_49 : firstAtomicSubtree 49 = true := by decide +kernel
theorem firstAtomic_sub_50 : firstAtomicSubtree 50 = true := by decide +kernel

/-- Subtrees 34 to 50 are true. -/
theorem firstAtomic_subtrees_34 (h : SubtreesFrom 51) : SubtreesFrom 34 :=
  subtreesFrom_step firstAtomic_sub_34 <|
    subtreesFrom_step firstAtomic_sub_35 <|
    subtreesFrom_step firstAtomic_sub_36 <|
    subtreesFrom_step firstAtomic_sub_37 <|
    subtreesFrom_step firstAtomic_sub_38 <|
    subtreesFrom_step firstAtomic_sub_39 <|
    subtreesFrom_step firstAtomic_sub_40 <|
    subtreesFrom_step firstAtomic_sub_41 <|
    subtreesFrom_step firstAtomic_sub_42 <|
    subtreesFrom_step firstAtomic_sub_43 <|
    subtreesFrom_step firstAtomic_sub_44 <|
    subtreesFrom_step firstAtomic_sub_45 <|
    subtreesFrom_step firstAtomic_sub_46 <|
    subtreesFrom_step firstAtomic_sub_47 <|
    subtreesFrom_step firstAtomic_sub_48 <|
    subtreesFrom_step firstAtomic_sub_49 <|
    subtreesFrom_step firstAtomic_sub_50 <|
    h

end OwnFixture
