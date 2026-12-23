import Fixtures.OwnershipAtomicRealizesWalk

/-!
# The kernel's walk of the first case's transcription (#1224): subtrees 68 to 84

Each theorem is the kernel's check of one subtree of the walk of
`firstAtomic` (`firstAtomicSubtree`, `OwnershipAtomicRealizesWalk.lean`).
The six files of subtrees import none of each other, so the build checks them
side by side; within a file the checks run one after another, so that no more
than one subtree's walk is in a process's memory at once.
-/

set_option Elab.async false

namespace OwnFixture

theorem firstAtomic_sub_68 : firstAtomicSubtree 68 = true := by decide +kernel
theorem firstAtomic_sub_69 : firstAtomicSubtree 69 = true := by decide +kernel
theorem firstAtomic_sub_70 : firstAtomicSubtree 70 = true := by decide +kernel
theorem firstAtomic_sub_71 : firstAtomicSubtree 71 = true := by decide +kernel
theorem firstAtomic_sub_72 : firstAtomicSubtree 72 = true := by decide +kernel
theorem firstAtomic_sub_73 : firstAtomicSubtree 73 = true := by decide +kernel
theorem firstAtomic_sub_74 : firstAtomicSubtree 74 = true := by decide +kernel
theorem firstAtomic_sub_75 : firstAtomicSubtree 75 = true := by decide +kernel
theorem firstAtomic_sub_76 : firstAtomicSubtree 76 = true := by decide +kernel
theorem firstAtomic_sub_77 : firstAtomicSubtree 77 = true := by decide +kernel
theorem firstAtomic_sub_78 : firstAtomicSubtree 78 = true := by decide +kernel
theorem firstAtomic_sub_79 : firstAtomicSubtree 79 = true := by decide +kernel
theorem firstAtomic_sub_80 : firstAtomicSubtree 80 = true := by decide +kernel
theorem firstAtomic_sub_81 : firstAtomicSubtree 81 = true := by decide +kernel
theorem firstAtomic_sub_82 : firstAtomicSubtree 82 = true := by decide +kernel
theorem firstAtomic_sub_83 : firstAtomicSubtree 83 = true := by decide +kernel
theorem firstAtomic_sub_84 : firstAtomicSubtree 84 = true := by decide +kernel

/-- Subtrees 68 to 84 are true. -/
theorem firstAtomic_subtrees_68 (h : SubtreesFrom 85) : SubtreesFrom 68 :=
  subtreesFrom_step firstAtomic_sub_68 <|
    subtreesFrom_step firstAtomic_sub_69 <|
    subtreesFrom_step firstAtomic_sub_70 <|
    subtreesFrom_step firstAtomic_sub_71 <|
    subtreesFrom_step firstAtomic_sub_72 <|
    subtreesFrom_step firstAtomic_sub_73 <|
    subtreesFrom_step firstAtomic_sub_74 <|
    subtreesFrom_step firstAtomic_sub_75 <|
    subtreesFrom_step firstAtomic_sub_76 <|
    subtreesFrom_step firstAtomic_sub_77 <|
    subtreesFrom_step firstAtomic_sub_78 <|
    subtreesFrom_step firstAtomic_sub_79 <|
    subtreesFrom_step firstAtomic_sub_80 <|
    subtreesFrom_step firstAtomic_sub_81 <|
    subtreesFrom_step firstAtomic_sub_82 <|
    subtreesFrom_step firstAtomic_sub_83 <|
    subtreesFrom_step firstAtomic_sub_84 <|
    h

end OwnFixture
