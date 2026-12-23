import Fixtures.OwnershipAtomicRealizesWalk

/-!
# The kernel's walk of the first case's transcription (#1224): subtrees 85 to 101

Each theorem is the kernel's check of one subtree of the walk of
`firstAtomic` (`firstAtomicSubtree`, `OwnershipAtomicRealizesWalk.lean`).
The six files of subtrees import none of each other, so the build checks them
side by side; within a file the checks run one after another, so that no more
than one subtree's walk is in a process's memory at once.
-/

set_option Elab.async false

namespace OwnFixture

theorem firstAtomic_sub_85 : firstAtomicSubtree 85 = true := by decide +kernel
theorem firstAtomic_sub_86 : firstAtomicSubtree 86 = true := by decide +kernel
theorem firstAtomic_sub_87 : firstAtomicSubtree 87 = true := by decide +kernel
theorem firstAtomic_sub_88 : firstAtomicSubtree 88 = true := by decide +kernel
theorem firstAtomic_sub_89 : firstAtomicSubtree 89 = true := by decide +kernel
theorem firstAtomic_sub_90 : firstAtomicSubtree 90 = true := by decide +kernel
theorem firstAtomic_sub_91 : firstAtomicSubtree 91 = true := by decide +kernel
theorem firstAtomic_sub_92 : firstAtomicSubtree 92 = true := by decide +kernel
theorem firstAtomic_sub_93 : firstAtomicSubtree 93 = true := by decide +kernel
theorem firstAtomic_sub_94 : firstAtomicSubtree 94 = true := by decide +kernel
theorem firstAtomic_sub_95 : firstAtomicSubtree 95 = true := by decide +kernel
theorem firstAtomic_sub_96 : firstAtomicSubtree 96 = true := by decide +kernel
theorem firstAtomic_sub_97 : firstAtomicSubtree 97 = true := by decide +kernel
theorem firstAtomic_sub_98 : firstAtomicSubtree 98 = true := by decide +kernel
theorem firstAtomic_sub_99 : firstAtomicSubtree 99 = true := by decide +kernel
theorem firstAtomic_sub_100 : firstAtomicSubtree 100 = true := by decide +kernel
theorem firstAtomic_sub_101 : firstAtomicSubtree 101 = true := by decide +kernel

/-- Subtrees 85 to 101 are true. -/
theorem firstAtomic_subtrees_85 (h : SubtreesFrom 102) : SubtreesFrom 85 :=
  subtreesFrom_step firstAtomic_sub_85 <|
    subtreesFrom_step firstAtomic_sub_86 <|
    subtreesFrom_step firstAtomic_sub_87 <|
    subtreesFrom_step firstAtomic_sub_88 <|
    subtreesFrom_step firstAtomic_sub_89 <|
    subtreesFrom_step firstAtomic_sub_90 <|
    subtreesFrom_step firstAtomic_sub_91 <|
    subtreesFrom_step firstAtomic_sub_92 <|
    subtreesFrom_step firstAtomic_sub_93 <|
    subtreesFrom_step firstAtomic_sub_94 <|
    subtreesFrom_step firstAtomic_sub_95 <|
    subtreesFrom_step firstAtomic_sub_96 <|
    subtreesFrom_step firstAtomic_sub_97 <|
    subtreesFrom_step firstAtomic_sub_98 <|
    subtreesFrom_step firstAtomic_sub_99 <|
    subtreesFrom_step firstAtomic_sub_100 <|
    subtreesFrom_step firstAtomic_sub_101 <|
    h

end OwnFixture
