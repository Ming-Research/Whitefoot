import Fixtures.OwnershipAtomicRealizesWalk

/-!
# The kernel's walk of the first case's transcription (#1224): subtrees 51 to 67

Each theorem is the kernel's check of one subtree of the walk of
`firstAtomic` (`firstAtomicSubtree`, `OwnershipAtomicRealizesWalk.lean`).
The six files of subtrees import none of each other, so the build checks them
side by side; within a file the checks run one after another, so that no more
than one subtree's walk is in a process's memory at once.
-/

set_option Elab.async false

namespace OwnFixture

theorem firstAtomic_sub_51 : firstAtomicSubtree 51 = true := by decide +kernel
theorem firstAtomic_sub_52 : firstAtomicSubtree 52 = true := by decide +kernel
theorem firstAtomic_sub_53 : firstAtomicSubtree 53 = true := by decide +kernel
theorem firstAtomic_sub_54 : firstAtomicSubtree 54 = true := by decide +kernel
theorem firstAtomic_sub_55 : firstAtomicSubtree 55 = true := by decide +kernel
theorem firstAtomic_sub_56 : firstAtomicSubtree 56 = true := by decide +kernel
theorem firstAtomic_sub_57 : firstAtomicSubtree 57 = true := by decide +kernel
theorem firstAtomic_sub_58 : firstAtomicSubtree 58 = true := by decide +kernel
theorem firstAtomic_sub_59 : firstAtomicSubtree 59 = true := by decide +kernel
theorem firstAtomic_sub_60 : firstAtomicSubtree 60 = true := by decide +kernel
theorem firstAtomic_sub_61 : firstAtomicSubtree 61 = true := by decide +kernel
theorem firstAtomic_sub_62 : firstAtomicSubtree 62 = true := by decide +kernel
theorem firstAtomic_sub_63 : firstAtomicSubtree 63 = true := by decide +kernel
theorem firstAtomic_sub_64 : firstAtomicSubtree 64 = true := by decide +kernel
theorem firstAtomic_sub_65 : firstAtomicSubtree 65 = true := by decide +kernel
theorem firstAtomic_sub_66 : firstAtomicSubtree 66 = true := by decide +kernel
theorem firstAtomic_sub_67 : firstAtomicSubtree 67 = true := by decide +kernel

/-- Subtrees 51 to 67 are true. -/
theorem firstAtomic_subtrees_51 (h : SubtreesFrom 68) : SubtreesFrom 51 :=
  subtreesFrom_step firstAtomic_sub_51 <|
    subtreesFrom_step firstAtomic_sub_52 <|
    subtreesFrom_step firstAtomic_sub_53 <|
    subtreesFrom_step firstAtomic_sub_54 <|
    subtreesFrom_step firstAtomic_sub_55 <|
    subtreesFrom_step firstAtomic_sub_56 <|
    subtreesFrom_step firstAtomic_sub_57 <|
    subtreesFrom_step firstAtomic_sub_58 <|
    subtreesFrom_step firstAtomic_sub_59 <|
    subtreesFrom_step firstAtomic_sub_60 <|
    subtreesFrom_step firstAtomic_sub_61 <|
    subtreesFrom_step firstAtomic_sub_62 <|
    subtreesFrom_step firstAtomic_sub_63 <|
    subtreesFrom_step firstAtomic_sub_64 <|
    subtreesFrom_step firstAtomic_sub_65 <|
    subtreesFrom_step firstAtomic_sub_66 <|
    subtreesFrom_step firstAtomic_sub_67 <|
    h

end OwnFixture
