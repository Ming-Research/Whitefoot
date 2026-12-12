import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block F, part 2 (#929): a step's writes lie under its row

The proofs of `WritesUnderRow` and `EffectCover`, each a theorem of namespace
`Kernel` whose type is the statement, or `EffectCover` under `FramesAgree`,
listed in `Whitefoot/theorems.txt` under this file. `WritesUnderRow` takes no
other statement as a premise; `EffectCover` takes `FramesAgree`, as block G's
statements do. `research/investigations/spec-redesign/LEAN-L4.md`, "Block F's
parts", gives the argument.
-/
