module

public import Whitefoot.SafetyProof.StatePath

/-! # The rules of an accepted source program's symbolic code

What the fold along a `StatePath` asks of the code, for a program that chapter
12's reader accepts. -/

@[expose] public section


namespace Kernel.StateProof
open Extend DescribeProof ReferentVersions

variable {R : Reader} {src : SourceProgram}

theorem MeasureRules.code (rules : MeasureRules R src)
    (sound : DerivesSound (R.setting src) (R.derives src)) : CodeRules (R.symbolic src) (R.derives src) where
  laws := rules.laws
  cells := rules.cells
  sources := rules.sources
  theory := rules.theory
  sound := sound
  formed := acceptedCodeFormed R src rules.accepts rules.reads
  headers := rules.accepts.headers
  wellFormed := Formed.accepted_wellFormed R src rules.accepts rules.reads rules.laws
  shape := source_transfer_shape R src rules.reads
  next := fun q => (source_call_and_next R src rules.reads q).1

end Kernel.StateProof
