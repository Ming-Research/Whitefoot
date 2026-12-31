module

public import Whitefoot.SyntaxProof.WorkedData

/-!
# The worked example's bytes as a literal

`workedExample` is built from its lines as strings, whose bytes the kernel
cannot compute (`WorkedData.lean`). Each line is the string of its
characters, so the bytes are the characters' codes, which the kernel
compares with the literal `exBytes`.
-/

@[expose] public section


namespace Kernel

/-- Each line of the worked example is the string of its characters. -/
theorem workedExampleLines_eq : workedExampleLines = linesC.map String.ofList := by decide +kernel

/-- The characters of a line end. -/
theorem newline_toList : ("\n" : String).toList = ['\n'] := by
  have h : ("\n" : String) = String.ofList ['\n'] := by decide +kernel
  rw [h, String.toList_ofList]

/-- The worked example's bytes are the literal `exBytes`. -/
theorem workedExample_eq : workedExample = exBytes := by
  unfold workedExample bytesOf
  rw [workedExampleLines_eq, String.toList_join]
  simp only [List.flatMap_map, String.toList_append, String.toList_ofList, newline_toList]
  decide +kernel

end Kernel
