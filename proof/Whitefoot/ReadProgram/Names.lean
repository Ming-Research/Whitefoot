module

public import Whitefoot.ReadRecords.InstanceNames
public import Whitefoot.Types

/-!
# The names of constants and nominal types in the source the rows run

That source is one for the whole program, and its constants stand in one table
by name. Two modules may each declare a constant or a type of one spelling,
and two functions a const parameter of one, so each takes a name written from
its identity, in frames as an instance's is (`ReadRecords/InstanceNames.lean`).
Every such name starts with `@` and a letter, which no written name and no
instance's name does. A prelude type keeps its spelling, which no program
declares again.
-/

@[expose] public section


namespace Kernel.ReadProgram

open Modules (DeclRef Inst)

/-- A constant of the program: a named one, or the const parameter of a name
at one instance of its function. -/
inductive ConstId where
  | named (r : DeclRef)
  | parameter (i : Inst) (x : String)
  deriving DecidableEq

open ReadRecords (keyChar)

def constantName : ConstId → String
  | .named r => String.ofList ('@' :: 'c' :: (Modules.component r.text []).flatMap keyChar)
  | .parameter i x => String.ofList ('@' :: 'g' :: (Modules.component x (ReadRecords.instanceChars i [])).flatMap keyChar)

/-- A nominal type's name. -/
def nominalName : DeclId → String
  | .prelude n => n
  | .host path => String.ofList ('@' :: 'h' :: Modules.component path [])
  | .program m n => String.ofList ('@' :: 'n' :: ReadRecords.safeFrame (Modules.component (Modules.declarationKey m n) []))

end Kernel.ReadProgram
