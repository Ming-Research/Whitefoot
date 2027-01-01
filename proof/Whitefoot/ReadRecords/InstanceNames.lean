module

public import Whitefoot.Modules.Composition

/-!
# The name of a concrete instance (FN-2, FN-6, PROG-3)

A source with one function for each instance [FN-6] needs a name for each.
The name is written from the instance's function, its type actuals and its
function actuals, each part in a frame of its own (`Modules.frame`), so two
instances with one name are one instance. It starts with `@`, which no
declaration's name and no name of the machine does.
-/

@[expose] public section


namespace Kernel.ReadRecords

open Modules (DeclRef TyTok TyRef Inst Site)

def natChars (n : Nat) : List Char → List Char := Modules.component (toString n)

/-- A token of a type actual: its form's letter and its parts. -/
def tokenChars : TyTok → List Char → List Char
  | .param k, tail => 'p' :: natChars k tail
  | .head name arity, tail => 'h' :: Modules.component name (natChars arity tail)
  | .const n, tail => 'c' :: natChars n tail
  | .constTerm name args, tail => 't' :: Modules.component name (natChars args tail)
  | .fnParam k, tail => 'q' :: natChars k tail
  | .fn r tys fns, tail => 'f' :: Modules.component r.text (natChars tys (natChars fns tail))

def typeChars : TyRef → List Char → List Char := Modules.frame tokenChars

mutual
def instanceChars : Inst → List Char → List Char
  | ⟨fn, tys, fns⟩, tail =>
    Modules.component fn.text (Modules.frame typeChars tys (instancesChars fns tail))

def instancesChars : List Inst → List Char → List Char
  | [], tail => '.' :: tail
  | i :: is, tail => '+' :: instanceChars i (instancesChars is tail)
end

def keyChar (c : Char) : List Char :=
  if c = ' ' then ['~','0'] else
  if c = '#' then ['~','1'] else
  if c = '?' then ['~','2'] else
  if c = '^' then ['~','3'] else
  if c = '&' then ['~','4'] else
  if c = '~' then ['~','5'] else
  if c = '$' then ['~','6'] else
  [c]

/-- Ordinary component frames begin with `+` or `.`. Mark an escaped frame
only when a delimiter would prevent the generated token from being read. -/
def safeFrame (xs : List Char) : List Char :=
  if xs.any (['#','^','$'].contains ·) then '~' :: xs.flatMap keyChar else xs

def safeInstance (i : Inst) : List Char := safeFrame (instanceChars i [])

/-- The one name of a concrete instance, whatever program and entry reach
it. -/
def instanceName (i : Inst) : String := String.ofList ('@' :: safeInstance i)

/-- The name of an instance in the source whose entry is the instance
`entry`: the entry is the function the machine starts, `main` [PROG-3]. -/
def unitName (entry i : Inst) : String := if i = entry then "main" else instanceName i

/-- The instance a call at a site of a caller instance's body selects
[FN-2]. -/
def calledInstance (pr : Modules.Params) (p : Modules.Program) (caller : Inst) (site : Site) : Option Inst :=
  (Modules.callsOf pr p caller).findSome? fun
    | .inst j s => if s == site then some j else none
    | .op .. => none

end Kernel.ReadRecords
