import Whitefoot.Types

/-! # Expanded generic positions and arguments

FN-3 expands a group in place. FN-6 compares positions in that list.
Substitution uses separate indices for the three kinds of parameters.
-/

namespace Kernel

def CArg.closed : CArg → Bool
  | .param _ => false
  | .op _ a b => a.closed && b.closed
  | _ => true

mutual
/-- A type and every type argument in it, at any depth. -/
def Ty.withArgs : Ty → List Ty
  | .named d ts cs => .named d ts cs :: Ty.withArgsList ts
  | .run p e => .run p e :: Ty.withArgs e
  | t => [t]

def Ty.withArgsList : List Ty → List Ty
  | [] => []
  | t :: ts => Ty.withArgs t ++ Ty.withArgsList ts
end

/-- FN-6 and layout traversal both need a type free of caller parameters,
including const parameters in operations on nested nominal arguments. -/
def Ty.closed (t : Ty) : Bool :=
  t.withArgs.all fun
    | .param _ => false
    | .named _ _ cs => cs.all CArg.closed
    | _ => true

namespace L3

inductive Kind where
  | ty
  | const
  | fn
  deriving DecidableEq, Repr

structure Position where
  ordinal : Nat
  kind : Kind
  index : Nat
  deriving DecidableEq, Repr

/-- Number the parameters of one expanded header in source order. -/
def positions (ks : List Kind) : List Position :=
  ks.zipIdx.map fun (k, i) => ⟨i, k, (ks.take i).count k⟩

/-- Recover a caller's full ordinal from a substitution index. -/
def ordinal? (ks : List Kind) (k : Kind) (j : Nat) : Option Nat :=
  ((positions ks).find? fun p => p.kind == k && p.index == j).map (·.ordinal)

/-- An argument's identity after group expansion and name resolution.
Nominals and function actuals both retain all their nested arguments.
Const parameters occur in the ordered expression as `CArg.param`. -/
inductive Argument where
  | typeParam (index : Nat)
  | fnParam (index : Nat)
  | constant (value : CArg)
  | int (bits : Nat) (signed : Bool)
  | float (bits : Nat)
  | unit
  | nominal (decl : DeclId) (args : List Argument)
  | function (decl : Modules.DeclRef) (args : List Argument)
  deriving Repr

def Argument.formal : Kind → Nat → Argument
  | .ty, j => .typeParam j
  | .const, j => .constant (.param j)
  | .fn, j => .fnParam j

def Argument.kind : Argument → Kind
  | .constant _ => .const
  | .fnParam _ | .function .. => .fn
  | _ => .ty

/-- Only a bare parameter can be forwarded. -/
def Argument.forwarded : Argument → Option Nat
  | .typeParam j | .fnParam j | .constant (.param j) => some j
  | _ => none

mutual
def Argument.closed : Argument → Bool
  | .typeParam _ | .fnParam _ => false
  | .constant a => a.closed
  | .nominal _ args | .function _ args => closedArgs args
  | _ => true

def closedArgs : List Argument → Bool
  | [] => true
  | a :: rest => a.closed && closedArgs rest
end

/-- FN-6 at the receiving ordinal, after FN-2 has checked arity. -/
def admitted (caller receiver : List Kind) (i : Nat) (a : Argument) : Bool :=
  receiver[i]? == some a.kind &&
    match a.forwarded with
    | some j => ordinal? caller a.kind j == some i
    | none => a.closed

end L3
end Kernel
