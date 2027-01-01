module

public import Whitefoot.Interfaces
public import Whitefoot.Judgments

/-!
# The callable boundary, the stage of chapter 9's judgments, and the entry
(FN-1, FN-7, WAIT-1)

A function's boundary is all a caller reads of it. A program is its functions
by name, each with its boundary and, for a Whitefoot definition, its resolved
body; a definition the build supplies, a host function's among them, has no
body here, since no call reads one.
-/

@[expose] public section


namespace Kernel

/-- A parameter: its name, its mode and its type. -/
structure BoundaryParam (T : Type) where
  name : String
  mode : PassMode
  type : T
  deriving DecidableEq, Repr

-- spec FN-1 0fb8bd4078f902b0
/-- One result: its ordinal is its place in the list, numbered from zero in
written order. Its binder spelling is required, distinct within a list
[TYPE-6], takes no part in the equality of callable signatures and denotes no
runtime storage, so it is no field here: every result judgment applies to
each ordinal on its own, by its type. -/
abbrev ResultSlot (T : Type) := T

/-- The category of a row entry: a read, or a write. -/
inductive Cat where
  | reads
  | writes
  deriving DecidableEq, Repr

/-- One row entry: its category, the reference parameter its path is rooted
at, and the steps below that root. A measure step names the descriptor word
that supports the measure [EFF-1, OP-15], so an entry that writes the page count
`pages.len` ends at the step of the length, as one that writes `len` does.
`pageCount` tells the two apart where the spelling or the measure written
matters; every comparison of places reads the steps alone. -/
structure Entry where
  cat : Cat
  root : String
  steps : List RStep
  pageCount : Bool := false
  deriving DecidableEq, Repr

/-- An effect row, its entries in written order; `[]` is `pure`. -/
abbrev EffRow := List Entry

-- spec FN-1 aa598c95d2bc7a53
-- spec REP-1 582fa47dc5a3e78b
-- spec FN-1 37835b0ad242e5de
-- spec FN-1 c6e5b408b50bb047
-- spec FN-1 a4437c40e310b102
-- spec WAIT-1 aacb9784d21b32b4
/-- A function's callable boundary, everything a caller reads of it: its
parameters' modes and types; its results in order, each an owned value of
its type, since a function returns owned values only and a position found by
a search is returned as an index with its bounds as a postcondition; its
effect row, which states the state it observes or changes through reference
parameters and is checked both ways against its body [EFF-2]; whether it
waits and whether it declares that it is repeatable [REP-1], which are parts of
the boundary and no effect entries; and its ordered
requirements and postconditions, interface propositions that a Whitefoot
definition proves [REL-6] and a definition the build supplies satisfies
[SCOPE-3] (`supplied`). For a written program it is read from part L13's
record view, a function's `DeclView.header` with part L3's typing over it
(#762). -/
structure Boundary (T K : Type) where
  params : List (BoundaryParam T)
  results : List (ResultSlot T)
  row : EffRow
  waits : Bool
  requires : List K
  ensures : List K
  supplied : Bool
  /-- Whether it declares that it is repeatable [REP-1]. -/
  repeatable : Bool := false

/-- The reference parameters of a boundary, by name. -/
def Boundary.refParams {T K : Type} (b : Boundary T K) : List String :=
  (b.params.filter fun p => p.mode != .owned).map (·.name)

/-- The value parameters of a boundary, by name, which positions in its row
name [EFF-1]. -/
def Boundary.valueParams {T K : Type} (b : Boundary T K) : List String :=
  (b.params.filter fun p => p.mode == .owned).map (·.name)

/-- A function of a program: its name, its boundary, its resolved body, none
for a definition the build supplies, and whether a host module of appendix B
declares it. No judgment of chapter 9 reads `host`: only the machine does,
where the host's outcomes are inputs of the execution (`RealizesCalls`). -/
structure Fn (T K : Type) where
  name : String
  boundary : Boundary T K
  body : Option (BodyView T)
  host : Bool := false

/-- A program: its functions, every instance concrete [FN-2]. For a written
program it is read from part L13's record view, with part L3's typing over the
same view (#762), not off part L2's derivation tree a second time. -/
abbrev Prog (T K : Type) := List (Fn T K)

/-- The function a name resolves to. -/
def Prog.fn? {T K : Type} (prog : Prog T K) (n : String) : Option (Fn T K) :=
  prog.find? (·.name == n)

/-- Whether a name resolves to a function a host module declares. -/
def Prog.isHost {T K : Type} (prog : Prog T K) (n : String) : Bool :=
  match prog.fn? n with
  | some f => f.host
  | none => false

-- spec FN-1 1fadc46144e1d4ad
/-- The boundary a callee's name resolves to: all a caller reads of the
callee, a recursive caller included. No judgment of a call reads the callee's
definition (`Fn.body`). -/
def boundaryOf {T K : Type} (prog : Prog T K) (n : String) : Option (Boundary T K) :=
  (prog.fn? n).map (·.boundary)

-- spec FN-7 51b6617c28db6f50
-- spec FN-7 ef7672d3da44ee3b
-- spec FN-7 23266b33e26a7928
-- spec WAIT-1 1544768c4d738780
/-- A program's entry: an ordinary function of the program, which the build
selects and calls with ordinary arguments [PROG-3]. Every rule of a function
holds of it, and no judgment of chapter 9 has a case of its own for it, so
selecting the entry, building its arguments and reading its result select no
verdict; it may wait, and it runs in the root context [WAIT-2], the strand
`[]` that `Machine.start` begins. -/
def Prog.entry? {T K : Type} (prog : Prog T K) (name : String) : Option (Fn T K) :=
  prog.fn? name

/-- What differs between a return statement and the declared results. -/
inductive Differs where
  | count
  | mode
  | type
  deriving DecidableEq, Repr

-- spec FN-1 5e601500b472c253
/-- An FN-1 rejection, at the return statement or at the extent of the
expression whose mode or type differs (`at`, its ordinal): the declared
results, the written ones, and which of count, mode or type differs. -/
structure Fn1Fail (T : Type) where
  node : Nat
  ordinal : Option Nat
  declared : List T
  written : List (PassMode × T)
  differs : Differs

-- spec FN-1 5d417d6e48b2f2ec
/-- The return judgment: a return statement writes one expression for each
declared result, and expression `i` gives exactly result ordinal `i`'s mode,
owned, and type, with no conversion [TYPE-4]. -/
def returnCheck {T : Type} [DecidableEq T] (node : Nat) (declared : List T)
    (written : List (PassMode × T)) : Option (Fn1Fail T) :=
  if written.length != declared.length then
    some { node, ordinal := none, declared, written, differs := .count }
  else
    let pairs := (List.range written.length).zip (written.zip declared)
    match pairs.find? (fun (_, (m, _), _) => m != .owned) with
    | some (i, _) => some { node, ordinal := some i, declared, written, differs := .mode }
    | none =>
      match pairs.find? (fun (_, (_, t), d) => !decide (t = d)) with
      | some (i, _) => some { node, ordinal := some i, declared, written, differs := .type }
      | none => none

end Kernel
