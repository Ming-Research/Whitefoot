module

public import Whitefoot.PropertyTable

/-!
# Deciding the properties that follow owned parts

`HasCopy`, `HasDrop`, `IsEqType` and `ConstAdmitted` each ask
whether some type reachable from a type, by steps its rows give, has a local
property: they are statements about a closure. The closure of an instance can
be infinite under generic recursion (a field of `S<T>` of type `S<Box<T>>`),
so these four decisions do not walk instances. They compute, for each
declaration at each capacity form, a summary: whether some type reachable from
its generic instance has the property itself (`hit`), and which of its type
parameters the property also reaches (`needs`). A type's summary is its
declaration's summary composed with its arguments' summaries.

The summaries are the least fixed point of one monotone round over the finite
lattice `Bool × ` a sorted duplicate-free list of parameter indices of each
key: each round that changes anything turns some `hit` to true or adds an
index below that declaration's parameter count to its `needs`, so at most
`roundBound` rounds change anything, and the iteration stops at the first
round that changes nothing. `CopyDecides` and the three other summary statements
say that the rounds reach that fixed point within the bound and that the
result decides the property.

`ReleaseWorks` needs the capacity of each substituted field, which the
zero flags of its declaration's arguments cannot determine. Its decision
visits the actual types under the finiteness condition of FN-6.
-/

@[expose] public section


namespace Kernel

/-- A sorted list of naturals with `n` inserted once. -/
def insertSorted (n : Nat) : List Nat → List Nat
  | [] => [n]
  | m :: ms => if n < m then n :: m :: ms else if n = m then m :: ms else m :: insertSorted n ms

/-- The union of two sorted duplicate-free lists, sorted and duplicate-free. -/
def unionSorted (a b : List Nat) : List Nat := a.foldl (fun acc n => insertSorted n acc) b

/-- What reaches the property from a type: whether a reachable type has it
itself, and the type parameters through which it may reach more. -/
structure Summary where
  hit : Bool := false
  needs : List Nat := []
  deriving DecidableEq, Repr

namespace Summary

def join (a b : Summary) : Summary := ⟨a.hit || b.hit, unionSorted a.needs b.needs⟩

/-- A summary over a declaration's parameters composed with its arguments'
summaries: each needed parameter contributes its argument's summary. -/
def compose (s : Summary) (args : List Summary) : Summary :=
  s.needs.foldl (fun (acc : Summary) j => acc.join (args.getD j {})) ({ hit := s.hit } : Summary)

end Summary

/-- A capacity form of a nominal type: written without const arguments, or
with const arguments, each the constant zero or not. These flags describe
only the arguments themselves. -/
inductive Cap where
  | runtime
  | consts (zero : List Bool)
  deriving DecidableEq, Repr

/-- Whether a const argument is the constant zero. -/
def CArg.isZero : CArg → Bool
  | .lit 0 => true
  | _ => false

def capOf : List CArg → Cap
  | [] => .runtime
  | cs => .consts (cs.map CArg.isZero)

/-- Every list of `n` flags. -/
def allMasks : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allMasks n).flatMap fun m => [false :: m, true :: m]

/-- The capacity forms of a declaration of `m` const parameters. -/
def capsOf (m : Nat) : List Cap :=
  .runtime :: (if m = 0 then [] else (allMasks m).map Cap.consts)

/-- The const arguments a capacity form writes: the constant zero where its
flag says so, and otherwise the declaration's own const parameter. -/
def capArgs : Cap → List CArg
  | .runtime => []
  | .consts zero => ((List.range zero.length).zip zero).map fun (k, z) =>
      if z then CArg.lit 0 else CArg.param k

/-- The generic instance of a declaration at a capacity form: its type
parameters and its function parameters as arguments, and the const arguments
the form writes. -/
def keyTy (inv : Inventory) (k : DeclId × Cap) : Ty :=
  let n := ((inv.find? k.1).map (·.tparams.length)).getD 0
  let m := ((inv.find? k.1).map (·.fparams)).getD 0
  .named k.1 ((List.range n).map Ty.param) (capArgs k.2) ((List.range m).map FnTy.param)

/-- A property that follows reachable types: the steps it takes and whether a
type has it itself. -/
structure Follow where
  steps : Inventory → Ty → List Ty
  hitAt : Inventory → Ty → Bool
  /-- Whether a type parameter with this bound may reach it. -/
  paramHit : Bound → Bool

/-- The summary table: one summary per declaration and capacity form. -/
abbrev Table := List ((DeclId × Cap) × Summary)

def Table.get (S : Table) (k : DeclId × Cap) : Summary :=
  ((S.find? (·.1 == k)).map (·.2)).getD {}

mutual
/-- A type's summary under a table. -/
def sumTy (P : Follow) (inv : Inventory) (S : Table) : Ty → Summary
  | .param k => { needs := [k] }
  | .named d ts cs _ => (S.get (d, capOf cs)).compose (sumList P inv S ts)
  | .int b s => { hit := P.hitAt inv (.int b s) }
  | .float b => { hit := P.hitAt inv (.float b) }
  | .unit => { hit := P.hitAt inv .unit }
  | .run p e => { hit := P.hitAt inv (.run p e) }

/-- `sumTy` over a list, in order. -/
def sumList (P : Follow) (inv : Inventory) (S : Table) : List Ty → List Summary
  | [] => []
  | t :: ts => sumTy P inv S t :: sumList P inv S ts
end

/-- Every key: each declaration at each capacity form. -/
def keys (inv : Inventory) : List (DeclId × Cap) :=
  inv.decls.flatMap fun (d, decl) => (capsOf decl.cparams).map (d, ·)

/-- One round: each key's summary from its generic instance's own hit and the
summaries of the types one step below it. -/
def round (P : Follow) (inv : Inventory) (S : Table) : Table :=
  (keys inv).map fun k =>
    let t := keyTy inv k
    (k, (P.steps inv t).foldl (fun (acc : Summary) u => acc.join (sumTy P inv S u))
      ({ hit := P.hitAt inv t } : Summary))

/-- The rounds after which nothing changes, when each index of `needs` is one
of `width` per type parameter: each changing round turns a `hit` to true or
adds an index to a key's `needs`, and a key has at most `width` times its
declaration's parameter count of them. -/
def roundBoundBy (inv : Inventory) (width : Nat) : Nat :=
  (keys inv).length * (inv.decls.foldl (fun m (_, d) => max m d.tparams.length) 0 * width + 2) + 1

/-- The bound for summaries whose `needs` are parameter indices. -/
def roundBound (inv : Inventory) : Nat := roundBoundBy inv 1

/-- Rounds of `step` from `S` until one changes nothing, at most `fuel` of
them. -/
def iterateRounds {α : Type} [BEq α] (step : α → α) : Nat → α → α
  | 0, S => S
  | n + 1, S =>
    let S' := step S
    if S' == S then S else iterateRounds step n S'

/-- Every key's summary empty: where the rounds start. -/
def initTable (inv : Inventory) : Table := (keys inv).map fun k => (k, {})

/-- The least fixed point of the rounds. -/
def summaries (P : Follow) (inv : Inventory) : Table :=
  iterateRounds (round P inv) (roundBound inv) (initTable inv)

/-- Whether the property reaches a type whose parameters have the bounds `ctx`. -/
def reaches (P : Follow) (inv : Inventory) (ctx : List Bound) (t : Ty) : Bool :=
  let s := sumTy P inv (summaries P inv) t
  s.hit || s.needs.any fun k => P.paramHit (boundOf ctx k)

/-- Copy fails at a reachable type whose own row denies it. -/
def copyFollow : Follow :=
  { steps := ownedStepTys, hitAt := fun inv t => !copyLocal inv [] t,
    paramHit := fun b => !b.grantsCopy }

def dropFollow : Follow :=
  { steps := dropStepTys, hitAt := fun inv t => !dropLocal inv [] t,
    paramHit := fun b => !b.grantsDrop }

def eqFollow : Follow :=
  { steps := ownedStepTys, hitAt := fun inv t => !eqLocal inv [] t,
    paramHit := fun b => !b.grantsEq }

/-- Whether a Placement cell keeps a value of the type out of a const item. -/
def excludesConst (inv : Inventory) (t : Ty) : Bool :=
  !(rowOf inv t).placement.admits .constItem

def constFollow : Follow :=
  { steps := ownedStepTys, hitAt := excludesConst, paramHit := fun _ => false }

def decideCopy (inv : Inventory) (ctx : List Bound) (t : Ty) : Bool := !reaches copyFollow inv ctx t
def decideDrop (inv : Inventory) (ctx : List Bound) (t : Ty) : Bool := !reaches dropFollow inv ctx t
def decideEq (inv : Inventory) (ctx : List Bound) (t : Ty) : Bool := !reaches eqFollow inv ctx t
def decideConstAdmitted (inv : Inventory) (t : Ty) : Bool := !reaches constFollow inv [] t

/-- Search for an action in the parts a value can hold. Each recursive
call visits a fresh type. The children of a nominal carry its actual
arguments, so a field of capacity `n - 1` loses its element at `n = 1`. -/
def releaseSearch (inv : Inventory) (ctx : List Bound) (seen pending : List Ty) : Option Bool :=
  match pending.dropWhile seen.contains with
  | [] => some false
  | t :: rest =>
    if releaseAction inv ctx t then some true
    else releaseSearch inv ctx (t :: seen) (holdingStepTys inv t ++ rest)
partial_fixpoint

/-- TYPE-12, Release does work. Requires a finite closure of owned parts,
as for an applied type in a regular inventory. On unchecked declarations
whose recursive arguments keep growing, the search may not terminate. -/
def decideReleaseWorks (inv : Inventory) (ctx : List Bound) (t : Ty) : Bool :=
  releaseSearch inv ctx [] [t] == some true

end Kernel
