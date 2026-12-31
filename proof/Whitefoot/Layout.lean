module

public import Whitefoot.Summaries
public import Whitefoot.Heap

/-!
# Allocation sizes and layout ceilings (OP-9)

A size a construction or a growth computes is computed at run time, and a
size the target cannot allocate is heap exhaustion; a stored type has fixed
language layout ceilings, which its Layout ceiling cell gives.
-/

@[expose] public section


namespace Kernel

-- spec OP-9 82bab48192baf018
-- spec OP-9 498625341cb3c011
-- spec OP-9 bb393a082269069a
/-- The outcome of a size a construction or a growth computes at run time
from its count, or from its lengths and their number: the byte size, or a
request the heap cannot serve, which is heap exhaustion [STOR-8]. Every count
is admitted: nothing about it is owed before the call. -/
inductive SizeOutcome where
  | size (bytes : Nat)
  | exhausted
  deriving DecidableEq, Repr

/-- The greatest value of `u64`. -/
def u64Max : Nat := 2 ^ 64 - 1

/-- The byte size of storage for `count` elements of stride `stride`, with
checked arithmetic: a product the selected target cannot allocate, its
greatest allocation being `target`, is heap exhaustion. -/
def allocSize (target count stride : Nat) : SizeOutcome :=
  if count * stride ≤ target then .size (count * stride) else .exhausted

/-- The byte size of segmented storage, computed from the number of its
lengths and their sum: the bytes of the block that holds one more boundary
than there are lengths and that total of elements, which the target's
checked arithmetic (`block`; `segmentBlock` in `TargetLayout.lean`) gives from the two, within
the target's greatest allocation `target`. A sum that wraps `u64`, or a block
the target cannot allocate, is heap exhaustion. -/
def segmentsSize (target : Nat) (block : Nat → Nat → Nat) (lengths : List Nat) : SizeOutcome :=
  let total := lengths.foldl (· + ·) 0
  if total ≤ u64Max then
    if block lengths.length total ≤ target then .size (block lengths.length total) else .exhausted
  else .exhausted

/-- Whether a step meets exhaustion: a size outcome the heap cannot serve. The
machine takes exhaustion from the trusted base (`Exhaust`), never as a value. -/
def SizeOutcome.exhausts : SizeOutcome → Bool
  | .exhausted => true
  | .size _ => false

/-- Whether the step a strand takes after `steps` steps, which requests storage
of a computed size, meets heap exhaustion: where the size is one the target
cannot allocate, or where the trusted base decides that the heap cannot serve
it (`Exhaust`). The construction and growth rows of part L5 take a step that
asks this, and stop the strand `exhausted` where it holds [EXEC-8]. -/
def sizeRequest (exhaust : Exhaust) (strand : StrandId) (steps : Nat) (outcome : SizeOutcome) : Bool :=
  outcome.exhausts || exhaust strand steps

-- spec OP-9 92b8b912e3f6fb05
-- spec OP-9 ed8b4b3c16ca41d0
/-- `round_up(x, a) = ceil(x / a) * a`, over unbounded naturals. An alignment
is at least one; `a = 0` leaves `x`. -/
def roundUp (x a : Nat) : Nat := if a = 0 then x else (x + a - 1) / a * a

-- spec OP-9 bea30a7caf8f7ed2
/-- The sequence rule: from offset zero, round each offset up to the next
pair's alignment and add its size; the aggregate alignment is the maximum of
one and the pairs' alignments, and the final offset is rounded up to it. -/
def seqRule (ps : List (Nat × Nat)) : Nat × Nat :=
  let (off, al) := ps.foldl (fun (acc : Nat × Nat) (p : Nat × Nat) =>
    (roundUp acc.1 p.2 + p.1, max acc.2 p.2)) (0, 1)
  (roundUp off al, al)

-- spec OP-9 0390aec6791befd5
/-- `stride_ceiling(T)`, `max(1, size_ceiling(T))` after the aggregate rule. -/
def strideCeiling (p : Nat × Nat) : Nat := max 1 p.1

/-- An enum's pair: (1, 1) when no variant has a payload field and there are
at most two variants, (4, 4) when none has one and there are more, and
otherwise the sequence rule over a (4, 4) tag followed by every variant's
payload fields in variant and field declaration order (`payloads`, read at
the enum's arguments, each paired by `pairOf`). -/
def tagLayout (decl : Option Decl) (payloads : List Ty) (pairOf : Ty → Option (Nat × Nat)) :
    Option (Nat × Nat) :=
  match decl with
  | none => none
  | some d =>
    if payloads.isEmpty then
      some (if d.variants.length ≤ 2 then (1, 1) else (4, 4))
    else
      (payloads.mapM pairOf).map fun ps => seqRule ((4, 4) :: ps)

/-- The constant capacity a form writes, if it writes a number. -/
def constCapacity : List CArg → Option Nat
  | [.lit n] => some n
  | _ => none

/-- The pair a Layout ceiling cell writes, if it writes one. -/
def LayoutCell.pair? : LayoutCell → Option (Nat × Nat)
  | .pair s a => some (s, a)
  | _ => none

/-- What a nominal type's Layout ceiling cell gives, its declaration being
`decl`, the types one step below it `steps`, its element type `elem` and its
const arguments `cs`, each type paired by `pairOf`: a pair as written; the
sequence rule over the steps' pairs; a tag then the variants' payloads; or the
element's pair repeated once per slot of its constant capacity, then a length
word or a length and an origin word. -/
def cellPair (cell : LayoutCell) (decl : Option Decl) (steps : List Ty) (elem : Option Ty)
    (cs : List CArg) (pairOf : Ty → Option (Nat × Nat)) : Option (Nat × Nat) :=
  match cell with
  | .pair s a => some (s, a)
  | .fieldsInSequence => (steps.mapM pairOf).map seqRule
  | .tagThenPayloads => tagLayout decl steps pairOf
  | .elementsRepeated => do
    let p ← elem.bind pairOf
    let k ← constCapacity cs
    pure (seqRule (List.replicate k p))
  | .elementsRepeatedThenWord => do
    let p ← elem.bind pairOf
    let k ← constCapacity cs
    pure (seqRule [seqRule (List.replicate k p), (8, 8)])
  | .elementsRepeatedThenTwoWords => do
    let p ← elem.bind pairOf
    let k ← constCapacity cs
    pure (seqRule [seqRule (List.replicate k p), (8, 8), (8, 8)])
  | _ => none

-- spec TYPE-12 60af658b4545ac7a
-- spec TYPE-12 7138576a9b81ec74
-- spec TYPE-12 9bb7f2fcc361aedc
-- spec TYPE-12 4a2cc9a2cc6340b9
-- spec TYPE-12 86f7e198ce6366d1
-- spec TYPE-12 4a376758962d72a3
-- spec TYPE-12 81b3838213097dda
-- spec TYPE-12 241af20041843b3a
-- spec OP-9 f43284d735b13277
-- spec OP-9 abe5f6f0f0c6be5f
/-- A type's `(size, alignment)` ceiling pair, the one its Layout ceiling cell
gives read at its arguments (`cellPair`): a pair as written, expanding none of
its parts; the sequence rule over its fields' pairs; a tag then the variants'
payloads; its element type's pair repeated once per slot of its constant
capacity, then a length word or a length and an origin word. A type
parameter's pair is its argument's, in each instance, and a constant capacity
is fixed at monomorphization, so a form at a parameter has no pair until then;
a run has none. `fuel` bounds the nesting the walk descends (`HasLayout`). -/
def layoutPair (inv : Inventory) : Nat → Ty → Option (Nat × Nat)
  | 0, _ => none
  | n + 1, .named d ts cs fs =>
    cellPair (rowOf inv (.named d ts cs fs)).layout (inv.find? d) (ownedStepTys inv (.named d ts cs fs)) ts.head? cs
      (layoutPair inv n)
  | _ + 1, t => (rowOf inv t).layout.pair?

/-- A type's ceiling pair: the pair `layoutPair` reaches at some depth. -/
def HasLayout (inv : Inventory) (t : Ty) (p : Nat × Nat) : Prop := ∃ n, layoutPair inv n t = some p

/-- The types whose pairs a type's Layout ceiling cell reads one step below
it: its owned parts' types for `fields in sequence` and `tag then payloads`,
and its element type for the cells that repeat elements. -/
def layoutStepTys (inv : Inventory) (t : Ty) : List Ty :=
  match (rowOf inv t).layout, t with
  | .fieldsInSequence, _ => ownedStepTys inv t
  | .tagThenPayloads, _ => ownedStepTys inv t
  | .elementsRepeated, .named _ ts _ _ => ts.take 1
  | .elementsRepeatedThenWord, .named _ ts _ _ => ts.take 1
  | .elementsRepeatedThenTwoWords, .named _ ts _ _ => ts.take 1
  | _, _ => []

/-- Which type parameters' pairs a declaration's Layout ceiling cell reads, at
each capacity form: the summaries' `needs` over `layoutStepTys`. -/
def layoutFollow : Follow :=
  { steps := layoutStepTys, hitAt := fun _ _ => false, paramHit := fun _ => false }

/-- A type's ceiling pair in the scope of a declaration whose type parameters
have the pairs `env`: a parameter's pair is the one `env` gives it, and a
nominal type's pair is its cell read in its declaration's own scope
(`cellPair`), its arguments' pairs being that scope's `env`. Only the
arguments whose pairs the cell reads are paired (`R`, the summaries of
`layoutFollow`), so an argument a cell expands none of, as a cell's content,
is never walked. -/
def layoutIn (inv : Inventory) (R : Table) : Nat → List (Option (Nat × Nat)) → Ty → Option (Nat × Nat)
  | 0, _, _ => none
  | _ + 1, env, .param k => env.getD k none
  | n + 1, env, .named d ts cs fs =>
    let needs := (R.get (d, capOf cs)).needs
    let env' := (List.range ts.length).map fun j =>
      if needs.contains j then layoutIn inv R n env (ts.getD j .unit) else none
    let generic : Ty := .named d ((List.range ts.length).map Ty.param) cs fs
    cellPair (rowOf inv generic).layout (inv.find? d) (ownedStepTys inv generic) (ts.head?.map fun _ => Ty.param 0) cs
      (layoutIn inv R n env')
  | _ + 1, _, t => (rowOf inv t).layout.pair?

/-- A type's ceiling pair, computed (`LayoutDecides`): `layoutIn` from the
type's own scope. A walk that enters the scope of one declaration at one
capacity form again before leaving it repeats that path without end, so a
type that has a pair is reached through at most one scope per such key, each
descending at most as deep as the type's or a field's nesting. -/
def layoutOf (inv : Inventory) (t : Ty) : Option (Nat × Nat) :=
  layoutIn inv (summaries layoutFollow inv)
    (((keys inv).length + 1) * (max t.depth (max inv.fieldDepth 2) + 2)) [] t

-- spec OP-9 1e4cedc57d90e25d
-- spec OP-9 584ba0fc21e83b48
/-- Target qualification of a stored type: its actual size, alignment and
stride on the target do not exceed the three language ceilings. A failure is
a target failure, before any code is emitted, never a guard of the program. -/
def Qualifies (actual : Nat × Nat × Nat) (ceiling : Nat × Nat) : Prop :=
  actual.1 ≤ ceiling.1 ∧ actual.2.1 ≤ ceiling.2 ∧ actual.2.2 ≤ strideCeiling ceiling

end Kernel
