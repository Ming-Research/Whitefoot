module

public import Whitefoot.Boundary

/-!
# Effect rows and their exactness (EFF-1, EFF-2)

A row's entries are written by EFF-1's productions; each names one path
rooted at a reference parameter, appears once in its category and is covered
by no other entry. A function's row is exact: what its body exhibits, each
access attributed to the most precise static path, is exactly what its
entries state.
-/

@[expose] public section


namespace Kernel

-- spec EFF-1 3a24ed74a9611a0f
-- spec EFF-1 f951b618eff132ca
-- spec EFF-1 81473f9c6b16fe31
-- spec EFF-1 83e19a0b46349d63
-- spec EFF-1 3df8d9265f11260c
-- spec EFF-1 23bf10fe83b757b4
-- spec EFF-1 f981a17ef6495f00
/-- One written suffix of an effect path, by the productions of EFF-1:
`"." IDENT`, `"." TYPEID "." IDENT`, `"[" IDENT "]"` and
`"[" IDENT ".." IDENT "]"`. An entry is `reads(path)` or `writes(path)`, a
path is its base `IDENT` and its suffixes, and a row is `pure` or its entries
separated by commas (`WrittenEntry`, `spell`). -/
inductive EffStep where
  | dot (ident : String)
  | payload (typeid ident : String)
  | index (ident : String)
  | range (lo hi : String)
  deriving DecidableEq, Repr

/-- An entry as it is written: its category, its base and its suffixes. -/
structure WrittenEntry where
  cat : Cat
  base : String
  suffixes : List EffStep
  deriving DecidableEq, Repr

/-- The one spelling of a step: a field, a measure and a window part are
`.IDENT`; a payload step `.TYPEID.IDENT`; a page selection `.pages` then its
position. The unknown descendant of a loop-header summary has none: no type
supplies it, so `eff1Check` refuses a row that holds one. -/
def RStep.spell : RStep → List EffStep
  | .field n => [.dot n]
  | .payload v f => [.payload v f]
  | .measure n => [.dot n]
  | .part .next => [.dot "next"]
  | .part .last => [.dot "last"]
  | .part .filled => [.dot "filled"]
  | .part .free => [.dot "free"]
  | .page p => [.dot "pages", .index p]
  | .index p => [.index p]
  | .range lo hi => [.range lo hi]
  | .below _ _ => []

-- spec EFF-1 10ea3fca640f6938
/-- An entry's one spelling [FORM-1]: its root is the bare name of its
reference parameter, which names the storage that parameter refers to, so a
path has no dereference step. A page count is written `.pages.len` in place of
the length whose word it names. -/
def Entry.spell (e : Entry) : WrittenEntry :=
  { cat := e.cat, base := e.root,
    suffixes := if e.pageCount then e.steps.dropLast.flatMap RStep.spell ++ [.dot "pages", .dot "len"]
      else e.steps.flatMap RStep.spell }

/-- A step as it is written [FORM-2]. -/
def EffStep.text : EffStep → String
  | .dot x => "." ++ x
  | .payload v f => "." ++ v ++ "." ++ f
  | .index x => "[" ++ x ++ "]"
  | .range lo hi => "[" ++ lo ++ ".." ++ hi ++ "]"

/-- An entry's path as it is written. -/
def Entry.text (e : Entry) : String :=
  String.join (e.spell.base :: e.spell.suffixes.map EffStep.text)

-- spec EFF-1 63f73e752f12b7ad
/-- Whether `o` comes after `e` in a row's canonical order, for two entries of
one category over the reference parameters `params`: `o`'s parameter comes
after `e`'s, or both have one parameter and `o`'s path has the greater bytes.
A path's bytes are its characters, since every token of one is ASCII
[FORM-3]. Every read entry stands before every write entry, which
`eff1Check` judges on its own; a category may appear more than once, and the
empty row has the one spelling `pure`. -/
def Entry.after (params : List String) (o e : Entry) : Bool :=
  let rank := fun (x : Entry) => params.findIdx (· == x.root)
  decide (rank e < rank o) || (rank e == rank o && decide (e.text < o.text))

-- spec EFF-1 0c781a2e5bb7928f
-- spec EFF-1 beb8217f267ada17
-- spec EFF-1 6604796e310cea16
-- spec EFF-1 ba8dbcea6af16ad8
/-- Whether an entry states an access: a read entry every observation at its
path and below it, and a write entry, which states that the operation
writes, replaces, moves out of or frees the storage there, every access at
its path and below it. A row has these two categories and no other: frame
residency, allocation and release carry no entry [STOR-8], the row tells no
memory from outside state and describes no scheduling or capability, and
`external`, `blocks`, `memory`, `world` and `capability` are ordinary
identifiers. -/
def Entry.states (e : Entry) (a : PathAccess) : Bool :=
  a.path.root == .refParam e.root && e.steps.isPrefixOf a.path.steps &&
    (e.cat == .writes || !a.write)

-- spec EFF-1 df2218d6d820969e
/-- Whether entry `e` is covered by entry `o` of the same row: `e` is a read
entry and `o` a write entry whose path followed by zero or more suffixes is
`e`'s, or both have one category and `o`'s path followed by one or more
suffixes is `e`'s. -/
def Entry.coveredBy (e o : Entry) : Bool :=
  e.root == o.root && o.steps.isPrefixOf e.steps &&
    ((e.cat == .reads && o.cat == .writes) ||
      (e.cat == o.cat && o.steps.length < e.steps.length))

/-- Which EFF-1 condition an entry fails. -/
inductive Eff1Why where
  | rootNotReference
  /-- Its `step`-th step below the root, numbered from 0, is not one the type
  it is taken from supplies: each field named below an effect path's root is
  a deferred use that EFF-1 judges by its owner's type, and a path continues
  only through the steps its type supplies. -/
  | stepNotSupplied (step : Nat)
  /-- It names this position by no value parameter of type `u64`, the first
  such name along its path. -/
  | positionNotU64 (name : String)
  /-- A write entry that names a measure other than the `len` of a window. -/
  | measureNotWritable
  | repeated
  /-- Covered by the entry of this place in written order, redundant
  [DIAG-1], repaired by deleting the covered entry [DIAG-5]. -/
  | covered (coverer : Nat)
  /-- Its `step`-th step below the root, numbered from 0, is a part or a page
  of a window whose length the row does not name; the window's path is the
  steps before it. -/
  | lengthMissing (step : Nat)
  /-- A read entry after a write entry, or an entry that an earlier one of its
  category comes after (`Entry.after`). The rejection's site is the complete
  row; the entry is the first out of order. -/
  | notCanonical
  deriving DecidableEq, Repr

-- spec EFF-1 bb327c452e876a15
-- spec EFF-1 36752bf794351caa
-- spec EFF-1 b433ca47a42175f8
-- spec EFF-1 90262d1457a1e47d
-- spec EFF-1 e245e9a2aef598f3
-- spec EFF-1 d5e745491fc1f0ac
-- spec EFF-1 79b27cbf0a256ace
-- spec EFF-1 fd8ec7b874131e3c
-- spec EFF-1 439572dec282e91b
-- spec EFF-1 cdb402c72c2051b8
/-- An EFF-1 rejection, at the entry of this place in written order, and for
one out of order at the complete row. -/
structure Eff1Fail where
  entry : Nat
  why : Eff1Why
  deriving DecidableEq, Repr

/-- The first of `steps`, numbered from `k`, that the type it is taken
from does not supply, starting from a place of type `t` and reading each
step's type by `TypeSys.step`; none when each is supplied. -/
def firstUnsupplied {T : Type} [TypeSys T] : T → List RStep → Nat → Option Nat
  | _, [], _ => none
  | t, s :: rest, k =>
    match TypeSys.step t s with
    | some t' => firstUnsupplied t' rest (k + 1)
    | none => some k

/-- The type the steps reach from a place of type `t`; none where one of them
is not supplied. -/
def typeBelow {T : Type} [TypeSys T] : T → List RStep → Option T
  | t, [] => some t
  | t, s :: rest => (TypeSys.step t s).bind fun u => typeBelow u rest

/-- Whether the place an entry's last step is taken from, over a parameter of
type `t`, supplies the step `s`. -/
def Entry.lastBaseSupplies {T : Type} [TypeSys T] (t : T) (e : Entry) (s : RStep) : Bool :=
  ((typeBelow t e.steps.dropLast).bind fun u => TypeSys.step u s).isSome

/-- The first step of an entry over a parameter of type `t` that is not
supplied (`firstUnsupplied`), a page count at a place without pages among
them. -/
def Entry.unsupplied {T : Type} [TypeSys T] (t : T) (e : Entry) : Option Nat :=
  match firstUnsupplied t e.steps 0 with
  | some k => some k
  | none =>
    if e.pageCount && !(e.steps.getLast? == some (.measure "len") && e.lastBaseSupplies t (.page "")) then
      some (e.steps.length - 1)
    else none

/-- Whether `n` is a value parameter of type `u64` among `params`, known by the
values that type has. -/
def namesU64 {T : Type} [TypeSys T] (params : List (BoundaryParam T)) (n : String) : Bool :=
  params.any fun p =>
    p.name == n && p.mode == .owned && TypeSys.intRange p.type == some (0, 18446744073709551615)

-- spec EFF-1 90262d1457a1e47d
/-- The first name of an index, a range endpoint or a page number along an
entry's path that is no value parameter of type `u64`. -/
def Entry.misnamed {T : Type} [TypeSys T] (params : List (BoundaryParam T)) (e : Entry) : Option String :=
  (e.steps.flatMap RStep.names).find? (!namesU64 params ·)

-- spec EFF-1 210666242a71097c
/-- Whether entry `e`, over a parameter of type `t`, is a write entry that
names a measure other than the `len` of a window. A type that supplies `len`
and `cap` is a window [WIN-1]. The page count and the length of a page are no such
`len`, and change only with it, though a path to the page count names the length's
word. -/
def Entry.writesOtherMeasure {T : Type} [TypeSys T] (t : T) (e : Entry) : Bool :=
  e.cat == .writes && match e.steps.getLast? with
    | some (.measure m) => e.pageCount || !(m == "len" && e.lastBaseSupplies t (.measure "cap"))
    | _ => false

/-- Whether a step names a part or a page of what it is taken from [WIN-2,
REF-4]. -/
def RStep.byLength : RStep → Bool
  | .part _ | .page _ => true
  | _ => false

/-- Whether an entry of either category names the length of the window at the
path `steps` below the parameter `root`: it names the window's `len` or its
page count, whose step is the length's, or its path followed by zero or more
suffixes is the window's. -/
def Entry.namesLength (o : Entry) (root : String) (steps : List RStep) : Bool :=
  o.root == root && (o.steps == steps ++ [.measure "len"] || o.steps.isPrefixOf steps)

-- spec EFF-1 d76fdb7b713b714c
/-- The first step of `e` that names a part or a page of a window whose length
the row does not name, the window's path being the steps before it. An
operation that reaches a part or a page observes the length that bounds it, so
no function has the effect such an entry declares. -/
def missingLength (row : EffRow) (e : Entry) : Option Nat :=
  (List.range e.steps.length).find? fun k =>
    (e.steps[k]?).any RStep.byLength && !row.any (·.namesLength e.root (e.steps.take k))

-- spec EFF-1 ff6590c486d3e869
-- spec EFF-1 85c9bb22eaf4ab34
/-- EFF-1's judgment of a row over the callable's parameters `params`: each
entry in written order stands after no write entry where it is a read entry,
names a path rooted at a reference parameter of the same callable, continues
only through steps its type supplies (`Entry.unsupplied`), names each position by a
value parameter of type `u64` (`Entry.misnamed`), has no earlier entry
of its category that comes after it (`Entry.after`), writes no measure but a
window's `len` (`Entry.writesOtherMeasure`) and appears once in its category;
then no entry in written order is covered by another entry of the row, reported
with the first covering entry in written order; then no entry in written order
names a part or a page of a window whose length the row does not name
(`missingLength`). -/
def eff1Check {T : Type} [TypeSys T] (params : List (BoundaryParam T)) (row : EffRow) : Option Eff1Fail :=
  let refParams := (params.filter fun p => p.mode != .owned).map (·.name)
  let idx := List.range row.length
  let fails : List Eff1Fail := idx.filterMap fun (i : Nat) =>
    match (row[i]? : Option Entry) with
    | none => none
    | some e =>
      if e.cat == .reads && (row.take i).any (·.cat == .writes) then some ⟨i, .notCanonical⟩
      else if !refParams.contains e.root then some ⟨i, .rootNotReference⟩
      else if let some k := (params.find? (·.name == e.root)).bind (fun p => e.unsupplied p.type) then
        some ⟨i, .stepNotSupplied k⟩
      else if let some n := e.misnamed params then some ⟨i, .positionNotU64 n⟩
      else if (row.take i).any (fun o => o.cat == e.cat && o.after refParams e) then some ⟨i, .notCanonical⟩
      else if (params.find? (·.name == e.root)).any (fun p => e.writesOtherMeasure p.type) then
        some ⟨i, .measureNotWritable⟩
      else if (row.take i).any (fun o => o.cat == e.cat && o.root == e.root && o.steps == e.steps) then
        some ⟨i, .repeated⟩
      else none
  let covers : List Eff1Fail := idx.filterMap fun (i : Nat) =>
    (idx.find? fun (j : Nat) => j != i && (match (row[i]? : Option Entry), (row[j]? : Option Entry) with
      | some e, some o => e.coveredBy o && o != e
      | _, _ => false)).map fun j => ⟨i, .covered j⟩
  let missing : List Eff1Fail := idx.filterMap fun (i : Nat) =>
    ((row[i]? : Option Entry).bind (missingLength row)).map fun k => ⟨i, .lengthMissing k⟩
  (fails ++ covers ++ missing).head?

-- spec EFF-2 eecb334e8b6a26fc
-- spec EFF-2 4640612369e2eed7
/-- The steps of a resolved place down to its nearest statically nameable
enclosing path: a position whose value is not a value parameter of the
callable, a dynamic element or range, or an unknown descendant
(`RStep.below`), ends the path before it, so no row writes a wildcard. -/
def staticPrefix (valueParams : List String) : List RStep → List RStep
  | [] => []
  | s :: rest =>
    if !s.isBelow && s.names.all valueParams.contains then s :: staticPrefix valueParams rest else []

-- spec EFF-2 08916e7f501d7fe3
-- spec EFF-2 dbc11c3de54c5bef
-- spec EFF-2 3477a431176da9dd
/-- What an access contributes to its function's row, after ordinary place
resolution [REF-1]: an access rooted in a formal contributes the most precise
static path for its resolved place, so a reference parameter's access names
the path the reference names; an access rooted in the activation's own
storage, also through a local reference or after a transfer into a binding or
a field, or in a constant, contributes nothing. No effect root follows an
owned value, and framing an access out of the row removes neither it nor its
footprint, which the machine still makes. -/
def project (valueParams : List String) (a : PathAccess) : Option PathAccess :=
  match a.path.root with
  | .refParam r => some { a with path := { root := .refParam r, steps := staticPrefix valueParams a.path.steps } }
  | _ => none

-- spec EFF-5 da3cafe29efe97fa
-- spec EFF-2 64dc28044f2138c6
/-- A position name of the callee's row takes the value its own argument
supplies, evaluated once at the call; the substitution reads no callee body
and keeps no ancestry of owned results or exclusive referents. -/
def substName {T K : Type} (callee : Boundary T K) (args : List CallArg) (n : String) : String :=
  match callee.params.findIdx? (·.name == n) with
  | some i =>
    match (args[i]? : Option CallArg) with
    | some (.byValue _ _ _ v) => v
    | _ => n
  | none => n

/-- A step with its position names substituted. -/
def substStep {T K : Type} (callee : Boundary T K) (args : List CallArg) : RStep → RStep
  | .index p => .index (substName callee args p)
  | .range lo hi => .range (substName callee args lo) (substName callee args hi)
  | .page p => .page (substName callee args p)
  | s => s

/-- One effect of a call: the argument that supplies it, the access, and,
for an effect of the callee's row, the declared steps it was substituted
from. -/
structure CallEffect where
  arg : Nat
  access : PathAccess
  declared : Option (List RStep)
  deriving DecidableEq, Repr

/-- A covering effect must belong to the same operand even when two
operands happen to be the same place. A write must cover a write. -/
def StateProof.SuppliedComparison.covers (actual formal : CallEffect) : Bool :=
  actual.arg == formal.arg && (!actual.access.write || formal.access.write) &&
    actual.access.path.root == formal.access.path.root &&
    formal.access.path.steps.isPrefixOf actual.access.path.steps

-- spec EFF-2 621860c43ebc51b0
/-- The substituted row: each entry rooted at reference parameter `i` takes
each path of actual argument `i`'s path set and appends its suffix, its
position names substituted. -/
def Boundary.substRow {T K : Type} (callee : Boundary T K) (args : List CallArg) : List CallEffect :=
  callee.row.flatMap fun e =>
    match callee.params.findIdx? (·.name == e.root) with
    | none => []
    | some i =>
      match (args[i]? : Option CallArg) with
      | some (.ref paths) => paths.map fun p =>
          ({ arg := i, declared := some e.steps,
             access := { write := e.cat == .writes,
                         path := { p with steps := p.steps ++ e.steps.map (substStep callee args) } } }
            : CallEffect)
      | _ => []

-- spec EFF-5 c56b0b0ee2ed0a73
/-- A by-value argument's effects: the consumption of its place for a move,
or a read of it for a copy, and a read of every place its offset atoms
read. -/
def byValueEffects (args : List CallArg) : List CallEffect :=
  (List.range args.length).flatMap fun (i : Nat) =>
    match (args[i]? : Option CallArg) with
    | some (.byValue move place offsets _) =>
      (place.toList.map fun p =>
          ({ arg := i, declared := none, access := { write := move, path := p } } : CallEffect)) ++
        offsets.map fun p =>
          ({ arg := i, declared := none, access := { write := false, path := p } } : CallEffect)
    | _ => []

-- spec EFF-5 ce4b6a75f9217937
-- spec HOST-3 d4e97d498f4fa4f8
/-- The accesses from the callee's substituted row and evaluation of its
by-value arguments. The call comparison also includes borrowed arguments'
offset and endpoint reads in `callOperandCheck`. The substituted row comes
from the callee's boundary alone. -/
def callAccesses {T K : Type} (callee : Boundary T K) (args : List CallArg) : List CallEffect :=
  callee.substRow args ++ byValueEffects args

/-- Restore an entry name only in a position, never in a field or holder. -/
def RStep.entryStep (names : List (String × String)) (s : RStep) : RStep :=
  let entry := fun x => (names.lookup x).getD x
  match s with
  | .index x => .index (entry x)
  | .page x => .page (entry x)
  | .range x y => .range (entry x) (entry y)
  | _ => s

/-- Project each access after substitution. The node retains the distinct
capture names of its actual paths, including both writes of an exchange. -/
def BodyView.rowSteps {T : Type} (b : BodyView T) (i : Nat) (a : PathAccess) : List RStep :=
  a.path.steps.map (RStep.entryStep ((b.aliases.lookup i).getD []))

def BodyView.rowAccess {T : Type} (b : BodyView T) (i : Nat) (a : PathAccess) : PathAccess :=
  { a with path := { a.path with steps := b.rowSteps i a } }

-- spec EFF-2 63119f52bd545da6
-- spec EFF-2 0eac5bd4aa99d21f
-- spec EFF-2 a4b698333e79bb4d
-- spec EFF-2 3381aea9fc547a8b
-- spec EFF-5 e254623853d6e6b8
/-- What a body exhibits: the union over every node of the structural graph,
reachable or not and in an uninhabited instance too, of what it contributes
by the construct table's Declared effect cells (`BodyView.contributes`, which
gives nothing for erased definitions, contracts, proofs and a counted loop's
compiler-owned captures), and at a call of the callee's accesses with the
actual arguments substituted, a call through a function parameter or a named
member with the instantiated formal's written row. Each is projected
(`project`). -/
def exhibited {T K : Type} (prog : Prog T K) (self : Boundary T K) (b : BodyView T) : List PathAccess :=
  (List.range b.nodes.length).flatMap fun (i : Nat) =>
    let own := b.contributes i
    let calls : List PathAccess := match b.node i with
      | .call site _ | .tail site _ =>
        (match boundaryOf prog site.callee with
         | some callee => (callAccesses callee site.args).map (·.access)
         | none => [])
      | _ => []
    (own ++ calls).filterMap fun a => project self.valueParams (b.rowAccess i a)

-- spec EFF-2 9c0798f3faa92051
/-- Whether an access exhibits an entry: a write at or below a write entry's
path, or a read or a write at or below a read entry's path. -/
def Entry.exhibitedBy (e : Entry) (a : PathAccess) : Bool :=
  a.path.root == .refParam e.root && e.steps.isPrefixOf a.path.steps &&
    (e.cat == .reads || a.write)

/-- Which direction of EFF-2 fails. -/
inductive Eff2Fail where
  /-- An exhibited access no entry states. -/
  | undeclared (a : PathAccess)
  /-- A declared entry no access exhibits: redundant [DIAG-1], repaired by
  deleting it from the row and from the row of the declaration that
  corresponds to the definition [DIAG-5, MOD-7]. -/
  | unexhibited (e : Entry)
  deriving DecidableEq, Repr

-- spec EFF-2 97c2e04309305b18
-- spec EFF-2 fd443eb7d95d05a3
-- spec EFF-2 d1739f715578e723
/-- EFF-2's judgment: every access the body exhibits lies under a declared
entry, and every declared entry is exhibited, so a body that exhibits
nothing has the empty row, erased contracts or not. -/
def eff2Check {T K : Type} (prog : Prog T K) (self : Boundary T K) (b : BodyView T) :
    Option Eff2Fail :=
  let ex := exhibited prog self b
  match ex.find? (fun a => !self.row.any (·.states a)) with
  | some a => some (.undeclared a)
  | none =>
    match self.row.find? (fun e => !ex.any e.exhibitedBy) with
    | some e => some (.unexhibited e)
    | none => none

end Kernel
