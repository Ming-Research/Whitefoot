import Whitefoot.Boundary

/-!
# Effect rows and their exactness (EFF-1, EFF-2)

A row's entries are written by EFF-1's productions; each names one path
rooted at a reference parameter, appears once in its category and is covered
by no other entry. A function's row is exact: what its body exhibits, each
access attributed to the most precise static path, is exactly what its
entries state.
-/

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
path has no dereference step. -/
def Entry.spell (e : Entry) : WrittenEntry :=
  { cat := e.cat, base := e.root, suffixes := e.steps.flatMap RStep.spell }

-- spec EFF-1 956fd565ed070f69
/-- A row's canonical order: every read entry before every write entry, each
in written argument order, the order of their roots among the parameters.
A category may appear more than once, and the empty row has the one spelling
`pure`. -/
def EffRow.canonical (params : List String) (row : EffRow) : EffRow :=
  let rank := fun (e : Entry) => params.findIdx (· == e.root)
  let byParam := fun (es : EffRow) => (List.range params.length).flatMap fun (i : Nat) =>
    es.filter fun e => rank e == i
  byParam (row.filter (·.cat == .reads)) ++ byParam (row.filter (·.cat == .writes))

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
  a deferred use that EFF-1 judges by its owner's type (draft line 1038), and
  a path continues only through the steps its type supplies (lines 1723 and
  1724). EFF-1's rejection line names no payload for this condition; the
  model takes the entry as the site. -/
  | stepNotSupplied (step : Nat)
  | repeated
  /-- Covered by the entry of this place in written order, redundant
  [DIAG-1], repaired by deleting the covered entry [DIAG-5]. -/
  | covered (coverer : Nat)
  /-- Not in the canonical order (`EffRow.canonical`), at the first entry in
  written order that differs from the canonical row's entry at that place.
  The rule states the order, and its rejection line names no site or payload
  for this condition; the model takes that entry as the site. -/
  | notCanonical
  deriving DecidableEq, Repr

-- spec EFF-1 c064af8242a7634f
-- spec EFF-1 c62f9ec3e293f0b9
-- spec EFF-1 bf5827a91430360b
-- spec EFF-1 cdb402c72c2051b8
/-- An EFF-1 rejection, at the entry of this place in written order. -/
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

-- spec EFF-1 faadb09654cc7c89
/-- EFF-1's judgment of a row over the callable's parameters `params`: each
entry names a path rooted at a reference parameter of the same callable,
continues only through steps its type supplies (`firstUnsupplied`), appears
once in its category, and is covered by no other entry of the row; the first
entry in written order that fails, with the first covering entry in written
order. A row whose entries meet these four conditions is then judged by its
order: it is the one spelling of its entries, their canonical order
(`Eff1Why.notCanonical`). -/
def eff1Check {T : Type} [TypeSys T] (params : List (BoundaryParam T)) (row : EffRow) : Option Eff1Fail :=
  let refParams := (params.filter fun p => p.mode != .owned).map (·.name)
  let idx := List.range row.length
  let fails : List Eff1Fail := idx.filterMap fun (i : Nat) =>
    match (row[i]? : Option Entry) with
    | none => none
    | some e =>
      if !refParams.contains e.root then some ⟨i, .rootNotReference⟩
      else if let some k := (params.find? (·.name == e.root)).bind (fun p => firstUnsupplied p.type e.steps 0) then
        some ⟨i, .stepNotSupplied k⟩
      else if (idx.filter fun (j : Nat) => decide (j < i) && (row[j]? : Option Entry) == some e).length > 0 then
        some ⟨i, .repeated⟩
      else
        match idx.find? (fun (j : Nat) => j != i && (match (row[j]? : Option Entry) with
            | some o => e.coveredBy o && o != e
            | none => false)) with
        | some j => some ⟨i, .covered j⟩
        | none => none
  match fails.head? with
  | some x => some x
  | none =>
    let canon := EffRow.canonical refParams row
    (idx.find? fun (i : Nat) => (row[i]? : Option Entry) != (canon[i]? : Option Entry)).map
      fun i => ⟨i, .notCanonical⟩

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

-- spec EFF-5 c1d53201f566c710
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

-- spec EFF-5 513e76fa71da0baf
-- spec HOST-3 e0085fa41c854d7e
/-- A call's accesses: exactly its substituted row's reads and writes and
each by-value argument's consumption or read. Its definition, a Whitefoot
body or one the build supplies, a host function's among them, adds none and
is never read: the callee is read through its boundary alone. -/
def callAccesses {T K : Type} (callee : Boundary T K) (args : List CallArg) : List CallEffect :=
  callee.substRow args ++ byValueEffects args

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
    (own ++ calls).filterMap (project self.valueParams)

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
