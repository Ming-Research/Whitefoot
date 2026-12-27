import Whitefoot.Value

/-!
# Roots, places, the store and accesses (EXEC-2, EXEC-3)

A place is a root and a path. The store maps each root to what it holds, and
a place under a root to the part of that value its path selects. An access is
a read, a write or a consumption of one place.
-/

namespace Kernel

-- spec EXEC-2 bdf1cde324dda3f5
/-- A root. A binding belongs to one activation, and each activation has a
new identity (`ActId`), so each activation of a function has new storage for
its bindings; an object's state, a frozen
object's value and a one-word cell's word belong to one object, and each
creation gives a new object (`ObjId`). An allocation is a node of the value
that owns it (`Owned.agg true`), new each time a step builds it. None of these
identities is a value: no `Owned` holds a root. -/
inductive Root where
  | binding (act : ActId) (name : String)
  | state (o : ObjId)
  | constant (name : String)
  | frozen (o : ObjId)
  | word (o : ObjId)
  deriving DecidableEq, Repr

/-- Whether a root is a frozen object's value, which only reads reach after
the object is made [SHARE-1]. -/
def Root.isFrozen : Root → Bool
  | .frozen _ => true
  | _ => false

/-- The three kinds of object [EXEC-2]. -/
inductive ObjKind where
  | shared
  | frozen
  | word
  deriving DecidableEq, Repr

-- spec EXEC-2 7518e7cc373cd67c
/-- The root of an object a handle names (`Owned.handle`): a shared object's
state, a frozen object's value, or a one-word cell's word. -/
def ObjKind.root : ObjKind → ObjId → Root
  | .shared, o => .state o
  | .frozen, o => .frozen o
  | .word, o => .word o

/-- A place: a root and a path into it. -/
structure Place where
  root : Root
  path : Path
  deriving DecidableEq, Repr

namespace Place

/-- The place of a binding's whole value. -/
def binding (act : ActId) (name : String) : Place := ⟨.binding act name, []⟩

/-- Whether `q` is `p` or a place under it. -/
def covers (p q : Place) : Bool :=
  q.root == p.root && p.path.isPrefixOf q.path

-- spec EXEC-3 0c642bdb4b0e443b
/-- Two places overlap when one is the other or under it. Over the concrete
paths of one execution this is the overlap relation [OWN-7], whose judgment
over a program's paths chapter 7 owns and must cover this one. -/
def overlaps (p q : Place) : Bool :=
  p.covers q || q.covers p

/-- Two places overlap outside a frozen object's value. Two handles may name
one frozen object, so paths judged disjoint may meet in its value, which no
step writes [OWN-7, SHARE-1]. -/
def clashes (p q : Place) : Bool :=
  p.overlaps q && !p.root.isFrozen

/-- `q` is `p` or a place under it, outside a frozen object's value. -/
def strikes (p q : Place) : Bool :=
  p.covers q && !p.root.isFrozen

-- spec WAIT-2 b9f9ca221f21ee68
/-- The place an access of an overlapped member reaches: under the first
cell of `redirect` that covers it, the same suffix under that cell's copy, a
binding of the member's own; any other place itself. -/
def redirectBy (redirect : List (Place × Place)) (p : Place) : Place :=
  match redirect.find? (fun (c, _) => c.covers p) with
  | some (c, copy) => ⟨copy.root, copy.path ++ p.path.drop c.path.length⟩
  | none => p

end Place

/-- Whether no place of a list is another's or lies within another. -/
def placesApart : List Place → Bool
  | [] => true
  | p :: ps => ps.all (fun q => !p.overlaps q) && placesApart ps

-- spec REF-4 24d878c64e78a798
/-- The base of selected elements, the place the selecting step applies to, and
whether that step selected entries of a map by their keys. Such entries lie in
no run of storage: a range step selects none of them, and the map keeps their
number (`Layout.lengths`). -/
structure RunBase extends Place where
  keyed : Bool
  deriving DecidableEq, Repr

instance : Coe RunBase Place := ⟨RunBase.toPlace⟩

/-- The base of a run of consecutive elements. -/
def Place.run (p : Place) : RunBase := ⟨p, false⟩

/-- The base of entries selected by their keys. -/
def Place.keyedBase (p : Place) : RunBase := ⟨p, true⟩

-- spec EXEC-2 5c21334b05565431
/-- What a root or an argument holds: an owned value, or, for a reference
variable, the place of its one target, a path [REF-1]; or, for a reference
whose path ends in a range, run or page step [REF-4], that path: its `base`,
the place the step applies to, and the element places the step selects, in
logical order, captured when the reference is formed. Its element `i` is the
place a subscript `r^[i]` selects and its length the reference's one measure
`len`.

Both forms also carry the places of the key sets [PRE-1] and of the handles of
frozen objects [SHARE-1] the reference depends on, its selectors. These are
dependencies of validity, never additional targets. A reference formed at a
written place records, in this order: those of the reference the place starts
from; the handle it crosses, where it enters a frozen object's value from
outside every such value, the first it crosses and the one that lies in none
(a place that starts in such a value, or enters none, adds nothing); and, for
entries of a map, the same two of the key set's own place and then that place.
An argument temporary records what a binding does. -/
inductive Held where
  | owned (v : Owned)
  | ref (p : Place) (selectors : optParam (List Place) [])
  | range (base : RunBase) (elems : List Place) (selectors : optParam (List Place) [])
  deriving DecidableEq

/-- The places a reference selects: its one target, or its elements; `none`
for an owned value. -/
def Held.targets : Held → Option (List Place)
  | .owned _ => none
  | .ref p _ => some [p]
  | .range _ es _ => some es

/-- The base of a range reference, the place its range step applies to;
`none` for a plain reference or an owned value. -/
def Held.base : Held → Option RunBase
  | .range b _ _ => some b
  | _ => none

/-- The place of the base of a range reference. -/
abbrev Held.basePlace (h : Held) : Option Place := h.base.map RunBase.toPlace

def Held.selectors : Held → List Place
  | .owned _ => []
  | .ref _ ks | .range _ _ ks => ks

/-- The paths that support a reference independently of its targets: the base
of a range and the selectors (`Held`). An empty selection retains both the map
and the selecting set. -/
structure RefSupport where
  base : Option RunBase
  selectors : List Place
  deriving DecidableEq, Repr

def Held.support (h : Held) : RefSupport := ⟨h.base, h.selectors⟩

def RefSupport.places (b : RefSupport) : List Place := b.base.toList.map (·.toPlace) ++ b.selectors

-- spec EXEC-3 1799a0a2f8272729
/-- The three kinds of access: a read gives the value a place holds, a write
gives the place a new value, and a consumption takes the value and leaves
the place, and every place under it, holding no value (`Store.put` with
`none`). -/
inductive AccessKind where
  | read
  | write
  | consume
  deriving DecidableEq, Repr

-- spec EXEC-3 757c8f85c4d7533a
/-- One access a step makes, which the row of the step gives (`Row`). The
declared effect, the interference of a call's arguments and the parallel
footprint take it by its kind and by its place's root. `claim` marks a write
of a one-word cell's word by a claim [SHARE-3]. `updateTarget` marks the
consumption of the first argument of an in-place update [OP-12]. -/
structure Access where
  kind : AccessKind
  place : Place
  claim : Bool := false
  updateTarget : Bool := false
  deriving DecidableEq, Repr

namespace Access

/-- Whether the access writes: a write, or a consumption, which counts as a
write of the place and of every place under it [EXEC-3]. -/
def writes (a : Access) : Bool := a.kind != .read

/-- Two accesses overlap when their places do [EXEC-3]. -/
def overlaps (a b : Access) : Bool := a.place.overlaps b.place

/-- Whether the access is a shared effect: a read or a claim of a one-word
cell's word [SHARE-3]. The write that moves a value into the word when the
cell is created, and the consumption that releases it at the end of its life,
are steps of EXEC-2's own and no shared effect. -/
def shared (a : Access) : Bool :=
  match a.place.root with
  | .word _ => a.kind == .read || a.claim
  | _ => false

-- spec EXEC-2 1c7bb2d57269b72a
-- spec SHARE-1 dc9d6fe8647695ac
-- spec SHARE-1 6cfda82d76fa0f5f
-- spec CONST-2 1e1f091c366696a8
/-- Whether the root of the access admits it, for a strand whose executing
atomic statement holds the objects `holding`: a binding of an activation
admits reads, writes and consumptions; a shared object's state admits them
only within an atomic statement on that object; an immutable root, a const
item's among them, admits reads only, so a const item is never moved or set;
and a one-word cell's word admits only its reads and claims. -/
def admitted (a : Access) (holding : List ObjId) : Bool :=
  match a.place.root with
  | .binding _ _ => true
  | .state o => holding.contains o
  | .constant _ => a.kind == .read
  | .frozen _ => a.kind == .read
  | .word _ => a.kind == .read || (a.kind == .write && a.claim)

end Access

-- spec EXEC-2 4bc62beb64966752
/-- The store: what each root holds. A place under a root holds the part of
that value its path selects, or no value. A root that holds nothing has no
entry. -/
structure Store where
  roots : List (Root × Held) := []
  /-- The activations that exist: begun and not ended. -/
  acts : List ActId := []

namespace Store

/-- The frozen objects' values, each with its root. -/
def frozenRoots (s : Store) : List (Root × Held) := s.roots.filter (·.1.isFrozen)

/-- What a root holds. -/
def root? (s : Store) (r : Root) : Option Held :=
  (s.roots.find? (·.1 == r)).map (·.2)

/-- What a place holds, or `none` when it holds no value. -/
def get? (s : Store) (p : Place) : Option Held :=
  match p.path, s.root? p.root with
  | [], h => h
  | path, some (.owned v) => (v.at? path).map Held.owned
  | _, _ => none

/-- Whether a place holds a value. -/
def holds (s : Store) (p : Place) : Bool := (s.get? p).isSome

-- spec EXEC-2 b7bf16909b1a2fd7
/-- Whether a root exists. A binding exists while its activation does, from
the step that begins the activation (`beginActivation`) to the step that ends
it (`dropActivation`): the return of a call, or for the first activation of a
started context or an overlapped member the join that waits for that strand.
Every other root exists throughout. -/
def rootExists (s : Store) : Root → Bool
  | .binding act _ => s.acts.contains act
  | _ => true

/-- Whether a place exists: its root exists, every proper prefix of its path
holds a value, and the last step of its path names a part of the aggregate it
steps into. -/
def placeExists (s : Store) (p : Place) : Bool :=
  s.rootExists p.root &&
  (List.range p.path.length).all (fun n => s.holds ⟨p.root, p.path.take n⟩) &&
    (match p.path.getLast? with
     | none => true
     | some i =>
       match s.get? ⟨p.root, p.path.dropLast⟩ with
       | some (.owned (.agg _ _ ps)) => decide (i < ps.length)
       | some (.owned (.keyed _)) => true
       | _ => false)

/-- The store with a root holding `h`, or nothing. -/
def setRoot (s : Store) (r : Root) (h : Option Held) : Store :=
  let rest := s.roots.filter (·.1 != r)
  match h with
  | some h => { s with roots := (r, h) :: rest }
  | none => { s with roots := rest }

/-- The store with a place holding `w`, or no value; `none` when the place
names no part. A path is held only by a whole root, since no value holds a
reference [EXEC-1]. -/
def put (s : Store) (p : Place) (w : Option Held) : Option Store :=
  match p.path with
  | [] => some (s.setRoot p.root w)
  | path =>
    match s.root? p.root, w with
    | some (.owned v), none => (v.setAt path none).map fun v' => s.setRoot p.root (some (.owned v'))
    | some (.owned v), some (.owned x) =>
      (v.setAt path (some x)).map fun v' => s.setRoot p.root (some (.owned v'))
    | _, _ => none

/-- The store with an activation begun: its bindings exist from here. -/
def beginActivation (s : Store) (act : ActId) : Store :=
  { s with acts := act :: s.acts }

/-- The store with an activation ended: every binding of it is removed and
exists no longer. -/
def dropActivation (s : Store) (act : ActId) : Store :=
  { roots := s.roots.filter fun (r, _) =>
      match r with
      | .binding a _ => a != act
      | _ => true,
    acts := s.acts.filter (· != act) }

/-- The roots of an activation's bindings that hold a value. -/
def activationRoots (s : Store) (act : ActId) : List Root :=
  s.roots.filterMap fun (r, _) =>
    match r with
    | .binding a _ => if a == act then some r else none
    | _ => none

/-- The values of an activation's bindings. -/
def activation (s : Store) (act : ActId) : List Held :=
  s.roots.filterMap fun (r, h) =>
    match r with
    | .binding a _ => if a == act then some h else none
    | _ => none

end Store

end Kernel
