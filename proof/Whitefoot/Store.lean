module

public import Whitefoot.Value
public import Whitefoot.ElementKeys

/-!
# Roots, places, the store and accesses (EXEC-2, EXEC-3)

A place is a root and a path. The store maps each root to what it holds, and
a place under a root to the part of that value its path selects. An access is
a read, a write or a consumption of one place.
-/

@[expose] public section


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
end Place

/-- The places one cell of an overlap site stands for: the place it names, or,
with `elements`, the elements below it that it takes [WAIT-2]. -/
structure CellPlaces extends Place where
  elements : Option Elements := none

instance : Coe Place CellPlaces := ⟨fun p => { toPlace := p }⟩

namespace CellPlaces

/-- One place the cell stands for, with the path below a member's copy at which
the copy holds that place's value: the copy itself for a cell that is one
place, and the payload of the entry with the element's key for a family. -/
def Part (c : CellPlaces) (q : Place) (sub : Path) : Prop :=
  match c.elements with
  | none => q = c.toPlace ∧ sub = []
  | some e => ∃ n, e.takes n = true ∧ q = ⟨c.root, c.path ++ e.path n⟩ ∧ sub = [n, 0]

/-- The places a cell stands for have the root of the place it names. -/
theorem Part.root {c : CellPlaces} {q : Place} {sub : Path} (h : c.Part q sub) : q.root = c.root := by
  unfold Part at h
  split at h
  · rw [h.1]
  · obtain ⟨_, _, rfl, _⟩ := h
    rfl

/-- For a place the cell covers, the path below a copy at which the copy holds
that place's value. -/
def below (c : CellPlaces) (p : Place) : Option Path :=
  if c.toPlace.covers p then
    match c.elements with
    | none => some (p.path.drop c.path.length)
    | some e => (e.slot (p.path.drop c.path.length)).map fun x => x.1 :: 0 :: x.2
  else none

/-- Whether a place is one the cell stands for or lies under one. -/
def covers (c : CellPlaces) (p : Place) : Bool := (c.below p).isSome

/-- `below` finds the one place of the cell that covers `p`. -/
theorem below_iff (c : CellPlaces) (p : Place) (l : Path) :
    c.below p = some l ↔ ∃ q sub, c.Part q sub ∧ q.covers p = true ∧ l = sub ++ p.path.drop q.path.length := by
  obtain ⟨⟨r, base⟩, elements⟩ := c
  obtain ⟨r', path⟩ := p
  unfold below Part
  cases elements with
  | none =>
    constructor
    · intro h
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      exact ⟨_, _, ⟨rfl, rfl⟩, h.1, h.2.symm⟩
    · rintro ⟨q, sub, ⟨rfl, rfl⟩, h, rfl⟩
      simp only [h, ↓reduceIte, List.nil_append]
  | some e =>
    constructor
    · intro h
      simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨cover, n, rest, slot, rfl⟩ := h
      obtain ⟨takes, eq⟩ := (e.slot_iff _ _ _).mp slot
      simp only [Place.covers, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at cover
      obtain ⟨rfl, tail, rfl⟩ := cover
      rw [List.drop_left] at eq
      subst eq
      refine ⟨_, _, ⟨n, takes, rfl, rfl⟩, ?_, ?_⟩
      · simp only [Place.covers, beq_self_eq_true, Bool.true_and, List.isPrefixOf_iff_prefix]
        exact ⟨rest, by rw [List.append_assoc]⟩
      · show _ = [n, 0] ++ _
        rw [← List.append_assoc, List.drop_left]
        rfl
    · rintro ⟨q, sub, ⟨n, takes, rfl, rfl⟩, h, rfl⟩
      simp only [Place.covers, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at h
      obtain ⟨rfl, tail, rfl⟩ := h
      have cover : Place.covers ⟨r', base⟩ ⟨r', base ++ (e.path n ++ tail)⟩ = true := by
        simp only [Place.covers, beq_self_eq_true, Bool.true_and, List.isPrefixOf_iff_prefix]
        exact ⟨_, rfl⟩
      have slot : e.slot (e.path n ++ tail) = some (n, tail) := (e.slot_iff _ _ _).mpr ⟨takes, rfl⟩
      simp only [List.append_assoc, cover, ↓reduceIte, List.drop_left, slot, Option.map_some]
      rw [← List.append_assoc, List.drop_left]
      rfl

theorem covers_iff (c : CellPlaces) (p : Place) :
    c.covers p = true ↔ ∃ q sub, c.Part q sub ∧ q.covers p = true := by
  unfold covers
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨l, h⟩
    obtain ⟨q, sub, part, cover, _⟩ := (c.below_iff p l).mp h
    exact ⟨q, sub, part, cover⟩
  · rintro ⟨q, sub, part, cover⟩
    exact ⟨_, (c.below_iff p _).mpr ⟨q, sub, part, cover, rfl⟩⟩

/-- The place whose value a copy of the cell holds at a path: the path back on
the cell, or on the element whose entry it reaches. -/
def above (c : CellPlaces) (l : Path) : Place :=
  match c.elements with
  | none => ⟨c.root, c.path ++ l⟩
  | some e =>
    match l with
    | n :: _ :: rest => ⟨c.root, c.path ++ e.path n ++ rest⟩
    | _ => c.toPlace

/-- At a path under a part's copy, `above` gives the same suffix on the part. -/
theorem Part.above {c : CellPlaces} {q : Place} {sub : Path} (h : c.Part q sub) (rest : Path) :
    c.above (sub ++ rest) = ⟨q.root, q.path ++ rest⟩ := by
  unfold Part at h
  unfold CellPlaces.above
  split at h
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · obtain ⟨n, _, rfl, rfl⟩ := h
    rfl

/-- `above` leads back from the place in a copy that `below` finds. -/
theorem above_below {c : CellPlaces} {p : Place} {l : Path} (h : c.below p = some l) : c.above l = p := by
  obtain ⟨q, sub, part, cover, rfl⟩ := (c.below_iff p l).mp h
  rw [part.above]
  simp only [Place.covers, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at cover
  obtain ⟨root, tail, path⟩ := cover
  obtain ⟨r, l⟩ := p
  dsimp only at root path ⊢
  rw [← root, ← path, List.drop_left]

/-- The path into a copy tells the part. -/
theorem Part.same {c : CellPlaces} {q q' : Place} {sub sub' : Path} (h : c.Part q sub) (h' : c.Part q' sub')
    {l l' : Path} (pre : sub ++ l <+: sub' ++ l') : q = q' ∧ sub = sub' := by
  unfold Part at h h'
  split at h
  · rename_i one
    rw [one] at h'
    exact ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩
  · rename_i e many
    rw [many] at h'
    obtain ⟨n, _, rfl, rfl⟩ := h
    obtain ⟨n', _, rfl, rfl⟩ := h'
    obtain ⟨_, eq⟩ := pre
    obtain rfl := (List.cons.inj eq).1
    exact ⟨rfl, rfl⟩

/-- Whether a place is one the cell stands for. -/
def isPart (c : CellPlaces) (q : Place) : Bool :=
  match c.elements with
  | none => q == c.toPlace
  | some _ =>
    match c.below q with
    | some [_, _] => true
    | _ => false

theorem isPart_part {c : CellPlaces} {q : Place} (h : c.isPart q = true) : ∃ sub, c.Part q sub := by
  unfold isPart at h
  split at h
  · rename_i one
    refine ⟨[], ?_⟩
    unfold Part
    rw [one]
    exact ⟨beq_iff_eq.mp h, rfl⟩
  · rename_i e many
    split at h
    · rename_i n i eq
      obtain ⟨q', sub, part, cover, list⟩ := (c.below_iff q _).mp eq
      have shape := part
      unfold Part at shape
      rw [many] at shape
      obtain ⟨n', _, _, rfl⟩ := shape
      have rest : q.path.drop q'.path.length = [] := (List.cons.inj (List.cons.inj list).2).2.symm
      simp only [Place.covers, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at cover
      obtain ⟨root, tail, path⟩ := cover
      rw [← path, List.drop_left] at rest
      rw [rest, List.append_nil] at path
      obtain ⟨r, l⟩ := q
      obtain ⟨r', l'⟩ := q'
      dsimp only at root path
      subst root path
      exact ⟨_, part⟩
    · cases h

/-- A place covered by one part's place has the suffix below it. -/
theorem below_part {c : CellPlaces} {q p : Place} {sub : Path} (h : c.Part q sub) (cover : q.covers p = true) :
    c.below p = some (sub ++ p.path.drop q.path.length) :=
  (c.below_iff p _).mpr ⟨q, sub, h, cover, rfl⟩

/-- Below one cell, one place covers another where its path into the copy
covers the other's. -/
theorem below_covers {c : CellPlaces} {p q : Place} {l l' : Path} (h : c.below p = some l)
    (h' : c.below q = some l') (pre : l <+: l') : p.covers q = true := by
  obtain ⟨a, sub, part, cover, rfl⟩ := (c.below_iff p l).mp h
  obtain ⟨a', sub', part', cover', rfl⟩ := (c.below_iff q l').mp h'
  obtain ⟨rfl, rfl⟩ := part.same part' pre
  simp only [Place.covers, Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix] at cover cover' ⊢
  obtain ⟨root, tail, eq⟩ := cover
  obtain ⟨root', tail', eq'⟩ := cover'
  refine ⟨root'.trans root.symm, ?_⟩
  have rest := (List.prefix_append_right_inj sub).mp pre
  rw [← eq, ← eq'] at rest ⊢
  rw [List.drop_left, List.drop_left] at rest
  exact (List.prefix_append_right_inj _).mpr rest

/-- Two parts of one cell whose places are one another's are the same part. -/
theorem Part.unique {c : CellPlaces} {q q' : Place} {sub sub' : Path} (h : c.Part q sub) (h' : c.Part q' sub')
    {p : Place} (cover : q.covers p = true) (cover' : q'.covers p = true) : q = q' ∧ sub = sub' := by
  have a := below_part h cover
  rw [below_part h' cover'] at a
  exact h.same h' (l := p.path.drop q.path.length) (l' := p.path.drop q'.path.length)
    ⟨[], by rw [List.append_nil]; exact (Option.some.inj a).symm⟩

/-- A cell that is one place covers what the place covers. -/
@[simp] theorem covers_place (q p : Place) : (CellPlaces.covers { toPlace := q } p) = q.covers p := by
  simp only [covers, below]
  cases h : q.covers p <;> simp

@[simp] theorem part_place (q p : Place) (sub : Path) :
    CellPlaces.Part { toPlace := q } p sub ↔ p = q ∧ sub = [] := Iff.rfl

end CellPlaces

namespace Place

-- spec WAIT-2 b9f9ca221f21ee68
/-- The place an access of an overlapped member reaches: under a place the
first cell of `redirect` that covers it stands for, the same suffix where that
cell's copy, a binding of the member's own, holds that place's value; any
other place itself. -/
def redirectBy (redirect : List (CellPlaces × Place)) (p : Place) : Place :=
  match redirect.find? (fun (c, _) => c.covers p) with
  | some (c, copy) => ⟨copy.root, copy.path ++ (c.below p).getD []⟩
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
  /-- Absolute lower endpoint, absent for a selection by keys. -/
  start : Option Nat
  deriving DecidableEq, Repr

def RunBase.keyed (b : RunBase) : Bool := b.start.isNone

/-- A re-slice retains its position even if it captures no slots. -/
def RunBase.advance (b : RunBase) (lo : Nat) : RunBase :=
  { b with start := b.start.map (· + lo) }

@[simp] theorem RunBase.advance_keyed (b : RunBase) (lo : Nat) :
    (b.advance lo).keyed = b.keyed := by
  simp [advance, keyed]

instance : Coe RunBase Place := ⟨RunBase.toPlace⟩

/-- The base of a run of consecutive elements. -/
def Place.run (p : Place) : RunBase := ⟨p, some 0⟩

/-- The base of entries selected by their keys. -/
def Place.keyedBase (p : Place) : RunBase := ⟨p, none⟩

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
  /-- On a window slot consumption, only these waiting holders defer
  the loss of the exact slot until their own call returns. -/
  deferred : List Root := []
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

/-- Whether a place holds an owned value, and not a reference or nothing. -/
def ownsValue (s : Store) (p : Place) : Bool :=
  match s.get? p with
  | some (.owned _) => true
  | _ => false

/-- Whether a reference can be formed to a place [REF-1]: it exists and its
root holds an owned value, complete or not. A place below its root exists only
where the root holds one, so this asks more than `placeExists` of a whole root
alone. -/
def borrowedThere (s : Store) (p : Place) : Bool :=
  s.placeExists p && s.ownsValue ⟨p.root, []⟩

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

namespace Kernel

section

/-- A return writes an owned value. Even for a nested target, the
binding that changes therefore holds an owned value afterwards. -/
theorem resultRoot {u v : Store} {d : Place} {w : Owned}
    (put : u.put d (some (.owned w)) = some v) :
    ∃ z, v = u.setRoot d.root (some (.owned z)) := by
  simp only [Store.put] at put
  split at put
  · exact ⟨w, (Option.some.inj put).symm⟩
  · split at put
    all_goals first
      | (cases put; done)
      | (obtain ⟨z, _, eq⟩ := Option.map_eq_some_iff.mp put; exact ⟨z, eq.symm⟩)

end

end Kernel
