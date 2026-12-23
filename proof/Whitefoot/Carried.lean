import Whitefoot.RelMeaning
import Whitefoot.PropertyTable

/-!
# The invariants a type carries (part L11)

INV-2's carried set, read on part L7's relation language. Part L7 leaves two
fields of `RelSetting` to this part, `Carried` and `carries`, which REL-3's
type invariant row reads at a function boundary (`invariantPositions` in
`Contract.lean`); `CarryInputs.setting` fills them with `Lifted` and
`carried`, so the list L7 reads is the one INV-2 computes.

What INV-2 reads beyond L7's setting is collected in `CarryInputs`: the
owned-part steps of a type, which part L3's Parts cell gives (`stepsOf`), the
invariants a type declares, the program's type instances, and the subscripts
a value holds. `research/investigations/spec-redesign/LEAN-L11.md` names the
part that fills each.

A carried invariant has two meanings. `Lifted.holdsAt` is the instance at
one tuple of subscript values, the form the derivation and a named
certificate step read; `Lifted.holds` takes every tuple. `walkHolds` takes
only the tuples whose subscripts a value holds, or a range reference's
referent, and `decideWalk` decides it in time linear in the value;
`LiftMeansParts` states that the two agree.
-/

namespace Kernel

/-- One owned-part step below a place of a type [OWN-15]: a field owned, and
the content `inner` of a cell; a payload field owned, of one variant; an
element owned, selected by an integer offset. A map's entry is an owned part
too, but its subscript takes a key, so no path of an invariant follows it.
Each step carries the part's type. -/
inductive PartStep (Ty : Type) where
  | field (f : String) (ty : Ty)
  | payload (v f : String) (ty : Ty)
  | index (ty : Ty)

namespace PartStep

variable {Ty : Type}

/-- The type of the part the step reaches. -/
def ty : PartStep Ty → Ty
  | .field _ t => t
  | .payload _ _ t => t
  | .index t => t

/-- Whether the step is a subscript. -/
def isIndex : PartStep Ty → Bool
  | .index _ => true
  | _ => false

end PartStep

/-- The number of subscripts on a path of steps, each step with its place
among its type's steps. -/
def subscriptsOf {Ty : Type} (path : List (Nat × PartStep Ty)) : Nat :=
  (path.filter (·.2.isIndex)).length

namespace TypeInvariant

/-- The binder a type invariant names its value by. -/
def binder : TypeInvariant → String
  | .rel _ b _ => b
  | .range b _ => b

/-- The invariant's name. -/
def name : TypeInvariant → String
  | .rel n _ _ => n
  | .range _ c => c.name

/-- What the invariant states of its binder. -/
def stated : TypeInvariant → Stated
  | .rel _ _ r => .rel r
  | .range _ c => .range c

/-- The number of the invariant's own bound variables: a range clause's, and
none for a relation. -/
def ownBinders : TypeInvariant → Nat
  | .rel .. => 0
  | .range _ c => c.binders.length

end TypeInvariant

-- spec INV-2 50369f2c3deef6a6
/-- What INV-2 reads beyond part L7's setting. -/
structure CarryInputs (base : RelSetting) where
  /-- The owned-part steps one step below a place of a type, in the
  declaration order of its fields, of its variants and then their payload
  fields, or its one element or content step, as TYPE-12's Parts cell gives
  them [OWN-15], but no step to a map's entry, whose subscript takes a key.
  Part L3 gives it as `stepsOf`. -/
  steps : base.Ty → List (PartStep base.Ty)
  /-- The invariants a type declares, in declaration order, each formed at
  the type's instance after substitution, so that a type with type
  parameters carries at each instance the invariants formed at it [REL-3,
  FN-2]. `CarryInputs.ofDeclared` gives it from a program's declarations
  (`DeclaredInvariants.lean`). -/
  declares : base.Ty → List TypeInvariant
  /-- The program's type instances, which are finite [FN-6] (part L3). -/
  instances : List base.Ty
  /-- The subscripts whose slot holds a part in a value of the type, which
  TYPE-12's slot map and measures give (parts L3 and L4); `SlotsPresent`
  states what it lists. -/
  present : base.Ty → Owned → List Int
  /-- Whether a type is a run of elements. A run is the referent of a range
  reference, whose elements are no owned part of the reference (TYPE-12's
  `elements reached`), and it is also what a segment offset of a `Segments`
  selects. Its steps are read only below that `Segments`, so at a position it
  carries nothing (`carriedAtPosition`). -/
  isRun : base.Ty → Bool := fun _ => false

/-- An invariant a type carries: an invariant `inv` declared by the type
`owner` of an owned part, lifted to the path that reaches that part, each
step with its place among its type's steps. `rank` is `inv`'s place among
the invariants `owner` declares. The empty path is the invariant the type
declares itself. -/
structure Lifted (Ty : Type) where
  path : List (Nat × PartStep Ty)
  owner : Ty
  rank : Nat
  inv : TypeInvariant

/-- Names for the bound variables a path's subscripts add: `n` names spelled
`#k`, which no written name has, none of them in `avoid`. They are the same
first names for every `n`, so a longer path extends a shorter one's. -/
def subscriptNames (avoid : List String) (n : Nat) : List String :=
  (((List.range (n + avoid.length)).map fun k => s!"#{k}").filter fun x => !avoid.contains x).take n

/-- The read a path of steps makes from a term: a field, a payload or a
subscript by the next name of `ns`, which a frame binds to the subscript's
value. -/
def pathTerm {Ty : Type} : Term → List String → List (PartStep Ty) → Term
  | t, _, [] => t
  | t, ns, .field f _ :: rest => pathTerm (.field t f) ns rest
  | t, ns, .payload v f _ :: rest => pathTerm (.payload t v f) ns rest
  | t, x :: ns, .index _ :: rest => pathTerm (.index t (.name x)) ns rest
  | t, [], .index _ :: rest => pathTerm t [] rest

/-- The frame with each name of the list bound to its integer, in order. -/
def RelFrame.bindAll {σ : RelSetting} (f : RelFrame σ) (xs : List (String × Int)) : RelFrame σ :=
  xs.foldl (fun (g : RelFrame σ) (p : String × Int) => g.bind p.1 p.2) f

namespace Lifted

variable {Ty : Type}

/-- The number of subscripts on the invariant's path, the bound variables it
adds. -/
def subscripts (c : Lifted Ty) : Nat := subscriptsOf c.path

/-- The steps of the path. -/
def steps (c : Lifted Ty) : List (PartStep Ty) := c.path.map (·.2)

/-- The places of the path's steps, which order paths of one length. -/
def places (c : Lifted Ty) : List Nat := c.path.map (·.1)

/-- The names the path's subscripts take below the carrying term `t`. -/
def names (c : Lifted Ty) (t : Term) : List String := subscriptNames t.names c.subscripts

/-- The read of the part from the carrying term `t`. -/
def partTerm (c : Lifted Ty) (t : Term) : Term := pathTerm t (c.names t) c.steps

/-- The declared invariant over the part: its binder replaced by the read of
the part, its own bound variables renamed apart from that read. -/
def stated (c : Lifted Ty) (t : Term) : Stated :=
  c.inv.stated.substMany [(c.inv.binder, c.partTerm t)]

-- spec INV-2 275ea6c6ca384f18
/-- The carried invariant's instance over the carrying term `t` at one tuple
of values of its path's subscripts, in order. At the empty path it is the
declared invariant itself. On a longer path it holds wherever the read of
the part is not defined, that is where the value does not hold the variant
of a payload selection on the path or a subscript selects no slot [REL-4],
and elsewhere it is the declared invariant over the part. A subscript's
values outside its type select no slot, so taking every integer states the
same as taking the values of its type. -/
def holdsAt (σ : RelSetting) (f : RelFrame σ) (t : Term) (c : Lifted σ.Ty) (subs : List Int) : Prop :=
  let f' := f.bindAll ((c.names t).zip subs)
  (c.path ≠ [] → Term.definedIn σ f' (c.partTerm t) = true) → Holds σ f' (c.stated t)

/-- The same, decided: the declared invariant's own ranges read the part, so
this enumerates only them. -/
def decideAt (σ : RelSetting) (f : RelFrame σ) (t : Term) (c : Lifted σ.Ty) (subs : List Int) : Bool :=
  let f' := f.bindAll ((c.names t).zip subs)
  !(c.path.isEmpty || Term.definedIn σ f' (c.partTerm t)) || decideStated σ f' (c.stated t)

/-- The carried invariant holds over `t`: at every tuple of its subscripts'
values. -/
def holds (σ : RelSetting) (f : RelFrame σ) (t : Term) (c : Lifted σ.Ty) : Prop :=
  ∀ subs : List Int, subs.length = c.subscripts → holdsAt σ f t c subs

end Lifted

/-- The subscripts a subscript step visits below a read's cursor of type
`ty`: each value `present` lists for the value the cursor reads, or, through
a range reference, each offset of its referent, whose elements a subscript
selects in logical order [REF-4]. An offset whose element the store does not
hold is visited too; the instance holds there, as it does wherever the read
of the part is not defined. -/
def subscriptsAt (σ : RelSetting) (present : σ.Ty → Owned → List Int) : Cursor → σ.Ty → List Int
  | .through _ h, _ =>
    match derefStep h .len with
    | some (.inr n) => (List.range n).map Int.ofNat
    | _ => []
  | c, ty =>
    match c.value? with
    | some w => present ty w
    | none => []

/-- The tuples of subscript values a value holds along a path from the read
`p`: a payload selection continues only where the value holds its variant,
and a subscript takes each value `subscriptsAt` gives for the read it
selects in, bound to the next name of `ns`. -/
def tuplesAlong (σ : RelSetting) (present : σ.Ty → Owned → List Int) :
    RelFrame σ → Term → List String → List (PartStep σ.Ty) → List (List Int)
  | _, _, _, [] => [[]]
  | f, p, ns, .field fl _ :: rest => tuplesAlong σ present f (.field p fl) ns rest
  | f, p, ns, .payload v fl _ :: rest =>
    if Term.definedIn σ f (.payload p v fl) then tuplesAlong σ present f (.payload p v fl) ns rest
    else []
  | f, p, x :: ns, .index _ :: rest =>
    match readAt σ f false p with
    | some (cur, ty, _) =>
      (subscriptsAt σ present cur ty).flatMap fun z =>
        (tuplesAlong σ present (f.bind x z) (.index p (.name x)) ns rest).map (z :: ·)
    | none => []
  | _, _, [], .index _ :: _ => []

/-- The tuples of subscript values at which the walk of a carried invariant
over `t` visits a part. -/
def presentTuples (σ : RelSetting) (present : σ.Ty → Owned → List Int) (f : RelFrame σ)
    (t : Term) (c : Lifted σ.Ty) : List (List Int) :=
  tuplesAlong σ present f t (c.names t) c.steps

/-- The walk's meaning of a carried invariant over `t`: its instance at each
part the value holds along the path. -/
def walkHolds (σ : RelSetting) (present : σ.Ty → Owned → List Int) (f : RelFrame σ)
    (t : Term) (c : Lifted σ.Ty) : Prop :=
  ∀ s ∈ presentTuples σ present f t c, Lifted.holdsAt σ f t c s

/-- The walk, decided, in time linear in the value. -/
def decideWalk (σ : RelSetting) (present : σ.Ty → Owned → List Int) (f : RelFrame σ)
    (t : Term) (c : Lifted σ.Ty) : Bool :=
  (presentTuples σ present f t c).all fun s => Lifted.decideAt σ f t c s

/-- A path being built: its steps, the types on it from the carrying type
on, and the type it reaches. -/
structure CarryPath (Ty : Type) where
  path : List (Nat × PartStep Ty)
  tys : List Ty
  last : Ty

/-- Every path one step longer than one of `rs`, in order: a step stops
before a part whose type is already on the path, and a path takes no third
subscript, below which no invariant is lifted. Paths of one length come out
in the declaration order of their steps. -/
def nextLevel (base : RelSetting) (inp : CarryInputs base) (rs : List (CarryPath base.Ty)) :
    List (CarryPath base.Ty) :=
  rs.flatMap fun r =>
    (inp.steps r.last).zipIdx.filterMap fun (s, k) =>
      if r.tys.any (fun u => base.sameTy s.ty u) then none
      else if s.isIndex && decide (2 ≤ subscriptsOf r.path) then none
      else some ({ path := r.path ++ [(k, s)], tys := r.tys ++ [s.ty], last := s.ty } : CarryPath base.Ty)

/-- The paths of `n` lengths from `rs` on, a shorter path first. -/
def reachLevels (base : RelSetting) (inp : CarryInputs base) :
    Nat → List (CarryPath base.Ty) → List (CarryPath base.Ty)
  | 0, _ => []
  | n + 1, rs => rs ++ reachLevels base inp n (nextLevel base inp rs)

/-- The invariants the part a path reaches declares, lifted to the path, in
their declaring type's order, where their own bound variables and the
path's subscripts number at most two. -/
def liftedAt (base : RelSetting) (inp : CarryInputs base) (r : CarryPath base.Ty) :
    List (Lifted base.Ty) :=
  (inp.declares r.last).zipIdx.filterMap fun (i, k) =>
    if i.ownBinders + subscriptsOf r.path ≤ 2 then
      some ({ path := r.path, owner := r.last, rank := k, inv := i } : Lifted base.Ty)
    else none

-- spec INV-2 fb84de6fec053b40
-- spec INV-2 b64b5f9acabd9a41
-- spec INV-2 cb55fb86c960de60
/-- The invariants a type carries, in the carried set's order: by path, a
shorter path first and paths of one length in the declaration order of their
steps, and within one path in the declaring type's order. A path stops
before a part whose type is already on it, the types compared as instances
(`sameTy`), and an invariant is lifted only where its own bound variables and
the path's subscripts number at most two. A path without repeated types
visits each type instance at most once, so the program's instances bound the
lengths the levels need. -/
def carried (base : RelSetting) (inp : CarryInputs base) (T : base.Ty) : List (Lifted base.Ty) :=
  let root : CarryPath base.Ty := { path := [], tys := [T], last := T }
  (reachLevels base inp (inp.instances.length + 1) [root]).flatMap (liftedAt base inp)

/-- The invariants the type at a position carries: its carried set, and none
where the type is the run a range reference names, which owns no element. -/
def carriedAtPosition (base : RelSetting) (inp : CarryInputs base) (T : base.Ty) :
    List (Lifted base.Ty) :=
  if inp.isRun T then [] else carried base inp T

-- spec INV-2 0b4a968527141eca
/-- Part L7's setting with the carried set filled in: `Carried` is `Lifted`
and `carries` is `carriedAtPosition`, so REL-3's type invariant row owes and gives
each carried invariant as it does one the type declares. -/
def CarryInputs.setting {base : RelSetting} (inp : CarryInputs base) : RelSetting :=
  { base with Carried := Lifted base.Ty, carries := carriedAtPosition base inp }

/-- A path INV-2 lets a type reach: from the type itself, one owned-part step
at a time, never to a part whose type is already on the path. -/
inductive PathReaches (base : RelSetting) (inp : CarryInputs base) (T : base.Ty) :
    List (Nat × PartStep base.Ty) → List base.Ty → base.Ty → Prop
  | root : PathReaches base inp T [] [T] T
  | step {p : List (Nat × PartStep base.Ty)} {tys : List base.Ty} {U : base.Ty} {k : Nat}
      {s : PartStep base.Ty} :
      PathReaches base inp T p tys U → (inp.steps U)[k]? = some s →
      (∀ u ∈ tys, base.sameTy s.ty u = false) →
      PathReaches base inp T (p ++ [(k, s)]) (tys ++ [s.ty]) s.ty

/-- INV-2's sentence: a type carries each invariant that the type of a part
it reaches declares, lifted to the path, where the invariant's own bound
variables and the path's subscripts number at most two. -/
inductive Carries (base : RelSetting) (inp : CarryInputs base) (T : base.Ty) :
    Lifted base.Ty → Prop
  | lifted {p : List (Nat × PartStep base.Ty)} {tys : List base.Ty} {U : base.Ty} {k : Nat}
      {i : TypeInvariant} :
      PathReaches base inp T p tys U → (inp.declares U)[k]? = some i →
      i.ownBinders + subscriptsOf p ≤ 2 →
      Carries base inp T { path := p, owner := U, rank := k, inv := i }

/-- The carried set's order: a shorter path first, paths of one length by
their steps' places, and within one path by the declaring type's order. -/
def carriedBefore {Ty : Type} (a b : Lifted Ty) : Prop :=
  a.path.length < b.path.length ∨
    (a.path.length = b.path.length ∧
      (a.places < b.places ∨ (a.places = b.places ∧ a.rank < b.rank)))

/-- The program's instances are closed under owned-part steps, and every
type is the same type as itself. -/
def Closed (base : RelSetting) (inp : CarryInputs base) : Prop :=
  (∀ T ∈ inp.instances, ∀ s ∈ inp.steps T, s.ty ∈ inp.instances) ∧ ∀ T, base.sameTy T T = true

/-- `present` lists exactly the subscripts whose slot, by TYPE-12's slot
map, holds a part of the value. -/
def SlotsPresent (base : RelSetting) (inp : CarryInputs base) : Prop :=
  ∀ ty w z, z ∈ inp.present ty w ↔ ∃ k, base.slot ty w z = some k ∧ (w.at? (base.slotPath ty k)).isSome = true

/-- The names a path's subscripts take below `t`, as a carried invariant on
that path names them. -/
def pathNames {Ty : Type} (t : Term) (p : List (Nat × PartStep Ty)) : List String :=
  subscriptNames t.names (subscriptsOf p)

/-! ## The steps part L3's Parts cell gives -/

/-- The owned-part steps of an L3 type that a path of an invariant follows
[INV-2], in declaration order, as its Parts cell gives them [OWN-15]: a
struct's fields and an enum's payload fields read at the type's arguments,
the element of a storage shape, and the content `inner` of a cell. Where the
type's subscript takes a segment offset, the step selects a segment, the run
of its elements, and that run's own step an element, so an element is two
index steps below. A map's entry has no step: its subscript takes a key, no
integer offset. A segment is `Ty.run false`, which is also the referent of a
`&[T]`; `carriedAtPosition` keeps that referent from carrying what a segment
does. `StepsOfAreOwnedParts` states how their types follow from
`ownedStepTys`'s, so the cell is stated once. -/
def stepsOf (inv : Inventory) (t : Ty) : List (PartStep Ty) :=
  match t with
  | .named _ ts cs fs =>
    match (rowOf inv t).parts with
    | .fieldsOwned | .payloadFieldsOwned =>
      match inv.declOf t with
      | some decl =>
        decl.fields.map (fun f => PartStep.field f.name (f.ty.subst ts cs fs)) ++
          decl.variants.flatMap fun v =>
            v.fields.map fun f => PartStep.payload v.name f.name (f.ty.subst ts cs fs)
      | none => []
    | .elementsOwned =>
      (ts.take 1).map fun e =>
        PartStep.index (if (rowOf inv t).subscript.contains .segmentOffset then Ty.run false e else e)
    | .contentOwned => (ts.take 1).map (PartStep.field "inner")
    | _ => []
  | .run false e => [PartStep.index e]
  | _ => []

/-- Whether a type is a run of elements (`CarryInputs.isRun`). -/
def Ty.isRun : Ty → Bool
  | .run .. => true
  | _ => false

end Kernel
