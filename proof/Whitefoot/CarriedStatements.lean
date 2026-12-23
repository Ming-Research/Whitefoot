import Whitefoot.CarriedLimit

/-!
# The statements of part L11

Each statement is a closed `Prop` listed in `theorems.txt`; the proofs are in
`CarriedProofs.lean`, and those of the limit on carried invariants in
`CarriedLimitProofs.lean`.
-/

namespace Kernel

/-- Over a program whose instances are closed under owned-part steps, the
computed list is exactly INV-2's carried set, each member once: the bound on
the levels never cuts a path. -/
def CarriedEnumerates : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (T : base.Ty),
    Closed base inp → T ∈ inp.instances →
      (∀ c, c ∈ carried base inp T ↔ Carries base inp T c) ∧ (carried base inp T).Nodup

/-- The computed list is in the carried set's order. -/
def CarriedOrdered : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (T : base.Ty),
    (carried base inp T).Pairwise carriedBefore

/-- Where `present` lists exactly the subscripts whose slot holds a part, a
carried invariant holds over a read of a value at every tuple of its
subscripts' values exactly when it holds at the tuples the walk visits. -/
def LiftMeansParts : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (f : RelFrame inp.setting) (t : Term)
    (T : base.Ty) (c : Lifted base.Ty),
    SlotsPresent base inp → c ∈ carried base inp T →
    (∃ cur e, readAt inp.setting f false t = some (cur, T, e)) →
    (Lifted.holds inp.setting f t c ↔ walkHolds inp.setting inp.present f t c)

/-- A value holds every invariant its type carries when the part it holds at
one path and one tuple of that path's subscripts holds every invariant the
part's type carries, and every other carried instance, at a path that does
not extend that one or at a tuple that does not extend that tuple, holds.
The frame is the one after a value is stored at that part, so a payload
selection on the path is read from the new outer value. -/
def StoredPartKeepsCarried : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (f : RelFrame inp.setting) (t : Term)
    (T U : base.Ty) (p : List (Nat × PartStep base.Ty)) (tys : List base.Ty) (s : List Int),
    PathReaches base inp T p tys U → s.length = subscriptsOf p →
    Term.definedIn inp.setting (f.bindAll ((pathNames t p).zip s))
        (pathTerm t (pathNames t p) (p.map (·.2))) = true →
    (∀ c' ∈ carried base inp U,
      Lifted.holds inp.setting (f.bindAll ((pathNames t p).zip s))
        (pathTerm t (pathNames t p) (p.map (·.2))) c') →
    (∀ c ∈ carried base inp T, ∀ subs : List Int, subs.length = c.subscripts →
      ¬ ((p.map (·.1)).IsPrefix c.places ∧ s.IsPrefix subs) →
      Lifted.holdsAt inp.setting f t c subs) →
    ∀ c ∈ carried base inp T, Lifted.holds inp.setting f t c

/-- The types the steps of an L3 type reach, from those its Parts cell gives:
the same in order, but a segment of the element type where the type's
subscript takes a segment offset, and none where it takes a key. -/
def followedStepTys (inv : Inventory) (t : Ty) : List Ty :=
  match (rowOf inv t).parts with
  | .elementsOwned =>
    if (rowOf inv t).subscript.contains .segmentOffset then (ownedStepTys inv t).map (Ty.run false)
    else ownedStepTys inv t
  | .entriesOwned => []
  | _ => ownedStepTys inv t

/-- The steps `stepsOf` gives a nominal L3 type reach the types its Parts
cell gives (`followedStepTys`), in order; the one step of a segment, a run
of elements side by side, reaches its element; and no other type has a step,
the run of pages a `&Run<T>` names among them. -/
def StepsOfAreOwnedParts : Prop :=
  ∀ (inv : Inventory) (t : Ty), (stepsOf inv t).map PartStep.ty =
    match t with
    | .named .. => followedStepTys inv t
    | .run false e => [e]
    | _ => []

/-! ## The limit on carried invariants

The limit (`WithinCarryLimit`) is defined on `carried`, the types' steps and
reachability. These statements say that the graph and the procedure of
`CarriedLimit.lean` compute it, and bound their work. They take a program's
type instances as a finite list closed under steps, as `CarriedEnumerates`
does; that a program has one is FN-6's, and `InstancesFinite` and
`PartTypesFinite` state it for part L3's types. -/

/-- Types the setting takes for one type are one, as part L3's are. -/
def SameTypes (base : RelSetting) : Prop := ∀ a b, base.sameTy a b = true → a = b

/-- Where a setting's steps are those `stepsOf` gives part L3's types, a step
INV-2 stops because its part's type is already on the path leads to a nominal
type, or to a run whose element type is on the path too. Every type a path
leaves is one of these. INV-2 stops at a repeated nominal type, and this
model at every repeated type (`nextLevel`): below a run met twice the one
step reaches that element type again, which is on the path, and a run
declares nothing, so both stops carry the same invariants. -/
def RepeatedPartsAreNominal : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (inv : Inventory) (ty : base.Ty → Ty),
    SameTypes base →
    (∀ U, (inp.steps U).map (fun s => ty s.ty) = (stepsOf inv (ty U)).map PartStep.ty) →
    ∀ (T : base.Ty) (p : List (Nat × PartStep base.Ty)) (tys : List base.Ty) (U : base.Ty)
      (k : Nat) (s : PartStep base.Ty) (u : base.Ty),
      PathReaches base inp T p tys U → (inp.steps U)[k]? = some s → u ∈ tys →
        base.sameTy s.ty u = true →
          (∃ d ts cs fs, ty s.ty = .named d ts cs fs) ∨ ∃ b e, ty s.ty = .run b e ∧ ∃ w ∈ tys, ty w = e

namespace CarryLimit

/-- `q` is `p` with steps added, each to a node not yet on the path and
within the subscripts left. -/
inductive Grows {Ty : Type} (g : CarryGraph Ty) (p : Prefix Ty) : Prefix Ty → Prop
  | refl : Grows g p p
  | take {q : Prefix Ty} {s : GStep Ty} : Grows g p q → s ∈ g.stepsAt q.last →
      s.cost ≤ q.left → s.to ∉ q.last :: q.before → Grows g p (q.take s)

/-- A chain of structs `f 0` to `f n`. `f 0` declares one invariant with no
bound variable of its own, and its parts have no parts and declare nothing.
Each other struct has two fields, both a box of the struct below it, and the
box `b k` holds `f k`. -/
structure IsFork (base : RelSetting) (inp : CarryInputs base) (f b : Nat → base.Ty) (n : Nat) :
    Prop where
  leaf : ∀ s ∈ inp.steps (f 0), inp.steps s.ty = [] ∧ inp.declares s.ty = []
  declared : ∃ i, inp.declares (f 0) = [i] ∧ i.ownBinders = 0
  fields : ∀ k < n, inp.steps (f (k + 1)) = [.field "left" (b k), .field "right" (b k)]
  box : ∀ k < n, inp.steps (b k) = [.field "inner" (f k)]
  bare : ∀ k < n, inp.declares (f (k + 1)) = [] ∧ inp.declares (b k) = []
  structs : ∀ j ≤ n, ∀ k ≤ n, f j = f k → j = k
  boxes : ∀ j < n, ∀ k < n, b j = b k → j = k
  apart : ∀ j ≤ n, ∀ k < n, f j ≠ b k

end CarryLimit

open CarryLimit

/-- The graph's nodes are the types the root leads to, each once, with their
steps and declared invariants in order, and it counts the ways of each
declared invariant as the rule does. A cycle of types is a cycle of the
graph. -/
def CarryGraphRepresents : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (T : base.Ty),
    SameTypes base → Closed base inp → T ∈ inp.instances →
      Represents base inp T (carryGraph inp T) ∧
        ∀ (v : Nat) (n : GNode base.Ty) (d : GDecl), (carryGraph inp T).nodes[v]? = some n →
          Ways base inp T n.ty (waysC (carryGraph inp T) v d).val

/-- Below a path the root lets grow, a step is kept exactly when `T` carries
an invariant whose path goes on through it. The completion of a path kept is
such an invariant, no other has a shorter path, and the distance kept with
the path is that path's length beyond it. -/
def CompletionExact : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (T : base.Ty),
    SameTypes base → Closed base inp → T ∈ inp.instances →
      ∀ p, Grows (carryGraph inp T) (rootPrefix base.Ty) p →
        (∀ s ∈ (carryGraph inp T).stepsAt p.last,
          (∃ q ∈ (kidsC (carryGraph inp T) p).val, q.2 = p.take s) ↔
            ∃ c, Carries base inp T c ∧ (p.take s).rpath.reverse <+: c.path) ∧
        ∀ q ∈ (kidsC (carryGraph inp T) p).val,
          ∃ h, (completeC (carryGraph inp T) q.1 q.2).val = some h ∧
            Carries base inp T h.lifted ∧ q.2.rpath.reverse <+: h.lifted.path ∧
            h.lifted.path.length = q.2.rpath.length + q.1 ∧
            ∀ c, Carries base inp T c → q.2.rpath.reverse <+: c.path →
              h.lifted.path.length ≤ c.path.length

/-- The pruned walk of the graph gives the carried set as `carried` does, the
same items in the same order. -/
def PrunedListSame : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (T : base.Ty),
    SameTypes base → Closed base inp → T ∈ inp.instances →
      (carriedC (carryGraph inp T)).val = carried base inp T

/-- The procedure accepts exactly the types within the limit. A refusal
returns the item the rule names, the ways of that item's invariant, and one
more path of that invariant than its allowance, all different. -/
def CarryLimitDecides : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (T : base.Ty),
    SameTypes base → Closed base inp → T ∈ inp.instances →
      ((decideCarryLimit inp T).val = none ↔ WithinCarryLimit base inp T) ∧
        ∀ r, (decideCarryLimit inp T).val = some r →
          CarryExcess base inp T r.item ∧ Ways base inp T r.item.owner r.ways ∧
          r.paths.length = carryFactor * r.ways + 1 ∧ r.paths.Nodup ∧
          ∀ c ∈ r.paths, c ∈ carriedPaths base inp T r.item.owner r.item.rank

/-- Every counter is within a polynomial of the types, steps and declared
invariants of the root's graph: for building the graph, for the decision,
whichever way it goes, and for listing the carried set, whose bound also
counts its members. A type within the limit has at most
`carryFactor * e * d` members with a nonempty path and `d` without. -/
def CarryWorkBounded : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (T : base.Ty),
    SameTypes base → Closed base inp → T ∈ inp.instances →
      ∀ (n e d : Nat), n = (carryGraph inp T).size → e = (carryGraph inp T).stepCount →
        d = (carryGraph inp T).declCount → ∀ k,
          (carryGraphC inp T).cost.get k ≤ buildBound n e d ∧
          (carryLimitC (carryGraph inp T)).cost.get k ≤ decideBound n e d ∧
          (decideCarryLimit inp T).cost.get k ≤ buildBound n e d + decideBound n e d ∧
          (carriedC (carryGraph inp T)).cost.get k ≤
            listBound n e d (carried base inp T).length ∧
          (WithinCarryLimit base inp T → (carriedC (carryGraph inp T)).cost.get k ≤
            listBound n e d (carryFactor * e * d + d))

/-- The number of invariants a type carries on nonempty paths. -/
def carriedBelow (base : RelSetting) (inp : CarryInputs base) (T : base.Ty) : Nat :=
  ((carried base inp T).filter fun c => !c.path.isEmpty).length

/-- A type within the limit carries at most `carryFactor * e * d` invariants
on nonempty paths, for the `e` steps and `d` declared invariants of its
graph. Over the positions of a program that are within the limit, the sum is
at most a product of three numbers of the program: `positions` bounds how
many there are, `steps` the steps and `decls` the declared invariants of all
its type instances. The three stay premises: the limit on generic expansion
(#1094) bounds the instances one module's input generates, and no bound holds
for a program whose levels lie in the bodies of different modules. -/
def CarryLimitTotal : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base), SameTypes base → Closed base inp →
    (∀ T ∈ inp.instances, WithinCarryLimit base inp T → carriedBelow base inp T ≤
      carryFactor * (carryGraph inp T).stepCount * (carryGraph inp T).declCount) ∧
    ∀ (at_ : List base.Ty) (positions steps decls : Nat),
      (∀ T ∈ at_, T ∈ inp.instances ∧ WithinCarryLimit base inp T) →
      at_.length ≤ positions →
      (inp.instances.map fun U => (inp.steps U).length).sum ≤ steps →
      (inp.instances.map fun U => (inp.declares U).length).sum ≤ decls →
      (at_.map (carriedBelow base inp)).sum ≤ positions * (carryFactor * steps * decls)

/-- A chain of `n` structs with two boxed fields each carries the invariant
at its end on `2 ^ n` paths, with `3 * n` ways to it. -/
def ForkCarries : Prop :=
  ∀ (base : RelSetting) (inp : CarryInputs base) (f b : Nat → base.Ty) (n : Nat),
    SameTypes base → Closed base inp → f n ∈ inp.instances → IsFork base inp f b n → 1 ≤ n →
      (carriedPaths base inp (f n) (f 0) 0).length = 2 ^ n ∧ Ways base inp (f n) (f 0) (3 * n)

end Kernel
