module

public import Whitefoot.References

/-!
# The derived release (STOR-3)

Which bindings an edge leaving scopes releases, in which order, and the walk
by which the release of a value of a type ends the handles it holds. The
machine carries the walk with each release it owes (`Pending.release`), and
the code a construct row produces carries the releases of each edge that
leaves a scope (`Control.scopeExit`), so the machine releases exactly where
and in the order these say.
-/

@[expose] public section


namespace Kernel

variable {Ty : Type} [DecidableEq Ty]

-- spec STOR-3 af4c5d84bbeedb51
-- spec STOR-3 23314ad5ed997657
-- spec STOR-3 dee45fdeda2c6593
-- spec STOR-3 31f9e0268faa8117
-- spec STOR-3 e128bc0bce065bf5
-- spec LIV-1 b006e4516d86ff13
-- spec LIV-1 1ea3c178512a006d
-- spec PROV-6 f79159d0554d8069
/-- The releases an edge that leaves scopes carries, derived from the checked
program and fixed by it: the scopes are listed innermost first, and each
own-mode binding live on the edge takes its derived release, innermost scope
first and in reverse of the listed order within a scope; a dead binding takes
none. A body read off the derivation tree lists one scope for each binding,
the last declared first (`releaseParam`), and one written by hand may list a
block's bindings as one scope in declaration order. Both give the releases in
reverse declaration order. Liveness agrees at every
join, so whether a release runs is no runtime state. The edges are the
structural graph's: a guaranteed self-tail transfer's edge is the scope exit
its node holds after capturing its arguments, so its releases run before the
transfer [FN-10]; an edge that leaves one entered body of a counted loop holds
the body's scope exit before the hidden counted update, and the header's
false edge holds none; host termination for unavailable resources is no edge
and carries none [SCOPE-3]. The state of a shared object and the value of a
frozen object belong to no binding: their release is the one their end of
life owes, by the walk their creation gave (`Control.create`). -/
def edgeReleases (b : Body Ty) (st : AState Ty) (scopes : List (List String)) : List (String × Ty) :=
  scopes.flatMap fun sc =>
    sc.reverse.filterMap fun x =>
      match b.decl? x with
      | some (t, .own) => if st.live.contains x then some (x, t) else none
      | _ => none

/-- The handles of parts in order, each walked at its type. -/
def walkParts (walk : Ty → Owned → List ObjId) (tys : List Ty) (ps : Parts) : List ObjId :=
  (List.range tys.length).flatMap fun i =>
    match ps.get? i, tys[i]? with
    | some (some w), some u => walk u w
    | _, _ => []

-- spec PRE-1 55d6688b3ba9e87f
/-- Walk the value of each `Some` entry once, one after another in the order
that is an input of the execution. No order of the keys and no scan position
fixes it. -/
def Sparse.walk (order : EntryOrder) (visit : Owned → List ObjId) (s : Sparse) : List ObjId :=
  (order.arrange (s.cells 0)).flatMap fun c =>
    match c.2 with
    | .nil => []
    | _ => visit (.agg false 1 c.2)

-- spec STOR-3 d8db2d81a33da410
-- spec STOR-3 6f9399a8ee8c6304
-- spec STOR-3 9ce3a15e7a0554d6
-- spec OWN-15 2f5c611e69e2dbfc
/-- The derived release's walk of a value of type `t`, as the order in which
it ends the handles the value holds: one walk over the value's owned parts,
the fields of a struct in declaration order, the payload fields of an enum's
active variant selected by its discriminant, and a storage's initialized
slots, or every slot of a type with no window or of a run of segments
(`filledEnd`), in ascending logical index order, and the value of each entry
of a map in the order its declaration states (`Sparse.walk`), each part
released before the value that holds it. The walk never enters the object a handle names: a handle's release is its own row's action,
the end of that handle. A full storage needs no emptiness premise. The fuel
is the value's size, which every step down consumes. -/
def walkF (tc : TypeCells Ty) : Nat → Ty → Owned → List ObjId
  | 0, _, _ => []
  | n + 1, t, v =>
    match v with
    | .handle o => [o]
    | .agg _ tag ps =>
      match tc.elem t with
      | some e =>
        match ps with
        | .full .unit (.full (.int 64 false _) (.full .unit (.full (.keyed s) (.full (.keyed _) .nil)))) =>
          Sparse.walk tc.entryOrder (walkF tc n e) s
        | .full (.int _ _ len) (.full (.int _ _ cap) (.full (.int _ _ head) (.full (.agg _ _ slots) _))) =>
          let sub := tc.subscript t
          (offsets 0 (filledEnd tc t len.toNat cap.toNat)).flatMap fun i =>
            match slots.get? (sub.slot head.toNat cap.toNat i) with
            | some (some w) => walkF tc n e w
            | _ => []
        | _ => []
      | none =>
        match tc.variants t with
        | [] => walkParts (walkF tc n) (tc.fields t) ps
        | vs => walkParts (walkF tc n) ((vs[tag]?).getD []) ps
    | _ => []

/-- The walk of the derived release of a value of type `t`. -/
def releaseWalk (tc : TypeCells Ty) (t : Ty) (v : Owned) : List ObjId :=
  walkF tc (v.size + 1) t v

/-- The release of a call's result, in the representation `packResults`
gives for a single value or for a list of ordinals [FN-1, WAIT-3]. -/
def resultListWalk (tc : TypeCells Ty) (types : List Ty) (v : Owned) : List ObjId :=
  match types, v with
  | [t], v => releaseWalk tc t v
  | ts, .agg _ _ ps => walkParts (releaseWalk tc) ts ps
  | _, _ => []

-- spec STOR-3 ed2fea8a6bceb48e
/-- The types a compile-time judgment of the derived release reads, each
once: the owned-part types reachable from `todo`, with the set already read,
so that a type that is one of its own proper owned parts, which makes the
walk's depth a runtime quantity, is read once and the traversal of a cyclic
type description ends. -/
def typeTraversal (tc : TypeCells Ty) : Nat → List Ty → List Ty → List Ty
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, t :: rest, seen =>
    if seen.contains t then typeTraversal tc n rest seen
    else typeTraversal tc n (rest ++ ownedPartTypes tc t) (seen ++ [t])

/-- The steps the traversal from `t` needs over a finite description `univ`
closed under owned parts: each type is read once and pushes its owned parts. -/
def traversalFuel (tc : TypeCells Ty) (univ : List Ty) : Nat :=
  univ.length + (univ.map fun u => (ownedPartTypes tc u).length).foldl (· + ·) 0 + 1

-- spec STOR-3 fc2c847b1a6eea62
-- spec STOR-3 85007c098fe49c61
/-- Whether the derived release of a type does work: the type itself or a
part its values can hold has a release action. The traversal omits an
element where a value cannot hold one [TYPE-12]. The action is the type's
row's cell, so no declaration, annotation, contract or binding attaches a
finalizer or any other user-defined action to a release, and a successful
assignment derives no release beyond its old value's own [WIN-4]. -/
def releaseDoesWork (tc : TypeCells Ty) (univ : List Ty) (t : Ty) : Bool :=
  let releaseCells := { tc with elem := fun u => if tc.canHoldElements u then tc.elem u else none }
  (typeTraversal releaseCells (traversalFuel releaseCells univ) [t] []).any tc.releaseAction

end Kernel
