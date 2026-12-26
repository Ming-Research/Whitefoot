import Whitefoot.Start
import Whitefoot.Realizes
import Whitefoot.CopyNames

/-!
# The types of what the entry receives (PROG-3)

The implementation passes values of the declared types, as every caller does,
and prepares each object as its creation would. `StartTyped` says so of one
start under one typing of the caller's bindings and of the objects, over the
cells chapter 7 reads.
-/

namespace Kernel

/-- The payloads a map's entries store, in key order. -/
def Sparse.payloads : Sparse → List Parts
  | .nil _ => []
  | .cell _ ps rest => ps :: rest.payloads

section
variable {Ty : Type}

/-- Whether an aggregate node is one of type `t`: the type has a value, the
node's tag is 0 but in an enum, and it is an allocation exactly where the
type's own release frees one [STOR-3]. A window or an array is a node of the
aggregate or of the cell that holds it, and the model gives the pages of paged
storage no node. -/
def nodeOfType (tc : TypeCells Ty) (t : Ty) (heap : Bool) (tag : Nat) : Bool :=
  heap == (tc.releaseAction t && ((tc.elem t).isNone || tc.keyed t)) &&
    (tag == 0 || !(tc.variants t).isEmpty) && !tc.noValue t

/-- Whether a window of type `t` can start at `head`: below the capacity in a
ring that has one, and at 0 where the subscript reads no head [WIN-1]. -/
def headOfType (tc : TypeCells Ty) (t : Ty) (cap head : Owned) : Bool :=
  match cap, head with
  | .int _ _ c, .int _ _ h => if (tc.subscript t).reads then c == 0 || decide (h < c) else h == 0
  | _, _ => false

/-- Whether a storage of type `t` has the capacity its type gives it, where
that is a constant. A type with no window stores its `len` as its `cap`
(`afterSlots`), so the same word is an array's constant length [TYPE-12]. -/
def sizeOfType (tc : TypeCells Ty) (t : Ty) (cap : Owned) : Bool :=
  match tc.size t, cap with
  | none, _ => true
  | some n, .int _ _ c => c == Int.ofNat n
  | some _, _ => false

/-- Whether the words after the elements of `v`, a run of `len` segments and
`cap` elements of type `t`, are its boundaries [OP-13]: one more than the
segments, from 0 to the number of elements, each segment's extent the two
boundaries around it. Any other list leaves a segment below `len` that no
step selects, or that is not what its boundaries say. -/
def boundariesOfType (tc : TypeCells Ty) (t : Ty) (v len cap : Owned) (bounds : Parts) : Bool :=
  match len, cap, L3.wordsOf bounds with
  | .int _ _ n, .int _ _ c, some bs =>
    bs.length == n.toNat + 1 && bs.head? == some 0 && bs.getLast? == some c.toNat &&
      (bs.zip bs.tail).zipIdx.all fun x =>
        decide (x.1.1 ≤ x.1.2) && tc.segmentExtent t v x.2 == some x.1
  | _, _, _ => false

/-- The parts of a value of type `t` that have no parts of their own, each
with its type: a scalar or a handle, reached through the fields of a struct,
the payload of an enum's variant, and the slots or entries of a storage, and
each number a storage or a key set keeps beside its elements, which is a
descriptor word (`TypeCells.word`): a window's length, capacity and head, the
boundaries of a run of segments, and a map's capacity. A part that has no such
shape, or whose node, head, constant size or boundaries are not of its type,
is listed as it is, so that a judgment of the list judges the whole value. The fuel is the value's size,
which every step down consumes. -/
def leavesF (tc : TypeCells Ty) : Nat → Ty → Owned → List (Ty × Owned)
  | 0, t, v => [(t, v)]
  | n + 1, t, v =>
    let words := fun (ps : List Owned) => ps.map fun w => (tc.word, w)
    match v with
    | .agg heap tag ps =>
      if !nodeOfType tc t heap tag then [(t, v)] else
      match tc.elem t with
      | some e =>
        match ps with
        | .full _ (.full cap (.full _ (.full (.keyed s) _))) =>
          words [cap] ++ s.payloads.flatMap fun p => leavesF tc n e (.agg false 1 p)
        | .full len (.full cap (.full head (.full (.agg false 0 slots) rest))) =>
          let bounds := match rest with
            | .full (.agg false 0 bs) _ =>
              if boundariesOfType tc t v len cap bs then words (bs.toList.filterMap id) else [(t, v)]
            | .nil => []
            | _ => [(t, v)]
          if !(headOfType tc t cap head && sizeOfType tc t cap) then [(t, v)] else
          words [len, cap, head] ++ bounds ++ slots.toList.flatMap fun
            | some w => leavesF tc n e w
            | none => []
        | _ => [(t, v)]
      | none =>
        if tc.keySet t && (tc.fields t).isEmpty then
          match ps with
          | .full len (.full bytes (.full cap _)) => words [len, bytes, cap]
          | _ => [(t, v)]
        else
        let ts := match tc.variants t with
          | [] => tc.fields t
          | vs => (vs[tag]?).getD []
        (ts.zip ps.toList).flatMap fun
          | (f, some w) => leavesF tc n f w
          | _ => []
    | _ => [(t, v)]

variable [DecidableEq Ty]

/-- Whether a part without parts is of its type: a scalar is a value of it
(`TypeCells.scalar`), and a handle names an object of the start of the kind
and the type its own type names [SHARE-1], where object `i` holds a value of
type `objectTy i`. -/
def startLeaf (tc : TypeCells Ty) (objects : List StartObject) (objectTy : Nat → Ty) (t : Ty) (v : Owned) : Bool :=
  match v with
  | .handle o =>
    match objects[o.2]? with
    | some x =>
      match x.kind with
      | .shared => decide (tc.state t = some (objectTy o.2))
      | k => decide (tc.content t = some (k, objectTy o.2))
    | none => false
  | .agg .. => false
  | .keyed _ => false
  | _ => tc.scalar t v

/-- Whether a value the entry receives is a value of type `t`: it fits the type
(`fitsTy`), and each part the fit leaves open is of its own type (`leavesF`,
`startLeaf`). The fit asks nothing of the object a handle names, takes a
struct's allocation for an inline node, and compares no capacity with a
constant one and no boundaries with the elements. -/
def startValue (tc : TypeCells Ty) (objects : List StartObject) (objectTy : Nat → Ty) (t : Ty) (v : Owned) : Bool :=
  fitsTy tc t v && (leavesF tc (v.size + 1) t v).all fun x => startLeaf tc objects objectTy x.1 x.2

/-- The type of a root that exists before the entry starts, but a named
constant's, which no start holds. -/
def startRootTy (callerTy : String → Ty) (objectTy : Nat → Ty) : Root → Option Ty
  | .binding _ x => some (callerTy x)
  | .frozen o => some (objectTy o.2)
  | _ => none

/-- Whether what the start passes the reference parameter `x`, of type `t`, of
the entry's body `b` is a reference to a place of that type [TYPE-8], to a
descriptor word where the row does not write through `x` [TYPE-2], or to
elements of a storage of the parameter's element type, read from the types of
the roots of the start (`argPlaced`, as for any argument), and whether each
place it depends on is a key set's [PRE-1]. A place under a named constant is
not typed here: the start does not hold the constant's value. -/
def startSelects (tc : TypeCells Ty) (start : EntryStart) (callerTy : String → Ty) (objectTy : Nat → Ty)
    (b : Body Ty) (x : String) (t : Ty) (h : Held) : Bool :=
  let store : Store := { roots := start.roots }
  let rootTy := startRootTy callerTy objectTy
  (h.sel?.any fun z =>
    match (match z with | .one q => q.root | .elems q _ => q.root) with
    | .constant _ => true
    | _ => argPlaced tc store rootTy b x t z) &&
    h.selectors.all fun q => (RowEdit.addressTy tc store rootTy q).any tc.keySet

/-- What the implementation passes the entry, whose body is `entry`, is of
its types [PROG-3], where the caller's binding `x` is of type `callerTy x`
and object `i` holds a value of type `objectTy i`: each object's value is of
its type and its walk is that type's derived walk [STOR-3], each binding of
the caller holds a value of its type under a name the machine gives no
binding of its own and no member's copy or temporary (`OpenName`), which the
implementation is free to choose, since no rule observes it, each value parameter's argument is of the parameter's
type, and each reference parameter's selects what a call may pass it
(`startSelects`). -/
structure StartTyped (tc : TypeCells Ty) (entry : Option (Body Ty)) (start : EntryStart)
    (callerTy : String → Ty) (objectTy : Nat → Ty) : Prop where
  objects : ∀ (i : Nat) (x : StartObject), start.objects[i]? = some x →
    startValue tc start.objects objectTy (objectTy i) x.value = true ∧ x.walk = releaseWalk tc (objectTy i)
  caller : ∀ (x : String) (v : Owned), (x, v) ∈ start.caller →
    startValue tc start.objects objectTy (callerTy x) v = true ∧ machineName x = false ∧ OpenName x
  args : ∀ b, entry = some b → ∀ (x : String) (t : Ty), (x, t, BindMode.own) ∈ b.params →
    ∃ v, (x, Held.owned v) ∈ start.args ∧ startValue tc start.objects objectTy t v = true
  refs : ∀ b, entry = some b → ∀ (x : String) (t : Ty), (x, t, BindMode.ref) ∈ b.params →
    ∀ h, (x, h) ∈ start.args → startSelects tc start callerTy objectTy b x t h = true

/-- The caller of a typed start keeps no binding under the name of a member's
copy of a cell or of a temporary. -/
theorem StartTyped.callerPlain {tc : TypeCells Ty} {entry : Option (Body Ty)} {start : EntryStart}
    {callerTy : String → Ty} {objectTy : Nat → Ty} (typed : StartTyped tc entry start callerTy objectTy) :
    start.CallerPlain := by
  intro x mem
  obtain ⟨⟨y, v⟩, held, rfl⟩ := List.mem_map.mp mem
  exact (typed.caller y v held).2.2

/-- The places the `writes` entries of body `b`'s row select through the
arguments of the start, as `writeEntryPlaces` reads them in a store. -/
def startWrites (b : Body Ty) (start : EntryStart) : List Place :=
  b.row.flatMap fun e =>
    if e.cat == .writes then heldRowPlaces e.path (start.args.lookup e.path.param) else []

/-- A handle of object `o` that no write to a place of `written` ends and the
entry does not own: one in a binding of the entry's caller, under none of
those places, or one in the value of a frozen object that such a handle
keeps, since nothing that value holds changes [SHARE-1]. -/
inductive HandleKept (start : EntryStart) (written : List Place) : ObjId → Prop where
  | caller {x : String} {v : Owned} {path : Path} {o : ObjId} : (x, v) ∈ start.caller →
      v.at? path = some (.handle o) → (∀ w ∈ written, w.covers ⟨.binding ([], 0) x, path⟩ = false) →
      HandleKept start written o
  | frozen {i : Nat} {z : StartObject} {o : ObjId} : HandleKept start written ([], i) →
      start.objects[i]? = some z → z.kind = .frozen → o ∈ z.value.handles → HandleKept start written o

/-- Each frozen object that a reference argument reaches keeps the handle its
caller formed the reference through. A reference into a frozen object is
valid only while that handle's place is neither consumed nor overwritten
[REF-2], so the call consumes none of these handles, and the entry writes none
where its row reaches the reference, since the call compared the write with
the reference's path [EFF-5]. -/
def FrozenKept (b : Body Ty) (start : EntryStart) : Prop :=
  ∀ (x : String) (t : Ty) (h : Held), (x, t, BindMode.ref) ∈ b.params → (x, h) ∈ start.args →
    ∀ p : Place, p ∈ h.targets.getD [] ∨ p ∈ h.support.places → ∀ o, p.root = .frozen o →
      HandleKept start (if b.row.any (·.path.param == x) then startWrites b start else []) o

variable {tc : TypeCells Ty} {objects : List StartObject} {objectTy : Nat → Ty} {t : Ty} {v : Owned}

theorem startValue_fits (h : startValue tc objects objectTy t v = true) : fitsTy tc t v = true :=
  (Bool.and_eq_true_iff.mp h).1

theorem startValue_part (h : startValue tc objects objectTy t v = true) {x : Ty × Owned}
    (mem : x ∈ leavesF tc (v.size + 1) t v) : startLeaf tc objects objectTy x.1 x.2 = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 x mem

/-- A handle of a shared object is of a type whose state type is the
object's. -/
theorem startValue_shared {i : Nat} {x : StartObject}
    (h : startValue tc objects objectTy t (.handle ([], i)) = true) (get : objects[i]? = some x)
    (kind : x.kind = .shared) : tc.state t = some (objectTy i) := by
  have here := startValue_part h (x := (t, .handle ([], i))) (by simp [leavesF])
  simpa [startLeaf, get, kind] using here

end

end Kernel
