import Whitefoot.Start
import Whitefoot.Realizes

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
  | .nil => []
  | .cell _ ps rest => ps :: rest.payloads

section
variable {Ty : Type}

/-- Whether an aggregate node is one of type `t`: its tag is 0 but in an
enum, and it is an allocation exactly where the type's own release frees one
[STOR-3]. A window or an array is a node of the aggregate or of the cell that
holds it, and the model gives the pages of paged storage no node. -/
def nodeOfType (tc : TypeCells Ty) (t : Ty) (heap : Bool) (tag : Nat) : Bool :=
  heap == (tc.releaseAction t && ((tc.elem t).isNone || tc.keyed t)) &&
    (tag == 0 || !(tc.variants t).isEmpty)

/-- Whether a window of type `t` can start at `head`: below the capacity in a
ring that has one, and at 0 where the subscript reads no head [WIN-1]. -/
def headOfType (tc : TypeCells Ty) (t : Ty) (cap head : Owned) : Bool :=
  match cap, head with
  | .int _ _ c, .int _ _ h => if (tc.subscript t).reads then c == 0 || decide (h < c) else h == 0
  | _, _ => false

/-- The parts of a value of type `t` that have no parts of their own, each
with its type: a scalar or a handle, reached through the fields of a struct,
the payload of an enum's variant, and the slots or entries of a storage, and
each number a storage or a key set keeps beside its elements, which is a
descriptor word (`TypeCells.word`): a window's length, capacity and head, the
boundaries of a run of segments, and a map's capacity. A part that has no such
shape, or whose node or head is not of its type, is listed as it is, so that
a judgment of the list judges the whole value. The fuel is the value's size,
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
            | .full (.agg false 0 bs) _ => words (bs.toList.filterMap id)
            | .nil => []
            | _ => [(t, v)]
          if !headOfType tc t cap head then [(t, v)] else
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

/-- Whether a value the entry receives is a value of type `t`: it has the
type's shape (`fitsTy`), which tells no scalar from another and no allocation
from an inline node, and each of its scalars, descriptor words and handles is
of its own type (`leavesF`, `startLeaf`). -/
def startValue (tc : TypeCells Ty) (objects : List StartObject) (objectTy : Nat → Ty) (t : Ty) (v : Owned) : Bool :=
  fitsTy tc t v && (leavesF tc (v.size + 1) t v).all fun x => startLeaf tc objects objectTy x.1 x.2

/-- What the implementation passes the entry, whose body is `entry`, is of
its types [PROG-3], where the caller's binding `x` is of type `callerTy x`
and object `i` holds a value of type `objectTy i`: each object's value is of
its type and its walk is that type's derived walk [STOR-3], each binding of
the caller holds a value of its type under a name the machine gives no
binding of its own, and each value parameter's argument is of the
parameter's type. -/
structure StartTyped (tc : TypeCells Ty) (entry : Option (Body Ty)) (start : EntryStart)
    (callerTy : String → Ty) (objectTy : Nat → Ty) : Prop where
  objects : ∀ (i : Nat) (x : StartObject), start.objects[i]? = some x →
    startValue tc start.objects objectTy (objectTy i) x.value = true ∧ x.walk = releaseWalk tc (objectTy i)
  caller : ∀ (x : String) (v : Owned), (x, v) ∈ start.caller →
    startValue tc start.objects objectTy (callerTy x) v = true ∧ machineName x = false
  args : ∀ b, entry = some b → ∀ (x : String) (t : Ty), (x, t, BindMode.own) ∈ b.params →
    ∃ v, (x, Held.owned v) ∈ start.args ∧ startValue tc start.objects objectTy t v = true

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
