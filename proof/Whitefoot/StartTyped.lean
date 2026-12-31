module

public import Whitefoot.Start
public import Whitefoot.Realizes
public import Whitefoot.CopyNames

/-!
# The types of what the entry receives (PROG-3)

The implementation passes values of the declared types, as every caller does,
and prepares each object as its creation would. `StartTyped` says so of one
start under one typing of the caller's bindings and of the objects, over the
cells chapter 7 reads.
-/

@[expose] public section


namespace Kernel

section
variable {Ty : Type} [DecidableEq Ty]

/-- Whether a handle of type `t` that names object `o` of the start names one
of the kind and the type its own type names [SHARE-1], where object `i` holds
a value of type `objectTy i`. -/
def startHandle (tc : TypeCells Ty) (objects : List StartObject) (objectTy : Nat → Ty) (t : Ty) (o : ObjId) : Bool :=
  match objects[o.2]? with
  | some x =>
    match x.kind with
    | .shared => decide (tc.state t = some (objectTy o.2))
    | k => decide (tc.object t = some (k, objectTy o.2))
  | none => false

/-- Whether a value the entry receives is a value of type `t`: it fits the
type (`fitsTy`), and each handle it is or holds names an object of the start as
the type at its place says (`startHandle`), which a value alone does not
show. -/
def startValue (tc : TypeCells Ty) (objects : List StartObject) (objectTy : Nat → Ty) (t : Ty) (v : Owned) : Bool :=
  fitsTy tc t v && v.handlePaths.all fun l =>
    match v.at? l, typeAtPath tc t v l with
    | some (.handle o), some e => startHandle tc objects objectTy e o
    | _, _ => false

/-- The named constants of a program: each constant a body declares, with its
declared type and the value `held` gives it, which is the code's
(`Code.consts`) [CONST-2]. -/
def OwnProgram.constants (prog : OwnProgram Ty) (held : List (String × Owned)) : List (String × Ty × Owned) :=
  prog.flatMap fun b => b.consts.filterMap fun (x, t) => (held.lookup x).map fun v => (x, t, v)

/-- The type of a root that exists before the entry starts, a named constant's
being the one it is declared with. -/
def startRootTy (constants : List (String × Ty × Owned)) (callerTy : String → Ty) (objectTy : Nat → Ty) :
    Root → Option Ty
  | .binding _ x => some (callerTy x)
  | .frozen o => some (objectTy o.2)
  | .constant x => (constants.find? (·.1 == x)).map (·.2.1)
  | _ => none

/-- What the store holds as the entry starts: the roots of the start and the
named constants, as `Machine.startAt` binds them. -/
def startStore (constants : List (String × Ty × Owned)) (start : EntryStart) : Store :=
  { roots := start.roots ++ constants.map fun c => (.constant c.1, .owned c.2.2) }

/-- Whether what the start passes the reference parameter `x`, of type `t`, of
the entry's body `b` is a reference to a place of that type [TYPE-8], to a
descriptor word where the row does not write through `x` [TYPE-2], or to
elements of a storage of the parameter's element type, read from the types of
the roots of the start (including frozen objects) and the named constants, and whether each place it depends on is a key set's [PRE-1]. -/
def startSelects (tc : TypeCells Ty) (constants : List (String × Ty × Owned)) (start : EntryStart)
    (callerTy : String → Ty) (objectTy : Nat → Ty) (b : Body Ty) (x : String) (t : Ty) (h : Held) : Bool :=
  let store := startStore constants start
  let rootTy := startRootTy constants callerTy objectTy
  h.sel?.any (argSelection tc store rootTy b x t) &&
    h.selectors.all fun q => (RowEdit.addressTy tc store rootTy q).any tc.keySet

/-- What the implementation passes the entry, whose body is `entry`, is of
its types [PROG-3], where the program's named constants are `constants`, the
caller's binding `x` is of type `callerTy x` and object `i` holds a value of type `objectTy i`: each object's value is of
its type and its walk is that type's derived walk [STOR-3], each binding of
the caller holds a value of its type under a name the machine gives no
binding of its own and no member's copy, temporary or opened state's (`OpenName`), which the
implementation is free to choose, since no rule observes it, each value parameter's argument is of the parameter's
type, and each reference parameter's selects what a call may pass it
(`startSelects`). -/
structure StartTyped (tc : TypeCells Ty) (entry : Option (Body Ty)) (constants : List (String × Ty × Owned))
    (start : EntryStart) (callerTy : String → Ty) (objectTy : Nat → Ty) : Prop where
  objects : ∀ (i : Nat) (x : StartObject), start.objects[i]? = some x →
    startValue tc start.objects objectTy (objectTy i) x.value = true ∧ x.walk = releaseWalk tc (objectTy i)
  caller : ∀ (x : String) (v : Owned), (x, v) ∈ start.caller →
    startValue tc start.objects objectTy (callerTy x) v = true ∧ machineName x = false ∧ OpenName x
  args : ∀ b, entry = some b → ∀ (x : String) (t : Ty), (x, t, BindMode.own) ∈ b.params →
    ∃ v, (x, Held.owned v) ∈ start.args ∧ startValue tc start.objects objectTy t v = true
  refs : ∀ b, entry = some b → ∀ (x : String) (t : Ty), (x, t, BindMode.ref) ∈ b.params →
    ∀ h, (x, h) ∈ start.args → startSelects tc constants start callerTy objectTy b x t h = true

/-- The argument's declared position includes a frozen root's object
type. The stack-only test accepts such roots without supplying that type. -/
theorem StartTyped.selection {tc : TypeCells Ty} {entry : Option (Body Ty)}
    {constants : List (String × Ty × Owned)} {start : EntryStart}
    {callerTy : String → Ty} {objectTy : Nat → Ty} {b : Body Ty}
    (typed : StartTyped tc entry constants start callerTy objectTy)
    (body : entry = some b) {x : String} {t : Ty} {h : Held} {z : Sel}
    (param : (x, t, BindMode.ref) ∈ b.params) (arg : (x, h) ∈ start.args)
    (sel : h.sel? = some z) :
    argSelection tc (startStore constants start) (startRootTy constants callerTy objectTy) b x t z = true := by
  have check := (Bool.and_eq_true_iff.mp (typed.refs b body x t param h arg)).1
  simpa only [sel, Option.any_some] using check

/-- The caller of a typed start keeps no binding under the name of a member's
copy of a cell or of a temporary. -/
theorem StartTyped.callerPlain {tc : TypeCells Ty} {entry : Option (Body Ty)}
    {constants : List (String × Ty × Owned)} {start : EntryStart}
    {callerTy : String → Ty} {objectTy : Nat → Ty} (typed : StartTyped tc entry constants start callerTy objectTy) :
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

/-- A handle of a shared object is of a type whose state type is the
object's. -/
theorem startValue_shared {i : Nat} {x : StartObject}
    (h : startValue tc objects objectTy t (.handle ([], i)) = true) (get : objects[i]? = some x)
    (kind : x.kind = .shared) : tc.state t = some (objectTy i) := by
  have here := (Bool.and_eq_true_iff.mp h).2
  simpa [Owned.handlePaths, Owned.at?, typeAtPath, startHandle, get, kind] using here

end

end Kernel
