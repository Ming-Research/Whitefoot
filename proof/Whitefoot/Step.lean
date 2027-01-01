module

public import Whitefoot.Start
public import Whitefoot.WindowEvents

/-!
# Rows and what one step of a row does (EXEC-5)

A row is what one step of a construct table row does, written as a program
over its own accesses: it reads or consumes a place and goes on from the
value that access gives, writes a place, and ends by saying where control
goes. A row sees the store only through the values its own reads and
consumptions return, so a later place and the value it computes depend only
on values the step read, and the accesses a step makes are everything it
depends on.

The rows are the construct table's and the operation table's (chapters 4
and 8). A program's code gives the row at each of its points (`Code`), so
the machine runs a program over its own points and translates it into no
other form: a point of a run is a point of the program.
-/

@[expose] public section


namespace Kernel

/-- How an overlapped reduction combines the copies of one family's cells
[WAIT-2]: by an operation from its identity, or by a constant mark. -/
inductive Family where
  | op (identity : Owned) (combine : Owned → Owned → Owned)
  | mark (constant : Owned)

/-- What the members of an overlap site accumulate, and its family: one cell,
or, with `elements`, each of the elements below `cell` that it takes, every
one a cell of its own [PAR-4]. The row that launches the site gives them, so
an element is known by its path and not by the members' values. The members'
rows access the cells themselves; when the site's permission is taken, the
machine gives each member one copy of its own (`copyPlace`) [WAIT-2]. -/
structure Cell where
  cell : Place
  family : Family
  elements : Option Elements := none

/-- The places a cell stands for. -/
def Cell.places (c : Cell) : CellPlaces := { toPlace := c.cell, elements := c.elements }

/-- One place cell number `index` of a site stands for: the place, its family,
and the path below a member's copy at which the copy holds its value. -/
structure CellPart where
  index : Nat
  sub : Path
  cell : Place
  family : Family

/-- The one part of cell number `i` that is one place. -/
def Cell.part (c : Cell) (i : Nat) : CellPart := { index := i, sub := [], cell := c.cell, family := c.family }

/-- The parts of a cell numbered `i`. A cell that is one place has one. -/
def CellPart.Of (x : CellPart) (i : Nat) (c : Cell) : Prop :=
  x.index = i ∧ x.family = c.family ∧ c.places.Part x.cell x.sub

/-- The parts of the cells a site lists. -/
def CellPart.In (x : CellPart) (cells : List Cell) : Prop :=
  ∃ c, cells[x.index]? = some c ∧ x.Of x.index c

@[simp] theorem CellPart.in_nil (x : CellPart) : x.In [] ↔ False :=
  ⟨fun ⟨_, h, _⟩ => by simp at h, False.elim⟩

theorem CellPart.In.mem {x : CellPart} {cells : List Cell} (h : x.In cells) :
    ∃ c ∈ cells, x.family = c.family ∧ c.places.Part x.cell x.sub := by
  obtain ⟨c, at_, _, fam, part⟩ := h
  exact ⟨c, List.mem_of_getElem? at_, fam, part⟩

theorem CellPart.In.bound {x : CellPart} {cells : List Cell} (h : x.In cells) : x.index < cells.length := by
  obtain ⟨c, at_, _⟩ := h
  exact (List.getElem?_eq_some_iff.mp at_).1

/-- The path into the copy of a cell tells the part. -/
theorem CellPart.In.same {x x' : CellPart} {cells : List Cell} (h : x.In cells) (h' : x'.In cells)
    (index : x.index = x'.index) {l l' : Path} (pre : x.sub ++ l <+: x'.sub ++ l') : x = x' := by
  obtain ⟨c, at_, _, fam, part⟩ := h
  obtain ⟨c', at', _, fam', part'⟩ := h'
  rw [index, at'] at at_
  obtain rfl := Option.some.inj at_
  obtain ⟨cell, sub⟩ := part.same part' pre
  cases x
  cases x'
  simp_all

/-- A cell that is one place is a part of itself. -/
theorem Cell.part_in {c : Cell} {cells : List Cell} {i : Nat} (h : cells[i]? = some c) (one : c.elements = none) :
    (c.part i).In cells := by
  refine ⟨c, h, rfl, rfl, ?_⟩
  simp [Cell.part, Cell.places, CellPlaces.Part, one]

/-- A host function's identity: its qualified name in its host module
[HOST-3]. -/
abbrev HostFn := String

-- spec SHARE-2 9dc6901b7d5f81ad
/-- A guard's test at an atomic statement's point: reads of places, then a
`Bool`. It has no write, claim or consumption, so a guard writes nothing
[SHARE-2]. -/
inductive Test where
  | read (p : Place) (k : Held → Test)
  | result (b : Bool)
  | outside (why : String)

-- spec SHARE-1 00eb04b496506146
-- spec SHARE-3 8a040f393bd3b2a1
/-- What an atomic statement's header gives the machine: whether its target's
handle is read-only [SHARE-1], the objects it names beside its target,
one-word cells to read before the statement's point, each read a step of its
own, and the test the point evaluates with the values those reads observed.
SHARE-2 admits no guard that reads a one-word cell, so the header of a source's statement names none (`atomicHeaderBy_words`): the
machine runs headers wider than the language's. A statement with no guard
reads no word and tests `true`. -/
structure Atomic where
  /-- For a guard evaluated by call rows, the caller binding that receives
  its Boolean. The point after acquisition starts the call. -/
  resultBinding : Option String := none
  readOnly : Bool := false
  words : List Place := []
  test : List Held → Test := fun _ => .result true
  /-- The objects the statement names beside its target, each of which settles
  once [SHARE-2], in the order the row read their handles. One may be named
  twice, or be the target. -/
  beside : List ObjId := []

/-- The objects of a list that are not among `seen`, each once, in order. -/
def freshObjects (seen : List ObjId) : List ObjId → List ObjId
  | [] => []
  | o :: os => if seen.contains o then freshObjects seen os else o :: freshObjects (o :: seen) os

-- spec SHARE-2 bddc4bde815bdf9b
/-- The objects a statement on `target` names, the target first, each once:
the statement counts as one handle of each [EXEC-2]. -/
def Atomic.held (h : Atomic) (target : ObjId) : List ObjId := target :: freshObjects [target] h.beside

theorem freshObjects_not_seen {o : ObjId} : ∀ {os seen : List ObjId}, o ∈ freshObjects seen os → o ∉ seen
  | [], _, h => by cases h
  | x :: xs, seen, h => by
    simp only [freshObjects] at h
    split at h
    · exact freshObjects_not_seen h
    · rename_i new
      rcases List.mem_cons.mp h with rfl | rest
      · simpa using new
      · exact fun mem => freshObjects_not_seen rest (List.mem_cons_of_mem _ mem)

theorem freshObjects_nodup : ∀ (os seen : List ObjId), (freshObjects seen os).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, seen => by
    simp only [freshObjects]
    split
    · exact freshObjects_nodup xs seen
    · exact List.nodup_cons.mpr
        ⟨fun mem => freshObjects_not_seen mem (List.mem_cons_self ..), freshObjects_nodup xs _⟩

theorem Atomic.held_nodup (h : Atomic) (target : ObjId) : (h.held target).Nodup :=
  List.nodup_cons.mpr
    ⟨fun mem => freshObjects_not_seen mem (List.mem_cons_self ..), freshObjects_nodup _ _⟩

theorem Atomic.target_mem_held (h : Atomic) (target : ObjId) : target ∈ h.held target :=
  List.mem_cons_self ..

theorem Atomic.held_ne_nil (h : Atomic) (target : ObjId) : h.held target ≠ [] := by
  simp [Atomic.held]

-- spec LEAD.overlap-permission 067873b7dc8e1da2
/-- Where control goes after a step, over the program's points `P`. -/
inductive Control (P : Type) where
  /-- Go on at a point of the same activation. -/
  | goto (next : P)
  /-- A call: a new activation of the callee starts at `entry`, in the
  caller's strand, its parameters bound to `args`; its results are written to
  `dests`, result ordinal `i` to the `i`-th, and the caller goes on at
  `resume` [FN-1]. -/
  | call (entry : P) (args : List (String × Held)) (dests : List Place) (resume : P)
  /-- Return from the activation with its results, one for each declared
  result, handed back together [FN-1], each a value: a reference never
  escapes the function that formed or received it [REF-3]. -/
  | ret (results : List Owned)
  /-- A guaranteed self-tail transfer [FN-10]: the actual values `args` are
  captured, the activation's remaining releases `rel` run in their order,
  each with the derived walk of its place's type [STOR-3], then the
  parameters receive the captured values all together and execution restarts
  at `entry`, the activation being replaced and not kept. -/
  | tail (entry : P) (args : List (String × Held)) (rel : List (Place × (Owned → List ObjId)))
  /-- Start a context executing the call at `entry` [WAIT-3]; `dest` is the
  binding of a binding statement, which holds the call's result from the
  join on. For a whole statement, `resultRelease` gives the child's
  derived walk for releasing the result before the child completes. -/
  | start (entry : P) (args : List (String × Held)) (dest : Option Place) (next : P)
      (resultRelease : Option (Owned → List ObjId) := none)
  /-- Wait for every context this activation started, then go on. -/
  | join (next : P)
  /-- Wait for the context this activation started whose result goes to the
  binding `dest`, write the result there, then go on [WAIT-3]. -/
  | joinOne (dest : Place) (next : P)
  /-- An overlap site: its members, each at its entry with its arguments,
  and the cells they accumulate. The implementation's choice (`Env.overlap`)
  executes them in order, or starts them as strands joined before `next`. -/
  | overlap (members : List (P × List (String × Held))) (cells : List Cell) (next : P)
  /-- Create an object of a kind holding `value`, its one handle written to
  `dest` [EXEC-2]. `walk` is the order in which the release of its state or
  value at its end of life ends the handles that value holds, the derived
  walk of the value's type [STOR-3]. -/
  | create (kind : ObjKind) (walk : Owned → List ObjId) (value : Owned) (dest : Place) (next : P)
  /-- A further handle to object `o`, written to `dest` [EXEC-2]. -/
  | share (o : ObjId) (dest : Place) (next : P)
  /-- Close the handle `handle` holds, consuming it; if it is the last end of
  a shared object's handles, `dest` receives the state [EXEC-2]. -/
  | close (handle : Place) (dest : Place) (next : P)
  /-- Bindings leave scope: the step records that the running activation's
  bindings named `ends` leave scope, then releases the values of the places of
  `rel`, one step each, each ending the handles its value holds in the order
  its walk gives, the derived walk of the place's type [STOR-3, EXEC-6], then
  goes on. The root of each place admits its consumption [EXEC-2], so a
  read-only statement releases nothing of its state [SHARE-2] and nothing
  releases a frozen value [SHARE-1] but its end of life. -/
  | scopeExit (ends : List String) (rel : List (Place × (Owned → List ObjId))) (next : P)
  /-- Begin an atomic statement on the object `target`, whose handle the row
  read, and on each object the header names beside it: from this step the
  statement counts as one handle of each until it completes [EXEC-2]; its
  guard's reads of one-word cells are steps of their own, and it takes effect
  at a later step, when no other statement holds any of these objects and its
  guard is true [SHARE-3]. -/
  | atomicBegin (target : ObjId) (header : Atomic) (next : P)
  /-- Complete the executing atomic statement. -/
  | atomicEnd (next : P)
  /-- A host call of `fn` with the argument values `args` [HOST-2, HOST-3]:
  its outcome goes to `dest`, and what the host writes through the arguments
  goes to `writes`, the places its substituted row writes. A call that `waits`
  becomes outstanding until the host produces its outcome; one that does not
  completes in its own step, one host effect whose accesses are those of the
  row that ends with it. -/
  | host (fn : HostFn) (args : List Owned) (waits : Bool) (dest : Place) (writes : List Place)
      (next : P)
  /-- Write to `dest` a value a row or a declaration of appendix A or B states
  to be an input of the execution [EXEC-7]. -/
  | input (dest : Place) (next : P)
  /-- A waiting host call of `fn` with the argument values `args` whose
  permitted histories end with its context's end event: the call starts, and
  the context ends the execution with a status [EXEC-8, HOST-2]. `dest` is the
  place the outcome of a call that completes would go to, where the program
  names one: this call never completes, so the step writes nothing there. The
  host's termination is a step of the host's (`terminateStep`), not of a
  row. -/
  | endExecution (fn : HostFn) (args : List Owned) (status : Held) (dest : Option Place := none)

-- spec EXEC-1 095cbe38de2d13e3
-- spec EXEC-5 37d029fb801eee2f
/-- One step of a construct table row: its reads and consumptions in order,
each going on from the value it gives, its writes, and the control it ends
with. A claim is one access of a one-word cell's word that reads the value
the word holds and, when `update` gives a value for it, writes that value,
and goes on from the value the word held; which values a claim writes is the
cell's row [SHARE-3]. `outside` ends a row whose operation table row's domain
does not hold at the values the step read, so that the step is not defined;
the value a row computes is that row's result value, a function of what it
read. -/
inductive Row (P : Type) where
  | read (p : Place) (k : Held → Row P)
  /-- Only the first argument taken by an in-place update is marked [OP-12]. -/
  | consume (p : Place) (k : Held → Row P) (updateTarget : optParam Bool false)
  | write (p : Place) (v : Held) (next : Row P)
  | claim (p : Place) (update : Held → Option Held) (k : Held → Row P)
  | outside (why : String)
  | finish (c : Control P)

/-- OP-11 captures both old values in the same step. In particular neither
access leaves a hole when both arguments reached the same slot. -/
def Row.exchange {P : Type} (p q : Place) (next : Row P) : Row P :=
  .read p fun a => .read q fun b => .write p b (.write q a next)

/-- A program's code: its entry point, the row at each point for an
activation, and the value of each named constant, which the store holds from
the start (`Machine.start`). The row does not see the store. A const item is
an immutable, program-lifetime, read-only static value that no release frees,
and no type whose Placement cell excludes a const item, a handle's type among
them, is a const's type [CONST-2], so a constant's value does no work when
released: it holds no handle and owns no allocation (`consts_static`). No two
visible consts share a spelling [TYPE-6], so each name is given once
(`consts_names`). A code with no constant gives none.

A code also carries what its entry receives, which the start binds
[PROG-3], and that a caller established it (`entryStart_formed`). A code
that gives nothing has an entry that receives nothing. -/
class Code (C : Type) (P : outParam Type) where
  entry : C → P
  rowAt : C → P → ActId → Row P
  /-- A selected supplied entry and its operands in declaration order.
  The second point is the continuation of the call that selected it. -/
  windowEntry : C → P → P → Option (WinOp × List String × Bool) := fun _ _ _ => none
  consts : C → List (String × Owned) := fun _ => []
  consts_static : ∀ c, (consts c).all (fun x => !x.2.releaseWork) = true := by intro _; rfl
  consts_names : ∀ c, ((consts c).map (·.1)).Nodup := by intro _; exact List.nodup_nil
  entryStart : C → EntryStart := fun _ => {}
  entryStart_formed : ∀ c, (entryStart c).Formed := by intro _; exact EntryStart.formed_empty

-- spec EXEC-5 c0d4d0b2f34d338c
/-- Whether an access is defined in a store: its place exists, holds a value
when the access is a read or a consumption, and has a root whose kind admits
the access. Together with a row that reaches `finish`, not `outside`, this is
when a step is defined. -/
def Access.defined (a : Access) (s : Store) (holding : List ObjId) : Bool :=
  s.placeExists a.place && (a.kind == .write || s.holds a.place) && a.admitted holding

/-- What a row's execution records, in order: each access it makes, and,
after a write that puts a reference into a whole root, the places that
reference selects [REF-1], its range base and the key sets it depends on. A
reference's validity is read from the trace [REF-2]. For realization the row
keeps the value taken by a marked consumption [OP-12] or the value a
claim wrote, if any [SHARE-3]. The trace keeps the access alone. -/
inductive RowEvent where
  | access (a : Access) (value : Option Held)
  | refBind (r : Root) (targets : List Place) (support : RefSupport)

/-- The record of a write of `v` to place `p`: the access, then the places a
reference written to a whole root selects, with a range's base. -/
def RowEvent.ofWrite (a : Access) (p : Place) (v : Held) : List RowEvent :=
  match p.path, v.targets with
  | [], some ts => [.access a none, .refBind p.root ts v.support]
  | _, _ => [.access a none]

/-- The accesses among a row's records. -/
def RowEvent.accesses (es : List RowEvent) : List Access :=
  es.filterMap fun
    | .access a _ => some a
    | .refBind _ _ _ => none

/-- What executing a row gives: the new store, what the step made in order,
and where control goes; or why the step is not defined. -/
inductive RowResult (P : Type) where
  | ok (s : Store) (events : List RowEvent) (c : Control P)
  | stuck (why : String)

/-- What a strand's step reaches besides its own bindings: the objects its
executing atomic statement holds, the statement's target first; whether the
target's handle is read-only; and, for an overlapped member, the places of
each cell it accumulates with the copy that stands for them [WAIT-2]. -/
structure StrandReach where
  holding : List ObjId := []
  readOnly : Bool := false
  redirect : List (CellPlaces × Place) := []

-- spec SHARE-2 7102ea1d0cbe7866
/-- The objects a write, consumption or claim is admitted under: the target of
the statement, the first object it holds, where the target's handle is not
read-only. A statement holds the state of each object beside its target for
reads only, and that of a target named through a read-only handle too. -/
def StrandReach.writeHolding (r : StrandReach) : List ObjId :=
  if r.readOnly then [] else r.holding.take 1

/-- What a statement may write it holds. -/
theorem StrandReach.writeHolding_sub {r : StrandReach} {o : ObjId} (h : o ∈ r.writeHolding) : o ∈ r.holding := by
  unfold StrandReach.writeHolding at h
  split at h
  · cases h
  · exact List.mem_of_mem_take h

/-- Why a write is not defined: its place does not exist or does not admit
it. A row's write and a lifecycle step's write (`lifecycleWrite`) give this
one reason. -/
def whyWriteUndefined : String := "a write of a place that does not exist or does not admit it"

-- spec EXEC-2 e6ba3ed17929c4ce
/-- Execute a row from a store, for a strand whose step reaches `r`. The
admitted accesses are checked here, for the steps of rows only; the creation
and the end of life of an object are steps of EXEC-2 (`Objects.lean`), which
this does not judge. Each access's place is first taken through the
member's copies (`Place.redirectBy`). -/
def execRow {P : Type} (r : StrandReach) : Row P → Store → List RowEvent → RowResult P
  | .read p k, s, acc =>
    let a : Access := { kind := .read, place := p.redirectBy r.redirect }
    match a.defined s r.holding, s.get? a.place with
    | true, some h => execRow r (k h) s (acc ++ [.access a none])
    | _, _ => .stuck "a read of a place that does not exist, holds no value or does not admit it"
  | .consume p k updateTarget, s, acc =>
    let a : Access := { kind := .consume, place := p.redirectBy r.redirect, updateTarget }
    match a.defined s r.writeHolding, s.get? a.place, s.put a.place none with
    | true, some h, some s' =>
      execRow r (k h) s' (acc ++ [.access a (if updateTarget then some h else none)])
    | _, _, _ => .stuck "a consumption of a place that does not exist, holds no value or does not admit it"
  | .write p v next, s, acc =>
    let a : Access := { kind := .write, place := p.redirectBy r.redirect }
    match a.defined s r.writeHolding, s.put a.place (some v) with
    | true, some s' => execRow r next s' (acc ++ RowEvent.ofWrite a a.place v)
    | _, _ => .stuck whyWriteUndefined
  | .claim p update k, s, acc =>
    let a : Access := { kind := .write, place := p.redirectBy r.redirect, claim := true }
    match a.defined s r.writeHolding, s.get? a.place with
    | true, some old =>
      match update old with
      | none => execRow r (k old) s (acc ++ [.access a none])
      | some new =>
        match s.put a.place (some new) with
        | some s' => execRow r (k old) s' (acc ++ [.access a (some new)])
        | none => .stuck "a claim of a place that names no part"
    | _, _ => .stuck "a claim of a place that does not exist, holds no value or does not admit it"
  | .outside why, _, _ => .stuck why
  | .finish c, s, acc => .ok s acc c

-- spec SHARE-3 e21f139e01feccd2
/-- Evaluate a guard's test at an atomic statement's point, on the store as
it is then, for a statement that holds `holding`: its reads, each defined as
a row's read is, and the value it gives. A one-word cell's word is read only
by a read of its own before the point, so a test that reads one is not
defined. -/
def evalTest (holding : List ObjId) : Test → Store → List Access → Except String (Bool × List Access)
  | .read p k, s, acc =>
    let a : Access := { kind := .read, place := p }
    match p.root, a.defined s holding, s.get? p with
    | .word _, _, _ => .error "a guard's test reads a one-word cell at the point"
    | _, true, some h => evalTest holding (k h) s (acc ++ [a])
    | _, _, _ => .error "a guard reads a place that does not exist, holds no value or does not admit it"
  | .result b, _, acc => .ok (b, acc)
  | .outside why, _, _ => .error why

end Kernel

namespace Kernel

namespace ReplayRows

theorem defined_exists {x : Access} {s : Store} {hs : List ObjId} (h : x.defined s hs = true) :
    s.placeExists x.place = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

end ReplayRows

end Kernel
