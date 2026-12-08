import Whitefoot.Store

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

namespace Kernel

/-- How an overlapped reduction combines the copies of one family's cells
[WAIT-2]: by an operation from its identity, or by a constant mark. -/
inductive Family where
  | op (identity : Owned) (combine : Owned → Owned → Owned)
  | mark (constant : Owned)

/-- One cell an overlapped run reduces into: the cell, the name of each
member's copy of it, and its family. -/
structure Cell where
  cell : Place
  copy : String
  family : Family

/-- Where control goes after a step, over the program's points `P`. -/
inductive Control (P : Type) where
  /-- Go on at a point of the same activation. -/
  | goto (next : P)
  /-- A call: a new activation of the callee starts at `entry`, in the
  caller's strand, its parameters bound to `args`; its result is written to
  `dest`, and the caller goes on at `resume`. -/
  | call (entry : P) (args : List (String × Held)) (dest : Option Place) (resume : P)
  /-- Return from the activation with its result. -/
  | ret (result : Option Held)
  /-- Start a context executing the call at `entry` [WAIT-3]. -/
  | start (entry : P) (args : List (String × Held)) (next : P)
  /-- Wait for every context this activation started, then go on. -/
  | join (next : P)
  /-- Start the members of an overlapped run, each at its entry with its
  arguments, reducing into `cells`; they are joined before `next`. -/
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
  /-- Bindings leave scope: the step records that the roots `ends` leave
  scope, then releases the values of the places of `rel`, one step each, each
  ending the handles its value holds in the order its walk gives, the derived
  walk of the place's type [STOR-3, EXEC-6], then goes on. -/
  | scopeExit (ends : List Root) (rel : List (Place × (Owned → List ObjId))) (next : P)
  /-- Begin an atomic statement on `targets`, whose handles the row read: from
  this step the statement counts as one handle of each object until it
  completes [EXEC-2], and it takes effect at a later step, when no other
  statement holds them [SHARE-3]. -/
  | atomicBegin (targets : List ObjId) (next : P)
  /-- Complete the executing atomic statement. -/
  | atomicEnd (next : P)
  /-- Start a host call whose outcome goes to `dest` [HOST-2]. -/
  | host (dest : Place) (next : P)
  /-- Write to `dest` a value a row or a declaration of appendix A or B states
  to be an input of the execution [EXEC-7]. -/
  | input (dest : Place) (next : P)
  /-- A context's end event, or the host's termination, ending the execution
  with a status [EXEC-8]. -/
  | endExecution (status : Held)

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
  | consume (p : Place) (k : Held → Row P)
  | write (p : Place) (v : Held) (next : Row P)
  | claim (p : Place) (update : Held → Option Held) (k : Held → Row P)
  | outside (why : String)
  | finish (c : Control P)

/-- A program's code: its entry point, and the row at each point for an
activation. The row does not see the store. -/
class Code (C : Type) (P : outParam Type) where
  entry : C → P
  rowAt : C → P → ActId → Row P

-- spec EXEC-5 c0d4d0b2f34d338c
/-- Whether an access is defined in a store: its place exists, holds a value
when the access is a read or a consumption, and has a root whose kind admits
the access. Together with a row that reaches `finish`, not `outside`, this is
when a step is defined. -/
def Access.defined (a : Access) (s : Store) (holding : List ObjId) : Bool :=
  s.placeExists a.place && (a.kind == .write || s.holds a.place) && a.admitted holding

/-- What a row's execution records, in order: each access it makes, and,
after a write that puts a reference into a whole root, the places that
reference selects [REF-1] and a range's base, which the trace keeps so that a
reference's validity is read from it [REF-2]. -/
inductive RowEvent where
  | access (a : Access)
  | refBind (r : Root) (targets : List Place) (base : Option Place)

/-- The record of a write of `v` to place `p`: the access, then the places a
reference written to a whole root selects, with a range's base. -/
def RowEvent.ofWrite (a : Access) (p : Place) (v : Held) : List RowEvent :=
  match p.path, v.targets with
  | [], some ts => [.access a, .refBind p.root ts v.base]
  | _, _ => [.access a]

/-- The accesses among a row's records. -/
def RowEvent.accesses (es : List RowEvent) : List Access :=
  es.filterMap fun
    | .access a => some a
    | .refBind _ _ _ => none

/-- What executing a row gives: the new store, what the step made in order,
and where control goes; or why the step is not defined. -/
inductive RowResult (P : Type) where
  | ok (s : Store) (events : List RowEvent) (c : Control P)
  | stuck (why : String)

-- spec EXEC-2 e6ba3ed17929c4ce
/-- Execute a row from a store, for a strand whose executing atomic statement
holds `holding`. The admitted accesses are checked here, for the steps of
rows only; the creation and the end of life of an object are steps of
EXEC-2 (`Objects.lean`), which this does not judge. -/
def execRow {P : Type} (holding : List ObjId) : Row P → Store → List RowEvent → RowResult P
  | .read p k, s, acc =>
    let a : Access := { kind := .read, place := p }
    match a.defined s holding, s.get? p with
    | true, some h => execRow holding (k h) s (acc ++ [.access a])
    | _, _ => .stuck "a read of a place that does not exist, holds no value or does not admit it"
  | .consume p k, s, acc =>
    let a : Access := { kind := .consume, place := p }
    match a.defined s holding, s.get? p, s.put p none with
    | true, some h, some s' => execRow holding (k h) s' (acc ++ [.access a])
    | _, _, _ => .stuck "a consumption of a place that does not exist, holds no value or does not admit it"
  | .write p v next, s, acc =>
    let a : Access := { kind := .write, place := p }
    match a.defined s holding, s.put p (some v) with
    | true, some s' => execRow holding next s' (acc ++ RowEvent.ofWrite a p v)
    | _, _ => .stuck "a write of a place that does not exist or does not admit it"
  | .claim p update k, s, acc =>
    let a : Access := { kind := .write, place := p, claim := true }
    match a.defined s holding, s.get? p with
    | true, some old =>
      match update old with
      | none => execRow holding (k old) s (acc ++ [.access a])
      | some new =>
        match s.put p (some new) with
        | some s' => execRow holding (k old) s' (acc ++ [.access a])
        | none => .stuck "a claim of a place that names no part"
    | _, _ => .stuck "a claim of a place that does not exist, holds no value or does not admit it"
  | .outside why, _, _ => .stuck why
  | .finish c, s, acc => .ok s acc c

end Kernel
