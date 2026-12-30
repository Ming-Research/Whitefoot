import Whitefoot.PointReading
import Whitefoot.Statements

/-!
# Scripts that drive the machine's own transitions

Each script is code whose rows are probes: their accesses and values are
written out, and they invent no construct. They run the sample S1 of
`research/investigations/spec-redesign/SKELETON.md` and the worked cases of
`research/investigations/spec-redesign/CHAPTERS-1-2.md`, and each `#guard`
fails the build when the machine gives another outcome.

A script's functions are lists of rows; a point is a function's index and a
row's index.
-/

namespace Probe

open Kernel

abbrev Pt := Nat × Nat

instance : PointReading Pt := {}

/-- Code whose functions are lists of probe rows; function 0 is the entry. -/
structure Script where
  fns : List (List (ActId → Row Pt))

/-- The row of a script at a point, for an activation. -/
def Script.rowOf (c : Script) (pt : Pt) (act : ActId) : Row Pt :=
  match c.fns[pt.1]? with
  | some rows =>
    match rows[pt.2]? with
    | some r => r act
    | none => .outside "no row at this point"
  | none => .outside "no function at this point"

instance : Code Script Pt where
  entry _ := (0, 0)
  rowAt := Script.rowOf

/-- A binding of an activation. -/
def v (act : ActId) (name : String) : Place := Place.binding act name

/-- A `u8` value. -/
def u8 (n : Int) : Owned := .int 8 false n

/-- An exit status reporting a code. -/
def statusOwned (n : Int) : Owned := Owned.agg false 0 (.full (u8 n) .nil)

/-- An exit status reporting a code, as a held value. -/
def status (n : Int) : Held := .owned (statusOwned n)

/-- Go on from the object a handle names. -/
def handleOf (k : ObjId → Row Pt) : Held → Row Pt
  | .owned (.handle o) => k o
  | _ => .outside "not a handle"

/-- The code an execution ended with. -/
def exitOf : Outcome Pt → Option Int
  | .ended [(.owned (.agg _ _ (.full (.int _ _ c) .nil)))] _ => some c
  | _ => none

/-- The trace of a run. -/
def traceOf {P : Type} : Outcome P → Array Event
  | .ended _ m => m.trace
  | .stopped _ m => m.trace
  | .outOfFuel m => m.trace

/-- Whether a run stopped with strand `s` stuck. -/
def stuckAt (o : Outcome Pt) (s : StrandId) : Bool :=
  match o with
  | .stopped ss _ =>
    match List.lookup s ss with
    | some (.stuck _) => true
    | _ => false
  | _ => false

/-- Whether each end of life in a run's trace gave the state to a close. -/
def endsOfLife (o : Outcome Pt) : List Bool :=
  (traceOf o).toList.filterMap fun e =>
    match e.kind with
    | .endOfLife _ r => some r
    | _ => none

/-- S1: two objects created with one argument, and a share. The statement on
`alias` reads what the statement on `first` wrote, and `second` is another
object. -/
def s1 : Script := ⟨[[
  -- let first = shared_new::<u8>(value: 0_u8);
  fun a => .finish (.create .shared Owned.handles (u8 0) (v a "first") (0, 1)),
  -- let second = shared_new::<u8>(value: 0_u8);
  fun a => .finish (.create .shared Owned.handles (u8 0) (v a "second") (0, 2)),
  -- let alias = shared_share::<u8>(shared: &first);
  fun a => .read (v a "first") (handleOf fun o => .finish (.share o (v a "alias") (0, 3))),
  -- atomic a = &first {
  fun a => .read (v a "first") (handleOf fun o => .finish (.atomicBegin o {} (0, 4))),
  --   set a^ = 5_u8; }
  fun a => .read (v a "first") (handleOf fun o =>
    .write ⟨.state o, []⟩ (.owned (u8 5)) (.finish (.atomicEnd (0, 5)))),
  -- let seen_second = 0_u8;
  fun a => .write (v a "seen_second") (.owned (u8 0)) (.finish (.goto (0, 6))),
  -- atomic b = &second {
  fun a => .read (v a "second") (handleOf fun o => .finish (.atomicBegin o {} (0, 7))),
  --   set seen_second = b^; }
  fun a => .read (v a "second") (handleOf fun o => .read ⟨.state o, []⟩ fun x =>
    .write (v a "seen_second") x (.finish (.atomicEnd (0, 8)))),
  -- let seen_alias = 0_u8;
  fun a => .write (v a "seen_alias") (.owned (u8 0)) (.finish (.goto (0, 9))),
  -- atomic c = &alias {
  fun a => .read (v a "alias") (handleOf fun o => .finish (.atomicBegin o {} (0, 10))),
  --   set seen_alias = c^; }
  fun a => .read (v a "alias") (handleOf fun o => .read ⟨.state o, []⟩ fun x =>
    .write (v a "seen_alias") x (.finish (.atomicEnd (0, 11)))),
  -- return std::process::exit_status(code: seen_second +wrap seen_alias);
  fun a => .read (v a "seen_second") fun x => .read (v a "seen_alias") fun y =>
    match x, y with
    | .owned (.int _ _ p), .owned (.int _ _ q) => .finish (.ret [(statusOwned ((p + q) % 256))])
    | _, _ => .outside "not a u8"
]]⟩

-- A machine that merged the two creations would read 5 from `second` and
-- exit 10; one that made the share a creation would read 0 through `alias`
-- and exit 0.
#guard exitOf (run s1) == some 5

/-- A second release of one place: the first consumed it, so it holds no
value and the second release is not defined. -/
def secondRelease : Script := ⟨[[
  fun a => .write (v a "x") (.owned (Owned.agg true 0 .nil)) (.finish (.goto (0, 1))),
  fun a => .finish (.scopeExit [] [(v a "x", Owned.handles)] (0, 2)),
  fun a => .finish (.scopeExit [] [(v a "x", Owned.handles)] (0, 3)),
  fun _ => .finish (.ret [(statusOwned 0)])
]]⟩

#guard stuckAt (run secondRelease) []

/-- One release of the same place ends the run. -/
def oneRelease : Script := ⟨[[
  fun a => .write (v a "x") (.owned (Owned.agg true 0 .nil)) (.finish (.goto (0, 1))),
  fun a => .finish (.scopeExit [] [(v a "x", Owned.handles)] (0, 2)),
  fun _ => .finish (.ret [(statusOwned 0)])
]]⟩

#guard exitOf (run oneRelease) == some 0

/-- A write under a frozen object's value: an immutable root admits reads
only, so the step is not defined. -/
def frozenWrite : Script := ⟨[[
  fun a => .finish (.create .frozen Owned.handles (Owned.agg false 0 (.full (u8 3) .nil)) (v a "h") (0, 1)),
  fun a => .read (v a "h") (handleOf fun o =>
    .write ⟨.frozen o, [0]⟩ (.owned (u8 4)) (.finish (.goto (0, 2)))),
  fun _ => .finish (.ret [(statusOwned 0)])
]]⟩

#guard stuckAt (run frozenWrite) []

/-- A read under the same value is defined. -/
def frozenRead : Script := ⟨[[
  fun a => .finish (.create .frozen Owned.handles (Owned.agg false 0 (.full (u8 3) .nil)) (v a "h") (0, 1)),
  fun a => .read (v a "h") (handleOf fun o => .read ⟨.frozen o, [0]⟩ fun x =>
    match x with
    | .owned (.int _ _ c) => .finish (.ret [(statusOwned c)])
    | _ => .outside "not a u8")
]]⟩

#guard exitOf (run frozenRead) == some 3

/-- Strand A runs an atomic statement on O while strand B closes the only
other handle of O. A releases its own handle inside the statement; which of
B's close and the statement's completion ends last is an input. -/
def closeDuringStatement : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 7) (v a "a") (0, 1)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "b") (0, 2))),
    fun a => .consume (v a "b") fun h => .finish (.start (1, 0) [("h", h)] none (0, 3)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.atomicBegin o {} (0, 4))),
    fun a => .finish (.scopeExit [] [(v a "a", Owned.handles)] (0, 5)),
    fun _ => .finish (.atomicEnd (0, 6)),
    fun _ => .finish (.join (0, 7)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .finish (.close (v a "h") (v a "got") (1, 1)),
    fun _ => .finish (.ret []) ]
]⟩

/-- The object the root context creates first. -/
def firstObject : ObjId := ([], 0)

/-- B's close executes while the statement executes: it is not the last end,
and the statement's completion, which is no close, releases the state. -/
def closeFirst : Env :=
  { inputs := { handleEndOrder := fun o => if o == firstObject then [[], [0], []] else [] } }

/-- B's close executes after the statement completed: it is the last end and
receives the state. -/
def closeLast : Env :=
  { inputs := { handleEndOrder := fun o => if o == firstObject then [[], [], [0]] else [] } }

#guard exitOf (run closeDuringStatement closeFirst) == some 0
#guard endsOfLife (run closeDuringStatement closeFirst) == [false]
#guard exitOf (run closeDuringStatement closeLast) == some 0
#guard endsOfLife (run closeDuringStatement closeLast) == [true]

/-- Strand B reads a frozen value and releases its handle; strand A then
releases the last handle, whose end of life releases the value. B's read and
that release are ordered: B's read before B's end of its handle, and that end
before the end of life. -/
def frozenLastHandle : Script := ⟨[
  [ fun a => .finish (.create .frozen Owned.handles (u8 3) (v a "a") (0, 1)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "b") (0, 2))),
    fun a => .consume (v a "b") fun h => .finish (.start (1, 0) [("h", h)] none (0, 3)),
    fun a => .finish (.scopeExit [] [(v a "a", Owned.handles)] (0, 4)),
    fun _ => .finish (.join (0, 5)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "h") (handleOf fun o => .read ⟨.frozen o, []⟩ fun _ => .finish (.goto (1, 1))),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ]
]⟩

def bReleasesFirst : Env :=
  { inputs := { handleEndOrder := fun o => if o == firstObject then [[0], []] else [] } }

#guard exitOf (run frozenLastHandle bReleasesFirst) == some 0
#guard endsOfLife (run frozenLastHandle bReleasesFirst) == [false]
#guard !races (traceOf (run frozenLastHandle bReleasesFirst))

/-- A probe claim of a word: it writes `n` when the word holds 0, the open
verdict, and writes nothing otherwise. -/
def claimWith (n : Int) : Held → Option Held
  | .owned (.int _ _ 0) => some (.owned (u8 n))
  | _ => none

/-- Two contexts claim one decision cell; the claims are shared effects, so
the one total order of shared effects orders them, and which wins is an
input. -/
def twoClaims : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "a") (0, 1)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "b") (0, 2))),
    fun a => .consume (v a "b") fun h => .finish (.start (1, 0) [("h", h)] none (0, 3)),
    fun a => .read (v a "a") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 1) fun _ => .finish (.goto (0, 4))),
    fun _ => .finish (.join (0, 5)),
    fun a => .read (v a "a") (handleOf fun o => .read ⟨.word o, []⟩ fun x =>
      match x with
      | .owned (.int _ _ c) => .finish (.ret [(statusOwned c)])
      | _ => .outside "not a u8") ],
  [ fun a => .read (v a "h") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 2) fun _ => .finish (.goto (1, 1))),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ]
]⟩

def aClaimsFirst : Env := { inputs := { sharedOrder := [[], [0]] } }
def bClaimsFirst : Env := { inputs := { sharedOrder := [[0], []] } }

#guard exitOf (run twoClaims aClaimsFirst) == some 1
#guard exitOf (run twoClaims bClaimsFirst) == some 2
#guard !races (traceOf (run twoClaims aClaimsFirst))
#guard !races (traceOf (run twoClaims bClaimsFirst))

/-- A control for the race check: B writes A's binding through a reference
while A writes it too, with nothing ordering the two writes. -/
def racing : Script := ⟨[
  [ fun a => .write (v a "x") (.owned (u8 0)) (.finish (.goto (0, 1))),
    fun a => .finish (.start (1, 0) [("r", .ref (v a "x"))] none (0, 2)),
    fun a => .write (v a "x") (.owned (u8 1)) (.finish (.goto (0, 3))),
    fun _ => .finish (.join (0, 4)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "r") fun h =>
      match h with
      | .ref p _ => .write p (.owned (u8 2)) (.finish (.goto (1, 1)))
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

#guard races (traceOf (run racing))

/-- The sum of two codes as a `u8` code. -/
def tens : Owned → Owned → Owned
  | .int _ _ p, .int _ _ q => u8 (p * 10 + q)
  | acc, _ => acc

/-- An overlap site of two members accumulating into `C[0]` by an operation
whose result shows the order of its operands, and into `M[0]` by the mark
`true`, which only the first member marks. Each member reaches the cells
through references it receives; when the site's permission is taken the
machine sends those accesses to the member's copies (`Place.redirectBy`). -/
def reduction : Script := ⟨[
  [ fun a => .write (v a "C") (.owned (Owned.agg false 0 (.full (u8 0) .nil))) (.finish (.goto (0, 1))),
    fun a => .write (v a "M") (.owned (Owned.agg false 0 (.full (Owned.bool false) .nil)))
      (.finish (.goto (0, 2))),
    fun a =>
      let args : List (String × Held) := [("c", .ref ⟨.binding a "C", [0]⟩), ("m", .ref ⟨.binding a "M", [0]⟩)]
      .finish (.overlap [((1, 0), args), ((2, 0), args)]
        [{ cell := ⟨.binding a "C", [0]⟩, family := .op (u8 0) tens },
         { cell := ⟨.binding a "M", [0]⟩, family := .mark (Owned.bool true) }] (0, 3)),
    fun a => .read ⟨.binding a "C", [0]⟩ fun x => .read ⟨.binding a "M", [0]⟩ fun y =>
      match x, y with
      | .owned (.int _ _ c), .owned m =>
        .finish (.ret [(statusOwned (c + (if m.isTrue then 100 else 0)))])
      | _, _ => .outside "not a cell" ],
  [ fun a => .read (v a "c") fun r => .read (v a "m") fun k =>
      match r, k with
      | .ref c _, .ref m _ => .read c fun x =>
        match x with
        | .owned w => .write c (.owned (tens w (u8 3))) (.write m (.owned (Owned.bool true))
            (.finish (.goto (1, 1))))
        | _ => .outside "not a cell"
      | _, _ => .outside "not a reference",
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "c") fun r =>
      match r with
      | .ref c _ => .read c fun x =>
        match x with
        | .owned w => .write c (.owned (tens w (u8 4))) (.finish (.goto (2, 1)))
        | _ => .outside "not a cell"
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

/-- The implementation's choice that takes every overlap site. -/
def overlapAll : Env := { overlap := fun _ _ => true }

-- Taken, the join combines the copies in member order, 0 then 3 then 4, so
-- C[0] is 34 and not 43; the mark writes `true` to M[0], adding 100. Not
-- taken, the members execute in order on the cells themselves, with the
-- same result [PAR-1].
#guard exitOf (run reduction overlapAll) == some 134
#guard !races (traceOf (run reduction overlapAll))
#guard exitOf (run reduction) == some 134

/-- Exhaustion the trusted base reports stops the strand. -/
def exhaustAtThirdStep : Env := { exhaust := fun s n => s.isEmpty && n == 2 }

#guard (match run s1 exhaustAtThirdStep with
  | .stopped ss _ => ss == [([], Stop.exhausted)]
  | _ => false)

/-- The root context starts context `[0]` and could then end the execution
with a status, while `[0]`'s first step meets exhaustion. -/
def exhaustBesideAnEnd : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [] none (0, 1)),
    fun _ => .finish (.endExecution "exit_now" [u8 3] (status 3)) ],
  [ fun _ => .finish (.ret []) ]
]⟩

def exhaustInContext : Env := { exhaust := fun s n => s == [0] && n == 0 }

-- STOR-8 line 3: exhaustion ends the program, so once `[0]` meets it no
-- strand takes a further step, and the root's end, a host execution event
-- with a status, never executes.
#guard (match run exhaustBesideAnEnd exhaustInContext with
  | .stopped ss _ => ss == [([], Stop.exhausted), ([0], Stop.exhausted)]
  | _ => false)

/-- The root context starts context `[0]` and then ends the execution, a
context's end event, while `[0]` has steps left: a host call, then a write of
a binding of its own. The end is a host execution event, so the order of host
effects places it among `[0]`'s host call, and the external history follows
the inputs; how far `[0]` has got when the execution ends is all that differs
in its own steps. -/
def endCutsShort : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [] none (0, 1)),
    fun _ => .finish (.endExecution "exit_now" [u8 7] (status 7)) ],
  [ fun a => .finish (.host "clock" [] true (v a "got") [] (1, 1)),
    fun a => .write (v a "seen") (.owned (u8 1)) (.finish (.goto (1, 2))),
    fun _ => .finish (.ret []) ]
]⟩

/-- The context's host call takes effect before the end, which is the root's
call of `exit_now` and its context end event. -/
def hostCallFirst : Env := { inputs := { hostOrder := [[0], [], []] } }

/-- The end takes effect before the context's host call. -/
def endFirst : Env := { inputs := { hostOrder := [[], [], [0]] } }

/-- Whether strand `s` has completed when a run stops. -/
def completedAt (o : Outcome Pt) (s : StrandId) : Bool :=
  let m := match o with
    | .ended _ m => m
    | .stopped _ m => m
    | .outOfFuel m => m
  match m.strand? s with
  | some st => st.completed
  | none => false

#guard history (traceOf (run endCutsShort hostCallFirst)) ==
  [Event.mk [0] (.hostCall "clock" [] 0) [0] false, Event.mk [] (.hostCall "exit_now" [u8 7] 0) [] false,
    Event.mk [] .ended [] false]
#guard history (traceOf (run endCutsShort endFirst)) ==
  [Event.mk [] (.hostCall "exit_now" [u8 7] 0) [] false, Event.mk [] .ended [] false]
#guard exitOf (run endCutsShort hostCallFirst) == some 7
#guard exitOf (run endCutsShort endFirst) == some 7
#guard !completedAt (run endCutsShort hostCallFirst) [0]
#guard !completedAt (run endCutsShort endFirst) [0]
#guard (strandEvents (traceOf (run endCutsShort endFirst)) [0]).isPrefixOf
  (strandEvents (traceOf (run endCutsShort hostCallFirst)) [0])

/-- The root context gives context `[0]` a further handle of an object and
joins it; `[0]` returns with the handle still in its binding, so no close or
release ends it and the object's end of life could never execute. -/
def contextKeepsHandle : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 7) (v a "a") (0, 1)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "b") (0, 2))),
    fun a => .consume (v a "b") fun h => .finish (.start (1, 0) [("h", h)] none (0, 3)),
    fun a => .finish (.scopeExit [] [(v a "a", Owned.handles)] (0, 4)),
    fun _ => .finish (.join (0, 5)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .finish (.ret []) ]
]⟩

#guard stuckAt (run contextKeepsHandle) [0]

/-- The same context returns the handle as its result, which no one
receives. -/
def contextReturnsHandle : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 7) (v a "a") (0, 1)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "b") (0, 2))),
    fun a => .consume (v a "b") fun h => .finish (.start (1, 0) [("h", h)] none (0, 3)),
    fun a => .finish (.scopeExit [] [(v a "a", Owned.handles)] (0, 4)),
    fun _ => .finish (.join (0, 5)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .consume (v a "h") fun h => match h with
    | .owned w => .finish (.ret [w])
    | _ => .outside "not a value" ]
]⟩

#guard stuckAt (run contextReturnsHandle) [0]

/-- A call returns a handle to a caller that gives the call no destination. -/
def callDropsHandle : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 7) (v a "a") (0, 1)),
    fun a => .consume (v a "a") fun h => .finish (.call (1, 0) [("h", h)] [] (0, 2)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .consume (v a "h") fun h => match h with
    | .owned w => .finish (.ret [w])
    | _ => .outside "not a value" ]
]⟩

#guard stuckAt (run callDropsHandle) []

/-- The strands that end a handle of object `obj` in a run, in the trace's
order. -/
def handleEnders (o : Outcome Pt) (obj : ObjId) : List StrandId :=
  (traceOf o).toList.filterMap fun e =>
    match e.kind with
    | .handleEnd x => if x == obj then some e.strand else none
    | _ => none

/-- The root context holds two handles of one object in one value, and
context `[0]` a third. The release of the root's value ends both of its
handles in one step, so they take two places in the object's order of handle
ends, one after the other. -/
def twoHandlesInOne : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (u8 7) (v a "a") (0, 1)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "b") (0, 2))),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "c") (0, 3))),
    fun a => .consume (v a "b") fun b => .consume (v a "c") fun c =>
      match b, c with
      | .owned hb, .owned hc =>
        .write (v a "x") (.owned (Owned.agg false 0 (.full hb (.full hc .nil)))) (.finish (.goto (0, 4)))
      | _, _ => .outside "not a handle",
    fun a => .consume (v a "a") fun h => .finish (.start (1, 0) [("h", h)] none (0, 5)),
    fun a => .finish (.scopeExit [] [(v a "x", Owned.handles)] (0, 6)),
    fun _ => .finish (.join (0, 7)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 1)),
    fun _ => .finish (.ret []) ]
]⟩

/-- Handle-end orders of the root context's first object. -/
def endOrder (order : List StrandId) : Env :=
  { inputs := { handleEndOrder := fun o => if o == firstObject then order else [] } }

#guard handleEnders (run twoHandlesInOne (endOrder [[0], [], []])) firstObject == [[0], [], []]
#guard exitOf (run twoHandlesInOne (endOrder [[0], [], []])) == some 0
#guard handleEnders (run twoHandlesInOne (endOrder [[], [], [0]])) firstObject == [[], [], [0]]
#guard exitOf (run twoHandlesInOne (endOrder [[], [], [0]])) == some 0
-- Under an order that puts `[0]`'s end between the root's two, no execution
-- takes the root's release: it would take the second place, which names `[0]`.
#guard (handleEnders (run twoHandlesInOne (endOrder [[], [0], []])) firstObject).isPrefixOf [[], [0], []]
#guard exitOf (run twoHandlesInOne (endOrder [[], [0], []])) == none

/-- A row that claims a word and then reads it makes two shared effects, and
each takes its own place in the order of shared effects; context `[0]`'s
claim comes after both. -/
def twoSharedInOneRow : Script := ⟨[
  [ fun a => .finish (.create .word Owned.handles (u8 0) (v a "a") (0, 1)),
    fun a => .read (v a "a") (handleOf fun o => .finish (.share o (v a "b") (0, 2))),
    fun a => .consume (v a "b") fun h => .finish (.start (1, 0) [("h", h)] none (0, 3)),
    fun a => .read (v a "a") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 1) fun _ => .read ⟨.word o, []⟩ fun _ => .finish (.goto (0, 4))),
    fun _ => .finish (.join (0, 5)),
    fun a => .read (v a "a") (handleOf fun o => .read ⟨.word o, []⟩ fun x =>
      match x with
      | .owned (.int _ _ c) => .finish (.ret [(statusOwned c)])
      | _ => .outside "not a u8") ],
  [ fun a => .read (v a "h") (handleOf fun o =>
      .claim ⟨.word o, []⟩ (claimWith 2) fun _ => .finish (.goto (1, 1))),
    fun a => .finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 2)),
    fun _ => .finish (.ret []) ]
]⟩

#guard exitOf (run twoSharedInOneRow { inputs := { sharedOrder := [[], [], [0]] } }) == some 1

end Probe
