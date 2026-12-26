import Fixtures.Concurrency

/-!
# Members that accumulate elements of an array

The members of a site choose, as they run, the elements they accumulate or
mark [PAR-4, WAIT-2]. Its cell stands for the array's elements
(`Cell.elements`), and each program here runs in order and with its sites
taken, through every interleaving (`sameUnderBoth`). The last section holds
the programs whose two choices end differently, or whose join would race, and
what refuses each.
-/

namespace Probe.ElementCells

open Kernel Probe Probe.Concurrency

/-! ## Values and rows -/

/-- An array of parts, `none` for a slot that holds no value. -/
def slots (xs : List (Option Owned)) : Owned := .agg false 0 (Parts.ofList xs)

/-- An array of `u8` values. -/
def arr (xs : List Int) : Owned := slots (xs.map fun x => some (u8 x))

/-- An operation on two `u8` values, what is above 255 dropped. -/
def onCodes (f : Nat → Nat → Nat) : Owned → Owned → Owned
  | .int _ _ a, .int _ _ b => u8 ((f a.toNat b.toNat % 256 : Nat) : Int)
  | a, _ => a

def add := onCodes (· + ·)
def most := onCodes max

/-- The reference parameter `r`'s place. -/
def through (a : ActId) (r : String) (k : Place → Row Pt) : Row Pt :=
  .read (v a r) fun h =>
    match h with
    | .ref p _ => k p
    | _ => .outside "not a reference"

/-- The index at a place. -/
def index (p : Place) (k : Nat → Row Pt) : Row Pt :=
  .read p fun h =>
    match h with
    | .owned (.int _ _ n) => k n.toNat
    | _ => .outside "not an index"

/-- Change the value at a place. -/
def change (p : Place) (f : Owned → Owned) (next : Row Pt) : Row Pt :=
  .read p fun h =>
    match h with
    | .owned x => .write p (.owned (f x)) next
    | _ => .outside "not a value"

def below (p : Place) (l : Path) : Place := ⟨p.root, p.path ++ l⟩

def done : Row Pt := .finish (.ret [])

/-- A root that gives `h` a value, reaches a site whose cells and members
`site` gives, and returns what `h` holds after it. -/
def program (init : Owned) (site : ActId → Row Pt) (bodies : List (List (ActId → Row Pt))) : Script := ⟨
  [ fun a => .write (v a "h") (.owned init) (.finish (.goto (0, 1))),
    site,
    fun a => .read (v a "h") fun h =>
      match h with
      | .owned x => .finish (.ret [x])
      | _ => .outside "not a value" ] :: bodies⟩

/-- The site whose members are given with their body's number, `k` and `x`,
each with a reference to `h`. -/
def over (cells : ActId → List Cell) (members : List (Nat × Nat × Int)) (a : ActId) : Row Pt :=
  .finish (.overlap (members.map fun (body, k, x) =>
    ((body, 0), [("h", .ref (v a "h")), ("k", .owned (u8 k)), ("x", .owned (u8 x))])) (cells a) (0, 2))

/-- The elements of `h` that the steps reach, those `only` admits. -/
def elems (family : Family) (steps : List (Option Nat) := [none]) (only : List Nat → Bool := fun _ => true)
    (a : ActId) : Cell := { cell := v a "h", family, elements := some { steps, only } }

/-- A member that combines `x` into the element the path gives for `k`. -/
def combines (f : Owned → Owned → Owned) (path : Nat → Path := fun k => [k]) : List (ActId → Row Pt) := [
  fun a => through a "h" fun h => index (v a "k") fun k => .read (v a "x") fun x =>
    match x with
    | .owned x => change (below h (path k)) (f · x) done
    | _ => .outside "not a value"]

/-- Both choices end with `h` holding `x`, without a race. -/
def endsWith (c : Script) (x : Owned) : Bool :=
  sameUnderBoth c takeAll && (finals c takeAll).map (·.ended) == [some (renderHeld (.owned x))]

/-! ## A site that lists one element -/

-- Members that meet in another element race on it.
def oneListed (ks : List Nat) : Script :=
  program (arr [5, 6, 7, 8]) (over (fun a => [{ cell := at' a "h" 0, family := .op (u8 0) add }])
    (ks.map fun k => (1, k, 1))) [combines add]

#guard sameUnderBoth (oneListed [0, 0, 1]) takeAll
#guard !raceFree (oneListed [0, 1, 1]) takeAll

/-! ## Equal ends -/

/-- A histogram: each member adds to the element its `k` names. -/
def histogram (init : Owned) (members : List (Nat × Int)) : Script :=
  program init (over (fun a => [elems (.op (u8 0) add) (a := a)]) (members.map fun (k, x) => (1, k, x)))
    [combines add]

#guard endsWith (histogram (arr [5, 6, 7, 255]) [(0, 1), (1, 1), (1, 1), (3, 1)]) (arr [6, 8, 7, 0])
-- A slot that holds no value and that no member touches.
#guard endsWith (histogram (slots [some (u8 5), none, some (u8 7)]) [(0, 1), (2, 2), (2, 4)])
  (slots [some (u8 6), none, some (u8 13)])
-- A contribution equal to the identity.
#guard endsWith (histogram (arr [5, 6]) [(1, 0), (1, 0)]) (arr [5, 6])
-- No member at all.
#guard endsWith (histogram (arr [5, 6]) []) (arr [5, 6])

/-- A run of `u8` values with the number of them in front. -/
def counted (n : Int) (xs : List (Option Owned)) : Owned := slots [some (u8 n), some (slots xs)]

-- Members that read the number of elements too.
#guard endsWith (program (counted 2 [some (u8 5), some (u8 6)])
    (over (fun a => [elems (.op (u8 0) add) (steps := [some 1, none]) (a := a)]) [(1, 0, 1), (1, 3, 1), (1, 1, 4)])
    [[fun a => through a "h" fun h => index (v a "k") fun k => index (below h [0]) fun n =>
        change (below h [1, k % n]) (add (u8 1)) done]])
  (counted 2 [some (u8 6), some (u8 8)])

def rows (xs : List (Int × Int)) : Owned := slots (xs.map fun x => some (pair x.1 x.2))

-- One field of the elements, the other one read.
#guard endsWith (program (rows [(1, 2), (3, 4)])
    (over (fun a => [elems (.op (u8 0) add) (steps := [none, some 1]) (a := a)]) [(1, 0, 0), (1, 1, 0), (1, 1, 0)])
    [[fun a => through a "h" fun h => index (v a "k") fun k => .read (below h [k, 0]) fun x =>
        match x with
        | .owned x => change (below h [k, 1]) (add · x) done
        | _ => .outside "not a value"]])
  (rows [(1, 3), (3, 10)])
-- Two fields as two cells.
#guard endsWith (program (rows [(1, 2), (3, 4)])
    (over (fun a => [elems (.op (u8 0) add) (steps := [none, some 0]) (a := a),
        elems (.op (u8 0) most) (steps := [none, some 1]) (a := a)])
      [(1, 1, 9), (2, 1, 9), (2, 1, 3), (1, 1, 2)])
    [combines add fun k => [k, 0], combines most fun k => [k, 1]])
  (rows [(1, 2), (14, 9)])

def matrix (xs : List (List Int)) : Owned := slots (xs.map fun x => some (arr x))

-- Two free subscripts.
#guard endsWith (program (matrix [[1, 2, 3], [4, 5, 6]])
    (over (fun a => [elems (.op (u8 0) add) (steps := [none, none]) (a := a)])
      [(1, 0, 1), (1, 5, 2), (1, 4, 3), (1, 5, 4)])
    [combines add fun k => [k / 3, k % 3]])
  (matrix [[2, 2, 3], [4, 8, 12]])

-- The site in a function that takes the array by reference: the launching row
-- reads the reference.
#guard endsWith (program (arr [5, 6, 7])
    (fun a => .finish (.call (2, 0) [("p", .ref (v a "h"))] [] (0, 2)))
    [combines add,
     [fun a => through a "p" fun h => .finish (.overlap ([0, 2, 2].map fun k =>
          ((1, 0), [("h", .ref h), ("k", .owned (u8 k)), ("x", .owned (u8 1))]))
        [{ cell := h, family := .op (u8 0) add, elements := some { steps := [none] } }] (2, 1)),
      fun _ => done]])
  (arr [6, 6, 9])

/-! ### Sites inside members -/

/-- A member that reaches a site over what its `h` names, with members that add
to the elements `ks` gives for its `k`. -/
def launches (cells : Place → List Cell) (ks : Nat → List Nat) : List (ActId → Row Pt) := [
  fun a => through a "h" fun h => index (v a "k") fun k => .finish (.overlap ((ks k).map fun (j : Nat) =>
    ((1, 0), [("h", .ref h), ("k", .owned (u8 (j : Int))), ("x", .owned (u8 1))])) (cells h) (2, 1)),
  fun _ => done]

def family (h : Place) : Cell := { cell := h, family := .op (u8 0) add, elements := some { steps := [none] } }
def first (h : Place) : Cell := { cell := below h [0], family := .op (u8 0) add }

/-- An outer and an inner site over one array. -/
def nested (outer inner : Place → List Cell) (ks : Nat → List Nat) : Script :=
  program (arr [5, 6, 7]) (over (fun a => outer (v a "h")) [(2, 0, 0), (2, 1, 0)]) [combines add, launches inner ks]

#guard endsWith (nested (fun h => [family h]) (fun h => [family h]) fun k => [k, 1]) (arr [6, 9, 7])
#guard endsWith (nested (fun h => [first h]) (fun h => [family h]) fun _ => [0, 0]) (arr [9, 6, 7])
#guard endsWith (nested (fun h => [family h]) (fun h => [first h]) fun _ => [0, 0]) (arr [9, 6, 7])
-- The outer site must list what the inner one combines into.
#guard !raceFree (nested (fun _ => []) (fun h => [family h]) fun k => [k, 1]) takeAll

/-! ## The other operations -/

-- Each old value and contribution is one under which a contribution left out
-- or applied twice, or another identity, changes the end.
def accumulates (identity : Int) (f : Nat → Nat → Nat) (xs : List (Nat × Int)) : Script :=
  program (arr [0xF0, 0x3C]) (over (fun a => [elems (.op (u8 identity) (onCodes f)) (a := a)])
    (xs.map fun (k, x) => (1, k, x))) [combines (onCodes f)]

#guard endsWith (accumulates 0 (· ||| ·) [(1, 1), (1, 0x80), (0, 2)]) (arr [0xF2, 0xBD])
#guard endsWith (accumulates 0 (· ^^^ ·) [(1, 0x0F), (1, 0x06), (0, 0xFF)]) (arr [0x0F, 0x35])
#guard endsWith (accumulates 255 (· &&& ·) [(1, 0x1F), (1, 0xF8), (0, 0x90)]) (arr [0x90, 0x18])
#guard !sameUnderBoth (accumulates 0 (· &&& ·) [(1, 0x1F), (1, 0xF8), (0, 0x90)]) takeAll

/-! ## Marks -/

/-- Members that write one constant to the elements their `k` names. -/
def marks (init : List (Option Owned)) (c : Owned) (ks : List Nat) : Script :=
  program (slots init) (over (fun a => [elems (.mark c) (a := a)]) (ks.map fun k => (1, k, 0)))
    [[fun a => through a "h" fun h => index (v a "k") fun k => .write (below h [k]) (.owned c) done]]

/-- Two elements marked, one twice, and one left as it was. -/
def marked (old constant : Owned) : Bool :=
  endsWith (marks [some old, some old, some old] constant [2, 0, 2]) (slots [some constant, some old, some constant])

#guard marked (u8 5) (u8 0)
-- `false`, which a copy must tell from a mark not made.
#guard marked (.agg false 1 .nil) (.agg false 0 .nil)
#guard marked (.float 64 0) (.float 64 4607182418800017408)
#guard marked (pair 1 2) (pair 3 4)
-- A variant with no payload and a tag other than those of `None` and `Some`.
#guard marked (.agg false 0 .nil) (.agg false 3 .nil)
#guard endsWith (marks [none, some (u8 5), none] (u8 1) [0, 1, 0]) (slots [some (u8 1), some (u8 1), none])

/-! ## Some of the elements -/

/-- The first member writes `h[0]`, the others add to the elements after it. -/
def oneApart (only : List Nat → Bool) : Script :=
  program (arr [1, 2, 3, 4]) (over (fun a => [elems (.op (u8 0) add) (only := only) (a := a)])
      [(2, 0, 5), (1, 1, 1), (1, 3, 1), (1, 3, 1)])
    [combines add, [fun a => through a "h" fun h => .write (below h [0]) (.owned (u8 5)) done]]

#guard endsWith (oneApart (· != [0])) (arr [5, 3, 3, 6])

-- Two operations, on the even and on the odd elements.
#guard endsWith (program (arr [1, 2, 3, 4])
    (over (fun a => [elems (.op (u8 0) add) (only := fun k => k.head?.any (· % 2 == 0)) (a := a),
        elems (.op (u8 0) most) (only := fun k => k.head?.any (· % 2 == 1)) (a := a)])
      [(1, 2, 7), (2, 3, 9), (1, 2, 1), (2, 3, 8)])
    [combines add, combines most])
  (arr [1, 2, 11, 9])

-- One member appends while the others add to filled slots. The launching row
-- reads how many there are, to tell the elements the cell takes. A launch of
-- the language makes no such read.
#guard endsWith (program (counted 2 [some (u8 5), some (u8 6), none])
    (fun a => index (at' a "h" 0) fun n => over
      (fun a => [elems (.op (u8 0) add) (steps := [some 1, none]) (only := fun k => k.head?.any (· < n)) (a := a)])
      [(2, 0, 0), (1, 1, 1), (1, 1, 1)] a)
    [combines add fun k => [1, k],
     [fun a => through a "h" fun h => index (below h [0]) fun n =>
        .write (below h [1, n]) (.owned (u8 9)) (.write (below h [0]) (.owned (u8 (n + 1))) done)]])
  (counted 3 [some (u8 5), some (u8 8), some (u8 9)])

/-! ## Row by row -/

/-- An outer site whose member `i` works on row `i` of a matrix, by an inner
site that lists every element of the matrix. -/
def byRow : Script :=
  program (matrix [[1, 2, 3], [4, 5, 6]]) (over (fun _ => []) [(2, 0, 0), (2, 1, 0)])
    [combines add fun k => [k / 3, k % 3],
     launches (fun h => [{ cell := h, family := .op (u8 0) add, elements := some { steps := [none, none] } }])
      fun i => [3 * i + 1, 3 * i + 1]]

#guard endsWith byRow (matrix [[1, 4, 3], [4, 7, 6]])

/-- The machine after the steps of the strands given. -/
def after (c : Script) (sched : List StrandId) : Option (Machine Pt) :=
  sched.foldl (fun m s => m.bind fun m => stepBy c takeAll m s) (some (Machine.start c))

/-- Both rows' members done, neither join run. -/
def bothWait : Option (Machine Pt) :=
  after byRow [[], [], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]]

/-- The places the accesses of the steps from `m` to `n` that write name. -/
def written (m n : Machine Pt) : List Place :=
  (n.trace.toList.drop m.trace.size).filterMap fun e =>
    match e.kind with
    | .access a => if a.writes then some a.place else none
    | _ => none

/-- What `join` leaves of the two inner joins, one after the other. -/
def joinBoth (join : Machine Pt → Strand Pt → List StrandId → List Cell → Except String (Machine Pt)) :
    Option (Machine Pt × Machine Pt) := do
  let m ← bothWait
  let one := fun (m : Machine Pt) (s : StrandId) => do
    let st ← m.strand? s
    match st.mode with
    | .joining ids cells _ => (join m st ids cells).toOption
    | _ => none
  let n ← one m [0]
  let n ← one n [1]
  some (m, n)

/-- A reduction that combines into every element of the matrix, touched or not:
not the machine's. -/
def reduceAll (m : Machine Pt) (st : Strand Pt) (ids : List StrandId) (cells : List Cell) :
    Except String (Machine Pt) :=
  let e : Elements := { steps := [none, none] }
  let keys := (List.range 2).flatMap fun i => (List.range 3).map fun j => Elements.code [i, j]
  reduceParts m st.id st.reach (ids.map (·, 0)) (cells.flatMap fun c => keys.map fun n =>
    { index := 0, sub := [n, 0], cell := below c.cell (e.path n), family := c.family })

/-- Whether two accesses of the matrix itself race. The events of a join that
order a member's accesses of its copy before the starter's come with the whole
step, so the copies are left out. -/
def matrixRaces (n : Machine Pt) : Bool :=
  races (n.trace.filter fun e =>
    match e.kind with
    | .access a => a.place.root == (v ([], 0) "h").root
    | _ => true)

-- The machine's join writes the elements touched alone, and the two do not
-- race. Writing every element gives the same values, and races.
#guard (joinBoth fun m st ids cells => reduceCells m st.id st.reach (ids.map (·, 0)) 0 cells).any fun (m, n) =>
  (written m n).map (·.path) == [[0, 1], [1, 1]] && !matrixRaces n
#guard (joinBoth reduceAll).any fun (m, n) => (written m n).length == 12 && matrixRaces n

/-! ## What must differ -/

-- The first program of "Some of the elements" with every element listed: the
-- plain write reaches the member's copy, and the join adds it to the old value.
#guard !sameUnderBoth (oneApart fun _ => true) takeAll
#guard (finals (oneApart fun _ => true) takeAll).map (·.ended) == [some (renderHeld (.owned (arr [6, 3, 3, 6])))]

/-- What the first member leaves in its copy of element 0, started from `x`. -/
def leaves (c : Script) (x : Int) : Option Held := do
  let m ← after c [[], []]
  let p : Place := ⟨(copyPlace ([0], 0) 0).root, [0, 0]⟩
  let s ← m.store.put p (some (.owned (u8 x)))
  let n ← stepBy c takeAll.solo { m with store := s } [0]
  n.store.get? p

/-- Whether the first member's contribution to element 0 is one its copy's
start does not change, as `MemberSite.Contributions` asks. -/
def contributes (c : Script) (x : Int) : Bool :=
  match leaves c 0, leaves c x with
  | some (.owned d), some (.owned w) => w == add (u8 x) d
  | _, _ => false

#guard contributes (histogram (arr [5, 6]) [(0, 1)]) 3
#guard !contributes (oneApart fun _ => true) 3

/-- A histogram whose first member does `row` with the element it reaches. -/
def misuses (row : Place → Place → Row Pt) : Script :=
  program (arr [5, 6, 7]) (over (fun a => [elems (.op (u8 0) add) (only := (· != [2])) (a := a)])
      [(1, 0, 1), (2, 0, 1), (1, 0, 1)])
    [combines add, [fun a => through a "h" fun h => row (below h [0]) (below h [2])]]

-- A member that stores what the element holds so far elsewhere, and one that
-- overwrites it.
#guard !sameUnderBoth (misuses fun p q => change p (add · (u8 1)) (.read p fun x => .write q x done)) takeAll
#guard !sameUnderBoth (misuses fun p _ => .write p (.owned (u8 9)) done) takeAll
#guard sameUnderBoth (misuses fun p q => change p (add · (u8 1)) (.write q (.owned (u8 9)) done)) takeAll

/-! ## Keys and entries -/

/-- The key of a path and back. -/
def roundTrip (e : Elements) (l rest : Path) : Bool :=
  match e.slot (l ++ rest) with
  | some (n, r) => e.takes n && e.path n == l && r == rest
  | none => false

#guard roundTrip { steps := [none] } [7] [1, 2]
#guard roundTrip { steps := [none, some 1, none] } [7, 1, 0] []
#guard roundTrip { steps := [none, none, none] } [2, 0, 5] [4]
#guard (({ steps := [none, some 1] } : Elements).slot [7, 0]).isNone
#guard (({ steps := [none], only := (· != [3]) } : Elements).slot [3]).isNone
#guard (((List.range 4).flatMap fun i => (List.range 4).map fun j => Elements.code [i, j]).eraseDups).length == 16

/-- `Some` holding `v`, `None`, and `Some` whose payload is taken out. -/
def entries (v : Owned) : List (Option Owned) :=
  [some (.agg false 1 (.full v .nil)), some (.agg false 0 .nil), some (.agg false 1 (.vacant .nil))]

/-- Each value put at an index is read back, and no two are stored alike. -/
def toldApart (d : EntryDefault) (vs : List (Option Owned)) : Bool :=
  let stored := vs.map (Sparse.pack d 4)
  stored.all Option.isSome && stored.eraseDups.length == vs.length &&
    (vs.zip stored).all fun (v, s) => s.any fun s => Sparse.unpack d 4 s == v

#guard toldApart (.map false) (entries (.agg false 0 .nil))
#guard toldApart (.filled (.bool false)) (entries (.agg false 0 .nil))
#guard toldApart (.filled (.bool true)) (entries (.agg false 0 .nil))
#guard toldApart (.filled (.int 8 false 0)) (entries (u8 0))
#guard toldApart (.filled .hole) (entries (.agg false 0 .nil))

end Probe.ElementCells
