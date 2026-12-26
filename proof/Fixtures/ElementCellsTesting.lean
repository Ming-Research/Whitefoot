import Fixtures.ConcurrencyPremises
import Fixtures.ElementCells
import Whitefoot.RaceByEvents
import Whitefoot.WalkClosure

/-!
# Accumulated elements: every way to list them, and the premises on them

The members of a site accumulate elements they choose as they run [PAR-4], and
the overlapped execution ends as the one in order does [WAIT-2]. The first
parts compare both with a fold over the contributions in member order,
computed here without the machine: over each pair and triple of ways in which
nested sites can list the same elements, over `Bool` and signed elements, over
an object's state, over contributions made in a callee, and over contributions
that cancel.

The theorems of part L12 say something of such a program only where its
premises hold. The last part decides them on the runs of programs that list
elements: the forms of `Whitefoot/PremiseForms.lean`, and here
`MemberSite.Contributions`, `MemberSite.Targets` and the clauses of
`CellsLawfulIn`, on samples of the copies' starts and of the elements, those an
array does not have among them. Each has a program that must fail it.
-/

namespace Probe.ElementCellsTesting

open Kernel Probe Probe.Concurrency Probe.ElementCells

/-! ## Runs -/

/-- The machines of the run that at each step takes the first strand in `order`
that has a step. -/
def along (c : Script) (env : Env) (order : List (Strand Pt) → List (Strand Pt)) : Nat → Machine Pt → List (Machine Pt)
  | 0, m => [m]
  | n + 1, m =>
    match (order m.strands).findSome? fun st => stepBy c env m st.id with
    | some m' => m :: along c env order n m'
    | none => [m]

/-- The runs that prefer the strands started first, and those started last. -/
def twoRuns (c : Script) (env : Env) : List (List (Machine Pt)) :=
  [along c env id 400 (Machine.start c), along c env List.reverse 400 (Machine.start c)]

/-- Whether both runs end with `x` and without a race. -/
def endsIn (c : Script) (env : Env) (x : Owned) : Bool :=
  (twoRuns c env).all fun ms => ms.getLast?.any fun m =>
    m.ended == some (.owned x) && !racesE m.trace.toList

/-- Whether the program ends with `x` in order and with every site taken. -/
def endsBoth (c : Script) (x : Owned) : Bool := endsIn c {} x && endsIn c takeAll x

/-! ## Every way to list the elements, at each level of nested sites -/

/-- The operation of a kind of element, with its identity; the last kind is
marked with 77. -/
def operation : Nat → Option (Int × (Nat → Nat → Nat))
  | 0 => some (0, (· + ·))
  | 1 => some (0, max)
  | 2 => some (255, (· &&& ·))
  | _ => none

/-- The kind of element `n` of a matrix of two rows and two columns: a digit of
`kinds` in base 4. -/
def kindOf (kinds n : Nat) : Nat := kinds / 4 ^ n % 4

def familyOf (t : Nat) : Family :=
  match operation t with
  | some (e, f) => .op (u8 e) (onCodes f)
  | none => .mark (u8 77)

/-- One place for each element; for each row, for each column, or for the whole
matrix, one cell for each kind. -/
inductive Way where
  | places
  | byRows
  | byColumns
  | whole

def ways : List Way := [.places, .byRows, .byColumns, .whole]

/-- The cell of the elements below `p` of kind `t`. -/
def listing (p : Place) (t : Nat) (steps : List (Option Nat)) (only : List Nat → Bool) : Cell :=
  { cell := p, family := familyOf t, elements := some { steps, only } }

/-- The cells that list every element of the matrix at `h`. -/
def cellsOf (kinds : Nat) (h : Place) : Way → List Cell
  | .places => (List.range 4).map fun n => { cell := below h [n / 2, n % 2], family := familyOf (kindOf kinds n) }
  | .byRows => (List.range 2).flatMap fun i => (List.range 4).map fun t =>
      listing (below h [i]) t [none] fun k => k.any fun j => kindOf kinds (2 * i + j) == t
  | .byColumns => (List.range 2).flatMap fun j => (List.range 4).map fun t =>
      listing h t [none, some j] fun k => k.any fun i => kindOf kinds (2 * i + j) == t
  | .whole => (List.range 4).map fun t =>
      listing h t [none, none] fun
        | [i, j] => kindOf kinds (2 * i + j) == t
        | _ => false

/-- A contribution of `x` to element `k`, by a member of body 1. -/
def leaf (kinds : Nat) : List (ActId → Row Pt) := [
  fun a => through a "h" fun h => index (v a "k") fun n => index (v a "x") fun x =>
    match operation (kindOf kinds n) with
    | some (_, f) => change (below h [n / 2, n % 2]) (onCodes f · (u8 x)) done
    | none => .write (below h [n / 2, n % 2]) (.owned (u8 77)) done]

/-- The members of the site a member of body 2 or 3 reaches. -/
def inner : Nat → Nat → Nat → List (Nat × Nat × Nat)
  | 2, k, x => [(1, k, x), (1, (k + 1) % 4, x + 1), (1, k, x + 2)]
  | _, k, x => [(2, k, x), (1, k, x + 8)]

/-- A member whose site lists the matrix as `way` says. -/
def reaches (kinds body : Nat) (way : Way) : List (ActId → Row Pt) := [
  fun a => through a "h" fun h => index (v a "k") fun k => index (v a "x") fun x =>
    .finish (.overlap ((inner body k x).map fun (b, k, x) =>
      ((b, 0), [("h", .ref h), ("k", .owned (u8 k)), ("x", .owned (u8 x))])) (cellsOf kinds h way) (body, 1)),
  fun _ => done]

def old : List Nat := [0x15, 0x2A, 0xF7, 0x63]

def square (xs : List Nat) : Owned :=
  matrix [(xs.take 2).map Int.ofNat, (xs.drop 2).map Int.ofNat]

/-- Up to three levels of sites over one matrix. -/
def levels (kinds : Nat) (members : List (Nat × Nat × Nat)) (outer middle innermost : Way) : Script :=
  program (square old) (over (fun a => cellsOf kinds (v a "h") outer) (members.map fun (b, k, x) => (b, k, Int.ofNat x)))
    [leaf kinds, reaches kinds 2 innermost, reaches kinds 3 middle]

/-- The contributions of a member, in member order. -/
def given : Nat × Nat × Nat → List (Nat × Nat)
  | (1, k, x) => [(k, x)]
  | (2, k, x) => (inner 2 k x).map (·.2)
  | (_, k, x) => (inner 2 k x).map (·.2) ++ [(k, x + 8)]

/-- The matrix after each contribution in turn. -/
def inTurn (kinds : Nat) (members : List (Nat × Nat × Nat)) : Owned :=
  square ((members.flatMap given).foldl (fun xs (k, x) =>
    xs.modify k fun o => match operation (kindOf kinds k) with
      | some (_, f) => f o x % 256
      | none => 77) old)

/-- One kind; a kind for each row; each kind once, in two orders. -/
def assignments : List Nat := [0, 0x50, 0xE4, 0x1B]

def twoLevels : List (Nat × Nat × Nat) := [(2, 0, 3), (2, 2, 5), (1, 0, 9)]

/-- The choices that take the outer sites alone, and the inner ones alone. -/
def outerTaken : Env := { overlap := fun o _ => o.isEmpty }
def innerTaken : Env := { overlap := fun o _ => !o.isEmpty }

#guard assignments.all fun kinds => ways.all fun outer => ways.all fun innermost =>
  let c := levels kinds twoLevels outer .whole innermost
  [{}, takeAll, outerTaken, innerTaken].all fun env => endsIn c env (inTurn kinds twoLevels)

#guard ways.all fun outer => ways.all fun middle => ways.all fun innermost =>
  endsIn (levels 0xE4 [(3, 0, 3), (3, 1, 5)] outer middle innermost) takeAll (inTurn 0xE4 [(3, 0, 3), (3, 1, 5)])

/-! ## Other elements and other ways to reach them -/

/-- Members of body 1 with the values they contribute to the elements of `h`. -/
def giving (cells : ActId → List Cell) (members : List (Nat × List (String × Owned))) (a : ActId) : Row Pt :=
  .finish (.overlap (members.map fun (k, xs) =>
    ((1, 0), ("h", .ref (v a "h")) :: ("k", .owned (u8 k)) :: xs.map fun (n, x) => (n, .owned x))) (cells a) (0, 2))

/-- Two members contribute `x` and `y` to the second of two elements. -/
def twice (identity : Owned) (f : Owned → Owned → Owned) (first second x y : Owned) : Bool :=
  endsBoth (program (slots [some first, some second])
      (giving (fun a => [elems (.op identity f) (a := a)]) [(1, [("x", x)]), (1, [("x", y)])]) [combines f])
    (slots [some first, some (f (f second x) y)])

def bool (b : Bool) : Owned := .agg false (if b then 1 else 0) .nil

def onBools (f : Bool → Bool → Bool) : Owned → Owned → Owned
  | .agg _ a _, .agg _ b _ => bool (f (a == 1) (b == 1))
  | a, _ => a

-- `Bool` elements: `false` is the tree of `None` too, and an identity here.
#guard [(false, Bool.or), (true, Bool.and), (false, Bool.xor)].all fun (e, f) =>
  [false, true].all fun o => [false, true].all fun x => [false, true].all fun y =>
    twice (bool e) (onBools f) (bool o) (bool o) (bool x) (bool y)

-- Signed elements whose identity is the least value; a product and a sum
-- clamped at the greatest value.
def i32 (n : Int) : Owned := .int 32 true n

def greater : Owned → Owned → Owned
  | .int _ _ a, .int _ _ b => i32 (max a b)
  | a, _ => a

#guard [-9, -3, -2147483648, 4].all fun x => twice (i32 (-2147483648)) greater (i32 (-7)) (i32 (-5)) (i32 x) (i32 (-4))
#guard twice (u8 1) (onCodes (· * ·)) (u8 3) (u8 5) (u8 7) (u8 11)
#guard [0, 9, 250].all fun x => twice (u8 0) (onCodes fun a b => min (a + b) 255) (u8 3) (u8 5) (u8 x) (u8 100)

-- The elements of an object's state, in the block of an atomic statement.
def inState : Script := ⟨[
  [ fun a => .finish (.create .shared Owned.handles (arr [5, 6, 7]) (v a "s") (0, 1)),
    fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (0, 2))),
    fun a => .read (v a "s") (handleOf fun o => .finish (.overlap ([(0, 1), (2, 2), (2, 4)].map fun (k, x) =>
      ((1, 0), [("h", .ref ⟨.state o, []⟩), ("k", .owned (u8 k)), ("x", .owned (u8 x))]))
      [family ⟨.state o, []⟩] (0, 3))),
    fun a => .read (v a "s") (handleOf fun o => .read ⟨.state o, []⟩ fun x =>
      .write (v a "seen") x (.finish (.atomicEnd (0, 4)))),
    fun a => .read (v a "seen") fun x =>
      match x with
      | .owned x => .finish (.ret [x])
      | _ => .outside "not a value" ],
  combines add ]⟩

#guard endsBoth inState (arr [6, 6, 13])

-- A callee makes the contribution, twice for each member.
def calls (next : Pt) (a : ActId) : Row Pt :=
  .read (v a "h") fun h => .read (v a "k") fun k => .read (v a "x") fun x =>
    .finish (.call (2, 0) [("h", h), ("k", k), ("x", x)] [] next)

#guard endsBoth (program (arr [5, 6, 7]) (over (fun a => [elems (.op (u8 0) add) (a := a)]) [(1, 0, 1), (1, 2, 3), (1, 0, 4)])
    [[calls (1, 1), calls (1, 2), fun _ => done], combines add])
  (arr [15, 6, 13])

/-! ### Contributions that cancel -/

/-- A member that adds `x` and then `y` to element `k`. -/
def addsBoth : List (ActId → Row Pt) := [
  fun a => through a "h" fun h => index (v a "k") fun k => index (v a "x") fun x =>
    change (below h [k]) (add · (u8 x)) (.finish (.goto (1, 1))),
  fun a => through a "h" fun h => index (v a "k") fun k => index (v a "y") fun y =>
    change (below h [k]) (add · (u8 y)) done]

def cancelling (members : List (Int × Int)) : Script :=
  program (arr [5, 6]) (giving (fun a => [elems (.op (u8 0) add) (a := a)])
    (members.map fun (x, y) => (1, [("x", u8 x), ("y", u8 y)]))) [addsBoth]

/-- How often the overlapped run writes element 1 of the array itself. -/
def joinWrites (c : Script) : List Nat :=
  (twoRuns c takeAll).map fun ms => match ms.getLast? with
    | some m => (written (Machine.start c) m).countP fun p => p.root == (v ([], 0) "h").root && p.path == [1]
    | none => 99

#guard ([0, 1, 255] : List Int).all fun x => ([0, 1, 255] : List Int).all fun y => ([0, 255] : List Int).all fun z =>
  let c := cancelling [(x, y), (z, 0)]
  endsBoth c (arr [5, (6 + x + y + z) % 256]) &&
    joinWrites c == List.replicate 2 (if (x + y) % 256 == 0 && z == 0 then 0 else 1)

/-! ## The premises -/

/-- The parts of the cells whose keys are below 12: elements the arrays here do
not have among them. -/
def sampled (cells : List Cell) : List CellPart :=
  cells.zipIdx.flatMap fun (c, i) => match c.elements with
    | none => [c.part i]
    | some e => ((List.range 12).filter e.takes).map fun n =>
        { index := i, sub := [n, 0], cell := below c.cell (e.path n), family := c.family }

/-- A taken launch as `MemberSite` has it. -/
structure Launch where
  before : Machine Pt
  starter : Strand Pt
  frame : Frame Pt
  cells : List Cell
  store : Store
  start : Machine Pt

/-- The launches of a run that takes every site. -/
def launchesIn (c : Script) (ms : List (Machine Pt)) : List Launch :=
  ms.flatMap fun m => m.strands.filterMap fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      match execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
      | .ok s _ (.overlap _ cells _) => (stepBy c takeAll m st.id).map fun n => ⟨m, st, f, cells, s, n⟩
      | _ => none
    | _, _, _ => none

def Launch.members (l : Launch) : List StrandId :=
  (l.start.members.filter fun x => !l.before.members.contains x).map (·.1)

/-! ### `MemberSite.Contributions` -/

/-- The store whose copies of member `y` hold `value` of each sampled element's
key, and `rest` at every other: a start `MemberSite.CopyStarts` admits. A mark's
copy holds none at the keys `value` gives none for. -/
def Launch.copies (l : Launch) (y : StrandId) (rest : Int) (value : Nat → Option Int) : Store :=
  let of := fun (c : Cell) (n : Nat) => match c.family, value n with
    | .op _ _, x => some (Held.owned (u8 (x.getD rest)))
    | .mark w, some _ => some (Held.owned w)
    | .mark _, none => none
  let filled := l.cells.zipIdx.foldl (fun s (c, i) =>
    let p := copyPlace (y, 0) i
    match c.elements with
    | none => s.setRoot p.root (of c 0)
    | some _ =>
      let fill := match c.family with
        | .op _ _ => EntryFill.int 8 false rest
        | .mark _ => .hole
      let empty := s.setRoot p.root (some (.owned (.keyed (.nil (.filled fill)))))
      (sampled l.cells).foldl (fun s x =>
        if x.index == i then (s.put (x.copy (y, 0)) (of c (x.sub.headD 0))).getD s else s) empty) l.start.store
  (List.range l.cells.length).foldl (fun s i =>
    s.setRoot (copyPlace (y, 0) i).root (filled.root? (copyPlace (y, 0) i).root)) l.start.store

/-- Whether two machines of a member's isolated runs are alike as
`MemberSite.Contributions` asks, outside the member's copies. -/
def alike (l : Launch) (y : StrandId) (u v : Machine Pt) : Bool :=
  let strand := match u.strand? y, v.strand? y with
    | some a, some b => decide (a.frames = b.frames) && a.mode.sameB b.mode && a.pending.isEmpty && b.pending.isEmpty &&
        a.holding == b.holding && a.completed == b.completed && decide (a.result = b.result) && a.steps == b.steps
    | _, _ => false
  strand && decide (u.trace = v.trace) && decide (u.origins = v.origins) && decide (u.objects = v.objects) &&
    u.walks.isEmpty && v.walks.isEmpty && u.store.acts == v.store.acts &&
    (u.store.roots ++ v.store.roots).all fun (r, _) =>
      (match r with
       | .binding a _ => y.isPrefixOf a.1
       | _ => false) || decide (u.store.root? r = v.store.root? r)

/-- Whether each access since the launch leaves the targets alone, and each of
the member's copy lies under a part. -/
def accessesApart (l : Launch) (y : StrandId) (u : Machine Pt) : Bool :=
  (u.trace.toList.drop l.start.trace.size).all fun e => match e.kind with
    | .access a =>
      ((sampled l.cells).all fun x => x.copyAccess l.starter.reach y a.place) &&
        (List.range l.cells.length).all fun i => a.place.root != (copyPlace (y, 0) i).root ||
          (sampled l.cells).any fun x => x.index == i && (x.copy (y, 0)).covers a.place
    | _ => true

/-- `Family.Leaves` at `u8`. -/
def leavesAs : Family → Option Held → Option Held → Option Held → Option Held → Bool
  | .op _ f, some (.owned u₁), some (.owned u₂), e₁, e₂ =>
    (List.range 256).any fun d => e₁ == some (.owned (f u₁ (u8 d))) && e₂ == some (.owned (f u₂ (u8 d)))
  | .op _ _, _, _, _, _ => false
  | .mark w, w₁, w₂, e₁, e₂ => (e₁ == some (.owned w) && e₂ == some (.owned w)) || (e₁ == w₁ && e₂ == w₂)

/-- Run the member alone from two starts, step by step, to its return. -/
def runsAlike (c : Script) (l : Launch) (y : StrandId) (s t : Store) : Nat → Machine Pt → Machine Pt → Bool
  | 0, _, _ => false
  | n + 1, u, v =>
    alike l y u v && accessesApart l y u && copyNamesAt c u &&
      match stepBy c takeAll.solo u y, stepBy c takeAll.solo v y with
      | some u', some v' => runsAlike c l y s t n u' v'
      | none, none => (u.strand? y).any (·.completed) && (sampled l.cells).all fun x =>
          let p := x.copy (y, 0)
          leavesAs x.family (s.get? p) (t.get? p) (u.store.get? p) (v.store.get? p)
      | _, _ => false

/-- `MemberSite.Contributions` on three starts of each member's copies: the
launch's own, and two that hold other values at every key. -/
def contributionsHold (c : Script) (l : Launch) : Bool :=
  l.members.all fun y =>
    ((sampled l.cells).all fun x => decide (l.start.store.get? (x.copy (y, 0)) = x.family.initialCopy) &&
      (x.sub.isEmpty || l.start.store.placeExists (x.copy (y, 0)))) &&
    let starts := [l.start.store, l.copies y 7 fun n => some (3 * n + 1),
      l.copies y 200 fun n => if n % 2 == 0 then none else some (255 - n)]
    starts.all fun s => starts.all fun t =>
      runsAlike c l y s t 60 { l.start with store := s } { l.start with store := t }

/-! ### `MemberSite.Targets` and `CellsLawfulIn` -/

/-- The parts of `MemberSite.Uses`: a cell that is one place, and the elements
whose copy some member's isolated run accesses. -/
def Launch.used (c : Script) (l : Launch) : List CellPart :=
  let runs := l.members.map fun y => (y, (along c takeAll.solo (·.filter (·.id == y)) 60 l.start).getLast?)
  (sampled l.cells).filter fun x => x.sub.isEmpty || runs.any fun (y, u) => u.any fun u =>
    (u.trace.toList.drop l.start.trace.size).any fun e => match e.kind with
      | .access a => (x.copy (y, 0)).covers a.place
      | _ => false

/-- What `MemberSite.Targets` asks of the parts given. -/
def targetsHold (S : SitesOf Path') (l : Launch) (parts : List CellPart) : Bool :=
  (parts.all fun x => parts.all fun z => (x.index == z.index && x.sub == z.sub) ||
    !(l.starter.reached x.cell).overlaps (l.starter.reached z.cell)) &&
  parts.all fun x => (x.reductionAccesses l.starter.reach).all fun a =>
    localB [l.before.store] l.frame.act l.starter.reach.redirect a.place &&
      a.defined l.store (if a.writes then l.starter.writes else l.starter.reach.holding) &&
      l.before.members.all fun (z, k) => !k.taken || !z.isPrefixOf l.frame.origin || accessCoveredB S l.before z k a

/-- What `CellsLawfulIn` asks of each part's value at the launch, and of its
place at each machine of the run where the starter waits at the join. -/
def valuesHold (ms : List (Machine Pt)) (l : Launch) : Bool :=
  (sampled l.cells).all fun x =>
    (match x.family, l.store.get? (l.starter.reached x.cell) with
     | .op _ _, some (.owned (.int 8 false _)) => true
     | .op _ _, none => !x.sub.isEmpty
     | .op _ _, _ => false
     | .mark _, _ => true) &&
    ms.all fun m => (m.strand? l.starter.id).all fun st =>
      !(match st.mode with | .joining .. => true | _ => false) || m.store.takesAt (st.reached x.cell) (u8 1)

/-! ### Together -/

/-- The place a constant path of the root's activation stands for. -/
def placeAt : Path' → Option Place
  | [] => none
  | n :: l => some ⟨(v ([], 0) n).root, l.map fun i => i.toNat?.getD 0⟩

def sites (view : StrandId → List (Member Path')) : SitesOf Path' :=
  { view := fun o n => .run (if n == 0 then view o else []), place := fun _ _ _ q => placeAt q }

def judges : Judges Path' := pathJudges (identities := ["add", "max"])

/-- The uses of a member that accumulates the places given as cell `cell`. -/
def accumulates (cell : Nat) (row : String) (ps : List Path') : List (FootAccess Path') :=
  ps.flatMap fun p =>
    [{ use := .cellRead cell true, place := some p }, { use := .opWrite cell row true true, place := some p }]

/-- The forms of the premises that read a machine, at every machine of both runs
under each choice, and the cover at each run's end. -/
def formsHold (c : Script) (S : SitesOf Path') : Bool :=
  [{}, takeAll].all fun env => (twoRuns c env).all fun ms =>
    (ms.all fun m => sitesAtChoice env judges S c m && rowsStayLocalAt c env m && handlesCountedAt m && cellsHoldAt c m &&
      copyNamesAt c m && soloRowsAt c env m && firstFrameChecks S c m) &&
    ms.getLast?.any fun m => m.ended.isSome && coveredInB S m

/-- The premises on each launch of a run that takes every site; there are at
least `count`. -/
def launchesHold (c : Script) (S : SitesOf Path') (count : Nat) : Bool :=
  (twoRuns c takeAll).all fun ms =>
    let ls := launchesIn c ms
    count ≤ ls.length && ls.all fun l => contributionsHold c l && targetsHold S l (l.used c) && valuesHold ms l

/-- Every premise, the views' permission included. -/
def premises (c : Script) (view : StrandId → List (Member Path')) (origins : List StrandId := [[]]) : Bool :=
  origins.all (fun o => judges.runPermits (view o)) && formsHold c (sites view) &&
    launchesHold c (sites view) origins.length

-- A histogram.
#guard premises (histogram (arr [5, 6, 7]) [(0, 1), (2, 2), (2, 4)]) fun _ =>
  ["0", "2", "2"].map fun k => { accesses := accumulates 0 "add" [["h", k]] }

-- Two fields as two cells, and a slot that holds no value.
#guard premises (program (slots [some (pair 1 2), none, some (pair 3 4)])
    (over (fun a => [elems (.op (u8 0) add) (steps := [none, some 0]) (a := a),
        elems (.op (u8 0) most) (steps := [none, some 1]) (a := a)]) [(1, 2, 9), (2, 2, 9), (2, 0, 3)])
    [combines add fun k => [k, 0], combines most fun k => [k, 1]])
  fun _ => [{ accesses := accumulates 0 "add" [["h", "2", "0"]] }, { accesses := accumulates 1 "max" [["h", "2", "1"]] },
    { accesses := accumulates 1 "max" [["h", "0", "1"]] }]

-- Marks, one of a slot that holds no value.
#guard premises (marks [none, some (u8 5), none] (u8 1) [0, 1, 0]) fun _ =>
  ["0", "1", "0"].map fun k => { accesses := [{ use := .markWrite 0 "1" true, place := some ["h", k] }] }

/-- A window of two filled slots, to which one member appends. -/
def appends : Script :=
  program (counted 2 [some (u8 5), some (u8 6), none])
    (over (fun a => [elems (.op (u8 0) add) (steps := [some 1, none]) (only := fun k => k.head?.any (· < 2)) (a := a)])
      [(2, 0, 0), (1, 1, 1), (1, 1, 1)])
    [combines add fun k => [1, k],
     [fun a => through a "h" fun h => index (below h [0]) fun n =>
        .write (below h [1, n]) (.owned (u8 9)) (.write (below h [0]) (.owned (u8 (n + 1))) done)]]

#guard premises appends fun _ =>
  [{ accesses := [rd ["h", "0"], wr ["h", "1", "2"], wr ["h", "0"]] },
   { accesses := accumulates 0 "add" [["h", "1", "1"]] }, { accesses := accumulates 0 "add" [["h", "1", "1"]] }]

/-- The views of `ElementCells.nested`: the outer members accumulate what
their own members do. -/
def nestedViews (ks : Nat → List Nat) (o : StrandId) : List (Member Path') :=
  match o with
  | [] => [0, 1].map fun k => { accesses := accumulates 0 "add" ((ks k).map fun j => ["h", toString j]) }
  | k :: _ => (ks k).map fun j => { accesses := accumulates 0 "add" [["h", toString j]] }

-- An inner site whose targets lie in the outer member's copy, with a family or
-- one place at either level.
#guard premises (ElementCells.nested (fun h => [family h]) (fun h => [family h]) fun k => [k, 1])
  (nestedViews fun k => [k, 1]) [[], [0], [1]]
#guard premises (ElementCells.nested (fun h => [first h]) (fun h => [family h]) fun _ => [0, 0])
  (nestedViews fun _ => [0, 0]) [[], [0], [1]]
#guard premises (ElementCells.nested (fun h => [family h]) (fun h => [first h]) fun _ => [0, 0])
  (nestedViews fun _ => [0, 0]) [[], [0], [1]]

/-- The views of `byRow`: an outer member writes its row, and its members
accumulate the row's second element. -/
def rowViews : StrandId → List (Member Path')
  | [] => [{ accesses := [wr ["h", "0"]] }, { accesses := [wr ["h", "1"]] }]
  | i :: _ => List.replicate 2 { accesses := accumulates 0 "add" [["h", toString i, "1"]] }

#guard premises byRow rowViews [[], [0], [1]]
-- Asked of every element the inner sites list, the outer views would not cover
-- the targets.
#guard (twoRuns byRow takeAll).all fun ms => ((launchesIn byRow ms).filter fun l => !l.cells.isEmpty).all fun l =>
  !targetsHold (sites rowViews) l (sampled l.cells)

/-! ### Programs that fail them -/

/-- Whether some launch fails `MemberSite.Contributions`. -/
def misused (c : Script) : Bool :=
  (twoRuns c takeAll).any fun ms => (launchesIn c ms).any fun l => !contributionsHold c l

#guard !misused (misuses fun p q => change p (add · (u8 1)) (.write q (.owned (u8 9)) done))
-- A partial value stored elsewhere, and an element overwritten.
#guard misused (misuses fun p q => change p (add · (u8 1)) (.read p fun x => .write q x done))
#guard misused (misuses fun p _ => .write p (.owned (u8 9)) done)
-- A plain write of an element the cell takes.
#guard misused (oneApart fun _ => true)
#guard !misused (oneApart (· != [0]))
-- A member that reads the whole array, elements of the cell included.
#guard misused (misuses fun p _ => .read ⟨p.root, []⟩ fun _ => change p (add · (u8 1)) done)

-- Two cells that take the same elements. The members reach the first cell's
-- copy alone, so the second's elements are no targets; were they, the two would
-- overlap.
#guard
  let c := program (arr [5, 6]) (over (fun a => [elems (.op (u8 0) add) (a := a), elems (.op (u8 0) most) (a := a)])
    [(1, 1, 1), (1, 1, 2)]) [combines add]
  (twoRuns c takeAll).all fun ms => (launchesIn c ms).all fun l =>
    targetsHold (sites fun _ => []) l (l.used c) && !targetsHold (sites fun _ => []) l (sampled l.cells)

end Probe.ElementCellsTesting
