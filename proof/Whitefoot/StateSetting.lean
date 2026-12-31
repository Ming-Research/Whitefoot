module

public import Whitefoot.Contract
public import Whitefoot.TypeCells

/-!
# What the state is made of, and what it reads from other chapters (part L8)

Chapter 11's state maps each root to a version and holds facts about values,
each value and version a node the state names. This file gives the nodes'
forms, which no other chapter reads, and `StateSetting`: what the state reads
from other chapters beyond what the relation language reads (`RelSetting`,
part L7). Each field names the rule that states it and the part of the model
that defines it. Every statement of part L8 quantifies over all settings. A
program's is `ChapterInput.chapterSetting` (`ChapterSetting.lean`), built from
those parts' definitions; `research/investigations/spec-redesign/LEAN-L8/1880.md`
says where each field comes from. A fixture may give a setting of its own.
-/

@[expose] public section


namespace Kernel

/-- A literal of a condition over the branches taken: the join `join` took
its input `input` [STATE-4]. -/
structure Took where
  join : String
  input : Nat
  deriving DecidableEq, Repr

/-- A condition over the branches taken: every literal holds. The empty
condition always holds. -/
abbrev Cond := List Took

/-- A step of a symbolic path: a field, a payload field of a variant, or a
subscript by a value the state names. In a place a step may change
[STATE-5], a subscript, a constant one included, stands for any offset. -/
inductive SStep where
  | field (f : String)
  | payload (v f : String)
  | index (i : String)
  deriving DecidableEq, Repr

/-- A symbolic path: the steps from a root. -/
abbrev SPath := List SStep

/-- Delimiters in a version or operand belong to that component. A
payload step also has to be distinct from two successive field steps. -/
def readComponent (x : String) : String :=
  String.ofList (x.toList.flatMap fun
    | '~' => ['~', '0']
    | '.' => ['~', '1']
    | '@' => ['~', '2']
    | '[' => ['~', '3']
    | ']' => ['~', '4']
    | c => [c])

def SStep.key : SStep → String
  | .field f => "." ++ readComponent f
  | .payload v f => "@" ++ readComponent v ++ "." ++ readComponent f
  | .index i => "[" ++ readComponent i ++ "]"

/-- The text of a path. -/
def SPath.key (p : SPath) : String := String.join (p.map SStep.key)

def versionReadName (ver : String) (p : SPath) : String :=
  "v " ++ readComponent ver ++ SPath.key p

/-- Resolve subscript aliases when the step takes its operands.
The stored path then refers directly to the older value nodes. -/
def SPath.canonical (p : SPath) (f : String → String) : SPath :=
  p.map fun s => match s with
    | .index i => .index (f i)
    | other => other

/-- The values a path's subscripts read, in order. -/
def SPath.subscripts (p : SPath) : List String :=
  p.filterMap fun s =>
    match s with
    | .index i => some i
    | _ => none

/-- Whether two steps are identical whatever the state [OWN-7]: they select
one field, one payload field of a variant, or an element by one value or by
two equal literals. `lit` gives the integer of a subscript that is a
literal. -/
def SStep.same (lit : String → Option Int) (s t : SStep) : Bool :=
  s == t ||
    match s, t with
    | .index i, .index j =>
      match lit i, lit j with
      | some a, some b => a == b
      | _, _ => false
    | _, _ => false

/-- Two steps no read and write along which meet, whatever the state: two
fields, two payload fields, of one variant or of two, only one of which a
value holds [STATE-3], or two different literal subscripts [OWN-7]. -/
def SStep.apart (lit : String → Option Int) : SStep → SStep → Bool
  | .field f, .field g => f != g
  | .payload v f, .payload w g => v != w || f != g
  | .index i, .index j =>
    match lit i, lit j with
    | some a, some b => a != b
    | _, _ => false
  | _, _ => false

/-- Whether two steps leave the comparison of the steps below them open:
they are one, or both are subscripts, which select one storage or two that
are apart [OWN-7]. -/
def SStep.passes (lit : String → Option Int) (s t : SStep) : Bool :=
  s.same lit t ||
    match s, t with
    | .index _, .index _ => true
    | _, _ => false

/-- Whether the steps of two paths below one root separate them with no fact
of a state [OWN-7, STATE-3]. -/
def SPath.apart (lit : String → Option Int) : SPath → SPath → Bool
  | s :: p, t :: q => s.apart lit t || (s.passes lit t && SPath.apart lit p q)
  | _, _ => false

/-- The rest of the path `p` below the path `q`, where the steps alone put
`p` at or below it [OWN-7, STATE-3]. -/
def SPath.below (lit : String → Option Int) : SPath → SPath → Option SPath
  | p, [] => some p
  | s :: p, t :: q => if s.same lit t then SPath.below lit p q else none
  | [], _ :: _ => none

/-- The read at a particular occurrence. The term includes the whole suffix
and each subscript. A selection consumes its own base, so a second use of
the name contributes a separate read. -/
structure ReadUse where
  scope : List Binder
  root : String
  term : Term
  selection : Option Bool -- none for a name, some atEntry for a referent

/-- The two REF-4 kinds have the same ordered selection semantics. -/
abbrev RangeMode := RangeKind

/-- The selection of a run, as a step below the place the run lies in. -/
inductive RangeStep where
  | range | page | segment | segAll | entries
  deriving DecidableEq, Repr

/-- One step of a location's shape: a step of a storage path, whose subscript
is `"*"`, or the selection of a run. -/
inductive ShapeStep where
  | place (s : SStep)
  | run (s : RangeStep)
  deriving DecidableEq, Repr

/-- What a loop's header says of where its holder may refer below one root
[REF-1]: one static shape, or every place at or below a known prefix
(`cover`). `suffix` is the steps after a cover's unknown tail: a reference
formed below a holder keeps them, and a header's description of a holder has
none [REF-1]. `lengths` says of a cover that a location it was joined of is a
length of selected entries, or a cover of one. `mode` is the kind of run the
holder refers to, where it refers to one. -/
structure HeaderLoc where
  root : String
  steps : List ShapeStep
  cover : Bool := false
  suffix : List ShapeStep := []
  mode : Option RangeMode := none
  lengths : Bool := false
  deriving DecidableEq, Repr

/-- The storage path at the start of a shape: the place itself where the shape
selects no run, and otherwise the place the first run lies in. -/
def HeaderLoc.path (l : HeaderLoc) : SPath :=
  l.steps.takeWhile (fun s => match s with | .place _ => true | .run _ => false) |>.filterMap fun
    | .place s => some s
    | .run _ => none

/-- Whether the path alone gives the place. -/
def HeaderLoc.plain (l : HeaderLoc) : Bool :=
  !l.cover && l.mode.isNone && l.steps.all fun
    | .place _ => true
    | .run _ => false

/-- A storage path's steps in a shape, each subscript standing for any
value. -/
def SPath.shape (p : SPath) : List ShapeStep :=
  p.map fun
    | .index _ => .place (.index "*")
    | s => .place s

/-- The storage steps of a shape. -/
def shapeStorage (steps : List ShapeStep) : SPath :=
  steps.filterMap fun
    | .place s => some s
    | .run _ => none

/-- The storage path of a location below its root, without the steps that
select a run: an element of a run is an element of the place the run lies
in. -/
def HeaderLoc.storage (l : HeaderLoc) : SPath := shapeStorage l.steps

/-- What a reference's path selects at its end: the place itself, a run of
elements, or the place `below` what the reference value `parent` refers to:
a run, and `below` starts with the offset of one of its elements [REF-4], or
one place a header saved. An
interval uses the values of its two endpoints at formation, and records the
reference value it is taken through, if any: to an earlier selection it slices,
or to the one place whose elements it selects. The entries a key set selects are
known by the two reference values they were formed from, one to the map and one to
the set [PRE-1]. A loop's header knows
a run, or a place at or below a known one, only as the reference its holder
has in the iteration (`saved`), with the location the header gives it, whose
shape the target's path is a prefix of. -/
inductive Capture where
  | plain
  | formal (mode : RangeMode)
  | interval (mode : RangeMode) (lo hi : String) (parent : Option String)
  | page (index : String)
  | segment (index : String)
  | all
  | saved (location : HeaderLoc)
  | element (parent : String) (below : SPath)
  | entries (map set : String)
  deriving DecidableEq, Repr

def Capture.positions : Capture → List String
  | .interval _ l h _ => [l, h]
  | .page i | .segment i => [i]
  | .element _ below => below.subscripts
  | .entries _ set => [set]
  | _ => []

/-- The step a run's selection adds to a location's shape. A formal's run
starts at its own referent root, and a saved reference's shape is its
header's (`HeaderInfo.locOf`). -/
def Capture.steps : Capture → List RangeStep
  | .interval .. => [.range]
  | .page .. => [.page]
  | .segment .. => [.segment]
  | .all => [.segAll]
  | .entries .. => [.entries]
  | .formal _ | .plain | .element .. | .saved _ => []

def Capture.parent? : Capture → Option String
  | .interval _ _ _ parent => parent
  | .element parent _ => some parent
  | .entries map _ => some map
  | _ => none

def Capture.operands (c : Capture) : List String := c.positions ++ c.parent?.toList

/-- The kind of the run a capture selects, and none where it selects one
place. -/
def Capture.mode? : Capture → Option RangeMode
  | .plain | .element .. => none
  | .interval mode .. | .formal mode => some mode
  | .page _ | .segment _ | .all => some .contiguous
  | .entries .. => some .run
  | .saved l => l.mode

/-- Whether the place the target's path names leads to `b`: it is the array
of a run formed there, and covers whatever a saved reference has, as it does
the array of a run a part or an element is taken of, which may be a saved
one. -/
def Capture.leadsTo (known b : Place) : Capture → Bool
  | .saved _ | .element .. | .interval _ _ _ (some _) | .entries .. => known.covers b
  | _ => known == b

def Capture.canonical (f : String → String) : Capture → Capture
  | .interval mode lo hi parent => .interval mode (f lo) (f hi) (parent.map f)
  | .page i => .page (f i)
  | .segment i => .segment (f i)
  | .element parent below => .element (f parent) (below.canonical f)
  | .entries map set => .entries (f map) (f set)
  | c => c

/-- Whether a capture selects a run of elements, and not one place. -/
def Capture.isRun (c : Capture) : Bool := c.mode?.isSome

/-- Whether a capture is the reference a holder has in an iteration, which the
target's path gives only a prefix of. -/
def Capture.isSaved : Capture → Bool
  | .saved _ => true
  | _ => false

/-- The reference value the place of a path with this capture lies below, `ref`
being the one that has the path: the run an element is taken of, or the
reference to one place a part extends. -/
def Capture.source (ref : String) : Capture → String
  | .element parent _ => parent
  | _ => ref

/-- The path from what `Capture.source` refers to, with an element's offset
first where that is a run, to the place a reference names; none for a run
itself. -/
def Capture.below : Capture → SPath
  | .element _ below => below
  | _ => []

/-- A row projection retains the terminal operation as well as the
ordinary steps that lead to it. The arguments of a selector name
already evaluated positions in the entry frame. -/
inductive SRowSelection where
  | whole
  | measure (name : String)
  | interval (lo hi : String)
  | page (index : String)
  | segment (index : String)
  | window (part : String)
  | all
  /-- The part `last` or `next` of a row, at a call that runs the function's
  body: each slot the body can reach by it. -/
  | reached (part : String)
  deriving DecidableEq, Repr

/-- An effect path below its parameter: ordinary steps, a selection and the
steps after it, and each selection after that with its own steps. -/
structure RowRegion where
  path : SPath
  selection : SRowSelection := .whole
  suffix : SPath := []
  rest : List (SRowSelection × SPath) := []
  deriving DecidableEq, Repr

/-- A region with each of its selections replaced. -/
def RowRegion.select (h : SRowSelection → SRowSelection) (r : RowRegion) : RowRegion :=
  { r with selection := h r.selection, rest := r.rest.map fun x => (h x.1, x.2) }

/-- Whether the row ends at a measure, not at contents. -/
def RowRegion.measured (r : RowRegion) : Bool :=
  match r.selection with
  | .measure _ => true
  | _ => r.rest.any fun x => match x.1 with
    | .measure _ => true
    | _ => false

/-- The names a selection takes its positions from. -/
def SRowSelection.positions : SRowSelection → List String
  | .interval lo hi => [lo, hi]
  | .page i | .segment i => [i]
  | _ => []

def RowRegion.positions (r : RowRegion) : List String :=
  r.path.subscripts ++ r.selection.positions ++ r.suffix.subscripts ++
    r.rest.flatMap fun x => x.1.positions ++ x.2.subscripts

/-! ### What the steps of an effect path select, in order -/

/-- A step of an effect path that is taken from an ordered run of elements
[OP-13, REF-4]: the element at an offset of the run, the elements between two
offsets of it, or their number. -/
inductive RunPick (α : Type) where
  | at (z : α)
  | within (lo hi : α)
  | count
  deriving DecidableEq, Repr

/-- Whether a selection gives an ordered run, whose own offsets the next
subscript counts. `last` and `next` give one slot, and a call that runs a body
each slot it can reach by them, which are places of the element type. -/
def SRowSelection.ordered : SRowSelection → Bool
  | .interval .. | .page _ | .segment _ | .all => true
  | .window p => p != "last" && p != "next"
  | _ => false

/-- A step of an effect path by what it selects: an ordinary step from one
place, a selection of a container's elements with the steps that are taken
from the run it gives, or a measure. -/
inductive RegionStep where
  | step (s : SStep)
  | select (sel : SRowSelection) (picks : List (RunPick String))
  | measure (name : String)
  deriving DecidableEq, Repr

/-- What the part of a window an entry of a function's row names selects at
a call that runs the function's body. One `last` stands for every slot the
body's successive removals reach, and one `next` for every slot its successive
appends do [WIN-2, EFF-2], so the call can write any filled slot under the one
and any free slot under the other. -/
def reachedPart (p : String) : String :=
  if p == "last" then "filled" else if p == "next" then "free" else p

/-- The selection whose slots a selection takes, each of which the next step is
taken from. -/
def SRowSelection.slots : SRowSelection → SRowSelection
  | .reached p => .window (reachedPart p)
  | sel => sel

/-- The steps of an effect path, read from one place, and, beside it, read
from an ordered run: the steps the run itself takes, and those after them. -/
def readRowSteps : List (Sum SStep SRowSelection) → List RegionStep × List (RunPick String) × List RegionStep
  | [] => ([], [], [])
  | .inl s :: t =>
    let r := readRowSteps t
    (.step s :: r.1, match s with
      | .index i => ([.at i], r.1)
      | _ => ([], .step s :: r.1))
  | .inr sel :: t =>
    let r := readRowSteps t
    match sel with
    | .whole => r
    | .measure m => (.measure m :: r.1, if m == "len" then ([.count], r.1) else ([], .measure m :: r.1))
    | .interval lo hi => (.select sel r.2.1 :: r.2.2, .within lo hi :: r.2.1, r.2.2)
    | _ =>
      let here := if sel.ordered then .select sel r.2.1 :: r.2.2 else .select sel [] :: r.1
      (here, [], here)

/-- The steps of a region after its first path, as written. -/
def RowRegion.after (r : RowRegion) : List (Sum SStep SRowSelection) :=
  .inr r.selection :: (r.suffix.map .inl ++ r.rest.flatMap fun x => .inr x.1 :: x.2.map .inl)

/-- What the steps of a region after its first path select. -/
def RowRegion.tail (r : RowRegion) : List RegionStep := (readRowSteps r.after).1

theorem readRowSteps_path (p : SPath) (t : List (Sum SStep SRowSelection)) :
    (readRowSteps (p.map .inl ++ t)).1 = p.map .step ++ (readRowSteps t).1 := by
  induction p with
  | nil => rfl
  | cons s p ih => exact congrArg (List.cons _) ih

/-- A region with no selection goes on by its suffix alone. -/
theorem RowRegion.tail_whole {r : RowRegion} (whole : r.selection = .whole) (rest : r.rest = []) :
    r.tail = r.suffix.map .step := by
  unfold RowRegion.tail RowRegion.after
  rw [whole, rest]
  show (readRowSteps (r.suffix.map .inl ++ [])).1 = _
  rw [readRowSteps_path]
  exact List.append_nil _

/-- Whether the picks end at the number of the elements. -/
def RunPick.counts {α : Type} (picks : List (RunPick α)) : Bool :=
  picks.any fun
    | .count => true
    | _ => false

/-- Whether a selection with its picks gives one element or each of several,
from which the next step is taken, and not a run of them. -/
def SRowSelection.single {α : Type} (sel : SRowSelection) (picks : List (RunPick α)) : Bool :=
  !sel.ordered || picks.any fun
    | .at _ => true
    | _ => false

/-- A place a step may change, below a root: the places at or below a path,
or the one word that stores a measure of the window at the path [WIN-1]. The
capacity, the length and a ring's start are such words, and a step may change
one and keep the others and the elements [STATE-3]. The path starts at the
root, or, with `above`, at any value at or below that place: the place is then
known only as a known prefix, an unknown tail and the path [REF-1, STATE-5]. -/
structure ChangedPlace where
  path : SPath
  word : Option String := none
  above : Option SPath := none
  deriving DecidableEq, Repr

/-- Whether the place is the whole of its root. -/
def ChangedPlace.whole (c : ChangedPlace) : Bool := c.path.isEmpty && c.word.isNone && c.above.isNone

theorem ChangedPlace.eq_of_whole {c : ChangedPlace} (h : c.whole = true) : c = { path := [] } := by
  obtain ⟨p, w, a⟩ := c
  cases p <;> cases w <;> cases a <;> simp_all [ChangedPlace.whole]

/-- The place `c`, described from a value, below every value at or below `R`.
All of each such value is all of the place `R`. -/
def ChangedPlace.belowAny (R : SPath) (c : ChangedPlace) : ChangedPlace :=
  if c.whole then { path := R } else { c with above := some R }

/-- The path from the root that the place gives: its own, or the known prefix. -/
def ChangedPlace.known (c : ChangedPlace) : SPath := c.above.getD c.path

/-- The changed place a row's entry names below the place `base` its reference
names. An entry that selects elements changes every element: a subscript
stands for any offset [STATE-5], so one place, with the offset `"*"`, covers the
slots of an interval, of a segment and of every row selector, a vacant slot's
too, and those of a page, whose step overlaps every element index and range at
its origin [OWN-7]. A measure's word overlaps no slot [WIN-2], so it is no part
of that place. An entry that goes on below a measure names no place, for a
measure has no parts, and the number of elements of a run is no word of its
own. -/
def changedBelow : List RegionStep → Option (SPath × Option String)
  | [] => some ([], none)
  | .step s :: t => (changedBelow t).map fun c => (s :: c.1, c.2)
  | .measure m :: t => if t.isEmpty then some ([], some m) else none
  | .select _ picks :: t =>
    if RunPick.counts picks then none else (changedBelow t).map fun c => (.index "*" :: c.1, c.2)

@[inherit_doc changedBelow]
def RowRegion.changed (base : SPath) (r : RowRegion) : Option ChangedPlace :=
  (changedBelow r.tail).map fun c => { path := base ++ r.path ++ c.1, word := c.2 }

/-- The activation retains the original reads, including their scopes.
Only the comparison of footprints widens a variable position. -/
structure FormalReads where
  parameter : String
  capture : String
  mode : Option RangeMode
  params : List String
  byValue : List String
  result : String
  reads : List RowRegion
  writes : List RowRegion
  requirements : List ReadUse
  postconditions : List ReadUse

def FormalReads.rows (d : FormalReads) := d.reads ++ d.writes

/-- The name of the input for this particular header target. Only
the target delivered by a live binding has a capture at this name. -/
abbrev TargetChoice := String

/-- An exact scalar length keeps its selection step. A cover grants no measure read. -/
def HeaderLoc.entriesLength (l : HeaderLoc) : Bool :=
  !l.cover && l.mode.isNone && l.suffix.isEmpty &&
    l.steps == (l.path.map ShapeStep.place) ++ [.run .entries, .place (.field "len")]

/-- Whether the location is a length's own, or a cover one may lie under. -/
def HeaderLoc.mayLength (l : HeaderLoc) : Bool := l.entriesLength || l.lengths

def choiceReads (choice : Option TargetChoice) := choice.toList

/-- One path of a reference's symbolic value [REF-1]: under its condition, a
root of the state, the version that root had where the reference was formed,
whose content the path's steps select their parts in, and the path. The path
is the place of a run where the target is one (`capture`), and of a saved
reference a known prefix of its place. -/
structure RefTarget where
  cond : Cond
  root : String
  ver : String
  path : SPath
  capture : Capture := .plain
  /-- For a path below a projected formal, the capture mapping the formal's
  logical slots to physical places, of a run taken of another reference
  too: its path is that one's. -/
  projection : Option String := none
  choice : Option TargetChoice := none
  /-- A saved scalar from the exact length projection, never a cover. -/
  entriesLength : Bool := false
  /-- A scalar a header saved below a cover that a length may lie under
  (`HeaderLoc.lengths`). -/
  lengths : Bool := false
  deriving DecidableEq, Repr

/-- Whether no place the target may name is a length of selected entries. A
length is a readonly word, so no write reaches it [TYPE-2], and a cover does not
say which of its places a reference has. -/
def RefTarget.writable (t : RefTarget) : Bool := !t.entriesLength && !t.lengths

/-- Whether a header's location of a target's root describes the target: one
shape where the location is plain, and otherwise a known prefix of the
target's path and a reference of the same kind [REF-1]. A cover describes every
place below its prefix, and any other location a length of selected entries
only where it is that length's own. A cover describes a place that may be a
length only where it says that it has one (`HeaderLoc.lengths`). -/
def HeaderLoc.describes (l : HeaderLoc) (t : RefTarget) : Bool :=
  l.root == t.root &&
    if l.plain then t.capture == .plain && t.path.shape == l.path.shape
    else t.capture.mode? == l.mode && l.path.shape.isPrefixOf t.path.shape &&
      (if l.cover then l.lengths || t.writable
       else l.entriesLength == t.entriesLength &&
        (!t.entriesLength || (t.capture != .plain && l.path.length == t.path.length)))

/-- Whether a header's location takes in another one: the same places, or, below
its known prefix, that one's among others. -/
def HeaderLoc.takesIn (l d : HeaderLoc) : Bool :=
  l.root == d.root && l.mode == d.mode &&
    if l.cover then l.steps.isPrefixOf d.steps && (l.lengths || !d.mayLength)
    else !d.cover && l.steps == d.steps

def RefTarget.operands (t : RefTarget) : List String :=
  t.capture.operands ++ t.projection.toList ++ choiceReads t.choice

/-- The inputs of a reference join, indexed as in its version. An input
names the next join or the node where the reference's targets were stored. -/
structure RefJoin where
  choice : String
  inputs : List (Nat × String)
  deriving DecidableEq

/-- The reachable reference joins of a read, in newest-first order. An
arrival follows only one route through the shared joins to its origin. -/
structure RefSelection where
  root : String
  joins : List (String × RefJoin) := []
  deriving DecidableEq

def RefJoin.follow (took : String → Option Nat) (origin : Option String)
    (entry : String × RefJoin) : Option String := do
  let node ← origin
  if node == entry.1 then
    let i ← took entry.2.choice
    entry.2.inputs.lookup i
  else some node

def RefSelection.origin (s : RefSelection) (took : String → Option Nat) : Option String :=
  s.joins.foldl (RefJoin.follow took) (some s.root)

def RefSelection.namesJoin (s : RefSelection) (j : String) : Bool :=
  s.joins.any (·.2.choice == j)

/-- A selected element is stored either under the ordinary backing
root or at an offset of a formal's private projection. For a subrange
the projection can name a larger capture than the reference itself. A write
through a reference also has the locations the reference has below the root,
on the path selecting this target (`locs`), and what it writes has content only
where they name the places the reference holds (`RangeSource.within`). -/
structure RangeSource where
  root : String
  ref : String
  projection : Option String
  locs : List HeaderLoc := []
  deriving DecidableEq, Repr

def RangeSource.operands (s : RangeSource) : List String := s.ref :: s.projection.toList

/-- A read of the current version at one possible target of a reference.
`target.ver` is the version its path captured when it was formed. An element
of a run is found by its offset among the elements a reference to the run
captured (`source`), and `path` then begins at that offset. -/
structure RefRead where
  target : RefTarget
  version : String
  path : SPath
  origin : String := ""
  source : Option RangeSource := none
  deriving DecidableEq

def RefRead.operands (r : RefRead) : List String :=
  r.version :: (r.path.subscripts ++ choiceReads r.target.choice ++ r.source.toList.flatMap RangeSource.operands)

/-- One path of a reference passed to a call of an operation table row: the
target, the range its root's version is read in, and the version the root had
before the call. -/
structure TableTarget where
  target : RefTarget
  src : RangeSource
  before : String
  deriving DecidableEq

/-- An operand of a call of an operation table row: a value, or a reference
by its paths, which stands for the window it names. -/
inductive TableOperand where
  | value (x : String)
  | ref (targets : List TableTarget)
  deriving DecidableEq

/-- A call of an operation table row through its record [OP-17]: the record,
the row and the operands, in the order of the record's parameters. The operands
are values and versions of the state before the call. -/
structure TableCall where
  callee : String
  op : String
  operands : List TableOperand
  deriving DecidableEq

/-- The names a target's window is read through. -/
def TableTarget.reads (t : TableTarget) : List String :=
  t.before :: t.src.ref :: (t.src.projection.toList ++ choiceReads t.target.choice)

/-- The targets of a call's reference operands. -/
def TableCall.targets (c : TableCall) : List TableTarget :=
  c.operands.flatMap fun
    | .ref ts => ts
    | .value _ => []

/-- The values a call takes by value. -/
def TableCall.values (c : TableCall) : List String :=
  c.operands.flatMap fun
    | .value x => [x]
    | .ref _ => []

/-- The names a call's operands are read through. -/
def TableCall.reads (c : TableCall) : List String :=
  c.values ++ c.targets.flatMap TableTarget.reads

/-- A symbolic value. Its operands and the versions it reads are named: each
is a node of the state. -/
inductive SVal where
  /-- A value of its own, which only the facts of its source bound: a call's
  result that no operation table row gives (`handed`) [CALL-6], a counted loop's binder at its header [STATE-5]. -/
  | own
  /-- A literal value. -/
  | lit (v : Owned)
  /-- The result of one row of the operation table at its operands [OP-17],
  the row named with its selected type arguments. -/
  | row (r : String) (args : List String)
  /-- A struct's or a variant's value built from its fields' values, in
  declared order, each with the step that selects it [TYPE-5]. -/
  | construct (tag : Nat) (fields : List (SStep × String))
  /-- The read of a version along a path [STATE-3]. -/
  | read (ver : String) (path : SPath)
  /-- The current read of the one target selected at this arrival. -/
  | refRead (alternatives : List RefRead) (selection : RefSelection)
  /-- A read at an offset of an ordered capture, with its suffix. -/
  | slot (ver : String) (src : RangeSource) (path : SPath)
  /-- An immutable projection for subscripts in a relation. -/
  | projection (ver : String) (src : RangeSource)
  /-- Length is a property of the capture alone. -/
  | extent (ref : String)
  /-- A measure of a value [MSR-1]. -/
  | measure (of : String) (m : String)
  /-- A reference's value: a finite set of paths, each with its condition
  [REF-1]. -/
  | ref (targets : List RefTarget)
  /-- The binding survives invalidation, independently of its usable paths. -/
  | summary (targets : List RefTarget)
  /-- A mapped read requires the same active target as a write. The
  conditions include every join between the header and the read. -/
  | guarded (targets : List RefTarget) (source : Option String)
  /-- The result of a call of an operation table row: what the row's Result
  value cell gives at the operands [STATE-3, OP-17], and a value of its own
  where the cell gives none. -/
  | handed (call : TableCall)
  deriving DecidableEq

/-- What a write leaves at and below the place it writes [STATE-3]: a written
value, read along the rest of each path; a value of its own, which a write of
a call's substituted effect row leaves [EFF-5]; or no value, which a
consumption leaves [OWN-17]. -/
inductive WriteKind where
  | value (v : String)
  | effect
  | consumed
  deriving DecidableEq

/-- A version: the content a root holds at a point [STATE-3]. -/
inductive Ver where
  /-- A version with no cases, whose content is the valuation's: a
  parameter's value at its function's entry, a reference parameter's
  referent there [STATE-6], a constant's one version, an atomic statement's
  state at each arrival at the statement [STATE-3]. -/
  | base
  /-- A version whose content is a value, which a step that writes the whole
  root gives. -/
  | value (v : String)
  /-- The new version a step that writes a place of an old version gives. -/
  | write (old : String) (place : SPath) (w : WriteKind)
  /-- Through a captured selection, at an offset of it or below one. -/
  | slots (old : String) (src : RangeSource) (place : SPath) (w : WriteKind)
  /-- What one entry of a call's row writes. The entry's places are those it
  selects in the version `before`, the root's at the call: a call evaluates
  every entry before any of them writes [EFF-5]. Each part of `old` at one of
  the places takes the part there of the version's one input, the root's
  content after the call. -/
  | region (old before : String) (src : RangeSource) (row : RowRegion)
  /-- What a call of an operation table row leaves in a window it is passed:
  the version `old` with the window that the call's `k`-th reference operand
  names, where `target` is its path, holding what the row's cells give there
  after the call [STATE-3, OP-17]. Where they give nothing the version is
  `old`, whose written places hold a value of their own, and has no content
  where the row changes less than those places (`TableCall.lacks`). -/
  | stored (old : String) (call : TableCall) (k : Nat) (target : TableTarget)
  /-- The new version under a condition, and the old one under the others
  [STATE-3]. -/
  | cond (c : Cond) (choice : Option TargetChoice) (chosen other : String)
  /-- A joined version: the version the input taken passes, under that
  input's conditions [STATE-4]. -/
  | joined (join : String) (inputs : List String)
  /-- A loop's header version, one for every iteration: a value of its own
  along each path at or below a place the body may change, and the entering
  version's read along every other path [STATE-5]. A projected version
  holds the elements of a range formal in capture order. -/
  | header (entering : String) (changes : List ChangedPlace) (projected : Bool)
  deriving DecidableEq

/-- One lookup in a storage layout. Range capture offsets use their
own ordered list and do not query the layout of the backing object. A segment
is looked up at its position, as an element is, and any other selector of a
row by itself. -/
inductive LayoutQuery where
  | slot (index : Int)
  | segment (index : Int)
  | rowSlots (sel : SRowSelection)
  | measure (name : String)

/-- The query of a subscript at an offset, or of a measure. -/
def LayoutQuery.lookup (z : Int) : Option String → LayoutQuery
  | none => .slot z
  | some m => .measure m

/-- The query of a row's selector, where `idx` gives the positions: a segment's
at the integer its position has. -/
def LayoutQuery.group (idx : String → Option Int) : SRowSelection → LayoutQuery
  | .segment x =>
    match idx x with
    | some z => .segment z
    | none => .rowSlots (.segment x)
  | sel => .rowSlots sel

/-- The other word a Measures cell relates its reading to [TYPE-12]. -/
inductive MeasureLink where
  | none
  | capacity
  | pages

def MeasureLink.relations (x y : Term) : MeasureLink → List Rel
  | .none => []
  | .capacity => [.cmp .le y (.measure x "cap")]
  | .pages =>
    let len := Term.measure x "len"
    let zero := Term.lit 64 false 0
    [.cmp .le y len, .truth2 .bor (.cmp .ne len zero) (.cmp .eq y zero),
      .truth2 .bor (.cmp .le len zero) (.cmp .lt zero y)]

/-- What chapter 11's state reads from other chapters beyond what the
relation language reads. -/
structure StateSetting extends RelSetting where
  /-- The base, ordered elements and selecting key sets of the last range
  binding. A setting without binding history cannot witness a capture absent
  from the store. -/
  rangeBinding : History → Root → Option (RunBase × List Place × List Place) := fun _ _ => none
  /-- The prelude's `Bool`, the type of a truth value (appendix A, L13). -/
  truth : Ty
  /-- The cells used by L4 to resolve REF-4 selectors, when this
  fragment admits range formation. -/
  rangeCells : Option (TypeCells Ty) := none
  /-- The internal type for logical indexing of an immutable projection.
  The model may already represent arrays in this order. -/
  projectionTy : Ty → Ty := id
  /-- Whether a value is a value of a type [TYPE-12] (L3). -/
  typed : Owned → Ty → Bool
  /-- An integer type's range: its least and its greatest value [TYPE-12]
  (L3). -/
  range : Ty → Option (Int × Int)
  /-- The comparison a comparison row states of its two operands [OP-17]
  (L5). -/
  rowCmp : String → Option Cmp
  /-- The truth row a row is, which combines the relations its operands
  state [OP-17] (L5). -/
  rowTruth : String → Option TruthRow
  /-- A row's result facts at its operands, relations over the operands and
  the result [OP-17] (L5). -/
  rowFacts : String → List Term → Term → List Rel
  /-- Whether the two operands of a row may stand in either order for its
  results to be one value [STATE-3]: the exact multiplication row's may, and
  no other's. -/
  commutes : String → Bool := fun _ => false
  /-- A row's Result value at machine operand values, where its Domain
  admits them [OP-17] (L5). -/
  apply : String → List Owned → Option Owned
  /-- What a measure's Measures cell states of it in every state, over the
  value and the measure's value [TYPE-12] (L3). -/
  measureFacts : Ty → String → Term → Term → List Rel
  /-- Additional relations requiring typed content at the source. -/
  measureLink : Ty → String → MeasureLink := fun _ _ => .none
  /-- The least and the greatest integer a constant's declaration gives at
  the positions a read of it may select [CONST-2] (L3). -/
  constBounds : String → Option (Int × Int)
  /-- The paths at or below a reference parameter's referent that its
  function's effect row names, by function and parameter [EFF-1] (L6). -/
  rowPaths : String → String → List RowRegion
  /-- The storage slots a row's selector names, for each selector but an
  interval, which takes logical offsets (L3, L6). A row may name a slot no
  subscript selects, as a window's `next` is. A circular buffer's start is
  applied here, and `layoutSupport` lists it. On a private projection a slot
  is the position of the element. The inputs are the positions frozen at the
  call. -/
  rowSlots : Ty → Owned → SRowSelection → (String → Option Int) → Option (List Nat) :=
    fun _ _ _ _ => none
  /-- Physical support of a storage measure, relative to its base (L3).
  The length of a range capture has no such place. -/
  measurePath : Ty → Owned → String → Option Path := fun _ _ _ => none
  /-- The type of a map's entry, where the type is a map's [TYPE-12] (L3). No
  symbolic path steps to one, so such a type has no element. A caller may still
  pass a reference to an entry, which then lies in a slot of the map, its key
  the slot's number. -/
  entry : Ty → Option Ty := fun _ => none
  /-- Whether the path leads from a value of the type to one of its descriptor
  words, to which a reference that is only read may refer [TYPE-2] (L3). It
  names those that hold no measure of the setting too, such as the length of
  selected map entries. -/
  word : Ty → Path → Bool := fun _ _ => false
  /-- Further descriptors determining a lookup, such as the start
  of a circular buffer. The measured word itself is included by
  layoutPaths, including the length word for an ordinary index. -/
  layoutSupport : Ty → Owned → LayoutQuery → List Path := fun _ _ _ => []
  /-- Whether finding the slot of a subscript (`none`) or the value of a
  measure (its name) may read the word that stores a measure, in any value of
  a type [TYPE-12] (L3). A change of a word it does not read keeps what it
  finds. A setting that says nothing says that every word may be read. -/
  lookupReads : Ty → Option String → String → Bool := fun _ _ _ => true
  /-- The entries a function's effect row writes, including their
  selectors and terminal operations [EFF-1] (L6). -/
  rowWrites : String → List (String × RowRegion)
  /-- The operation table row a function is the record of, where it is one, or
  the construction it is, with its type arguments, where that gives what its
  result holds [OP-17, OP-13] (L5). -/
  rowOp : String → Option String := fun _ => none
  /-- What an operation table row gives at its operands, a reference operand
  being the window it names: each such window's content after the row, in
  operand order, and the row's result; none where the cells give none
  [OP-17] (L5). A construction gives no window, and its result as
  `Prelude.constructionResult` has it [OP-13]. -/
  rowStored : String → List (Ty × Owned) → Option (List Owned × Owned) := fun _ _ => none
  /-- The reference parameters of a function that is the record of an operation
  table row, in the order of the windows `rowStored` gives, each with the place
  of its operand among the row's [OP-17] (L5, L6). A setting that says nothing
  has no fact of what a row keeps (`StateLaws.row_keeps`). -/
  rowRefs : String → List (String × Nat) := fun _ => []
  /-- The functions of a function's component of the call graph [CALL-6]
  (L6). -/
  component : String → List String
  /-- An invariant a type carries, as a clause over its binder [INV-2]
  (L11). -/
  carriedClause : Carried → String × Stated
  /-- The theory step of the one derivation: whether a set of relations is
  contradictory, with no instance formed, no definition opened and no case
  split [DER-1] (L9). -/
  theoryContra : List Rel → Bool
  /-- The least integer `c` for which the theory step finds `F >= c + 1`
  contradictory with a set of relations, where one exists [DER-1] (L9).
  `TheorySup` states that it is that least integer. -/
  theorySup : List Rel → Term → Option Int
  /-- The steps to the parts one step below a value of a type, each with the
  type it leads to, in STATE-4's order: a struct's fields or the fields of an
  enum's variants, as declared, then a `Box`'s content [TYPE-12] (L3). Every
  field and payload field of the type is among them (`StateLaws.steps_fields`,
  `StateLaws.steps_payloads`): a header finds by them the parts a write below
  an unknown tail may change [STATE-5]. -/
  partSteps : Ty → List (SStep × Ty)
  /-- The most such steps below one another in a value of a type of the
  program, with at most one of them into a payload (L3). -/
  partDepth : Nat
  /-- How many of the integers and measures of a joined value's type a join
  bounds [STATE-4]. A fixture lowers it. -/
  partCeiling : Nat := 512

def StateSetting.fullMeasureFacts (σ : StateSetting) (ty : σ.Ty) (m : String) (x y : Term) : List Rel :=
  σ.measureFacts ty m x y ++ (σ.measureLink ty m).relations x y

/-- Synthetic join placement only establishes the measured word. -/
def StateSetting.readFacts (σ : StateSetting) (linked : Bool) (ty : σ.Ty) (m : String) (x y : Term) : List Rel :=
  if linked then σ.fullMeasureFacts ty m x y else σ.measureFacts ty m x y

/-- Whether a subscript of a type selects one element: it does unless the type
is a run of segments, where it selects a segment [TYPE-12, REF-4]. A setting
that gives no cells has no such type. -/
def StateSetting.selectsElement (σ : StateSetting) (ty : σ.Ty) : Bool :=
  σ.rangeCells.all fun tc => !tc.segmented ty

/-- Whether field and payload steps can account for this node in an equality
proof. A layout may have hidden storage even when there is no subscript. -/
def StateSetting.equalityNode (σ : StateSetting) (t : σ.Ty) : Bool :=
  σ.isEquality t && (σ.element t).isNone &&
    σ.rangeCells.all fun tc => !tc.handle t && !tc.keySet t && !tc.cell t && (tc.elem t).isNone

-- spec STATE-3 615ddf22e2e33a95
/-- Whether the results of row `r` at two lists of operands are one value:
the operands are one in order, or in the other order where the row's two
operands may stand in either [STATE-3]. `same` says which two operands are
one. -/
def StateSetting.sameOperands (σ : StateSetting) (same : String → String → Bool) (r : String)
    (xs ys : List String) : Bool :=
  (xs.length == ys.length && (xs.zip ys).all fun (x, y) => same x y) ||
    (σ.commutes r && match xs, ys with
      | [a, b], [c, d] => same a d && same b c
      | _, _ => false)

/-- The measures a type has, in the order of its Measures cell [TYPE-12]. -/
def StateSetting.partMeasures (σ : StateSetting) (ty : σ.Ty) : List String :=
  ["len", "cap", "head", "pages.len", "bytes"].filter (σ.hasMeasure ty)

/-- Whether a step enters a payload. -/
def SStep.isPayload : SStep → Bool
  | .payload _ _ => true
  | _ => false

/-- The steps below a value of a type, none into a payload where one is
entered above. -/
def StateSetting.partsBelow (σ : StateSetting) (entered : Bool) (ty : σ.Ty) : List (SStep × σ.Ty) :=
  (σ.partSteps ty).filter fun s => !(entered && s.1.isPayload)

/-- Count each distinct subproblem once within a traversal. Two fields of
the same type contribute twice to the position, but share the count of
their descendants. Depth and the payload restriction both affect it. -/
def StateSetting.countParts (σ : StateSetting) (depth : Nat) (entered : Bool) (ty : σ.Ty)
    (seen : List (Nat × Bool × σ.Ty × Nat)) : Nat × List (Nat × Bool × σ.Ty × Nat) :=
  match seen.find? fun (d, e, t, _) => d == depth && e == entered && σ.sameTy t ty with
  | some (_, _, _, n) => (n, seen)
  | none =>
    let (n, seen) := if σ.isInteger ty then (1, seen) else
      let start := ((σ.partMeasures ty).length, seen)
      match depth with
      | 0 => start
      | d + 1 =>
        (σ.partsBelow entered ty).foldl (init := start) fun (k, acc) (s, t) =>
          let (m, acc) := σ.countParts d (entered || s.isPayload) t acc
          (k + m, acc)
    (n, (depth, entered, ty, n) :: seen)

/-- How many integers and measures a type has along at most `depth` steps, an
integer type itself. -/
def StateSetting.partCount (σ : StateSetting) (depth : Nat) (entered : Bool) (ty : σ.Ty) : Nat :=
  (σ.countParts depth entered ty []).1

/-- How many integers and measures a joined value's type has before the first
at or below a path, and a measure there, in STATE-4's order; none for a path
no part has. -/
def StateSetting.partPlace (σ : StateSetting) : Bool → σ.Ty → SPath → Option String → Option Nat
  | _, _, [], none => some 0
  | entered, ty, [], some m =>
    ((σ.partMeasures ty).findIdx? (· == m)).map fun k =>
      (σ.partsBelow entered ty).foldl
        (fun k s => k + σ.partCount σ.partDepth (entered || s.1.isPayload) s.2) k
  | entered, ty, s :: rest, m =>
    let below := σ.partsBelow entered ty
    (below.findIdx? (·.1 == s)).bind fun k => (below[k]?).bind fun at_ =>
      (σ.partPlace (entered || s.isPayload) at_.2 rest m).map fun place =>
        (below.take k).foldl (fun k s => k + σ.partCount σ.partDepth (entered || s.1.isPayload) s.2) place

-- spec STATE-4 98713d0603ac465f
/-- Whether a join bounds what a path, and a measure there, reads of a joined
value of a type: each measure below a subscript, and of the integers and
measures the type has along the paths of parts, in their order, the first
`partCeiling`. For a path to a value that is no integer, the first of those
below it. -/
def StateSetting.boundsPart (σ : StateSetting) (ty : σ.Ty) (p : SPath) (m : Option String) : Bool :=
  p.any (fun s => match s with | .index _ => true | _ => false) ||
    (σ.partPlace false ty p m).any fun place => decide (place < σ.partCeiling)

/-- The name `fixedLen` reads a type's `len` under, which no source name
spells. -/
def lenProbe : String := "%len"

/-- The `len` every value of a type has, where the type's Measures cell
states that `len` equals one literal [TYPE-12]. The cell's facts hold of
every value of the type (`StateLaws.measures`), and this one names no value,
so the length it fixes does not depend on the value; no value is passed to
read it. -/
def fixedLen (σ : StateSetting) (ty : σ.Ty) (base : Term) : Option Term :=
  (σ.measureFacts ty "len" base (.name lenProbe)).findSome? fun
    | .cmp .eq (.name y) (.lit bits signed z) => if y == lenProbe then some (.lit bits signed z) else none
    | _ => none

/-- The `len` of a base of a type [WIN-1]: the literal its type fixes
(`fixedLen`), and otherwise the base's measure. -/
def lenTerm (σ : StateSetting) (ty : σ.Ty) (base : Term) : Term :=
  (fixedLen σ ty base).getD (.measure base "len")

-- spec STATE-3 0aa549764f4f36aa
/-- The places a call of an operation table row changes, of those its effect
row writes: the entries whose value the row's Result value and Result facts
cells do not give as the value before the call [STATE-3, OP-17]. Growth keeps
the length, a ring's start and every element, so of the window in its cell it
changes the capacity alone. A ring's front row keeps the capacity, and moves
the start, so every logical offset names another element.

A row not listed changes what it writes. `insert_at`, `remove_at` and
`split_off` write every filled slot, though their cells give the elements
below the index as before. A header's subscripts stand for any offset
[STATE-5], so the elements below the index are among the places a header
takes as changed either way, and a larger list only leaves more to a value of
its own. A header reads this list. The state after one call takes what the row
gives each window from `rowStored`, and the row changes nothing else of the
window (`RowChanges`). -/
def changedPlaces (op : String) (writes : List (String × RowRegion)) : List (String × RowRegion) :=
  match op with
  | "grow" | "grow_paged" =>
    writes.map fun (r, w) => (r, { w with path := w.path ++ [SStep.field "inner"], selection := .measure "cap" })
  | "place_front" | "take_front" =>
    writes.flatMap fun (r, w) =>
      [(r, { w with selection := .measure "len" }), (r, { w with selection := .measure "head" }),
       (r, { w with selection := .all })]
  | _ => writes

/-- The places a call of a function changes, over its parameters: those of the
operation table row it is the record of, and otherwise the places its effect
row writes [STATE-3]. -/
def StateSetting.rowChanges (σ : StateSetting) (fn : String) : List (String × RowRegion) :=
  match σ.rowOp fn with
  | some op => changedPlaces op (σ.rowWrites fn)
  | none => σ.rowWrites fn

/-- Whether a call of a function changes less than its effect row writes, as
growth and a ring's front rows do. What the row gives is then all that says
which parts the call left as they were. -/
def StateSetting.changesLess (σ : StateSetting) (fn : String) : Bool :=
  σ.rowChanges fn != σ.rowWrites fn

/-- The places a call of a function changes of what its parameter `x` refers
to, each from there. -/
def StateSetting.changesOf (σ : StateSetting) (fn x : String) : List ChangedPlace :=
  (σ.rowChanges fn).filterMap fun (y, r) => if y == x then r.changed [] else none

/-- The relation `F >= c + 1`. -/
def atLeastNext (F : Term) (c : Int) : Rel :=
  .cmp .ge F (.lit 128 true (c + 1))

/-- `theorySup` gives the least integer for which the theory step finds the
form above it contradictory. -/
def TheorySup (σ : StateSetting) : Prop :=
  ∀ fs F c, σ.theorySup fs F = some c →
    σ.theoryContra (atLeastNext F c :: fs) = true ∧
      ∀ d, d < c → σ.theoryContra (atLeastNext F d :: fs) = false

end Kernel
