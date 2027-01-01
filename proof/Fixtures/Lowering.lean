import Lean
import Whitefoot.Attempts
import Whitefoot.OwnLiterals
import Whitefoot.OwnProofs.Interface
import Whitefoot.Prelude.MapRows
import Whitefoot.Prelude.Supplied
import Whitefoot.Walk
import Whitefoot.SecondCaseBodies

/-!
# A lowering of checked bodies to the machine, for the fixtures of part L4

The statements of part L4 speak of any code that realizes a checked program
(`RealizesProgram`). The construct table (part L2) will give the real code;
until then the fixtures run their bodies through this lowering, built from
what part L4 gives the construct table: the releases of each edge that
leaves scopes (`nodeReleases`, `edgeReleasesFor`) and the run-time
resolution of a written place (`resolvePlace`'s reads). A node of function
`fn` is the point `(fn, j)`, and its row makes, in order, the reads and
consumptions resolving its places takes, the accesses its events make, and
the control its last event gives.

`checkRun` runs the lowered code on the machine and checks, at every step a
frame is about to take, that the step realizes its node (`stepRealizes`)
under the values the run gave the captured symbols, that every frame of the
strand agrees with the analysis (`frameAgrees`, the invariant
`FramesAgree`), and that the conclusions of the statements with fixtures hold
there. It shows less than
`RealizesProgram`: only that these runs realize their programs.

`checkWalk` makes the same checks at every machine of every interleaving of
a code that starts strands, each strand judged in its mode, a strand waiting
at a join against the state on entry to its join's node, with the shape of
the strands (`shapeFindings`, `Strands.StrandsShape`).
-/

namespace OwnFixture

open Kernel

/-- The fixtures' types, named. -/
abbrev T := String

/-- Whether the program's entry has no parameter. -/
def entryHasNoParameter {Ty : Type} (prog : OwnProgram Ty) : Bool :=
  prog[0]?.all (·.params.isEmpty)

end OwnFixture

/-- The number of a source occurrence, which the fixtures write as its own
value where no step reads it; a loop header's identity has none. -/
def Kernel.Sym.own : Kernel.Sym → Nat
  | .at n => n
  | .header .. => 0

/-- A number a fixture passes where a captured symbol stands is the source
occurrence of that number, as a numeral is. -/
instance : Coe Nat Kernel.Sym := ⟨.at⟩

/-- The captured symbols the references a state holds valid name in their
locations, including projections from a cover's target (`Loc.syms`). -/
def Kernel.AState.heldSyms {Ty : Type} (a : Kernel.AState Ty) : List Kernel.Sym :=
  a.holders.flatMap fun h =>
    if h.invalid.isSome then [] else h.targets.flatMap Kernel.Loc.syms

namespace OwnFixture

open Kernel

/-- A row of the fixtures' type property table: the cells chapter 7 reads. -/
structure TRow where
  name : String
  copy : Bool := false
  dropStatus : DropStatus := .allowed
  fields : List String := []
  variants : List (List String) := []
  elem : Option String := none
  window : Bool := false
  ring : Bool := false
  rangeKind : Option RangeKind := none
  pageSize : Nat := 0
  segmented : Bool := false
  handle : Bool := false
  primitive : Bool := false
  cell : Bool := false
  releaseAction : Bool := false
  object : Option (ObjKind × String) := none
  keyed : Bool := false
  keySet : Bool := false
  entryView : Option String := none
  readOnly : Bool := false
  run : Bool := false
  size : Option Nat := none

/-- The types the fixtures name, each the type of a case it transcribes. -/
def rows : List TRow := [
  { name := "u64", copy := true, primitive := true },
  { name := "u8", copy := true, primitive := true },
  { name := "unit", copy := true, primitive := true },
  { name := "bool", copy := true, variants := [[], []] },
  { name := "Status", copy := true, fields := ["u8"] },
  { name := "Shared", handle := true, releaseAction := true, object := some (.shared, "u64") },
  { name := "SharedRead", handle := true, releaseAction := true, object := some (.shared, "u64"), readOnly := true },
  { name := "Shared<u8>", handle := true, releaseAction := true, object := some (.shared, "u8") },
  { name := "Shared<bool>", handle := true, releaseAction := true, object := some (.shared, "bool") },
  { name := "Shared<Slots<u64>>", handle := true, releaseAction := true, object := some (.shared, "Slots<u64>") },
  { name := "Shared<Outer>", handle := true, releaseAction := true, object := some (.shared, "Outer") },
  { name := "Shared<Deep>", handle := true, releaseAction := true, object := some (.shared, "Deep") },
  { name := "Shared<Slots<Box<u64>>>", handle := true, releaseAction := true,
    object := some (.shared, "Slots<Box<u64>>") },
  { name := "Shared<Shelves>", handle := true, releaseAction := true, object := some (.shared, "Shelves") },
  { name := "Shared<Ring<Shared>>", handle := true, releaseAction := true, object := some (.shared, "Ring<Shared>") },
  { name := "Shared<Link>", handle := true, releaseAction := true, object := some (.shared, "Link") },
  { name := "Link", variants := [[], ["Shared<Link>"]] },
  { name := "Box<u64>", fields := ["u64"], cell := true, releaseAction := true },
  { name := "Slots<u8>", elem := some "u8", window := true, rangeKind := some .contiguous },
  { name := "Box<Slots<u8>>", fields := ["Slots<u8>"], cell := true, releaseAction := true },
  { name := "Slots<Box<u64>>", elem := some "Box<u64>", window := true,
    rangeKind := some .contiguous },
  { name := "Array<u64>", copy := true, elem := some "u64", rangeKind := some .contiguous },
  { name := "ArrayPair", copy := true, fields := ["Array<u64>", "Array<u64>"] },
  { name := "Array<u8>", copy := true, elem := some "u8", rangeKind := some .contiguous },
  { name := "Range<u8>", copy := true, elem := some "u8", rangeKind := some .contiguous, run := true },
  { name := "Range<u64>", copy := true, elem := some "u64", rangeKind := some .contiguous, run := true },
  { name := "Range<Slots<u8>>", elem := some "Slots<u8>", rangeKind := some .contiguous, run := true },
  { name := "Range<Box<u64>>", elem := some "Box<u64>", rangeKind := some .contiguous, run := true },
  { name := "Paged<u64>", elem := some "u64", window := true, rangeKind := some .run, pageSize := 4 },
  { name := "PagedPair", fields := ["Paged<u64>", "Paged<u64>"] },
  { name := "Run<u64>", elem := some "u64", rangeKind := some .run, run := true },
  { name := "Ring<u64>", elem := some "u64", window := true, ring := true },
  { name := "Ring<Shared>", elem := some "Shared", window := true, ring := true },
  { name := "RingSlots", fields := ["Shared", "Shared"] },
  { name := "RingPair", fields := ["Ring<u64>", "Ring<u64>"] },
  { name := "Ring<Outer>", elem := some "Outer", window := true, ring := true },
  { name := "Rings", fields := ["Ring<Outer>", "Ring<Outer>"] },
  { name := "Ticket", dropStatus := .declaredNodrop, fields := ["u64"] },
  { name := "Token", fields := ["u64"] },
  { name := "Cell", fields := ["u64"] },
  { name := "Owner", fields := ["Array<u64>"] },
  { name := "Holder", fields := ["Box<u64>"] },
  { name := "Guard", dropStatus := .declaredNodrop, fields := ["Box<u64>"] },
  { name := "Parcel", dropStatus := .declaredNodrop, variants := [["Box<u64>"]] },
  { name := "Wrapper", dropStatus := .unavailable, fields := ["Guard"] },
  { name := "Keeper", dropStatus := .unavailable, fields := ["Ticket", "Box<u64>"] },
  { name := "Slots<u64>", elem := some "u64", window := true, rangeKind := some .contiguous },
  { name := "Pair", copy := true, fields := ["u64", "u64"] },
  { name := "Shelf", fields := ["Slots<u64>"] },
  { name := "Shelves", fields := ["Slots<Box<u64>>", "Slots<Box<u64>>"] },
  { name := "ByteShelves", fields := ["Slots<u8>", "Slots<u8>"] },
  { name := "Slots<Ticket>", dropStatus := .unavailable, elem := some "Ticket", window := true,
    rangeKind := some .contiguous },
  { name := "Chunk", dropStatus := .unavailable, fields := ["Slots<u8>", "Slots<Ticket>"] },
  { name := "Inner", fields := ["u64"] },
  { name := "Outer", fields := ["Inner", "u64"] },
  { name := "Deep", fields := ["Outer", "u64"] },
  { name := "OuterPair", fields := ["Outer", "Outer"] },
  { name := "Array<Outer>", elem := some "Outer", rangeKind := some .contiguous },
  { name := "Range<Outer>", elem := some "Outer", rangeKind := some .contiguous, run := true },
  { name := "E", variants := [["u64", "u64"], ["u64", "u64"]] },
  { name := "Slots<E>", elem := some "E", window := true, rangeKind := some .contiguous },
  { name := "Top", fields := ["Slots<E>", "Slots<E>"] },
  { name := "SlotChoice", variants := [["Slots<u64>"], ["Ring<u64>"]] },
  { name := "ChoicePair", fields := ["SlotChoice", "SlotChoice"] },
  { name := "BoxHandle", fields := ["Box<u64>", "Shared"] },
  { name := "NestedHandles", fields := ["BoxHandle", "Shared"] },
  { name := "Either", variants := [["Slots<u8>"], ["u64"]] },
  { name := "TokenOrCell", variants := [["Token"], ["Cell"]] },
  { name := "Ring<Slots<u64>>", elem := some "Slots<u64>", window := true, ring := true },
  { name := "PairE", fields := ["E", "E"] },
  { name := "EB", variants := [["Box<u64>"], ["u64"]] },
  { name := "PairEB", fields := ["EB", "EB"] },
  { name := "WindowRecord", fields := ["u64", "u64", "u64", "Cell"] },
  { name := "Shared<WindowRecord>", handle := true, releaseAction := true, object := some (.shared, "WindowRecord") },
  { name := "Shared<Slots<u64>>", handle := true, releaseAction := true, object := some (.shared, "Slots<u64>") },
  { name := "Opt<u64>", variants := [[], ["u64"]] },
  { name := "Opt<Three>", variants := [[], ["u64"], ["u64"]] },
  { name := "Map<Three>", elem := some "Opt<Three>", releaseAction := true, keyed := true },
  { name := "Map<u64>", elem := some "Opt<u64>", releaseAction := true, keyed := true },
  { name := "Option<u8>", copy := true, variants := [[], ["u8"]] },
  { name := "Map<u8>", elem := some "Option<u8>", keyed := true, releaseAction := true },
  { name := "KeySet", keySet := true, releaseAction := true },
  { name := "Entries<u8>", elem := some "Option<u8>", entryView := some "Option<u8>" },
  { name := "MapPair", fields := ["Map<u8>", "Map<u8>"] },
  { name := "Option<Three>", variants := [[], ["Box<u64>"], ["Box<u64>"]] },
  { name := "Map<Three>", elem := some "Option<Three>", keyed := true, releaseAction := true },
  { name := "Shared<Map<u8>>", handle := true, releaseAction := true, object := some (.shared, "Map<u8>") },
  { name := "Option<Box<u64>>", variants := [[], ["Box<u64>"]] },
  { name := "Map<Box<u64>>", elem := some "Option<Box<u64>>", keyed := true, releaseAction := true },
  { name := "CancelState", fields := ["bool"] },
  { name := "Shared<CancelState>", handle := true, releaseAction := true, object := some (.shared, "CancelState") },
  { name := "SharedRead<CancelState>", handle := true, releaseAction := true, object := some (.shared, "CancelState"),
    readOnly := true },
  { name := "CancelSource", fields := ["Shared<CancelState>"] },
  { name := "CancelWatch", fields := ["SharedRead<CancelState>"] },
  { name := "Option<Map<u8>>", variants := [[], ["Map<u8>"]] },
  { name := "Map<Map<u8>>", elem := some "Option<Map<u8>>", keyed := true, releaseAction := true },
  { name := "Entries<Map<u8>>", elem := some "Option<Map<u8>>", entryView := some "Option<Map<u8>>" },
  { name := "WinNode", fields := ["Slots<WinNode>"] },
  { name := "Slots<WinNode>", elem := some "WinNode", window := true, rangeKind := some .contiguous },
  { name := "HandlePair", fields := ["Shared", "Shared<u8>"] },
  { name := "HandleChoice", variants := [["Shared"], ["Shared<u8>"]] },
  { name := "Frozen<KeySet>", handle := true, releaseAction := true, object := some (.frozen, "KeySet") },
  { name := "Frozen<u64>", handle := true, releaseAction := true, object := some (.frozen, "u64") },
  { name := "Frozen<Frozen<u64>>", handle := true, releaseAction := true, object := some (.frozen, "Frozen<u64>") },
  { name := "DecisionState", copy := true, variants := [[], [], []] },
  { name := "DecisionCell", handle := true, releaseAction := true, object := some (.word, "DecisionState") },
  { name := "Option<u64>", copy := true, variants := [[], ["u64"]] },
  { name := "Shared<FrozenLink>", handle := true, releaseAction := true, object := some (.shared, "FrozenLink") },
  { name := "FrozenLink", variants := [[], ["Shared<FrozenLink>", "Frozen<Frozen<u64>>"]] },
  { name := "Frozen<DecisionState>", handle := true, releaseAction := true, object := some (.frozen, "DecisionState") },
  { name := "Shared<DecisionState>", handle := true, releaseAction := true, object := some (.shared, "DecisionState") },
  { name := "Verdict", fields := ["DecisionCell", "u8"] },
  { name := "Shared<Verdict>", handle := true, releaseAction := true, object := some (.shared, "Verdict") }]

/-- The row of a type, or the default row. -/
def row (t : T) : TRow := (rows.find? (·.name == t)).getD { name := t }

/-- The subscript cell: a ring's slot is `(head + i) mod cap`, read from its
descriptor; every other subscript selects slot `i`. -/
def subscriptOf (t : T) : Subscript :=
  if (row t).ring then
    { injective := true, reads := true, slot := fun h c i => if c == 0 then 0 else (h + i) % c }
  else { injective := true, reads := false, slot := fun _ _ i => i }

/-- The values of the fixtures' three primitive types [TYPE-1]. -/
def scalarOf (t : T) (v : Owned) : Bool :=
  if t == "u64" then v.isInt 64 false
  else if t == "u8" then v.isInt 8 false
  else t == "unit" && v.isUnit

/-- The cells chapter 7 reads, from `rows`. -/
def cells : TypeCells T where
  copy t := (row t).copy
  dropStatus t := (row t).dropStatus
  fields t := (row t).fields
  variants t := (row t).variants
  elem t := (row t).elem
  window t := (row t).window
  subscript := subscriptOf
  rangeKind t := (row t).rangeKind
  pageSize t := (row t).pageSize
  segmentExtent _ _ _ := none
  segmented t := (row t).segmented
  handle t := (row t).handle
  primitive t := (row t).primitive
  scalar := scalarOf
  cell t := (row t).cell
  releaseAction t := (row t).releaseAction
  word := "u64"
  size t := (row t).size
  noValue t := (row t).run
  object t := (row t).object
  keyed t := (row t).keyed
  keySet t := (row t).keySet
  entryView t := (row t).entryView
  readOnly t := (row t).readOnly
  run t := (row t).run

/-! ## Values -/

/-- A `u64`. -/
def u (n : Nat) : Owned := .int 64 false n

/-- A `Bool`. -/
def bool (b : Bool) : Owned := Owned.bool b

/-- An exit status reporting a code. -/
def status (n : Nat) : Owned := .agg false 0 (.full (.int 8 false n) .nil)

/-- A storage value in the model's layout: `len`, `cap`, `head` and the slots. -/
def storage (len cap head : Nat) (slots : List (Option Owned)) : Owned :=
  .agg false 0 (.full (u len) (.full (u cap) (.full (u head) (.full (.agg false 0 (Parts.ofList slots)) .nil))))

/-- A run of segments in the model's layout: its segment count as `len`, its
element total as `cap`, `head` 0, its elements as the slots and its boundaries
after them [OP-13]. -/
def segmentRunOf (count : Nat) (bounds : List Nat) (elems : List Owned) : Owned :=
  .agg false 0 (.full (u count) (.full (u elems.length) (.full (u 0)
    (.full (.agg false 0 (Parts.ofList (elems.map some)))
      (.full (.agg false 0 (Parts.ofList (bounds.map fun b => some (u b)))) .nil)))))

/-- A struct of parts. -/
def strct (ps : List Owned) : Owned := .agg false 0 (Parts.ofList (ps.map some))

/-- A heap cell holding a value. -/
def boxed (v : Owned) : Owned := .agg true 0 (.full v .nil)

/-- The number an integer value holds. -/
def natOf : Held → Nat
  | .owned (.int _ _ n) => n.toNat
  | _ => 0

/-! ## Places of a body -/

/-- The whole binding. -/
def B (x : String) : RPlace T := ⟨.binding x, []⟩

/-- A place rooted in a binding. -/
def at_ (x : String) (s : List (StepR T)) : RPlace T := ⟨.binding x, s⟩

/-- A place through a reference variable. -/
def via (r : String) (s : List (StepR T) := []) : RPlace T := ⟨.binding r, .deref :: s⟩

/-- A consumption. -/
def mv (p : RPlace T) : Leaf T := .use p .move

/-- A bare use. -/
def bare (p : RPlace T) : Leaf T := .use p .bare

/-- A literal. -/
def lit (v : Owned) : Leaf T := .lit v

/-- A node. -/
def nd (evs : List (Ev T)) (succ : List Nat) (back : Option Nat := none) (counted : Option String := none) :
    Node T :=
  { evs, succ, back, counted }

/-! ## The lowering -/

/-- A point: a function and a node. -/
abbrev Pt := Nat × Nat

/-- The lowering launches no parallel group, so no point of it is a member's.
The points of one code that save references are read by `Lowered.reading`. -/
instance : PointReading Pt := {}

/-- A program with the derivation's answers, which the lowering reads, the
changes `patch` makes to the lowering's rows at some points: the code of a
counterexample, which departs from the lowering there, or the value of an
operation chapter 7's events do not model, written where a node writes the
aggregate of its operands (`Fixtures/SecondCase.lean`), the value the code
gives each named constant, whose release does no work and whose names are
distinct (`Code.consts`), and the tests of atomic statements' guards, which
the program's events name only by the places they read. -/
structure Lowered where
  prog : OwnProgram T
  facts : List (Nat × Query T) := []
  nodeFacts : List (Pt × Query T) := []
  patch : List (Pt × (Row Pt → Row Pt)) := []
  consts : List (String × Owned) := []
  /-- The test of the guard of the atomic statement whose binding is the
  second name in the function the first names, over the values its guard's
  places hold, in order; a statement listed nowhere tests `true`. -/
  guards : List ((Nat × String) × (List Held → Bool)) := []
  /-- The states on entry to the nodes of a function the analysis gives
  (`analyzeBody`), as a literal the rows read for the function the first
  names, so that the kernel, which follows every interleaving of a code
  (`walk`), does not analyze its body again at each step; a function listed
  nowhere is analyzed. `Lowered.insAgree` checks the list. -/
  ins : List (Nat × List (Option (AState T))) := []
  /-- The references saved at the points a node of preparations goes to. A
  point is a number here, so the code states them for its one run. -/
  saved : List (Pt × List (String × Held)) := []
  consts_static : consts.all (fun x => !x.2.releaseWork) = true := by decide
  consts_names : (consts.map (·.1)).Nodup := by decide

/-- The points of a code, with the references it states they save. -/
@[reducible] def Lowered.reading (L : Lowered) : PointReading Pt := { saved := fun q => L.saved.lookup q }

/-- A row with each value it writes changed by `f`, given the place it
writes, and the control it ends with changed by `g`. -/
def patchRow (f : Place → Held → Held) (g : Control Pt → Control Pt) : Row Pt → Row Pt
  | .read p k => .read p fun h => patchRow f g (k h)
  | .consume p k mark => .consume p (fun h => patchRow f g (k h)) mark
  | .write p v next => .write p (f p v) (patchRow f g next)
  | .claim p u k => .claim p u fun h => patchRow f g (k h)
  | .outside why => .outside why
  | .finish c => .finish (g c)

/-- A self-tail transfer whose arguments bind what `f` gives for each name and
the value bound to it; another control as it is. -/
def tailBinds (f : String → Held → Held) : Control Pt → Control Pt
  | .tail entry args rel => .tail entry (args.map fun (x, h) => (x, f x h)) rel
  | c => c

/-- The derivation gives the function's facts and those specific to this node.
A bound on a reference may hold only at the node where it is used. -/
def Lowered.pr (L : Lowered) (fn j : Nat) (q : Query T) : Bool :=
  L.facts.contains (fn, q) || L.nodeFacts.contains ((fn, j), q)

/-- Go on from the value of a captured symbol: the binding it is read from,
or, for a literal, its own number. -/
def withSym (b : Body T) (act : ActId) (i : Sym) (k : Nat → Row Pt) : Row Pt :=
  match b.syms.find? (·.1 == i) with
  | some (_, x) => .read (Place.binding act x) fun h => k (natOf h)
  | none => k i.own

/-- Go on from descriptor words of the storage at `q`, read in order. -/
def withWords (q : Place) : List Nat → (List Nat → Row Pt) → Row Pt
  | [], k => k []
  | w :: rest, k => .read (q.below [w]) fun h => withWords q rest fun vs => k (natOf h :: vs)

/-- The slots of offsets of the storage at `q`. -/
def slotsAt (t : T) (q : Place) (h c : Nat) (offs : List Nat) : List Place :=
  offs.map fun j => q.below [Layout.slots, (subscriptOf t).slot h c j]

/-- Go on from the head and capacity a subscript reads, or zeros. -/
def withShape (t : T) (q : Place) (k : Nat → Nat → Row Pt) : Row Pt :=
  if (subscriptOf t).reads then withWords q [Layout.head, Layout.cap] fun vs => k (vs.getD 0 0) (vs.getD 1 0)
  else k 0 0

/-- One step of a place resolved at run time, with the reads it takes, in
the order `resolveAccesses` gives them. -/
def stepRow (b : Body T) (act : ActId) (sel : Sel) (s : StepR T) (k : Sel → Row Pt) : Row Pt :=
  match sel, s with
  | sel, .deref => k sel
  | .one q, .field i => k (.one (q.below [i]))
  | .one q, .payload _ i => k (.one (q.below [i]))
  | .one q, .measure m => k (.one (q.below [m]))
  | .one q, .index t i =>
    withSym b act i fun n => withShape t q fun h c => k (.one (q.below [Layout.slots, (subscriptOf t).slot h c n]))
  | .elems _ es, .index _ i =>
    withSym b act i fun n =>
      match es[n]? with
      | some q => k (.one q)
      | none => .outside "a subscript past the elements of a range"
  | .one q, .range t lo hi =>
    withSym b act lo fun l => withSym b act hi fun h' =>
      withShape t q fun h c => k (.elems (q.run.advance l) (slotsAt t q h c (offsets l h')))
  | .elems base es, .range _ lo hi =>
    if base.keyed then .outside "a range of selected entries" else
    withSym b act lo fun l => withSym b act hi fun h' => k (.elems (base.advance l) ((es.drop l).take (h' - l)))
  | .elems base es, .measure m =>
    if m == Layout.len && base.keyed then k (.one (base.below [Layout.lengths, es.length]))
    else .outside "a measure of a range that no place holds"
  | .one q, .page t p =>
    withSym b act p fun n => withWords q [Layout.len] fun lens =>
      let bsz := cells.pageSize t
      withShape t q fun h c => k (.elems (q.run.advance (n * bsz)) (slotsAt t q h c (offsets (n * bsz) (min ((n + 1) * bsz) (lens.getD 0 0)))))
  | .one q, .key i =>
    match b.syms.find? (·.1 == i) with
    | some (_, x) =>
      .read (Place.binding act x) fun bytes => .mapEntry (.ref q) bytes fun entry =>
        match entry with
        | .ref e _ => k (.one e)
        | _ => .outside "a key that names no entry"
    | none => .outside "a key captured from no reference"
  | _, _ => .outside "a step this lowering does not resolve"

/-- The steps of a place resolved at run time. -/
def stepsRow (b : Body T) (act : ActId) : Sel → List (StepR T) → (Sel → Row Pt) → Row Pt
  | sel, [], k => k sel
  | sel, s :: rest, k => stepRow b act sel s fun sel' => stepsRow b act sel' rest k

/-- A written place resolved at run time [REF-1]: through a reference
variable, the place or the elements it holds, captured when it was formed. -/
def captureRow (b : Body T) (act : ActId) (p : RPlace T) (k : List Place → Sel → Row Pt) : Row Pt :=
  match p.root, p.steps with
  | .binding r, .deref :: rest =>
    if b.isRef r then
      .read (Place.binding act r) fun h =>
        match h with
        | .ref q _ => stepsRow b act (.one q) rest (k h.selectors)
        | .range base es _ => stepsRow b act (.elems base es) rest (k h.selectors)
        | _ => .outside "a reference variable that holds no reference"
    else stepsRow b act (.one (Place.binding act r)) p.steps (k [])
  | .binding x, steps => stepsRow b act (.one (Place.binding act x)) steps (k [])
  | .constant c, steps => stepsRow b act (.one ⟨.constant c, []⟩) steps (k [])
  | .state x, steps =>
    .read (Place.binding act x) fun hv =>
      match hv with
      | .ref q _ => stepsRow b act (.one q) steps (k [])
      | _ => .outside "an atomic statement's binding that holds no reference"
  | .refParam _, _ => .outside "a written place is never rooted in a parameter's target"

/-- A read or write uses the selected targets only. -/
def resolveRow (b : Body T) (act : ActId) (p : RPlace T) (k : Sel → Row Pt) : Row Pt :=
  captureRow b act p fun _ => k

/-- Go on from one place a resolution selects. -/
def onePlace (sel : Sel) (k : Place → Row Pt) : Row Pt :=
  match sel with
  | .one q => k q
  | .elems _ _ => .outside "a range used as one place"

/-- A place read by value: the length a range reference captured is counted
from the reference, which alone is read. -/
def readRow (b : Body T) (act : ActId) (p : RPlace T) (k : Held → Row Pt) : Row Pt :=
  match p.root, isCapturedLength cells b p with
  | .binding r, true =>
    .read (Place.binding act r) fun h =>
      match h with
      | .range _ es _ => k (.owned (.int 64 false es.length))
      | _ => .outside "a captured length of no range"
  | _, _ => resolveRow b act p fun sel => onePlace sel fun q => .read q k

/-- An operand: its resolution, then a read of a bare place or a consumption. -/
def leafRow (b : Body T) (act : ActId) : Leaf T → (Held → Row Pt) → Row Pt
  | .lit v, k => k (.owned v)
  | .use p .bare, k => readRow b act p k
  | .use p .move, k => resolveRow b act p fun sel => onePlace sel fun q => .consume q k

/-- Operands in order. -/
def leavesRow (b : Body T) (act : ActId) : List (Leaf T) → (List Held → Row Pt) → Row Pt
  | [], k => k []
  | l :: ls, k => leafRow b act l fun h => leavesRow b act ls fun hs => k (h :: hs)

/-- The owned value a held value is, or unit. -/
def ownedOf : Held → Owned
  | .owned v => v
  | _ => .unit

/-- The value a computed source gives from its operands' values. The
lowering cannot compute an operation chapter 7 does not model, so it writes
the aggregate of its operands' values in its place, which a fixture's patch
replaces with the operation's value (`Lowered.patch`); unpatched, it is not
of the operation's result type, and realization refuses the write
(`writesMatchSources`). -/
def srcValue : Src T → List Held → Held
  | .leaf _, h :: _ => h
  | .agg heap tag _, hs => .owned (.agg heap tag (Parts.ofList (hs.map fun h => some (ownedOf h))))
  | .op _ _, hs => .owned (.agg false 0 (Parts.ofList (hs.map fun h => some (ownedOf h))))
  | _, _ => .owned .unit

/-- The values a return gives, one for each source in order, from the values
`hs` its operands hold; none where a source is a reference. -/
def returned : List (Src T) → List Held → Option (List Owned)
  | [], _ => some []
  | s :: ss, hs =>
    match srcValue s (hs.take s.leaves.length), returned ss (hs.drop s.leaves.length) with
    | .owned v, some vs => some (v :: vs)
    | _, _ => none

/-- A call's arguments: an owned operand's value, or the reference a place
forms. -/
def argsRow (b : Body T) (act : ActId) : List (Arg T) → (List Held → Row Pt) → Row Pt
  | [], k => k []
  | .own l :: as, k => leafRow b act l fun h => argsRow b act as fun hs => k (h :: hs)
  | .ref p :: as, k => captureRow b act p fun ks sel => argsRow b act as fun hs => k (sel.capture ks :: hs)

/-- Writes of values to bindings, in order. -/
def writesRow (act : ActId) : List (String × Held) → Row Pt → Row Pt
  | [], next => next
  | (x, v) :: rest, next => .write (Place.binding act x) v (writesRow act rest next)

/-- The bindings a call makes in its callee `cb`'s activation of the values
`hs` it passes: each parameter's, then each reference parameter's entry target
(`Body.boundNames`). -/
def bindingsOf (cb : Option (Body T)) (hs : List Held) : List (String × Held) :=
  match cb with
  | none => []
  | some cb =>
    let ps := cb.params.zip hs
    ps.map (fun (p, h) => (p.1, h)) ++ (ps.filter (·.1.2.2 == .ref)).map fun (p, h) => (entryName p.1, h)

/-- The machine path of a static path of fields and payload fields. -/
def stepsPath : List (StepR T) → Option Path
  | [] => some []
  | .field i :: rest => (stepsPath rest).map (i :: ·)
  | .payload _ i :: rest => (stepsPath rest).map (i :: ·)
  | _ => none

/-- The machine place of a release location. -/
def releasePlace (act : ActId) : Loc T → Option Place
  | .path ⟨.binding x, s⟩ => (stepsPath s).map fun p => ⟨.binding act x, p⟩
  | _ => none

/-- The place of the state a guard's place names through a binding of the
atomic statement: `named` pairs each binding with the object whose whole state
it refers to [SHARE-2]. -/
def guardPlace (named : List (String × ObjId)) (p : RPlace T) : Option Place :=
  match p.root, p.steps with
  | .binding y, .deref :: rest => (named.lookup y).bind fun o => (stepsPath rest).map fun path => ⟨.state o, path⟩
  | _, _ => none

/-- Go on from the objects the handles at `ps` name, read in order. -/
def handlesRow (b : Body T) (act : ActId) : List (RPlace T) → (List ObjId → Row Pt) → Row Pt
  | [], k => k []
  | p :: ps, k =>
    resolveRow b act p fun sel => onePlace sel fun q =>
      .read q fun hv =>
        match hv with
        | .owned (.handle o) => handlesRow b act ps fun os => k (o :: os)
        | _ => .outside "an atomic statement's handle place that holds no handle"

/-- A guard's test: a read of each of its places in order, then `test` of the
values read. -/
def guardTest (ps : List Place) (test : List Held → Bool) : Test :=
  let rec go : List Place → List Held → Test
    | [], acc => .result (test acc.reverse)
    | p :: rest, acc => .read p fun v => go rest (v :: acc)
  go ps []

/-- The test of the guard of the atomic statement whose binding is `x` in
function `fn`; `true` for a statement `guards` does not list. -/
def Lowered.guardOf (L : Lowered) (fn : Nat) (x : String) : List Held → Bool :=
  ((L.guards.find? (·.1 == (fn, x))).map (·.2)).getD fun _ => true

/-- The successor `k` of a node; with none, the loop head its backedge
returns to. -/
def succAt (node : Node T) (k : Nat) : Nat := node.succ.getD k (node.back.getD 0)

/-- The step of an event that is not its node's last, the node's event at
index `k`, which names its temporaries. -/
def evRow (c : Ctx T) (b : Body T) (act : ActId) (st : AState T) (k : Nat) (e : Ev T) (next : Row Pt) :
    Row Pt :=
  match e with
  | .init x s => leavesRow b act s.leaves fun hs => .write (Place.binding act x) (srcValue s hs) next
  | .assign p s =>
    leavesRow b act s.leaves fun hs =>
      let st' := (useLeaves c st s.leaves).1
      resolveRow b act p fun sel => onePlace sel fun q =>
        match targetJudgment c st' p with
        | .displaces =>
          .read q fun old => .write (Place.binding act (tempName "old" k)) old (.write q (srcValue s hs) next)
        | _ => .write q (srcValue s hs) next
  | .swap p q =>
    if e.valueWrites.any b.isRef then .outside "an exchange of reference bindings" else
    resolveRow b act p fun left => onePlace left fun x =>
      resolveRow b act q fun right => onePlace right fun y =>
        .read x fun a => .read y fun d => .write x d (.write y a next)
  | .read p => readRow b act p fun _ => next
  | .prepareRef x => .read (Place.binding act x) fun _ => next
  | .formRef r p => captureRow b act p fun ks sel => .write (Place.binding act r) (sel.capture ks) next
  | .formRange r base lo hi =>
    match b.placeTy cells base with
    | some t => captureRow b act (base.extend [.range t lo hi]) fun ks sel => .write (Place.binding act r) (sel.capture ks) next
    | none => .outside "a range over a base of no known type"
  | .formEntries r m keys _ =>
    captureRow b act m fun ks sel => onePlace sel fun q =>
      captureRow b act keys fun ks' sel' => onePlace sel' fun s =>
        .mapEntries (.ref q ks) (.ref s ks') fun h => .write (Place.binding act r) h next
  | .destructure l bs cov =>
    leafRow b act l fun h =>
      let part := fun (i : Nat) => Held.owned (((ownedOf h).at? [i]).getD .unit)
      writesRow act ((bs.map fun (x, i) => (x, part i)) ++ cov.map fun i => (coverName k i, part i)) next
  | .select l _ bs cov =>
    leafRow b act l fun h =>
      let part := fun (i : Nat) => Held.owned (((ownedOf h).at? [i]).getD .unit)
      writesRow act ((bs.map fun (x, i) => (x, part i)) ++ cov.map fun i => (coverName k i, part i)) next
  | .call _ _ _ _ true => .outside "a self-tail call without its scope exit"
  | .pop base x =>
    match b.placeTy cells base with
    | some t =>
      resolveRow b act base fun sel => onePlace sel fun q =>
        withWords q [Layout.len, Layout.head, Layout.cap] fun vs =>
          let n := vs.getD 0 0
          let slot := q.below [Layout.slots, (subscriptOf t).slot (vs.getD 1 0) (vs.getD 2 0) (n - 1)]
          .consume slot fun v => .write (q.below [Layout.len]) (.owned (u (n - 1))) (.write (Place.binding act x) v next)
    | none => .outside "a window operation on a base of no known type"
  | _ => .outside "an event this lowering does not lower"

/-- The control of a call of function `f` that passes `hs` and whose result goes
to `dest`. A call of a host function is a host call, which carries the owned
values and names the places the row lets the host write [HOST-2]. A call of
`exit_now` ends the execution whether it binds its result or not (appendix B),
with its first argument as the code, and so does one that binds none, which
the machine's host call has no place for. -/
def callControl (L : Lowered) (f : Nat) (hs : List Held) (dest : List Place) (next : Pt) : Control Pt :=
  match (L.prog[f]?).bind fun cb => cb.host.map fun h => (cb, h) with
  | none => .call (f, 0) (bindingsOf L.prog[f]? hs) dest next
  | some (cb, h) =>
    let owned := hs.filterMap fun
      | .owned v => some v
      | _ => none
    match h.name == "exit_now", dest with
    | false, d :: _ => .host h.name owned h.waits d ((hostWriteTargets cells cb hs).map (·.1)) next
    | _, _ =>
      .endExecution h.name owned (.owned (.agg false 0 (Parts.ofList (owned.take 1 |>.map some)))) dest.head?

/-- The step of the last event of a node, the node's event at index `k`,
which ends with its control; `rel` and `ends` are the node's releases and the
bindings that leave scope. -/
def lastRow (L : Lowered) (c : Ctx T) (b : Body T) (fn : Nat) (act : ActId) (node : Node T) (st : AState T)
    (rel : List (Place × (Owned → List ObjId))) (ends : List String) (k : Nat) (e : Ev T) : Row Pt :=
  let next := (fn, succAt node 0)
  match e with
  | .scopeExit _ => .finish (.scopeExit ends rel next)
  | .call f args _ dests false =>
    argsRow b act args fun hs => .finish (callControl L f hs (dests.map (Place.binding act)) next)
  | .update p f args _ =>
    resolveRow b act p fun sel => onePlace sel fun q =>
      let rest := fun (h : Held) => argsRow b act args fun hs =>
        .finish (callControl L f (h :: hs) [q] next)
      if targetConsumed c p then .consume q rest true else .read q rest
  | .ret ss _ =>
    leavesRow b act (ss.flatMap Src.leaves) fun hs =>
      match returned ss hs with
      | some vs => .finish (.ret vs)
      | none => .outside whyReturnRef
  | .share x s t =>
    let kind := ((b.decl? x).bind fun d => (cells.object d.1).map (·.1)).getD .shared
    leavesRow b act s.leaves fun hs =>
      .finish (.create kind (releaseWalk cells t) (ownedOf (srcValue s hs)) (Place.binding act x) next)
  | .start f args dest =>
    leavesRow b act args fun hs =>
      let walk := startResultWalk cells L.prog[f]? dest.isSome
      .finish (.start (f, 0) (bindingsOf L.prog[f]? hs) (dest.map (Place.binding act)) next walk)
  | .join => .finish (.join next)
  | .joinOne x => .finish (.joinOne (Place.binding act x) next)
  | .input x _ => .finish (.input (Place.binding act x) next)
  | .handle x h =>
    resolveRow b act h fun sel => onePlace sel fun q =>
      .read q fun hv =>
        match hv with
        | .owned (.handle o) => .finish (.share o (Place.binding act x) next)
        | _ => .outside "a further handle of a place that holds no handle"
  | .close x y =>
    .write (Place.binding act x) (.owned (.agg false 0 .nil))
      (.finish (.close (Place.binding act y) (Place.binding act x) next))
  | .atomicBegin x h g =>
    let named := g.named x h
    handlesRow b act (named.map (·.2)) fun os =>
      let binds := (named.map (·.1)).zip os
      let at_ := min g.before g.beside.length
      match os[at_]?, g.guard.mapM (guardPlace binds) with
      | some o, some ps =>
        writesRow act (binds.map fun (y, i) => (y, .ref ⟨.state i, []⟩))
          (.finish (.atomicBegin o { beside := os.eraseIdx at_, test := fun _ => guardTest ps (L.guardOf fn x) } next))
      | none, _ => .outside "an atomic statement that names no target"
      | _, none => .outside "a guard's place this lowering does not resolve"
  | .atomicEnd _ => .finish (.atomicEnd next)
  | .branch p =>
    resolveRow b act p fun sel => onePlace sel fun q =>
      .read q fun h => .finish (.goto (fn, succAt node (if (ownedOf h).isTrue then 0 else 1)))
  | .test p v =>
    resolveRow b act p fun sel => onePlace sel fun q =>
      .read q fun h =>
        let tag := match ownedOf h with
          | .agg _ t _ => t
          | _ => v + 1
        .finish (.goto (fn, succAt node (if tag == v then 0 else 1)))
  | e => evRow c b act st k e (.finish (.goto next))

/-- The row of a node that reads or claims the word of the cell a reference
variable names and returns what it holds after: the one the supplied functions
of [PRE-1] run (`Prelude.decision`). A claim's value is the literal operand of
the operation the node returns; with none the word is read. -/
def decisionRow (act : ActId) (h : RPlace T) (s : Src T) : Row Pt :=
  match h, s with
  | ⟨.binding r, [.deref]⟩, .op _ [] => .read (Place.binding act r) fun cell => Prelude.decision cell none
  | ⟨.binding r, [.deref]⟩, .op _ [.lit v] => .read (Place.binding act r) fun cell => Prelude.decision cell (some v)
  | _, _ => .outside "a decision this lowering does not lower"

/-- The events of a node in order from its event at index `k`, the last
ending with its control. A self-tail call and the scope exit after it end in
one transfer, which binds what the call passes in the next activation and
carries the releases of the scopes left [FN-10]. -/
def evsRow (L : Lowered) (c : Ctx T) (b : Body T) (fn : Nat) (act : ActId) (node : Node T)
    (rel : List (Place × (Owned → List ObjId))) (ends : List String) : Nat → AState T → List (Ev T) → Row Pt
  | _, _, [] => .finish (.goto (fn, succAt node 0))
  | k, st, [e] => lastRow L c b fn act node st rel ends k e
  | k, st, e :: e' :: es =>
    match e, e', es with
    | .decide h _, .ret [s] _, [] => decisionRow act h s
    | .call f args _ _ true, .scopeExit _, [] =>
      argsRow b act args fun hs => .finish (.tail (f, 0) (bindingsOf L.prog[f]? hs) rel)
    | _, _, _ => evRow c b act st k e (evsRow L c b fn act node rel ends (k + 1) (evStep c st e).1 (e' :: es))

/-- The states on entry to the nodes of function `fn`, whose body is `b`:
those `ins` lists for it, or the analysis's. -/
def Lowered.insOf (L : Lowered) (fn : Nat) (b : Body T) : List (Option (AState T)) :=
  match L.ins.find? (·.1 == fn) with
  | some (_, t) => t
  | none => (analyzeBody cells (L.pr fn) b).pass.ins

/-- Whether each function `ins` lists has a body, whose analysis gives the
states listed. -/
def Lowered.insAgree (L : Lowered) : Bool :=
  L.ins.all fun (fn, t) =>
    match L.prog[fn]? with
    | some b => decide (t = (analyzeBody cells (L.pr fn) b).pass.ins)
    | none => false

/-- The row of node `j` of function `fn` for an activation. -/
def nodeRow (L : Lowered) (fn j : Nat) (act : ActId) : Row Pt :=
  match L.prog[fn]? with
  | none => .outside "no function"
  | some b =>
    match ((L.insOf fn b)[j]?).bind id, b.nodes[j]? with
    | some st0, some node =>
      let c := ctxAt cells (L.pr fn) b j
      let (rels, ends) := nodeReleases c st0 node.evs
      let rel := rels.filterMap fun (l, t) => (releasePlace act l).map fun q => (q, releaseWalk cells t)
      evsRow L c b fn act node rel ends 0 st0 node.evs
    | _, _ => .outside "no node"

/-- The row of the code at a point for an activation: the lowering's, as
`patch` changes it there. -/
def Lowered.rowAt (L : Lowered) (pt : Pt) (act : ActId) : Row Pt :=
  match L.patch.find? (·.1 == pt) with
  | some (_, g) => g (nodeRow L pt.1 pt.2 act)
  | none => nodeRow L pt.1 pt.2 act

instance : Code Lowered Pt where
  entry _ := (0, 0)
  rowAt L pt act := L.rowAt pt act
  consts L := L.consts
  consts_static L := L.consts_static
  consts_names L := L.consts_names

/-! ## Runs and their checks -/

/-- The values the run gave the captured symbols, by activation. -/
abbrev Vals := List ((ActId × Sym) × Nat)

/-- The fixture walks retain the declared types of the actual creation
steps on this path. The new event identifies the strand whose old frame
names the creating node, including when a caller passed the handle on. -/
abbrev Creations := List (ObjId × T)

def noteCreations (l : Lowered) (m next : Machine Pt) (created : Creations) : Creations :=
  if next.walks.length == m.walks.length then created else
    (next.trace.extract m.trace.size next.trace.size).toList.foldl (fun acc e =>
      match e.kind with
      | .create o =>
        let ty := do
          let st ← m.strand? e.strand
          let f ← st.frames.head?
          let b ← l.prog[f.point.1]?
          let node ← b.nodes[f.point.2]?
          let .share _ _ t ← node.evs.getLast? | none
          return t
        match ty with
        | some t => (o, t) :: acc
        | none => acc
      | _ => acc) created

/-- The valuation of a frame's symbols: a symbol a step read, its value; a
literal, its own number. -/
def valOf (vals : Vals) (act : ActId) (s : Sym) : Nat :=
  ((vals.find? (·.1 == (act, s))).map (·.2)).getD s.own

/-- The symbols the written places of a node's events capture, and those its
selections of map entries give their key sets. -/
def nodeSyms (node : Node T) : List Sym :=
  ((node.evs.flatMap Ev.places).flatMap fun p =>
    p.steps.flatMap fun
      | .index _ i | .key i | .segment _ i | .page _ i => [i]
      | .range _ lo hi => [lo, hi]
      | _ => []) ++
  node.evs.filterMap fun
    | .formEntries _ _ _ i => some i
    | _ => none

/-- The code of the keys of a key set, or of the key set a reference is to
[PRE-1]. -/
def keySetValue (s : Store) : Held → Option Nat
  | .owned v => (Prelude.KeySet.ofOwned v).map Prelude.KeySet.capture
  | .ref q _ =>
    match s.get? q with
    | some (.owned v) => (Prelude.KeySet.ofOwned v).map Prelude.KeySet.capture
    | _ => none
  | .range .. => none

/-- The value of a symbol captured from a binding that holds `h`: a number's
own value, the code of the bytes a key's reference names [OP-4], or that of
a key set's keys. -/
def symValue (s : Store) (h : Held) : Nat :=
  (keySetValue s h).getD <| match h with
  | .range _ ps _ => Sparse.index (ps.filterMap fun p =>
      match s.get? p with
      | some (.owned v) => Prelude.KeySet.byte (some v)
      | _ => none)
  | h => natOf h

/-- The values of the symbols the step of a frame at node `j` reads now. -/
def readSyms (L : Lowered) (m : Machine Pt) (vals : Vals) (act : ActId) (fn j : Nat) : Vals :=
  match L.prog[fn]?, (L.prog[fn]?).bind (·.nodes[j]?) with
  | some b, some node =>
    (nodeSyms node).foldl (fun vs s =>
      match b.syms.find? (·.1 == s) with
      | some (_, x) =>
        match m.store.get? (Place.binding act x) with
        | some h => ((act, s), symValue m.store h) :: vs.filter (·.1 != (act, s))
        | none => vs
      | none => vs) vals
  | _, _ => vals

/-- What a check found: the statement or relation, and where. -/
abbrev Finding := String × String

/-- The owners `ReleasedExactlyOnce` says a step does not lose: each root a
scope exit ends, and each root of an activation a self-tail transfer replaces,
that holds a value owning an allocation or a handle is one it releases, and no binding of a returning activation holds such a value. -/
def lostOwners (act : ActId) (here : String) : RowResult Pt → List Finding
  | .ok store _ (.scopeExit ends rel _) =>
    (ends.map (Root.binding act)).filterMap fun r =>
      match store.root? r with
      | some (.owned v) =>
        if v.releaseWork && !(rel.map (·.1)).contains (⟨r, []⟩ : Place) then
          some ("ReleasedExactlyOnce", s!"{here}: a scope exit ends an owner it does not release")
        else none
      | _ => none
  | .ok store _ (.tail _ _ rel) =>
    (store.activationRoots act).filterMap fun r =>
      match store.root? r with
      | some (.owned v) =>
        if v.releaseWork && !(rel.map (·.1)).contains (⟨r, []⟩ : Place) then
          some ("ReleasedExactlyOnce", s!"{here}: a self-tail transfer leaves an owner it does not release")
        else none
      | _ => none
  | .ok store _ (.ret _) =>
    (store.activationRoots act).filterMap fun r =>
      match store.root? r with
      | some (.owned v) =>
        if v.releaseWork then some ("ReleasedExactlyOnce", s!"{here}: a return leaves an owner in its activation")
        else none
      | _ => none
  | _ => []

/-- Whether two lists of handles are one multiset. -/
def sameHandles (a b : List ObjId) : Bool :=
  (a ++ b).all fun o => a.count o == b.count o

/-- Whether the walk a started context carries for its result ends, at the
value its last return gives, the handles the walk of the function's one
result type ends. -/
def resultWalked (cells : TypeCells T) (m : Machine Pt) (f : Frame Pt) (results : List T) (ctl : Control Pt) :
    Bool :=
  match ctl with
  | .ret [v] =>
    match (m.strands.find? (·.id == f.act.1)).bind (·.resultRelease), results with
    | some w, [t] => w v == releaseWalk cells t v
    | _, _ => true
  | _ => true

/-- The step premises of `ReleasedExactlyOnce` a step at a frame breaks: its
row drops or makes a handle, or leaves a temporary its node releases of
another shape than the release's type (`RowsKeepHandles`); or a walk its scope
exit or its self-tail transfer carries ends other handles than its type's derived walk, or than the
handles the value holds, at the value the release meets, each release
consuming its place before the next (`ExitsWalkTheirType`); or its return
leaves a value with release work in a binding of a copied type
(`ReturnedCopiesOwnNothing`); or the last
return of a started context meets a walk that ends other handles of the
result than the walk of the function's result type (`StartsWalkTheirType`,
read at the one value the walk is applied to); or a value that passes between
it and the host holds a handle (`HostValuesHoldNoHandle`). And whether the row
hands on a handle no access of its event found at that type
(`RowsKeepHandleTypes`), or leaves one after some of its accesses at a type
the store before it held it at nowhere (`PrefixHandleOrigins`). Beside them, a value the environment gives the step
that is not of its declared type's shape (`HostValuesFit`, a premise of the
relation that reads the environment). -/
def premiseFindings (cells : TypeCells T) (env : Env) (L : Lowered) (vals : Vals) (m : Machine Pt) (st : Strand Pt)
    (f : Frame Pt) (here : String) (res : RowResult Pt) : List Finding :=
  -- attemptsAll visits the initial store and the continuation of each
  -- completed access, including the terminal outside or finish.
  let rootTy := stackRootTy L.prog { node := fun p => some p } st.frames
  let origins := Row.attemptsAll st.reach (fun _ u _ =>
    u.roots.all fun x => rootKeepsTypes cells (rootTy m.store) (rootTy u) m.store u x.1)
    (L.rowAt f.point f.act) m.store []
  let originFinding := if origins then [] else [("PrefixHandleOrigins", here)]
  match nodeAt? cells L.prog L.pr f.point.1 f.point.2, res with
  | some (c, st0, node), .ok store evs ctl =>
    let typed := handleTypesKeptFrom (keyWidths (valOf vals f.act)) c L.prog (rowStoreBefore L m st f)
        (RowEvent.accesses evs) ctl 0 0 st0 node.evs
    let rels := (nodeReleases c st0 node.evs).1
    let kept := sameHandles (storeHandles m.store) (storeHandles store ++ ctl.carriedHandles)
    let tempsFit := rels.all fun (l, t) =>
      match l with
      | .path ⟨.binding x, []⟩ =>
        (c.body.decl? x).isSome ||
          (match store.root? (.binding f.act x) with
           | some (.owned v) => fitsTy cells t v
           | _ => true)
      | _ => true
    let walks : Bool :=
      match ctl with
      | .scopeExit _ rel _ | .tail _ _ rel =>
        let tys := rels.filterMap fun (l, t) => (releasePlace f.act l).map fun _ => t
        rel.length == tys.length &&
          ((rel.zip tys).foldl (fun (acc : Bool × Store) x =>
            let ((q, w), t) := x
            let ok := match acc.2.get? q with
              | some (.owned v) => w v == releaseWalk cells t v && sameHandles (w v) v.handles
              | _ => true
            (acc.1 && ok, (acc.2.put q none).getD acc.2)) (true, store)).1
      | _ => true
    let copies : Bool :=
      match ctl with
      | .ret _ =>
        (store.activationRoots f.act).all fun r =>
          match r, store.root? r with
          | .binding _ x, some (.owned v) =>
            (match c.body.decl? x with
             | some (t, .own) => copyOwnsNothing cells t v
             | _ => true)
          | _, _ => true
      | _ => true
    (if kept && tempsFit then [] else [("RowsKeepHandles", here)]) ++
      (if typed then [] else [("RowsKeepHandleTypes", here)]) ++ originFinding ++
      (if walks then [] else [("ExitsWalkTheirType", here)]) ++
      (if copies then [] else [("ReturnedCopiesOwnNothing", here)]) ++
      (if resultWalked cells m f c.body.results ctl then [] else [("StartsWalkTheirType", here)]) ++
      (if (ctl.hostHandles env f.origin (m.counts f.origin) store).isEmpty then [] else
        [("HostValuesHoldNoHandle", here)]) ++
      (if controlValuesFit env c (valOf vals f.act) L.prog node store m f ctl then [] else [("HostValuesFit", here)])
  | _, _ => originFinding

/-- The frames of a strand, from `g` down, that do not agree with the
analysis's state on entry to their node (`frameAgrees`, the roots' types read
from the strand's frames `frames`): the running frame, but at the places
`releasing` whose releases the strand owes, and each frame waiting on a call,
but at the places `holes` the frames above it write on their return. Check
the possible writes of `above` against its bindings, references and saved destinations (`waitsHeld`). -/
def stackChecksWith (cells : TypeCells T) (L : Lowered) (vals : Vals) (m : Machine Pt) (frames : List (Frame Pt)) :
    List (Frame Pt) → List Place → List Place → Option (Frame Pt) → List Finding
  | [], _, _, _ => []
  | g :: rest, holes, releasing, above =>
    let here := s!"function {g.point.1} node {g.point.2}"
    let agrees : Bool :=
      match L.prog[g.point.1]? with
      | some b =>
        match ((analyzeBody cells (L.pr g.point.1) b).pass.ins[g.point.2]?).bind id with
        | some a =>
          frameAgrees (fun _ => false) cells (valOf vals g.act) m.store m.trace (stackRootTy L.prog { node := fun p => some p } frames m.store) b g.act
            holes releasing a
        | none => false
      | none => false
    let held : Bool :=
      match above with
      | some ab => waitsHeld cells L.prog L.pr m.store g.point.1 g.point.2 g.act ab.point.1 ab.act ab.dests
      | none => true
    (if agrees then [] else [("FrameAgrees", here)]) ++
      (if held then [] else [("FrameAgrees", s!"{here}: what the frame above writes")]) ++
      stackChecksWith cells L vals m frames rest (holes ++ g.dests) [] (some g)

def stackChecks := stackChecksWith cells

/-- The events of program `L` that are not typed (`evTyped`) over the type
table `tc`, each as its function, its node and its place in the node. -/
def untypedEventsIn (tc : TypeCells T) (L : Lowered) : List (Nat × Nat × Nat) :=
  (List.range L.prog.length).flatMap fun fn =>
    match L.prog[fn]? with
    | none => []
    | some b =>
      (List.range b.nodes.length).flatMap fun j =>
        match b.nodes[j]? with
        | none => []
        | some node =>
          (List.range node.evs.length).filterMap fun k =>
            match node.evs[k]? with
            | some e => if evTyped tc L.prog fn b e then none else some (fn, j, k)
            | none => none

/-- One access of a row's execution (`RowAccess`): the store it is made in,
the records before it, the access, its records, and the store it leaves. -/
structure RowStepAt where
  before : Store
  prior : List RowEvent
  access : Access
  added : List RowEvent
  after : Store

/-- The accesses of a row's execution from a store, in order (`RowAccess`):
the store each is made in and the records before it are those `execRow`
gives of the row stopped before it (`Row.beforeAccess`), and its records and
the store it leaves those of the row stopped after it. `count` is the number
of accesses the whole execution makes; a prefix of an execution that finishes
keeps its continuations, so it makes the same accesses. -/
def rowAccesses (r : StrandReach) (point : Pt) (row : Row Pt) (s : Store) (count : Nat) : List RowStepAt :=
  let states := (List.range (count + 1)).map fun i =>
    match execRow r (Row.beforeAccess point i row) s [] with
    | .ok s' es _ => some (s', es)
    | .stuck _ => none
  (List.range count).filterMap fun i =>
    match states[i]?, states[i + 1]? with
    | some (some (s0, e0)), some (some (s1, e1)) =>
      (RowEvent.accesses e1)[i]?.map fun a => ⟨s0, e0, a, e1.drop e0.length, s1⟩
    | _, _ => none

/-- A test of whether an access keeps a selection: given the store it is made
in, the reference variable's name, the access and the selection. -/
abbrev KeepsTest := Store → String → Access → RowSelection T → Bool

/-- Whether each holder that the state `out` after a node holds valid and
that the row's records `evs` do not bind in activation `act` is a holder of
the state `input` on entry to the node, with the same description
(`RowEntryHolder`). -/
def entryHoldersKept (act : ActId) (input out : AState T) (evs : List RowEvent) : Bool :=
  out.holders.all fun h =>
    h.invalid.isSome || input.holders.contains h ||
      evs.any fun
        | .refBind r _ _ => r == Root.binding act h.name
        | .access .. => false

/-- The statements of block D's part 4 but `RowLastBinding` that fail after
the row a frame `f` runs, from the store it leaves `store`, its records `evs`
and its control `ctl`, against the analysis's states `input` and `out` on
entry to and after the node: the fits of the live own-mode bindings and of the
entry targets the row reaches, the owners, the entries apart, the entries' types, the references well formed, and the
holders on entry (`RowEntryHolder`). -/
def rowEstablishedFindings (cells : TypeCells T) (L : Lowered) (st : Strand Pt) (f : Frame Pt) (b : Body T)
    (input out : AState T) (store : Store) (evs : List RowEvent) (ctl : Control Pt) : List Finding :=
  let holes := ctl.pendingDest
  let rootTy := stackRootTy L.prog { node := fun p => some p } st.frames store
  let named : List (String × Bool) :=
    [("RowLiveFit", liveFit cells store b f.act holes out),
     ("RowEntryTargetsFit", entryTargetsFit cells store b f.act holes),
     ("RowOwnersLive", ownersLive store b f.act holes ctl.releasedPlaces out),
     ("RowEntriesApart", rowsApartHeld store b f.act),
     ("RowEntriesTyped", entriesTyped cells store rootTy b f.act),
     ("RowHeldWellFormed", heldWellFormed store f.act),
     ("RowEntryHolder", entryHoldersKept f.act input out evs)]
  named.filterMap fun (k, ok) => if ok then none else some (k, s!"function {f.point.1} node {f.point.2}")

/-- Whether a selected slot is counted wherever the binding requires it. -/
def bindingSlotOk (cells : TypeCells T) (entry : Store) (b : Body T) (f : Frame Pt)
    (s : Store) (rt : Root → Option T) (q : Place) : Bool :=
  let entered := rowEntryTargets entry b f.act f.point.2
  let judged := !outsideAct f.act q || entered.any fun t => t.covers q && t != q
  !judged || slotFilled cells s rt q

/-- Whether a selection at an event boundary has its selected slots counted
wherever the binding requires it, and every place of `rowEntryTargets`
strictly inside a selected place outside the activation counted too, and the
key sets the reference depends on live (`RowBoundarySelected`). -/
def boundarySlotsOk (cells : TypeCells T) (entry : Store) (b : Body T) (f : Frame Pt)
    (s : Store) (rt : Root → Option T) (w : RowSelection T) : Bool :=
  let entered := rowEntryTargets entry b f.act f.point.2
  (w.targets.all fun q =>
    bindingSlotOk cells entry b f s rt q &&
      (!outsideAct f.act q || entered.all fun t => !(q.covers t && t != q) || slotFilled cells s rt t)) &&
    selectorRootsLive (fun _ => false) s w.held

/-- The reference a record `refBind` with targets `ts` and support `support`
writes, which is the only one with that `Held.targets` and `Held.support`;
none where no reference has them. -/
def recordHeld (ts : List Place) (support : RefSupport) : Option Held :=
  match support.base, ts with
  | some b, es => some (.range b es support.selectors)
  | none, [q] => some (.ref q support.selectors)
  | none, _ => none

/-- The records `RowFormedPlacesPresent` judges over the accesses `steps` of a
row of activation `act` of body `b`: at each access whose records bind, in
`act`, a reference variable of `bound` (those the node's events bind), the
variable, whether the places the record selects exist in the store before the
access, a whole root among them holding an owned value, and the key sets the
reference depends on lie outside the variable's own binding, and whether, where the places and a range's base lie outside the
activation, they hold values of the variable's declared shape but at the
places `holes` of the variable exempts and the key sets are backed (true
within the activation). -/
def formedPlacesJudged (cells : TypeCells T) (b : Body T) (act : ActId) (bound : List String)
    (holes : String → List Place) (steps : List RowStepAt) : List (String × Bool × Bool) :=
  steps.flatMap fun x => x.added.flatMap fun
    | .refBind (.binding a name) ts support =>
      match (if a == act && bound.contains name then recordHeld ts support else none) with
      | some held =>
        [(name, ts.all x.before.borrowedThere && support.selectors.all (·.root != .binding act name),
          !(ts.all (outsideAct act) && support.base.all (outsideAct act)) ||
            heldFits (fun _ => false) cells x.before (holes name) b name held)]
      | none => []
    | _ => []

/-- The findings of `RowFormedPlacesPresent` at `here` for the records judged. -/
def formedFindingsOf (here : String) (judged : List (String × Bool × Bool)) : List Finding :=
  judged.flatMap fun (name, present, fits) =>
    (if present then [] else [("RowFormedPlacesPresent", s!"{here}: {name}")]) ++
      (if fits then [] else [("RowFormedPlacesPresent", s!"{here}: {name} fit")])

/-- The findings of `RowFormedPlacesPresent` over the accesses `steps`. -/
def formedPlacesFindings (cells : TypeCells T) (b : Body T) (act : ActId) (bound : List String)
    (holes : String → List Place) (here : String) (steps : List RowStepAt) : List Finding :=
  formedFindingsOf here (formedPlacesJudged cells b act bound holes steps)

/-- The records `RowFormedPlacesPresent` judges on the row a frame `f` of
strand `st` runs at machine `m`: the accesses of the row's execution, the
variables its node binds, and the holes its control leaves (`selectionHoles`).
`rowFindings` reports the findings of exactly these. -/
def rowFormedJudged (cells : TypeCells T) (L : Lowered) (m : Machine Pt) (st : Strand Pt) (f : Frame Pt) :
    List (String × Bool × Bool) :=
  let (fn, j) := f.point
  match L.prog[fn]?, execRow st.reach (L.rowAt (fn, j) f.act) m.store [] with
  | some b, .ok _ evs ctl =>
    formedPlacesJudged cells b f.act ((b.nodes.getD j {}).evs.flatMap Ev.boundRefs)
      (selectionHoles m.store b f.act j (b.nodes.getD j {}) ctl)
      (rowAccesses st.reach f.point (L.rowAt (fn, j) f.act) m.store (RowEvent.accesses evs).length)
  | _, _ => []

/-- Whether the key sets a stored reference `held` depends on are backed in
`s` and lie in no reference variable of activation `act` (`KeySetsHeld`). -/
def keySetsHeld (b : Body T) (act : ActId) (s : Store) (held : Held) : Bool :=
  selectorRootsLive (fun _ => false) s held && held.selectors.all fun q =>
    match q.root with
    | .binding a y => a != act || !(b.decl? y).any fun x => x.2 == .ref
    | _ => true

/-- The findings, at each event boundary of the row a frame `f` of strand
`st` runs at machine `m` (`RowRun.boundary`), of the boundary clauses of
block D's part 4c: `BoundaryShaped` where a live own-mode binding of the
analysis's state there, an entry target the row reaches or the state of the
statement open on entry does not have its declared shape but, after the
node's last event, at the row's pending destination (`boundaryHoles`),
`EntryKeySetsHeld` where a parameter's entry binding depends on a key set
`keySetsHeld` refuses,
`BoundarySelected` where the reference a valid reference variable of that state
holds depends on such a key set or does not fit outside the activation but at
the same boundary's holes (`boundarySelectionHoles`), `EntryInnerFilled` where a place
of the entry target of a parameter the row reaches, strictly under a reached
entry target or in the activation, is not a filled slot
(`RowOccupied.EntryInnerFilled`), and `EntryOccupancyKept` where a reached
entry target outside the activation is a filled slot in the row's entry store
and is not one there. The store at the boundary after `n` events
is the one before the access those events end at (`rowAccesses`), or the
row's last store after its last access. -/
def boundaryFindings (cells : TypeCells T) (L : Lowered) (vals : Vals) (m : Machine Pt) (st : Strand Pt) (f : Frame Pt) :
    List Finding :=
  let (fn, j) := f.point
  match L.prog[fn]? with
  | none => []
  | some b =>
    match ((analyzeBody cells (L.pr fn) b).pass.ins[j]?).bind id,
        execRow st.reach (L.rowAt (fn, j) f.act) m.store [] with
    | some input, .ok store evs ctl =>
      let c := ctxAt cells (L.pr fn) b j
      let node := b.nodes.getD j {}
      let total := (RowEvent.accesses evs).length
      let steps := rowAccesses st.reach f.point (L.rowAt (fn, j) f.act) m.store total
      let here := s!"function {fn} node {j}"
      let entered := rowEntryTargets m.store b f.act j
      (List.range (node.evs.length + 1)).flatMap fun n =>
        let pre := node.evs.take n
        let holes := if n == node.evs.length then ctl.pendingDest else []
        let k := (nodeAccesses (keyWidths (valOf vals f.act)) c input pre).length
        let cut : Option Store := if k == total then some store else (steps[k]?).map (·.before)
        match cut with
        | none => [("BoundaryShaped", s!"{here}: no store at boundary {n}")]
        | some s =>
          let a := pre.foldl (fun x e => (evStep c x e).1) input
          let rt := stackRootTy L.prog { node := fun p => some p } st.frames s
          let openFits : Bool :=
            (b.openBinders j).all fun x =>
              match b.decl? x, boundState m.store f.act x with
              | some (t, .ref), some q => holdsFitExcept cells s t q holes
              | _, _ => true
          let entryKeys := b.params.all fun p =>
            (s.root? (.binding f.act (entryName p.1))).all (keySetsHeld b f.act s)
          let shaped := liveFit cells s b f.act holes a && entryTargetsFit cells s b f.act holes && openFits
          let inner := (b.params.filter fun p => b.inRow p.1).all fun p =>
            match rootSel s f.act (.refParam p.1) with
            | some x =>
              x.places.all fun q =>
                !(!outsideAct f.act q || entered.any fun t => t.covers q && t != q) || slotFilled cells s rt q
            | none => true
          let selectedFits := a.holders.all fun h => h.invalid.isSome ||
            match s.root? (.binding f.act h.name) with
            | some v => keySetsHeld b f.act s v &&
              (!((v.targets.getD []).all (outsideAct f.act) && v.base.all (outsideAct f.act)) ||
                heldFits (fun _ => false) cells s (rowHoles m.store b f.act holes ++
                  referentHoles (ctl.waitingBinder node) h.name (b.openState j m.store f.act)) b h.name v)
            | none => false
          let kept := entered.all fun t =>
            !(outsideAct f.act t &&
              slotFilled cells m.store (stackRootTy L.prog { node := fun p => some p } st.frames m.store) t) ||
              slotFilled cells s rt t
          (if shaped then [] else [("BoundaryShaped", s!"{here}: boundary {n}")]) ++
            (if entryKeys then [] else [("EntryKeySetsHeld", s!"{here}: boundary {n}")]) ++
            (if selectedFits then [] else [("BoundarySelected", s!"{here}: boundary {n}")]) ++
            (if inner then [] else [("EntryInnerFilled", s!"{here}: boundary {n}")]) ++
            (if kept then [] else [("EntryOccupancyKept", s!"{here}: boundary {n}")])
    | _, _ => []

/-- The findings of the statements of block D's parts 4 to 6 on the row a
frame `f` of strand `st` runs at machine `m`: the boundary clauses of part 4c
(`boundaryFindings`), those of part 4 on what the row
leaves (`rowEstablishedFindings`), and those on its accesses, each read
from `execRow` of the row's prefixes (`rowAccesses`), for each reference
variable valid at an event boundary of the row, its end included, over the
accesses before that boundary (`RowAccess.SurvivesTo`),
judged by the definitions the statements read (`selectedIn` and the
physical type checks for `RowSelected`, `selectionHoles`, and `keepsAccess` for `RowAccess.Keeps`
with the roots' types in the store the access is made in, unless
`keeps` gives another test): `RowFormedPlacesPresent` at each access whose
records bind a reference variable the node's events bind, where the places the
record selects do not exist before it or, outside the activation, do not fit
the variable's declared shape (`rowFormedJudged`); `RowLastBinding` where none of its locations
selects what the access whose records hold its last binding leaves, and
`RowBindingOccupied` where a selection one of them has there holds a slot,
of a storage in the activation or strictly under a reached entry target
or the open state, that the descriptor does not count filled (`slotFilled`);
at each access after that, or from the row's start where the row does
not bind it, for a selection one of its locations has before the access,
`RowInvalidationSound` where the access does not keep it and
`RowSelectionKept` where it does and the selection is not had after the
access; and `RowBoundarySelected` where, at the boundary, none of its
locations has a selection whose slots that clause counts filled, and whose
reached entry targets and open state strictly inside a place outside the
activation are too (`boundarySlotsOk`), and, once for the boundary, for each
place of `rowEntryTargets` outside the activation that is a filled slot in the
store the row starts from and not in the boundary's, all over the type table
`cells`.
An interior boundary is read in the store and records `execRow` leaves
before the access after it, against the analysis state after the events
before it. The findings at the row's end come first, as for the output's
holders; those of earlier boundaries follow, once each. The step's
realization and its frame's agreement on entry, which the statements take,
are the caller's to check. -/
def rowFindings (cells : TypeCells T) (L : Lowered) (vals : Vals) (m : Machine Pt) (st : Strand Pt)
    (f : Frame Pt) (keeps : Option KeepsTest := none) : List Finding :=
  let (fn, j) := f.point
  match L.prog[fn]? with
  | none => []
  | some b =>
    let pass := (analyzeBody cells (L.pr fn) b).pass
    match (pass.ins[j]?).bind id, (pass.outs[j]?).bind id, execRow st.reach (L.rowAt (fn, j) f.act) m.store [] with
    | some input, some out, .ok store evs ctl =>
      let val := valOf vals f.act
      let rootTy := stackRootTy L.prog { node := fun p => some p } st.frames
      let node := b.nodes.getD j {}
      let holes := selectionHoles m.store b f.act j node ctl
      let kept : KeepsTest := keeps.getD fun before x a w =>
        keepsAccess cells val before (rootTy before) f.act st.id (m.originOf st.id) x a w
      let row := L.rowAt (fn, j) f.act
      let steps := rowAccesses st.reach f.point row m.store (RowEvent.accesses evs).length
      let here := s!"function {fn} node {j}"
      let selected := fun (h : Holder T) (s : Store) (es : List RowEvent) (w : RowSelection T) =>
        selectedIn (fun _ => false) cells val s (m.afterRow st.id s es).trace (rootTy s) b f.act (holes h.name) h w &&
          w.held.qualified cells s (rootTy s) b h && w.loc.knownTyped cells val s (rootTy s) f.act
      let selections := fun (h : Holder T) (s : Store) (es : List RowEvent) =>
        match s.root? (Root.binding f.act h.name) with
        | some held =>
          match held.targets with
          | some ts => (h.targets.map fun l => (⟨held, ts, l⟩ : RowSelection T)).filter (selected h s es)
          | none => []
        | none => []
      let accessFindings := fun (h : Holder T) (count : Nat) =>
        let root := Root.binding f.act h.name
        let binds := fun (es : List RowEvent) => es.any fun
          | .refBind r _ _ => r == root
          | .access .. => false
        let upto := steps.take count
        let last := (List.range upto.length).foldl (fun acc i =>
          match upto[i]? with
          | some x => if binds x.added then some i else acc
          | none => acc) none
        let start : List Finding × List RowStepAt :=
          match last with
          | some i =>
            match upto[i]? with
            | some x =>
              let ws := selections h x.after (x.prior ++ x.added)
              ((if ws.isEmpty then [("RowLastBinding", s!"{here}: {h.name}")] else []) ++
                (if ws.any (fun w => !w.targets.all (bindingSlotOk cells m.store b f x.after (rootTy x.after)))
                  then [("RowBindingOccupied", s!"{here}: {h.name}")] else []), upto.drop (i + 1))
            | none => ([], [])
          | none => ([], upto)
        start.1 ++ start.2.flatMap fun x =>
          let ws := selections h x.before x.prior
          (if ws.any (fun w => !kept x.before h.name x.access w) then
            [("RowInvalidationSound", s!"{here}: {h.name}")] else []) ++
          (if ws.any (fun w => kept x.before h.name x.access w && !selected h x.after (x.prior ++ x.added) w) then
            [("RowSelectionKept", s!"{here}: {h.name}")] else [])
      let selectionFindings := fun (h : Holder T) (s : Store) (es : List RowEvent) =>
        if (selections h s es).any (boundarySlotsOk cells m.store b f s (rootTy s)) then []
        else [("RowBoundarySelected", s!"{here}: {h.name}")]
      let windowFindings := fun (s : Store) =>
        ((rowEntryTargets m.store b f.act j).filter fun t =>
          outsideAct f.act t && slotFilled cells m.store (rootTy m.store) t &&
            !slotFilled cells s (rootTy s) t).map fun t =>
          ("RowBoundarySelected", s!"{here}: entry target {reprStr t}")
      let c := ctxAt cells (L.pr fn) b j
      let interior : List (AState T × Store × List RowEvent × Nat) :=
        (List.range node.evs.length).filterMap fun i =>
          let pre := node.evs.take i
          let k := (nodeAccesses (keyWidths (valOf vals f.act)) c input pre).length
          match execRow st.reach (Row.beforeAccess f.point k row) m.store [] with
          | .ok s es _ => some (pre.foldl (fun a e => (evStep c a e).1) input, s, es, k)
          | .stuck _ => none
      let valid := fun (a : AState T) => a.holders.filter (·.invalid.isNone)
      let final := (valid out).flatMap fun h => accessFindings h steps.length
      let atEnd := windowFindings store ++ (valid out).flatMap fun h => selectionFindings h store evs
      let inside := interior.flatMap fun (a, s, es, k) =>
        windowFindings s ++ (valid a).flatMap fun h => accessFindings h k ++ selectionFindings h s es
      boundaryFindings cells L vals m st f ++ formedFindingsOf here (rowFormedJudged cells L m st f) ++
      rowEstablishedFindings cells L st f b input out store evs ctl ++
        final ++ ((atEnd ++ inside).filter fun x => !final.contains x).eraseDups
    | _, _, _ => []

/-- The valid reference variables of analysis state `a` of body `b`, of
function `fn`, with a location rooted at an own-mode binding that `a` holds
dead (`ValidRootsLive`). -/
def stateRootFaults (fn : Nat) (b : Body T) (a : AState T) : List String :=
  a.holders.flatMap fun h =>
    if h.invalid.isSome then [] else
    h.targets.filterMap fun l =>
      match l.root with
      | .binding x => if b.isOwn x && !a.live.contains x then some s!"function {fn}: {h.name} at {x}" else none
      | _ => none

/-- The pass gives both endpoints. Walk the proper nonempty prefixes
from each input once to include the states between events. -/
def rootFaults (cells : TypeCells T) (L : Lowered) : List String :=
  (List.range L.prog.length).flatMap fun fn =>
    match L.prog[fn]? with
    | none => []
    | some b =>
      let pass := (analyzeBody cells (L.pr fn) b).pass
      let check := stateRootFaults fn b
      let endpoints := ((pass.ins ++ pass.outs).filterMap id).flatMap check
      endpoints ++ (List.range b.nodes.length).flatMap fun j =>
        match b.nodes[j]?, (pass.ins[j]?).bind id with
        | some node, some input =>
          let c := ctxAt cells (L.pr fn) b j
          (node.evs.dropLast.foldl (fun (acc : AState T × List String) e =>
            let next := (evStep c acc.1 e).1
            (next, acc.2 ++ check next)) (input, [])).2
        | _, _ => []

/-- What a machine passed shows of one row: that it realizes its node
(`stepRealizesAt`), begins a statement only where no frame of its strand names
state (`rowOutsideState`) and leaves the open state whole (`rowStateFit`). -/
def rowPassesAt (at? : Option (Ctx T × AState T × Node T)) (nodes : Nat → Nat → Option (Ctx T × AState T × Node T))
    (val : Valuation) (prog : OwnProgram T) (nodeOf : NodeMap Pt T) (fn : Nat) (st : Store) (act : ActId)
    (before : Nat → Option Store) (frames : List (Frame Pt)) (res : RowResult Pt) : Bool :=
  stepRealizesAt at? val prog nodeOf fn st act before frames res &&
    rowOutsideState at? nodes nodeOf st act frames res && rowStateFit at? st act res

/-- The checks at a frame about to take a step: that it realizes its node
(report the first failing clause among its actions, what it writes, what it leaves and
the sources of its formations; a fact of the machine that fails, on the states
its strand names, the open state or a begin's type, is reported under the same
name, `realizes`), that it meets the step premises of
`ReleasedExactlyOnce` (`premiseFindings`), that the strand's frames agree with the
analysis (`FramesAgree`, `stackChecks`), that after its row's events the
frame agrees with the state after its node, but at the place its control
writes later and the places it releases (`RowEventsAgree`'s conclusion), and
the conclusions of `ConsumedNotReused`, `ValidReferenceExists`,
`StaticValidityIsRefValid`, `NoHoleObserved` and the owners
`ReleasedExactlyOnce` says no step loses there; and, at a step that realizes
its node, where the frame agrees on entry, the
statements of block D's parts 4 to 6 on the row, each by its name
(`rowFindings`). -/
def frameChecks (cells : TypeCells T) (L : Lowered) (vals : Vals) (m : Machine Pt) (st : Strand Pt)
    (f : Frame Pt) (created : Creations) (env : Env := {}) : List Finding :=
  let (fn, j) := f.point
  match L.prog[fn]? with
  | none => [("realizes", s!"no function {fn}")]
  | some b =>
    let an := analyzeBody cells (L.pr fn) b
    let res := execRow st.reach (L.rowAt (fn, j) f.act) m.store []
    let realized := rowPassesAt (nodeAt? cells L.prog L.pr fn j) (nodeAt? cells L.prog L.pr) (valOf vals f.act) L.prog
      { node := some } fn m.store f.act (rowStoreBefore L m st f) st.frames res
    let here := s!"function {fn} node {j}"
    let beginFindings : List Finding :=
      match res with
      | .ok store _ (.atomicBegin target hd _) => (hd.held target).flatMap fun o =>
        let types := (created.filter (·.1 == o)).map Prod.snd
        (if m.walks.any (·.1 == o) then [] else [("realizes", s!"{here}: creation record")]) ++
        (if !types.isEmpty && types.all (beginAtType cells L.prog { node := some } st.frames f store o)
         then [] else [("realizes", s!"{here}: creation type")])
      | _ => []
    let unrealized : List Finding :=
      if realized then [] else
      match nodeAt? cells L.prog L.pr fn j, res with
      | some (c, st0, node), .ok store evs ctl =>
        let val := valOf vals f.act
        let before := rowStoreBefore L m st f
        let reason :=
          if !stepActs c fn L.prog { node := some } st.frames val m.store f.act before st0 node store evs ctl then here
          else if !writesMatchSources (keyWidths val) c before (RowEvent.accesses evs) st0 node.evs ctl then s!"{here}: what it writes"
          else if !openStateFit c m.store store f.act node ctl then s!"{here}: open state"
          else if !stepLeaves c L.prog val m.store f.act before st0 node store evs ctl then s!"{here}: what it leaves"
          else if !rowSources c L.prog val m.store (stackRootTy L.prog { node := some } st.frames) f.act before
              ⟨st0, 0, 0, []⟩ node.evs then s!"{here}: what it forms"
          else s!"{here}: atomic sources"
        [("realizes", reason)]
      | _, _ => [("realizes", here)]
    let afterRow : List Finding :=
      match res, (an.pass.outs[j]?).bind id with
      | .ok store evs ctl, some o =>
        if frameAgrees (fun _ => false) cells (valOf vals f.act) store (m.afterRow st.id store evs).trace
            (stackRootTy L.prog { node := fun p => some p } st.frames store) b f.act ctl.pendingDest ctl.releasedPlaces o
            (ctl.waitingBinder (b.nodes.getD j {}))
        then []
        else [("RowEventsAgree", here)]
      | _, _ => []
    let entryAgrees : Bool :=
      match (an.pass.ins[j]?).bind id with
      | some a =>
        frameAgrees (fun _ => false) cells (valOf vals f.act) m.store m.trace (stackRootTy L.prog { node := fun p => some p } st.frames m.store) b
          f.act [] [] a
      | none => false
    let rows : List Finding :=
      if (realized || !beginFindings.isEmpty) && entryAgrees then rowFindings cells L vals m st f
      else []
    let joins : List Finding :=
      if joinsTakeUnboundStarts m f res then [] else [("JoinsTakeUnboundStarts", here)]
    let grounded := L.facts.all fun (g, query) =>
      match query with
      | .apart p q => g != fn || apartGround cells (L.pr fn j) b (valOf vals f.act) m.store f.act p q
      | _ => true
    let r1 : List Finding :=
      (if grounded then [] else [("ApartGround", here)]) ++
      unrealized ++ beginFindings ++ joins ++
        lostOwners f.act here res ++ premiseFindings cells env L vals m st f here res ++
        stackChecksWith cells L vals m st.frames st.frames [] (pendingPlaces st.pending) none ++ afterRow ++ rows
    match (an.pass.ins[j]?).bind id with
    | none => r1
    | some a =>
      let live := a.live.filterMap fun x =>
        if m.store.holds (Place.binding f.act x) then none else some ("ConsumedNotReused", s!"{here}: {x}")
      let refs := a.holders.flatMap fun h =>
        if staticValid an j h.name then
          (if refValid m.trace (.binding f.act h.name) then [] else
            [("StaticValidityIsRefValid", s!"{here}: {h.name}")]) ++
          (if (heldTargets m.store (.binding f.act h.name)).all m.store.placeExists then [] else
            [("ValidReferenceExists", s!"{here}: {h.name}")])
        else []
      let firstPlaces := (((b.nodes[j]?).bind (·.evs.head?)).map Ev.places).getD []
      let holes := firstPlaces.filterMap fun p =>
        match p.steps.getLast? with
        | some (.index _ _) =>
          if boundedIn (L.pr fn j) p && variantsProved (L.pr fn j) p && stepsTyped cells b p && !namesPart p then
            match resolvePlace cells b (valOf vals f.act) m.store f.act p with
            | some sel => if sel.places.all m.store.holds then none else some ("NoHoleObserved", here)
            | none => none
          else none
        | _ => none
      r1 ++ live ++ refs ++ holes

/-- The checks of every frame of a machine about to take a row step, of
the frames of every strand about to take a step it owes, the running frame
but at the places of the releases it owes (`stackChecks`), reported as
`FrameAgrees owed`, of the frames of every strand waiting at a join, the
waiting frame against the state on entry to its join's node, reported as
`FrameAgrees joining`, of the frames of every strand waiting on the host, the
first against the state on entry to the point the call goes on at but at the
place its outcome goes to (`Strand.awaited`), reported as `FrameAgrees host`,
with whether the places the outcome and the host's writes go to exist, and of
the frames of every strand whose atomic statement
has begun and not taken effect, the waiting frame against the state on entry
to its begin's node, reported as `FrameAgrees atomic`. -/
def machineChecks (cells : TypeCells T) (L : Lowered) (vals : Vals) (m : Machine Pt)
    (created : Creations) (env : Env := {}) : List Finding :=
  m.strands.flatMap fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ => if st.completed then [] else frameChecks cells L vals m st f created env
    | .run, _ :: _, _ :: _ =>
      if st.completed then [] else
        (stackChecksWith cells L vals m st.frames st.frames [] (pendingPlaces st.pending) none).map fun (k, w) =>
          (k ++ " owed", w)
    | .joining _ _ _, _, _ :: _ =>
      if st.completed then [] else
        (stackChecksWith cells L vals m st.frames st.frames [] (pendingPlaces st.pending) none).map fun (k, w) =>
          (k ++ " joining", w)
    | .host _ dest writes _ _, _, f :: _ =>
      if st.completed then [] else
        (stackChecksWith cells L vals m st.frames st.frames [dest] (pendingPlaces st.pending) none).map (fun (k, w) =>
          (k ++ " host", w)) ++
        (if (dest :: writes).all m.store.placeExists then []
         else [("HostStopsExcluded", s!"function {f.point.1} node {f.point.2}: a place that does not exist")])
    | .atomic _ _ _ _, _, f :: _ =>
      if st.completed then [] else
        (if guardStateFit cells L.prog { node := some } m st then []
         else [("realizes", s!"function {f.point.1} node {f.point.2}: guard state")]) ++
        (stackChecksWith cells L vals m st.frames st.frames [] (pendingPlaces st.pending) none).map fun (k, w) =>
          (k ++ " atomic", w)
    | _, _, _ => []

/-- The header identities the known prefix of a location names. -/
def headerSyms (l : Loc T) : List Sym :=
  (l.known.steps.flatMap StepR.syms).filter fun
    | .header .. => true
    | _ => false

/-- Whether a header identity stands for a key or for the keys of a set. -/
def namesKeys : Sym → Bool
  | .header _ _ _ pre _ => pre.getLast? == some .key || pre.getLast? == some .keys
  | .at _ => false

/-- Every assignment to each of the symbols of a value below `bound` or, for a
key or the keys of a set, of one of the codes `codes`. -/
def assignments (bound : Nat) (codes : List Nat) : List Sym → List (List (Sym × Nat))
  | [] => [[]]
  | s :: rest => (List.range bound ++ if namesKeys s then codes else []).flatMap fun v =>
      (assignments bound codes rest).map ((s, v) :: ·)

/-- The valuation `vals` gives a frame, with the symbols of `asg` given its
values. -/
def valWith (vals : Vals) (act : ActId) (asg : List (Sym × Nat)) (s : Sym) : Nat :=
  ((asg.find? (·.1 == s)).map (·.2)).getD (valOf vals act s)

/-- The first values below 5, or for a key or a set's keys the codes the
activation's symbols have, of the header identities of one of reference
variable `g`'s locations under which it selects what the variable holds in
the machine's store, if any: a search for a valuation that makes the
variable's description select it (`holderSelected`). With declared root
types the same location must also pass `holderLocated`. -/
def selectingAsg (cells : TypeCells T) (m : Machine Pt) (vals : Vals) (act : ActId) (g : Holder T)
    (rt : Option (Root → Option T)) :
    Option (List (Sym × Nat)) :=
  match m.store.root? (.binding act g.name) with
  | some held =>
    match held.targets with
    | some ts =>
      let codes := ((vals.filter (·.1.1 == act)).map (·.2)).eraseDups
      let tries := g.targets.flatMap fun l => (assignments 5 codes (headerSyms l).eraseDups).map fun asg => (l, asg)
      (tries.find? fun (l, asg) =>
        let v := valWith vals act asg
        locHolds cells v m.store act l ts held.base &&
          rt.all fun ty => l.knownTyped cells v m.store ty act).map (·.2)
    | none => none
  | none => none

/-- The state on entry to node `k` of function `fn`, with the reference
variables the loop of head `k` may rebind (`reboundAt`). -/
def entryAt (cells : TypeCells T) (L : Lowered) (fn k : Nat) : Option (AState T × List String) :=
  match L.prog[fn]? with
  | none => none
  | some b => (((analyzeBody cells (L.pr fn) b).pass.ins[k]?).bind id).map fun a => (a, reboundAt b k)

/-- The values a frame at node `k` gives the identities of the loop head `k`:
for each reference variable the loop may rebind that the state on entry holds
valid and whose description does not select what it holds under the values
so far, the first values a search finds under which one of its locations does
(`selectingAsg`), if any. Prefer a qualified path when one exists.
The frame agreement check also covers paths without layout evidence. -/
def arriveSyms (cells : TypeCells T) (L : Lowered) (m : Machine Pt) (vals : Vals)
    (rt : Root → Option T) (act : ActId) (fn k : Nat) :
    Vals :=
  match L.prog[fn]? with
  | none => vals
  | some b =>
    let rb := reboundAt b k
    if rb.isEmpty then vals else
    match ((analyzeBody cells (L.pr fn) b).pass.ins[k]?).bind id with
    | none => vals
    | some a =>
      a.holders.foldl (fun vs g =>
        if g.invalid.isSome || !rb.contains g.name || holderLocated cells (valOf vs act) m.store rt act g then vs else
        let asg := selectingAsg cells m vs act g (some rt)
        match asg.orElse (fun _ =>
            if holderSelected cells (valOf vs act) m.store act g then none else selectingAsg cells m vs act g none) with
        | some asg => asg.foldl (fun vs (s, v) => ((act, s), v) :: vs.filter (·.1 != (act, s))) vs
        | none => vs) vals

/-- The symbols every frame about to take a row step reads now, after each
frame gives the identities of the loop head it is at, if it is at one, values
under which the descriptions of the variables the loop may rebind select what
they hold (`arriveSyms`). -/
def stepVals (L : Lowered) (m : Machine Pt) (vals : Vals) (cells : TypeCells T := OwnFixture.cells) : Vals :=
  m.strands.foldl (fun vs st =>
    let rt := stackRootTy L.prog { node := some } st.frames m.store
    let vs := st.frames.foldl (fun vs f => arriveSyms cells L m vs rt f.act f.point.1 f.point.2) vs
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ => readSyms L m vs f.act f.point.1 f.point.2
    | _, _, _ => vs) vals

/-- A run of lowered code with the checks at each machine it passes. -/
structure Report where
  machine : Machine Pt
  findings : List Finding

/-- Whether a frame of the machine is about to take a row step at a point
`stop` names. -/
def stepsAt (m : Machine Pt) (stop : Pt → Bool) : Bool :=
  m.strands.any fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ => !st.completed && stop f.point
    | _, _, _ => false

/-- Where a step does not carry the valuation `before` of frame `f` to `now`
for the state on entry to its node (`CapturesCarried`). For a valid reference
the loop may not rebind, report each changed symbol in its locations,
including cover suffixes, and in the key sets it depends on. For one it may rebind, report a description that
does not select what it holds under `now` though it does under values a
search finds (`selectingAsg`). -/
def carriedMoved (cells : TypeCells T) (L : Lowered) (m : Machine Pt) (before now : Vals)
    (rt : Root → Option T) (f : Frame Pt)
    (here : String) : List Finding :=
  match entryAt cells L f.point.1 f.point.2 with
  | none => []
  | some (a, rb) =>
    let kept : List Sym := (a.holders.flatMap fun g =>
      if g.invalid.isSome || rb.contains g.name then [] else
        g.targets.flatMap Loc.syms ++ (g.dependencies.flatMap (·.selector.syms)).filter (!·.keyed)).eraseDups
    (kept.filterMap fun i =>
      if valOf now f.act i == valOf before f.act i then none else some ("CapturesKept", s!"{here}: symbol {i}")) ++
    a.holders.filterMap fun g =>
      let v := valOf now f.act
      if g.invalid.isSome || !rb.contains g.name then none
      else if !holderLocated cells v m.store rt f.act g && (selectingAsg cells m now f.act g (some rt)).isSome then
        some ("CapturesKept", s!"{here}: {g.name} misses its storage type")
      else if !holderSelected cells v m.store f.act g && (selectingAsg cells m now f.act g none).isSome then
        some ("CapturesKept", s!"{here}: {g.name} selects nothing")
      else none

/-- Where the step to machine `m` does not carry the captured symbols its
frames' valid references name (`CapturesKept`), under the valuation the run keeps:
for the first frame of a strand whose activation the machine before had, and
for a frame that waits whose activation ran first in the machine before, as a
call leaves its caller, where the step does not carry its valuation for the
state on entry to its node (`carriedMoved`); and for every other frame below
the first, each symbol whose value is not the one it had. `before` and `now`
are the values of the machine before and of `m`, `acts` the activations of
the machine before and `firsts` those of its strands' first frames. -/
def capturesMoved (L : Lowered) (m : Machine Pt) (before now : Vals) (acts : List ActId)
    (firsts : List ActId := []) (cells : TypeCells T := OwnFixture.cells) : List Finding :=
  m.strands.flatMap fun st =>
    match st.frames with
    | [] => []
    | f :: waiting =>
      (if acts.contains f.act then
        carriedMoved cells L m before now (stackRootTy L.prog { node := some } st.frames m.store) f s!"function {f.point.1} node {f.point.2}"
      else []) ++
      waiting.flatMap fun g =>
        if firsts.contains g.act then
          carriedMoved cells L m before now (stackRootTy L.prog { node := some } st.frames m.store) g s!"function {g.point.1} node {g.point.2}, waiting"
        else
          now.filterMap fun ((a, i), v) =>
            if a == g.act && valOf before a i != v then
              some ("CapturesKept", s!"function {g.point.1} node {g.point.2}, waiting: symbol {i}")
            else none

/-- Run for at most `fuel` steps, checking each machine and the captured
symbols each step keeps (`capturesMoved`), and end once the checks of a step
at a point `stop` names are made. `vals`, `acts` and `firsts` are the values,
the activations and the first frames' activations of the machine before. -/
def checkFrom (cells : TypeCells T) (env : Env) (L : Lowered) (stop : Pt → Bool) :
    Nat → Machine Pt → Vals → List ActId → List ActId → Creations → List Finding → Report
  | 0, m, _, _, _, _, acc => ⟨m, acc⟩
  | n + 1, m, vals, acts, firsts, created, acc =>
    if m.ended.isSome then ⟨m, acc⟩ else
    let now := stepVals L m vals cells
    let acc := acc ++ capturesMoved L m vals now acts firsts cells ++ machineChecks cells L now m created env
    if stepsAt m stop then ⟨m, acc⟩ else
    match pick L env m with
    | some m' =>
      checkFrom cells env L stop n m' now (m.strands.flatMap fun st => st.frames.map (·.act))
        (m.strands.filterMap fun st => st.frames.head?.map (·.act)) (noteCreations L m m' created) acc
    | none => ⟨m, acc⟩

/-- Check a fixed lowering, run under `env`, against the supplied table at every
step, including the steps a strand owes. Changing the table leaves the machine code fixed. -/
def checkRun (L : Lowered) (fuel : Nat := 400) (cells : TypeCells T := OwnFixture.cells) (env : Env := {}) : Report :=
  checkFrom cells env L (fun _ => false) fuel (Machine.start L) [] [] [] [] []

/-- Run lowered code from its start with its checks, up to and including the
checks of the first step at a point `stop` names. -/
def checkRunUntil (L : Lowered) (stop : Pt → Bool) (fuel : Nat := 400) (env : Env := {}) : Report :=
  checkFrom cells env L stop fuel (Machine.start L) [] [] [] [] []

/-! ## Every interleaving -/

/-- The function of the activation a strand began with, its last frame's
(`Strands.lastFn` for the lowering's points). -/
def firstFn (fs : List (Frame Pt)) : Option Nat := fs.getLast?.map (·.point.1)

/-- `Strands.ResultFits` for the lowering's points: while strand `y` has not
completed, the activation it began with runs a function whose one result is of
type `t`, and a result it holds is an owned value of `t`'s shape. -/
def resultFitsB (cells : TypeCells T) (prog : OwnProgram T) (y : Strand Pt) (t : T) : Bool :=
  (y.completed || (match firstFn y.frames with
    | some fn => (prog[fn]?).map (·.results) == some [t]
    | none => false)) &&
  match y.result with
  | some (.owned v) => fitsTy cells t v
  | some _ => false
  | none => true

/-- `Strands.ChildOf` for the lowering's points: strand `i` is among `xs`, and
where its result goes to a binding of frame `g`'s activation, `g`'s function
declares that binding own-mode with a type the strand's result fits. -/
def childOfB (cells : TypeCells T) (prog : OwnProgram T) (xs : List (Strand Pt)) (g : Frame Pt)
    (i : StrandId) : Bool :=
  match xs.find? (·.id == i) with
  | none => false
  | some y =>
    match y.resultTo with
    | some ⟨.binding a name, []⟩ =>
      a != g.act ||
        match (prog[g.point.1]?).bind (·.decl? name) with
        | some (t, .own) => resultFitsB cells prog y t
        | _ => false
    | _ => true

/-- `Strands.Joining` for the lowering's points: frame `g` waits at a join
node for the strands `ids`, then goes on at `next`, a successor of the node in
its function; after a join of every strand, none of `ids` has its result go
to a binding; after the join of one binding, `ids` is the one strand whose
result goes to that binding of `g`'s activation; each is `g`'s child. -/
def joiningB (cells : TypeCells T) (prog : OwnProgram T) (xs : List (Strand Pt)) (g : Frame Pt)
    (ids : List StrandId) (next : Pt) : Bool :=
  match (prog[g.point.1]?).bind (·.nodes[g.point.2]?) with
  | none => false
  | some node =>
    next.1 == g.point.1 && (node.succ.contains next.2 || node.back == some next.2) &&
      (match node.evs.getLast? with
       | some .join => ids.all fun i => ((xs.find? (·.id == i)).bind (·.resultTo)).isNone
       | some (.joinOne name) =>
         match ids with
         | [i] =>
           match xs.find? (·.id == i) with
           | some y => y.resultTo == some (Place.binding g.act name)
           | none => false
         | _ => false
       | _ => false) &&
      ids.all (childOfB cells prog xs g)

/-- `Strands.AtomicWait` for the lowering's points: frame `g` is at a node
whose last event begins an atomic statement, and `next` is a successor of the
node in its function. -/
def atomicWaitB (prog : OwnProgram T) (g : Frame Pt) (next : Pt) : Bool :=
  match (prog[g.point.1]?).bind (·.nodes[g.point.2]?) with
  | none => false
  | some node =>
    next.1 == g.point.1 && (node.succ.contains next.2 || node.back == some next.2) &&
      match node.evs.getLast? with
      | some (.atomicBegin ..) => true
      | _ => false

/-- `Strands.StrandShape` for the lowering's points, where every point is at
a node. -/
def strandShapeB (cells : TypeCells T) (prog : OwnProgram T) (xs : List (Strand Pt)) (x : Strand Pt) : Bool :=
  x.redirect.isEmpty && x.within.isEmpty && decide x.holding.Nodup && (!x.completed || x.frames.isEmpty) &&
    (match x.mode, x.frames with
     | .run, _ => true
     | .joining ids [] next, g :: _ => joiningB cells prog xs g ids next
     | .atomic _ _ _ next, g :: _ => x.holding.isEmpty && atomicWaitB prog g next
     | _, _ => false) &&
    x.frames.all fun g => g.children.all (childOfB cells prog xs g)

/-- Where `m` is not in `Strands.StrandsShape` for the lowering's points: one
finding where the strands' identities repeat or a sequential program
has more than one, and one for each strand out of its shape, saying whether it
waits at a join. -/
def shapeFindings (cells : TypeCells T) (prog : OwnProgram T) (m : Machine Pt) : List Finding :=
  (if decide ((m.strands.map Strand.id).Nodup) && (!prog.sequential || m.strands.length == 1) then []
   else [("StrandsShape", s!"{m.strands.length} strands")]) ++
  (m.strands.filter fun x => !strandShapeB cells prog m.strands x).map fun x =>
    ("StrandsShape", match x.mode with
      | .joining .. => s!"strand {x.id} waiting at a join"
      | .atomic .. => s!"strand {x.id} waiting at an atomic statement"
      | _ => s!"strand {x.id}")

/-- What a walk of every interleaving found: the findings, the machines it
checked, the sequences of steps it followed to their end (`paths`), those
that ended the execution with each exit code (`exits`), and whether it met a
machine with two strands that have not completed (`twoLive`), one with a
strand waiting at a join (`joining`), one with a strand whose atomic statement
has begun and not taken effect (`atomic`), and one with a strand that holds an
object (`holding`). -/
structure WalkReport where
  findings : List Finding := []
  machines : Nat := 0
  paths : Nat := 0
  exits : List (Option Nat) := []
  twoLive : Bool := false
  joining : Bool := false
  atomic : Bool := false
  holding : Bool := false

/-- Two walks' reports together. -/
def WalkReport.add (a b : WalkReport) : WalkReport :=
  { findings := a.findings ++ b.findings, machines := a.machines + b.machines, paths := a.paths + b.paths,
    exits := a.exits ++ b.exits, twoLive := a.twoLive || b.twoLive, joining := a.joining || b.joining,
    atomic := a.atomic || b.atomic, holding := a.holding || b.holding }

/-- The findings of one kind. -/
def WalkReport.of (r : WalkReport) (kind : String) : List String :=
  (r.findings.filter (·.1 == kind)).map (·.2)

/-- The exit code of a machine whose execution ended. -/
def exitOf (m : Machine Pt) : Option Nat :=
  match m.ended with
  | some [(.owned (.agg _ _ (.full (.int _ _ n) .nil)))] => some n.toNat
  | _ => none

/-- Follow every step each strand has from `m` (`nextMachines`), for at most
`fuel` steps along each sequence, with the checks of `checkFrom` at every
machine before the execution ends (`machineChecks`, which judges every strand,
and `capturesMoved`) and the shape of the strands (`shapeFindings`). A
sequence that ends where no strand has a step and the execution has not
ended is reported (`ends`), and one that runs out of fuel (`walk`). `vals`,
`acts` and `firsts` are the values, the activations and the first frames'
activations of the machine before. -/
def walkFrom (cells : TypeCells T) (L : Lowered) :
    Nat → Machine Pt → Vals → List ActId → List ActId → Creations → WalkReport
  | 0, _, _, _, _, _ => { findings := [("walk", "a sequence of steps longer than the walk's bound")], paths := 1 }
  | n + 1, m, vals, acts, firsts, created =>
    if m.ended.isSome then { machines := 1, paths := 1, exits := [exitOf m] } else
    let now := stepVals L m vals cells
    let here : WalkReport :=
      { findings := capturesMoved L m vals now acts firsts cells ++ machineChecks cells L now m created ++
          shapeFindings cells L.prog m,
        machines := 1,
        twoLive := decide (2 ≤ (m.strands.filter (!·.completed)).length),
        joining := m.strands.any fun st =>
          match st.mode with
          | .joining .. => true
          | _ => false,
        atomic := m.strands.any fun st =>
          match st.mode with
          | .atomic .. => true
          | _ => false,
        holding := m.strands.any fun st => !st.holding.isEmpty }
    let nexts := nextMachines L {} m
    if nexts.isEmpty then here.add { findings := [("ends", "no strand has a step")], paths := 1 } else
    let acts' := m.strands.flatMap fun st => st.frames.map (·.act)
    let firsts' := m.strands.filterMap fun st => st.frames.head?.map (·.act)
    nexts.foldl (fun r m' => r.add (walkFrom cells L n m' now acts' firsts' (noteCreations L m m' created))) here

/-- Check a lowering at every machine of every interleaving from its start. -/
def checkWalk (L : Lowered) (fuel : Nat := 60) (cells : TypeCells T := OwnFixture.cells) : WalkReport :=
  walkFrom cells L fuel (Machine.start L) [] [] [] []

/-- The code a run ended with, if it ended. -/
def Report.exit (r : Report) : Option Nat :=
  match r.machine.ended with
  | some [(.owned (.agg _ _ (.full (.int _ _ n) .nil)))] => some n.toNat
  | _ => none

/-- Whether some strand is stuck at the run's end. -/
def Report.stuck (L : Lowered) (r : Report) : Bool :=
  (stopsOf L {} r.machine).any fun (_, x) =>
    match x with
    | .stuck _ => true
    | _ => false

/-- The findings of one kind. -/
def Report.of (r : Report) (kind : String) : List String :=
  (r.findings.filter (·.1 == kind)).map (·.2)

/-- The findings of the statements on a row's accesses and at its event
boundaries, those of `rowFindings` but part 4's on what the row leaves
(`rowEstablishedFindings`). -/
def Report.rowStatements (r : Report) : List Finding :=
  r.findings.filter fun (k, _) =>
    ["BoundaryShaped", "EntryKeySetsHeld", "BoundarySelected", "EntryInnerFilled", "EntryOccupancyKept", "RowLastBinding",
      "RowBindingOccupied", "RowFormedPlacesPresent", "RowInvalidationSound", "RowSelectionKept",
      "RowBoundarySelected"].contains k

/-- Check the terminal balance for registered objects and every identity
in the results, even if no creation registered it. Count each occurrence. -/
def endedOrKept (t : Array Event) (s : Store) (objs : List ObjId) (start : EntryStart := {})
    (results : List ObjId := []) : Bool :=
  let extra := (results.filter fun o => !objs.contains o).eraseDups
  (objs ++ extra).all (fun o => handlesGiven t o == handlesEnded t o + (stateHandles s).count o +
      (start.callerHandles s).count o + results.count o) &&
    s.roots.all fun (r, v) =>
      match r.object? with
      | some o => v.handleList.isEmpty || decide (handlesEnded t o < handlesGiven t o)
      | none => true

/-- `EndsByHost`, decided. -/
def endsByHost (t : Array Event) : Bool :=
  t.any (fun e => e.kind matches .hostTermination _) ||
    (List.range t.size).any fun i =>
      match t[i]?, t[i + 1]? with
      | some d, some e => d.strand == e.strand && (d.kind matches .hostCall ..) && (e.kind matches .ended)
      | _, _ => false

/-- `ReleasedExactlyOnce`'s conclusions over the run's trace: no handle ended
twice; when the execution ended by the root context's return, every handle ended but those
in the results, the states of objects and the storage of the entry's caller (`endedOrKept`); and every free comes just after a
consumption by the same strand, the release whose value owned what it frees.
As in the statement, the end clause speaks of no trace that says the host
ended the execution (`endsByHost`): one the host terminates or a host call
ends keeps its handles as they are [HOST-2, EXEC-5]. -/
def Report.releasedOnce (r : Report) (start : EntryStart := {}) : Bool :=
  let t := r.machine.trace
  let objs := r.machine.objects.map (·.1)
  let freesReleased := (List.range t.size).all fun i =>
    match t[i]? with
    | some e =>
      match e.kind with
      | .free _ =>
        match t[i - 1]? with
        | some d =>
          decide (0 < i) && d.strand == e.strand &&
            (match d.kind with
             | .access a => a.kind == .consume
             | _ => false)
        | none => false
      | _ => true
    | none => true
  objs.all (fun o => decide (handlesEnded t o ≤ handlesGiven t o)) &&
    (r.machine.ended.isNone || endsByHost t ||
      endedOrKept t r.machine.store objs start (returnedHandles r.machine.ended)) && freesReleased

/-- The objects whose handles the trace ends, in order. -/
def Report.handleEnds (r : Report) : List ObjId :=
  r.machine.trace.toList.filterMap fun e =>
    match e.kind with
    | .handleEnd o => some o
    | _ => none

/-- Whether the reference a root of an activation holds is valid by the
trace at the run's end. -/
def Report.refValidAt (r : Report) (act : ActId) (x : String) : Bool :=
  refValid r.machine.trace (.binding act x)

end OwnFixture
