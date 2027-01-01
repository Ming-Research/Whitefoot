module

public import Whitefoot.StateCall

/-!
# Whether a loop's header lists what its body writes (STATE-5)

A loop's header version holds the entering content except at the places the
header lists, so the list must have every place at which an iteration's
version of a root can differ from the one on entering the loop. The versions a
body makes are nodes of the next-header input's state, each made of older ones,
so the state itself shows what an iteration writes: `State.listedVersions` goes
through the nodes the body added, from the oldest on, and keeps those versions
that differ from the entering one at listed places alone.
-/

@[expose] public section


namespace Kernel

/-! ## The place a change below a reference is at -/

/-- The place a reference refers to: a root and the static path below it, a
subscript standing for any offset. A reference formed through a range is a
`run` of the place's elements, whose own offsets start at the run's first
element, so the place is more than it refers to [REF-4]. A reference to a part
of an element of a run is formed through the range too, and its path ends at
that part; `elements` holds only of a reference to the elements themselves,
whose path ends at the value that has them. -/
structure ReferentPlace where
  root : String
  path : SPath := []
  run : Bool := false
  elements : Bool := false

/-- The changed place of an entry of a call's row, for a reference to `p`. An
entry that writes the whole of a run changes elements and nothing else of the
value that has them: the range may start at any offset [STATE-5], and no
measure's word overlaps a slot [WIN-2]. An entry that goes on below the run
starts with a subscript, so its place is an element's already. -/
def ReferentPlace.changed (p : ReferentPlace) (row : RowRegion) : Option ChangedPlace :=
  if p.elements && row == ({ path := [] } : RowRegion) then some { path := p.path ++ [.index "*"] }
  else row.changed p.path

/-- A path with every subscript standing for any offset [STATE-5]. -/
def SPath.anyOffsets (p : SPath) : SPath :=
  p.map fun
    | .index _ => .index "*"
    | s => s

/-- What a change of `row` below a reference at the location changes: the
row's place below the location's (`ReferentPlace.changed`), and below a known
prefix that place under any value at or below the prefix [STATE-5]. -/
def HeaderLoc.changed (l : HeaderLoc) (row : RowRegion) : Option (String × ChangedPlace) :=
  let base := if l.cover then shapeStorage l.suffix else l.storage
  (({ root := l.root, path := base, elements := l.mode.isSome } : ReferentPlace).changed row).map fun c =>
    let c := { c with path := c.path.anyOffsets }
    (l.root, if l.cover then c.belowAny l.storage else c)

/-! ## The places a list takes in -/

/-- Whether what `d`'s own path names is at or below what `c`'s names, or is the
same measure's word. -/
def ChangedPlace.ownTakesIn (c d : ChangedPlace) : Bool :=
  if c.word.isNone then c.path.anyOffsets.isPrefixOf d.path.anyOffsets
  else c.path.anyOffsets == d.path.anyOffsets && c.word == d.word

/-- Whether the place `d` is at or below the listed place `c`, or is the same
measure's word. Below a known prefix any value may have `c`'s own path. -/
def ChangedPlace.takesIn (c d : ChangedPlace) : Bool :=
  match c.above, d.above with
  | none, none => c.ownTakesIn d
  | none, some R => c.word.isNone && c.path.anyOffsets.isPrefixOf R.anyOffsets
  | some R, none => (List.range (d.path.length + 1)).any fun k =>
      R.anyOffsets.isPrefixOf (SPath.anyOffsets (d.path.take k)) && c.ownTakesIn { d with path := d.path.drop k }
  | some R, some R' => R.anyOffsets.isPrefixOf R'.anyOffsets && c.ownTakesIn d

/-- Whether the place is every value at or below a known prefix. All of those
is all of the prefix, and a place says so by the prefix alone
(`ChangedPlace.belowAny`): the values a content has at or below it do not
include a part that holds none, which a write may fill. -/
def ChangedPlace.everyValue (c : ChangedPlace) : Bool := c.above.isSome && c.path.isEmpty && c.word.isNone

/-- Whether the list has each of the places. -/
def placesListed (listed places : List ChangedPlace) : Bool :=
  places.all fun d => listed.any (·.takesIn d)

/-- The places a write entry of a function's row declares, below its
parameter's referent. An entry that goes on with a subscript below a run names
one element of it, and the element's place has no step for the run
(`shapeStorage`): both spellings of the place count, and a page's also below
the window's `pages`. A list may have either, for the entry covers the same
write [EFF-2]. The parts `last` and `next` select one slot, so a subscript
below them goes into what the slot holds and has one spelling. -/
def RowRegion.declaredPlaces (row : RowRegion) : List ChangedPlace :=
  let run := fun (base : SPath) => { path := base ++ (SStep.index "*" :: row.suffix) } :: match row.suffix with
    | .index _ :: rest => [{ path := base ++ (SStep.index "*" :: rest) }]
    | _ => []
  match row.selection with
  | .whole | .measure _ => (row.changed []).toList
  | .page _ => run row.path ++ run (row.path ++ [.field "pages"])
  | .window part =>
    if part == "last" || part == "next" then [{ path := row.path ++ (SStep.index "*" :: row.suffix) }]
    else run row.path
  | .interval .. | .segment _ | .all => run row.path

/-- Whether each part of a parameter's referent the header lists is at or below
a place the function's row declares to write. This leaves out a header with a
part no write entry covers, which no body of the function writes: each write a
body has, on a path taken or not, lies under an entry [EFF-2], and a subscript
or a range is compared as any offset. A root the header lists whole, one that
is no parameter's referent, and a value of the function's own are not asked. -/
def HeaderInfo.partsDeclared {σ : StateSetting} (h : HeaderInfo) (entering : State σ) : Bool :=
  h.writes.all fun (r, c) => c.whole ||
    (entering.formal? r).all fun d => placesListed (d.writes.flatMap (·.declaredPlaces)) [c]

/-- The places of the root that an entry writes through a source, by each
location of its reference below the root (`HeaderLoc.changed`). The reference a
formal's root is read by names the root itself and has no locations. -/
def RangeSource.changes (src : RangeSource) (row : RowRegion) : Option (List ChangedPlace) :=
  if src.locs.isEmpty then
    if src.projection == some src.ref then (row.changed []).map ([·]) else none
  else src.locs.mapM fun l => if l.root == src.root then (l.changed row).map (·.2) else none

/-! ## The versions that differ at listed places alone -/

/-- A pending window follows the captured reference in its root's coordinates.
Its alternatives can have different locations. Only their presence matters
until each target checks its own changes at the stored result. -/
def RangeSource.windowKey (src : RangeSource) : String × String × Option String × Bool :=
  (src.root, src.ref, src.projection, src.locs.isEmpty)

/-- How a version differs from the entering one: at `listed` places alone, or
also in the window that the call's reference `src` names in the version
`before`, where one of the conditions `due` holds, or under any where there is
no such list. A row that changes less than its record writes leaves its window
so until the state gives the window what the row does (`callValued`). -/
inductive Differing where
  | listed
  | window (src : RangeSource) (before : String) (due : Option (List (Cond × Option TargetChoice)))
  deriving DecidableEq

/-- How the version a node makes differs from the entering one of its root `r`,
which `projection` reads, by the versions `known` it is made of. A version of
another kind, or one that writes a place the list does not have, is not known
to differ at the listed places. -/
def Ver.differing (σ : StateSetting) (r : String) (projection : Option String) (listed : List ChangedPlace)
    (known : String → Option Differing) : Ver → Option Differing
  | .write old p _ =>
    if projection.isNone && known old == some .listed && placesListed listed [{ path := p }] then some .listed
    else none
  | .slots old src p _ =>
    if src.root == r && src.projection == projection && known old == some .listed &&
        (src.changes { path := p }).any (placesListed listed) then some .listed
    else none
  | .region old before src row =>
    if src.root == r && src.projection == projection && !src.locs.isEmpty && known before == some .listed then
      if known old == some .listed && (src.changes row).any (placesListed listed) then some .listed
      else match known old with
        | some .listed => some (.window src before none)
        | some (.window src' before' _) =>
          if src'.windowKey = src.windowKey ∧ before' = before then some (.window src before none) else none
        | none => none
    else none
  | .cond c choice chosen other =>
    match known chosen, known other with
    | some .listed, some .listed => some .listed
    | some (.window src before none), some .listed => some (.window src before (some [(c, choice)]))
    | some (.window src before none), some (.window src' before' (some due)) =>
      if src'.windowKey = src.windowKey ∧ before' = before then some (.window src before (some ((c, choice) :: due))) else none
    | _, _ => none
  | .stored old call k t =>
    let param := (σ.rowRefs call.callee)[k]?
    let operand := param.bind fun x => call.operands[x.2]?
    let rows := (σ.rowChanges call.callee).filter fun w => (param.map (·.1)) == some w.1
    if t.src.root == r && t.src.projection == projection && σ.rowOp call.callee == some call.op &&
        (match operand with
          | some (.ref ts) => ts.contains t
          | _ => false) &&
        known t.before == some .listed && rows.all fun w => (t.src.changes w.2).any (placesListed listed) then
      match known old with
      | some .listed => some .listed
      | some (.window src before (some due)) =>
        if src.windowKey = t.src.windowKey ∧ before = t.before ∧ σ.changesLess call.callee = true then
          match due.filter (· != (t.target.cond, t.target.choice)) with
          | [] => some .listed
          | due => some (.window t.src before (some due))
        else none
      | _ => none
    else none
  | .joined _ ins => if ins.all fun x => known x == some .listed then some .listed else none
  | .header entering places p =>
    if known entering == some .listed && p == projection.isSome && placesListed listed places then some .listed else none
  | _ => none

/-- The versions of the root `r`, whose version on entering the loop is
`ver`, that the nodes added to the entering state's make and that are known to
differ from it (`Ver.differing`), each of its type. -/
def State.listedVersions {σ : StateSetting} (entering input : State σ) (r ver : String)
    (listed : List ChangedPlace) : List (String × Differing) :=
  let added := input.nodes.take (input.nodes.length - entering.nodes.length)
  added.reverse.foldl (fun known n =>
    match n.kind with
    | .ver k =>
      if (entering.tyOf ver).any (σ.sameTy n.ty) then
        match k.differing σ r (entering.projectionOf r) listed (fun x => known.lookup x) with
        | some d => (n.name, d) :: known
        | none => known
      else known
    | .val _ => known) [(ver, .listed)]

/-- Whether the header takes the root from the entering state with the listed
places from the iteration: the root is no holder whose locations it gives, no
counter, and none it lists whole. -/
def HeaderInfo.takesPart (h : HeaderInfo) (r : String) : Bool :=
  !h.summaries.any (·.1 == r) && h.counted.map (·.root) != some r && !h.writes.any fun w => w.1 == r && w.2.whole

/-- The places the header lists of a root. -/
def HeaderInfo.placesOf (h : HeaderInfo) (r : String) : List ChangedPlace :=
  (h.writes.filter (·.1 == r)).map (·.2)

/-- The roots of the entering state of which a next-header input's version is
not known to differ from the entering one at the places the header lists alone
[STATE-5]. A header that takes the root whole, or gives it a version of its
own, needs no list of it, nor does a root the input no longer has. A list with
a place that says no part it names (`ChangedPlace.everyValue`) is none. Nor is
one of a parameter's referent of which the function's row has no entry: the
function writes nothing of it [EFF-2], so nothing compares its version with
the store (`formalAgreement`). -/
def HeaderInfo.unlisted {σ : StateSetting} (h : HeaderInfo) (entering input : State σ) : List String :=
  (entering.roots.filter fun (r, ver) => h.takesPart r &&
    (input.rootVer r).any fun now => (h.placesOf r).any ChangedPlace.everyValue ||
      !(h.placesOf r).isEmpty && (entering.formal? r).any (·.rows.isEmpty) ||
      (entering.listedVersions input r ver (h.placesOf r)).lookup now != some .listed).map (·.1)

end Kernel
