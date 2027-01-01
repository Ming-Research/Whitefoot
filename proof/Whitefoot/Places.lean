module

public import Whitefoot.TypeCells
public import Whitefoot.Prelude.Maps
public import Whitefoot.PropertyTable

/-!
# Resolved places and the one overlap relation (OWN-7, WIN-1, WIN-2)

A resolved place is a static root and steps. The judgment `judge` compares
two of them position by position, asking the state's derivation the questions
`Query` names; `concretize` gives the machine's places a resolved place
selects in a store, under the values its captured offsets were fixed to.
`OverlapSound` in `OwnStatements.lean` states that the judgment covers the
machine's overlap (`Place.overlaps`).
-/

@[expose] public section


namespace Kernel

/-- The four named parts of a window [WIN-2]. -/
inductive WinPart where
  | next
  | last
  | filled
  | free
  deriving DecidableEq, Repr

-- spec OWN-7 4fe08c5f9642b395
/-- The root of a place: a binding of the body, a reference parameter's
target as the callee sees it, a named constant, or the state of the object an
atomic statement holds, named by the statement's binding, whose path is that
state [SHARE-2]: the statement reads its handle once, as it begins, so the
handle forms no path, and the root leaves scope with the binding. A resolved
place has each referent step through a local reference variable replaced by
the path the variable names [REF-1], so its root is never a local reference
variable. -/
inductive SRoot where
  | binding (name : String)
  | refParam (name : String)
  | constant (name : String)
  | state (binder : String)
  deriving DecidableEq, Repr

/-- The kind of a step with its captured values left out: what a static path
shape keeps of the step [REF-1]. -/
inductive StepTag where
  | deref
  | field (i : Nat)
  | payload (variant i : Nat)
  | index
  | key
  | keys
  | segment
  | range
  | segAll
  | page
  | part (w : WinPart)
  | measure (m : Nat)
  | content
  deriving DecidableEq, Repr

/-- A captured value: an index offset, a range endpoint or a page index, fixed
at the formation that captured it [REF-1]. `at n` is the value the source's
occurrence `n` captured. `header` is the opaque identity a loop header gives a
captured value of a reference variable its body may rebind, one for each loop
head, variable, root, endpoint and sequence of step kinds from the root down to
the step that holds the value [REF-1]. -/
inductive Sym where
  | at (n : Nat)
  | header (loop : Nat) (holder : String) (root : SRoot) (path : List StepTag) (endpoint : Nat)
  deriving DecidableEq, Repr

/-- A numeral names the source occurrence of that number. -/
instance {n : Nat} : OfNat Sym n := ⟨.at n⟩

instance : ToString Sym where
  toString
    | .at n => toString n
    | .header l h _ p e => s!"header({l}, {h}, {p.length}, {e})"

-- spec OWN-7 7616227064c56b90
/-- A step of a path. A written place may hold the referent step `deref`
directly after a reference variable; a resolved place holds none. An index,
segment, range or page step carries the type of its base, whose subscript
cell and reference-origin column the judgment reads, and its captured
symbols; two steps are identical exactly when they are equal, of one kind and
selecting by the same field, variant and field, captured symbols or selector. `measure`
is a word of a storage's descriptor (`Layout`), `part` a window's named part,
`segAll` the selector `all` over a run of segments [REF-4], and `content` the
field `inner` of a handle of a frozen object, the value the handle names
[SHARE-1]. -/
inductive StepR (Ty : Type) where
  | deref
  | field (i : Nat)
  | payload (variant i : Nat)
  | index (base : Ty) (i : Sym)
  | key (bytes : Sym)
  | keys (selection : Sym)
  | segment (base : Ty) (i : Sym)
  | range (base : Ty) (lo hi : Sym)
  | segAll (base : Ty)
  | page (base : Ty) (k : Sym)
  | part (base : Ty) (w : WinPart)
  | measure (m : Nat)
  | content
  deriving DecidableEq, Repr

/-- The kind of a step: the step with its base type and its captured values
left out. Two resolved places of one root whose steps have the same kinds, in
order, have one static path shape [REF-1]. -/
def StepR.tag {Ty : Type} : StepR Ty → StepTag
  | .deref => .deref
  | .field i => .field i
  | .payload v i => .payload v i
  | .index .. => .index
  | .key .. => .key
  | .keys .. => .keys
  | .segment .. => .segment
  | .range .. => .range
  | .segAll _ => .segAll
  | .page .. => .page
  | .part _ w => .part w
  | .measure m => .measure m
  | .content => .content

/-- What the steps of a path crossed that no program writes through: a storage's
descriptor word, and a handle of a frozen object into the value it names
[TYPE-2, SHARE-1]. -/
structure PathCrossings where
  measure : Bool := false
  content : Bool := false
  deriving DecidableEq, Repr

/-- What either of two paths crossed. -/
def PathCrossings.or (a b : PathCrossings) : PathCrossings := ⟨a.measure || b.measure, a.content || b.content⟩

/-- A place: a root and its steps. -/
structure RPlace (Ty : Type) where
  root : SRoot
  steps : List (StepR Ty) := []
  deriving DecidableEq, Repr

/-- A location a reference may name: a path, or the description `R.**` of
[REF-1]'s loop-header summary, a known prefix `anchor` followed by an unknown
descendant cover, with the identity of its current selected target, the
finite suffix a checked projection retains below that target, and what a
location the cover stands for crossed (`Loc.crossed`): a
summarized description retains every readonly restriction crossed at
formation [REF-1], and the steps below its prefix are gone. -/
inductive Loc (Ty : Type) where
  | path (p : RPlace Ty)
  | cover (anchor : RPlace Ty) (target : Nat × String) (suffix : List (StepR Ty))
    (crossed : PathCrossings)
  deriving DecidableEq, Repr

/-- What of a page a reference selects, as far as the filled window must reach
to hold it [OP-10]: the element at an offset of the page, the elements of the
page up to an offset, or the whole extent the page's formation captured, where
the reference held at a place is one to that page [REF-4]. A variable that may
name several pages owes each page only what a reference to it captured. -/
inductive PagePart (Ty : Type) where
  | index (i : Sym)
  | upto (hi : Sym)
  | whole (held : RPlace Ty)
  deriving DecidableEq, Repr

/-- A question the overlap judgment asks of the state at the point it judges:
two captured values are distinct, one is below another or at most another, a
captured value is below or at most a base's `len` or below its page count, a
part of a base's page lies below its `len`, the enum at a place holds a
variant, or two places with different roots that no root separates select
disjoint storage, and neither covers the base of a range the other selects
(`Query.holds`). The state and the one derivation answer the questions about values
(parts L8 and L9); here the answer is a parameter, `pr`. At a node of a
function the last, `apart`, is answered by that function's effect row and
contract, part L6's `rowApart`: a reference parameter's referent is not a
state the function opens, and each place it
holds is known only along the paths the row names [STATE-6], and every caller
compared those paths across its arguments [EFF-5]. That is the node's answer
for every judgment that asks OWN-7 there; chapter 9's judgments read it
through `OverlapAt.withRow`, and a judgment that takes `pr` as a parameter
reads it once its `pr` at the node is built from the same row. Until then
the derivation that answers its other questions answers `apart` no, so such
places overlap for it, which refuses more and admits no pair `rowApart`
refuses. -/
inductive Query (Ty : Type) where
  | ne (a b : Sym)
  | lt (a b : Sym)
  | le (a b : Sym)
  | ltLen (i : Sym) (base : RPlace Ty)
  | leLen (i : Sym) (base : RPlace Ty)
  | ltPageCount (t : Ty) (i : Sym) (base : RPlace Ty)
  | pageFilled (t : Ty) (k : Sym) (part : PagePart Ty) (base : RPlace Ty)
  | variant (p : RPlace Ty) (v : Nat)
  | apart (p q : RPlace Ty)
  deriving DecidableEq, Repr

/-- Whether a question is whether two places are apart. -/
def Query.isApart {Ty : Type} : Query Ty → Bool
  | .apart .. => true
  | _ => false

/-- What the judgment says of two places: one place, disjoint, equal or
disjoint [OWN-7, line 11], or overlapping. -/
inductive PathVerdict where
  | same
  | disjoint
  | sameOrDisjoint
  | overlap
  deriving DecidableEq, Repr

/-- What one position says, all its predecessors being transparent. -/
inductive PosV where
  | identical
  | transparent
  | separates
  | overlaps
  deriving DecidableEq, Repr

variable {Ty : Type} [DecidableEq Ty]

namespace RPlace

/-- The place with steps appended. -/
def extend (p : RPlace Ty) (s : List (StepR Ty)) : RPlace Ty := { p with steps := p.steps ++ s }

/-- The place cut to its first `n` steps. -/
def take (p : RPlace Ty) (n : Nat) : RPlace Ty := { p with steps := p.steps.take n }

end RPlace

namespace Loc

/-- The location's root. -/
def root : Loc Ty → SRoot
  | .path p => p.root
  | .cover a _ _ _ => a.root

/-- The location with steps appended. -/
def extend : Loc Ty → List (StepR Ty) → Loc Ty
  | .path p, s => .path (p.extend s)
  | .cover a t suf crossed, s => .cover a t (suf ++ s) crossed

/-- The known prefix of the location: its path, or its anchor. -/
def known : Loc Ty → RPlace Ty
  | .path p => p
  | .cover a _ _ _ => a

end Loc

/-- The descriptor words that say which places a step selects from a storage,
beside its captured values: `head` and `cap` where the type's subscript reads
them, and for a window part; `cap`, the element total, for the selector `all`;
and the boundaries of a run for one of its segments [REF-4]. The length a
measure step names, as a location's last step, is with a run's element total,
which only a write of the whole storage changes. A step's own read of `len`,
a part's or a page's, is not one of these: the specification attributes that read to
the path that names it. -/
def StepR.positionWords (tc : TypeCells Ty) (last : Bool) : StepR Ty → List Nat
  | .index t _ | .range t _ _ | .page t _ => if (tc.subscript t).reads then [Layout.head, Layout.cap] else []
  | .part _ _ => [Layout.head, Layout.cap]
  | .segAll _ => [Layout.cap]
  | .segment _ _ => [Layout.bounds]
  | .measure w => if last && w == Layout.len then [Layout.cap] else []
  | _ => []

/-- The words the steps read, each as the steps before the one that reads it
followed by the word. -/
def positionSteps (tc : TypeCells Ty) (s : List (StepR Ty)) : List (List (StepR Ty)) :=
  (List.range s.length).flatMap fun k =>
    match s[k]? with
    | some x => (x.positionWords tc (k + 1 == s.length)).map fun w => s.take k ++ [.measure w]
    | none => []

/-- The descriptor words that say which places a location selects
(`StepR.positionWords`), as locations: of a path, those of its steps; of a
cover, those of its anchor and those its suffix reads below the target. An
access at a location reads them first [EXEC-5], and a row that names the
location by a position says nothing of them [EFF-2]. -/
def Loc.positionReads (tc : TypeCells Ty) : Loc Ty → List (Loc Ty)
  | .path p => (positionSteps tc p.steps).map fun s => .path { p with steps := s }
  | .cover a t suf crossed =>
    ((positionSteps tc a.steps).map fun s => .path { a with steps := s }) ++
      (positionSteps tc suf).map fun s => .cover a t s crossed

/-- Prefixes at which explicit content steps read handles, in traversal order.
The index identifies the occurrence even when two handles name one object. -/
def handleSteps (s : List (StepR Ty)) : List (List (StepR Ty)) :=
  (List.range s.length).filterMap fun i =>
    match s[i]? with
    | some StepR.content => some (s.take i)
    | _ => none

/-- The anchor and the suffix of a cover have their own starting points.
The hidden tail contributes no explicit step of its own. -/
def Loc.handleReads : Loc Ty → List (Loc Ty)
  | .path p => (handleSteps p.steps).map fun s => .path { p with steps := s }
  | .cover a t suf crossed =>
    ((handleSteps a.steps).map fun s => .path { a with steps := s }) ++
      (handleSteps suf).map fun s => .cover a t s crossed

/-- Whether a step names a measure: a storage's descriptor word. -/
def StepR.isMeasure : StepR Ty → Bool
  | .measure _ => true
  | _ => false

/-- Every step of a location, those of a loop-header summary's suffix after
those of its known prefix. -/
def Loc.allSteps : Loc Ty → List (StepR Ty)
  | .path p => p.steps
  | .cover a _ suffix _ => a.steps ++ suffix

-- spec REF-1 21d4358c077a9688
/-- Whether a location may name a place through a descriptor word: a path, or
a cover's anchor or suffix, with a `measure` step, or a cover of a location
that crossed one. -/
def Loc.throughMeasure : Loc Ty → Bool
  | .path p => p.steps.any StepR.isMeasure
  | .cover a _ suf crossed => crossed.measure || (a.steps ++ suf).any StepR.isMeasure

/-- Whether a step enters the value of a frozen object through its handle. -/
def StepR.isContent : StepR Ty → Bool
  | .content => true
  | _ => false

/-- Whether a location may name a place in a frozen object's value: a path, or
a cover's anchor or suffix, with a `content` step, or a cover of a location
that crossed one [REF-1, SHARE-1]. -/
def Loc.throughContent : Loc Ty → Bool
  | .path p => p.steps.any StepR.isContent
  | .cover a _ suf crossed => crossed.content || (a.steps ++ suf).any StepR.isContent

/-- The steps before the first that enters a frozen object's value, where one
does. They lead to the handle it enters through. -/
def beforeContent : List (StepR Ty) → Option (List (StepR Ty))
  | [] => none
  | .content :: _ => some []
  | s :: ss => (beforeContent ss).map (s :: ·)

/-- The location of the handle through which a location enters a frozen
object's value, the first it crosses [SHARE-1]: its steps before that one. A
cover of a location that crossed such a handle does not say where below its
anchor the handle lies, so that is every place there, and no captured target
is known of it. -/
def Loc.handlePart : Loc Ty → Option (Loc Ty)
  | .path p => (beforeContent p.steps).map fun s => .path ⟨p.root, s⟩
  | .cover a t suf crossed =>
    match beforeContent a.steps with
    | some s => some (.path ⟨a.root, s⟩)
    | none =>
      if crossed.content then some (.cover a (t.1, "$handle" ++ t.2) [] {})
      else (beforeContent suf).map fun s => .cover a t s crossed

/-- The readonly restrictions a location crossed, which a summary of it keeps
[REF-1]. -/
def Loc.crossed (l : Loc Ty) : PathCrossings := ⟨l.throughMeasure, l.throughContent⟩

/-- What the locations of a list crossed. -/
def crossedAny (ls : List (Loc Ty)) : PathCrossings := ⟨ls.any Loc.throughMeasure, ls.any Loc.throughContent⟩

/-- Whether a step selects slots of a storage: an index, segment, range,
selector `all`, page or window part step. -/
def StepR.isSlot : StepR Ty → Bool
  | .index .. | .key _ | .keys _ | .segment .. | .range .. | .segAll _ | .page .. | .part .. => true
  | _ => false

/-- Whether the state proves two captured values distinct. -/
def provedNe (pr : Query Ty → Bool) (a b : Sym) : Bool :=
  pr (.ne a b) || pr (.ne b a) || pr (.lt a b) || pr (.lt b a)

/-- Whether a step that selects slots of a storage reaches nothing of its part
`m`. A descriptor word lies before the slots. The boundaries of a run of
segments (`Layout.bounds`) lie after them, and only the steps of such a run
are told apart from them: in a map the part at that index holds the lengths of
selected entries (`Layout.lengths`), and a step that selects entries reaches
theirs. -/
def StepR.clearOf (m : Nat) : StepR Ty → Bool
  | .segment .. | .segAll _ => decide (m ≠ Layout.slots)
  | s => s.isSlot && decide (m < Layout.slots)

-- spec OWN-7 3afabc911c499f18
/-- Two range steps are disjoint when the state proves one ends at or before
the other starts, or either is empty: formation proved each start no greater
than its end [REF-4]. -/
def rangesApart (pr : Query Ty → Bool) (lo hi lo' hi' : Sym) : Bool :=
  pr (.le hi lo') || pr (.le hi' lo) || pr (.le hi lo) || pr (.le hi' lo')

/-- An index step and a range step are apart when the state proves the index
below the range's start, the range's end at or below the index, or the range
empty. -/
def indexApart (pr : Query Ty → Bool) (i lo hi : Sym) : Bool :=
  pr (.lt i lo) || pr (.le hi i) || pr (.le hi lo)

-- spec WIN-2 82abe75799d4a20a
/-- Two named parts of one window: `next` is contained in `free` and `last` in
`filled`, and `filled` and `free` do not overlap, so every other pair of
distinct parts is separated. -/
def partPart : WinPart → WinPart → PosV
  | .next, .free => .overlaps
  | .free, .next => .overlaps
  | .last, .filled => .overlaps
  | .filled, .last => .overlaps
  | a, b => if a == b then .identical else .separates

-- spec WIN-2 1b8d22615d70fa87
/-- A named part beside an element index of the window `base`: `next` and
`free` are separated from an `r[i]` exactly where `i < r.len` is proved in the
state the two are compared in, the subscript being live there; `last` and
`filled` overlap every index. -/
def partIndex (pr : Query Ty → Bool) (base : RPlace Ty) (w : WinPart) (i : Sym) : PosV :=
  match w with
  | .next => if pr (.ltLen i base) then .separates else .overlaps
  | .free => if pr (.ltLen i base) then .separates else .overlaps
  | _ => .overlaps

/-- A named part beside a range of the window `base`: `next` and `free` are
separated from `r[lo..hi]` where `hi <= r.len` or `hi <= lo` is proved;
`last` and `filled` overlap every range. -/
def partRange (pr : Query Ty → Bool) (base : RPlace Ty) (w : WinPart) (lo hi : Sym) : PosV :=
  match w with
  | .next => if pr (.leLen hi base) || pr (.le hi lo) then .separates else .overlaps
  | .free => if pr (.leLen hi base) || pr (.le hi lo) then .separates else .overlaps
  | _ => .overlaps

-- spec WIN-2 193183c439466026
/-- A named part beside a page step: a page is contained in `filled`, overlaps
`last`, and is separated from `next` and `free` while its captured extent
stays filled [OWN-7, line 9]. -/
def partPage (w : WinPart) : PosV :=
  match w with
  | .next => .separates
  | .free => .separates
  | _ => .overlaps

-- spec REF-4 5d122c11425c4d49
/-- Two index steps, or two segment indices `&s[i]`, which are separated
exactly as two elements are: transparent on a base whose
subscript is injective, separating where the state proves their offsets
distinct, and overlapping otherwise. -/
def indexPair (tc : TypeCells Ty) (pr : Query Ty → Bool) (t : Ty) (i j : Sym) : PosV :=
  if (tc.subscript t).injective then
    if provedNe pr i j then .separates else .transparent
  else .overlaps

/-- The base type a step using a storage descriptor carries. Keyed
selections address slots directly by the captured bytes. -/
def StepR.baseTy? : StepR Ty → Option Ty
  | .index t _ | .segment t _ | .range t _ _ | .segAll t | .page t _ | .part t _ => some t
  | _ => none

/-- Whether two steps both select slots and carry different base types. -/
def typesDiffer (a b : StepR Ty) : Bool :=
  match a.baseTy?, b.baseTy? with
  | some t, some u => t != u
  | _, _ => false

/-- Whether a step selects the elements of a storage, a set of places one
level below it, so that an index or a range step after it selects among those
elements and goes no deeper: a range, a page, a segment, the selector `all`
or a window's named part [OWN-7, line 8]. -/
def StepR.selectsElems : StepR Ty → Bool
  | .keys _ | .range .. | .page .. | .segment .. | .segAll _ | .part .. => true
  | _ => false

/-- Whether the subscript cell of the base type a step carries, if it carries
one, says distinct offsets select distinct slots [TYPE-12]. -/
def StepR.injectiveIn (tc : TypeCells Ty) (s : StepR Ty) : Bool :=
  match s.baseTy? with
  | some t => (tc.subscript t).injective
  | none => true

/-- Whether every step of a place that selects elements carries a base type
whose subscript cell is injective, so that the elements it selects are
distinct slots. -/
def RPlace.elemsDistinct (tc : TypeCells Ty) (p : RPlace Ty) : Bool :=
  p.steps.all fun s => !s.selectsElems || s.injectiveIn tc

-- spec OWN-7 18ea38e63dd9d22d
-- spec OWN-7 ce6ae9bf7178ddf2
-- spec OWN-7 976ee5051ac7b5bd
-- spec WIN-2 eb711f57bdc99c4e
/-- One position of two paths whose predecessors are all transparent; `base`
is the place the position's steps step from. Two field steps of different
fields separate; two payload steps of one variant separate by field, and of
different variants select the same storage and overlap; two index steps follow
`indexPair`; two page steps separate where their indices are proved distinct;
ranges and an index beside a range separate where proved apart. A window's
named parts answer by [WIN-2]'s fixed data, a page step being contained in
`filled`, and a measure, a word of the descriptor, overlaps no slot [OWN-7].
Every other pair overlaps. Two steps that select slots and carry different
base types overlap (`typesDiffer`): the machine selects each step's slots by
its own type's subscript cell, and two steps of one storage carry its one
type in a resolved place. Two steps that select slots of a type whose
subscript cell is not injective overlap, as two index steps do, and so do two
below a step that selected elements over such a type (`elemsDistinct`): their
offsets do not tell their slots apart, and every row that admits a range, a
page, a segment, `all` or a window's parts has an injective cell [TYPE-12,
REF-4]. A measure is separate from a step that selects slots where it names
another part of the storage: a descriptor word, or the boundaries of a run of
segments beside a step of that run (`StepR.clearOf`). -/
def stepJudge (tc : TypeCells Ty) (pr : Query Ty → Bool) (base : RPlace Ty) (a b : StepR Ty) :
    PosV :=
  if a == b then .identical else
  if typesDiffer a b then .overlaps else
  if a.isSlot && b.isSlot && !(a.injectiveIn tc && base.elemsDistinct tc) then .overlaps else
  match a, b with
  | .field _, .field _ => .separates
  | .measure _, .measure _ => .separates
  | .payload v i, .payload w j => if v == w && i != j then .separates else .overlaps
  | .index t i, .index _ j => indexPair tc pr t i j
  | .segment t i, .segment _ j => indexPair tc pr t i j
  | .page _ i, .page _ j => if provedNe pr i j then .separates else .overlaps
  | .range _ lo hi, .range _ lo' hi' => if rangesApart pr lo hi lo' hi' then .separates else .overlaps
  | .index _ i, .range _ lo hi => if indexApart pr i lo hi then .separates else .overlaps
  | .range _ lo hi, .index _ i => if indexApart pr i lo hi then .separates else .overlaps
  | .part _ x, .part _ y => partPart x y
  | .part _ w, .index _ i => partIndex pr base w i
  | .index _ i, .part _ w => partIndex pr base w i
  | .part _ w, .range _ lo hi => partRange pr base w lo hi
  | .range _ lo hi, .part _ w => partRange pr base w lo hi
  | .part _ w, .page .. => partPage w
  | .page .., .part _ w => partPage w
  | .measure m, b => if b.clearOf m then .separates else .overlaps
  | a, .measure m => if a.clearOf m then .separates else .overlaps
  | _, _ => .overlaps

-- spec OWN-7 f2510f5e31821558
-- spec OWN-7 a2afbb6d5b1ce508
/-- The two step lists compared position by position from `base`. A position
is transparent when its steps are identical or `indexPair` says so; past a
run of transparent positions, the places are one place when every position
was identical, and otherwise equal or disjoint, when they end together; a
place that ends first is an ancestor of the other and overlaps it. Steps
below two range or page steps are compared only past an identical pair: a
pair that does not separate overlaps there, and a separation separates all
their descendants. -/
def judgeSteps (tc : TypeCells Ty) (pr : Query Ty → Bool) (base : RPlace Ty) :
    List (StepR Ty) → List (StepR Ty) → Bool → PathVerdict
  | [], [], same => if same then .same else .sameOrDisjoint
  | [], _ :: _, _ => .overlap
  | _ :: _, [], _ => .overlap
  | a :: as, b :: bs, same =>
    match stepJudge tc pr base a b with
    | .identical => judgeSteps tc pr (base.extend [a]) as bs same
    | .transparent => judgeSteps tc pr (base.extend [a]) as bs false
    | .separates => .disjoint
    | .overlaps => .overlap

/-- Whether two distinct roots select disjoint storage: two bindings, two
constants, a binding and any other root, and a constant and an object's state
do. A reference parameter's target is storage of a caller, which a path
rooted in a named constant or another parameter may name [REF-1], so this
judgment, which reads no body, separates it from no root but the body's own
bindings; beside the state a statement of the body opens, the state's
answer separates it (`Query.apart`) [OWN-7]. The states of two statements
may be one object's, so that pair is not separated either. -/
def rootsApart : SRoot → SRoot → Bool
  | .refParam _, .binding _ | .binding _, .refParam _ => true
  | .refParam _, _ | _, .refParam _ => false
  | .state _, .state _ => false
  | a, b => a != b

/-- Whether a place holds a referent step. A resolved place holds none
[OWN-7]: each referent step through a reference variable is replaced by the
path the variable names. -/
def RPlace.hasDeref (p : RPlace Ty) : Bool := p.steps.contains .deref

/-- Whether two places of different roots are separated by their roots:
`rootsApart` separates the roots and neither place holds a referent step,
through which a binding that holds a reference selects another root's
storage. -/
def rootsApartFor (p q : RPlace Ty) : Bool := rootsApart p.root q.root && !p.hasDeref && !q.hasDeref

-- spec OWN-7 ac82a01eafe85cfe
/-- The judgment of two resolved places. It is over complete paths: with
`k < l` proved, `rows^[a][k]` and `rows^[b][l]` are disjoint whatever `a` and
`b` are; with only `k <= l` proved they are equal or disjoint, so they
overlap; and `grid[k]` against `grid[i][j]` is decided at `k` against `i`. Two
places of one length whose every position is transparent are one place or
separate storages, which the judgment does not tell apart (`sameOrDisjoint`).
The exchange reads `equalOrDisjoint` besides (`exchangeVerdict`). Two places with different roots
that `rootsApart` does not separate, such as the
referents of two reference parameters, are disjoint where the state answers
that they are apart (`Query.apart`): the referent of each reference parameter
[STATE-6] and the state an atomic statement opens [STATE-3] are each a root of
their own. Two referents are answered apart along the paths the function's row
names, which every caller compared [EFF-5], and a referent and an opened state
with no row entry [SHARE-2, WAIT-1]. Roots separate
only places that hold no referent step (`rootsApartFor`). -/
def judge (tc : TypeCells Ty) (pr : Query Ty → Bool) (p q : RPlace Ty) : PathVerdict :=
  if p.root == q.root then judgeSteps tc pr ⟨p.root, []⟩ p.steps q.steps true
  else if rootsApartFor p q then .disjoint
  else if pr (.apart p q) then .disjoint else .overlap

/-- Whether two steps at one position are identical or both index steps. A
subscript of segments, one of a map by a key and one by a key set are index
steps too, and two index steps below one base carry the base's one type. The
entry under a key beside the entries under a key set is left out: the two
begin places of different kinds, which no exchange takes [OP-11]. -/
def StepR.sameOrIndex (a b : StepR Ty) : Bool :=
  a == b || match a, b with
    | .index t _, .index u _ => t == u
    | .segment t _, .segment u _ => t == u
    | .key _, .key _ | .keys _, .keys _ => true
    | _, _ => false

/-- Whether two step lists have one length and `sameOrIndex` holds at every
position. -/
def sameOrIndexSteps : List (StepR Ty) → List (StepR Ty) → Bool
  | [], [] => true
  | a :: as, b :: bs => a.sameOrIndex b && sameOrIndexSteps as bs
  | _, _ => false

-- spec OWN-7 03d558ae4f516e43
/-- Whether two places are equal or disjoint, whatever their offsets are,
which the exchange reads [OP-11]: they have one root and one length, and at
every position their steps are identical or both index steps. No property of
the subscript enters: two index steps of one base select one slot or two. It
separates no pair, so `judge` does not read it. -/
def equalOrDisjoint (p q : RPlace Ty) : Bool :=
  p.root == q.root && sameOrIndexSteps p.steps q.steps

-- spec OWN-7 b21a9cd8a7e30d38
/-- Two resolved places overlap exactly when the judgment does not separate
them; every access, effect, validity, fact and permission judgment that asks
whether two places overlap asks this. -/
def overlapsR (tc : TypeCells Ty) (pr : Query Ty → Bool) (p q : RPlace Ty) : Bool :=
  judge tc pr p q != .disjoint

/-- Whether two places are separated before either ends: their common-length
prefixes are judged disjoint. Two places of different roots one of which
holds a referent step are not: the step may select another root's storage,
which the cut places do not show. -/
def separatedBefore (tc : TypeCells Ty) (pr : Query Ty → Bool) (p q : RPlace Ty) : Bool :=
  let n := min p.steps.length q.steps.length
  (p.root == q.root || (!p.hasDeref && !q.hasDeref)) && judge tc pr (p.take n) (q.take n) == .disjoint

-- spec OWN-7 8eaea7123ba0057d
/-- The judgment of two locations. A cover `R.**` overlaps R, every ancestor
and every descendant: against a cover, two locations are disjoint only when
their known prefixes separate before the unknown tail. Two locations that
share a captured current target compare their finite relative suffixes by
the judgment above; different suffixes below unrelated targets in one cover
separate nothing. -/
def judgeLoc (tc : TypeCells Ty) (pr : Query Ty → Bool) : Loc Ty → Loc Ty → PathVerdict
  | .path p, .path q => judge tc pr p q
  | .cover a t s _, .cover b u s' _ =>
    if t == u then judgeSteps tc pr a s s' true
    else if separatedBefore tc pr a b then .disjoint else .overlap
  | .cover a _ _ _, .path q => if separatedBefore tc pr a q then .disjoint else .overlap
  | .path q, .cover a _ _ _ => if separatedBefore tc pr a q then .disjoint else .overlap

/-- `equalOrDisjoint` for two locations. Two covers of one captured current
target compare their finite relative suffixes, as in `judgeLoc`; of any other
pair with a cover, nothing shows the two equal or disjoint. -/
def equalOrDisjointLoc : Loc Ty → Loc Ty → Bool
  | .path p, .path q => equalOrDisjoint p q
  | .cover _ t s _, .cover _ u s' _ => t == u && sameOrIndexSteps s s'
  | _, _ => false

/-- OWN-7's verdict on a possible pair of an exchange's targets [OP-11]: the
judgment's own, and equal or disjoint where only the steps show it, as for two
entries of one map, which no offsets separate. -/
def exchangeVerdict (tc : TypeCells Ty) (pr : Query Ty → Bool) (l m : Loc Ty) : PathVerdict :=
  match judgeLoc tc pr l m with
  | .overlap => if equalOrDisjointLoc l m then .sameOrDisjoint else .overlap
  | v => v

-- spec OWN-7 244898c52d92d4fd
/-- Whether two locations overlap: a pair the judgment does not separate
overlaps. A call's substituted effect paths are compared with one another and
with every live reference's path by this relation [EFF-5, REF-2]. -/
def overlapsLoc (tc : TypeCells Ty) (pr : Query Ty → Bool) (a b : Loc Ty) : Bool :=
  judgeLoc tc pr a b != .disjoint

/-- One step of `levelsOf`, from the depth so far and whether the step before
selected elements. -/
def levelStep (acc : Nat × Bool) : StepR Ty → Nat × Bool
  | .deref => acc
  | .index .. => if acc.2 then (acc.1, false) else (acc.1 + 1, false)
  | .range .. => if acc.2 then (acc.1, true) else (acc.1 + 1, true)
  | .measure _ => if acc.2 then (acc.1, false) else (acc.1 + 1, false)
  | x => (acc.1 + 1, x.selectsElems)

/-- The depth below its root that steps reach in storage, the depth
`concretize` selects at: each step goes one level down, except a referent
step, which goes none, and an index or a range step among the elements a step
before it selected, which selects among them at their level. The length of
such elements lies at their level too (`Layout.lengths`). The elements as a
whole count as deep as one of them, which `runAbove` tells apart. -/
def levelsOf (s : List (StepR Ty)) : Nat :=
  (s.foldl levelStep (0, false)).1

/-- The longest prefix of steps no deeper than `n` levels (`levelsOf`): the
place at that depth, or the elements it selects there. -/
def takeLevels (s : List (StepR Ty)) (n : Nat) : List (StepR Ty) :=
  (((List.range (s.length + 1)).reverse.find? fun k => decide (levelsOf (s.take k) ≤ n)).map s.take).getD []

/-- One step of `runRank`: where a path that ends at the step stands among
those of its level, from where the path before it stood. -/
def rankStep (acc : Nat) : StepR Ty → Nat
  | .deref => acc
  | .keys _ | .page .. | .segAll _ => 0
  | .segment .. => 1
  | .range .. => if acc == 1 || acc == 2 then 2 else 0
  | _ => 3

/-- Where the place a path ends at stands among those of its level, the higher
the lower: 0 for a run of a storage's elements, `x[lo..hi]`, a page, the
entries `m[ks]` or `s.all`; 1 for a segment `s[i]`, which an index step selects
below `s.all`; 2 for a range within a segment; and 3 for an element, the length
of a run and every other place [REF-4]. -/
def runRank (s : List (StepR Ty)) : Nat := s.foldl rankStep 3

/-- Whether `s` ends at a run that stands above what `t`, as many levels deep,
ends at (`runRank`), a difference the levels do not count. So `x[lo..hi]` may
be a proper prefix of `x[lo..hi][i]` and of `x[k]`, `m[ks]` of `m[ks].len`,
and `s.all` of `s[i]`, and none of them the other way round. -/
def runAbove (s t : List (StepR Ty)) : Bool :=
  levelsOf s == levelsOf t && decide (runRank s < runRank t)

/-- Whether the depth of a place below one root says nothing of its depth
below the other: two different roots, one of them a reference parameter,
whose target is a caller's place at a depth the body does not know [REF-1].
A caller may pass `&w` and `&w[1]`, so a place below the one may be a proper
ancestor of a place below the other at any depths. -/
def depthsUnknown : SRoot → SRoot → Bool
  | .refParam x, .refParam y => x != y
  | .refParam _, _ | _, .refParam _ => true
  | _, _ => false

/-- Extra machine path components below a captured target. A slot is under
the slots part. Within already selected elements an index, a range or the
length can step, and none descends: a map's lengths lie as deep as its
entries (`Layout.lengths`). A referent can change roots. -/
def suffixDepth : Bool → List (StepR Ty) → Option Nat
  | _, [] => some 0
  | _, .deref :: _ => none
  | true, .index _ _ :: ss => suffixDepth false ss
  | true, .range _ _ _ :: ss => suffixDepth true ss
  | true, .measure _ :: ss => suffixDepth false ss
  | true, _ :: _ => none
  | false, s :: ss => (suffixDepth s.selectsElems ss).map ((if s.isSlot then 2 else 1) + ·)

/-- Compare machine depths from a common starting kind. Failure to
walk from that kind cannot witness ancestry. -/
def depthAt (cmp : Nat → Nat → Bool) (s t : List (StepR Ty)) (elems : Bool) : Bool :=
  match suffixDepth elems s, suffixDepth elems t with
  | some m, some n => cmp m n
  | _, _ => false

/-- A parameter can start at captured elements. Other resolved roots
start at a single place (`rootSel`). -/
def pathDepthMayReach (cmp : Nat → Nat → Bool) (r : SRoot) (s t : List (StepR Ty)) : Bool :=
  depthAt cmp s t false || match r with
    | .refParam _ => depthAt cmp s t true
    | _ => false

/-- The target of two covers may be one place or captured elements.
Exclude ancestry by depth only if the logical levels and both possible
machine depths exclude it. A remaining referent step leaves depth unknown. -/
def suffixMayReach (cmp : Nat → Nat → Bool) (s t : List (StepR Ty)) : Bool :=
  cmp (levelsOf s) (levelsOf t) || s.contains .deref || t.contains .deref ||
    depthAt cmp s t false || depthAt cmp s t true

/-- Whether `w` may be a proper prefix of `t`, a destructive write's question
[REF-2]: possible proper ancestry, a judgment distinct from overlap. Ancestry
is depth in storage, not the count of written steps: `x[lo..hi][i]` is the
element `x[lo + i]`, one level below `x`, so `w` is compared with `t`'s place
at `w`'s logical depth (`levelsOf`, `takeLevels`). A run a path ends at is above
what lies among its elements (`runAbove`). A machine slot descends
through the slots field too. A syntactic extension on one root is always
a content write, including when it still has a referent step. Below roots whose depths are
unknown to each other (`depthsUnknown`) the judgment is conservative, as
[REF-2] asks: `w` may be a proper prefix of `t` unless the two are disjoint.
A cover's target is its anchor or below it, so where `t`'s steps start the
anchor's the target is at or below a place `t` selects and is no proper prefix
of one [REF-2]. -/
def mayProperPrefix (tc : TypeCells Ty) (pr : Query Ty → Bool) : Loc Ty → Loc Ty → Bool
  | .path w, .path t =>
    if depthsUnknown w.root t.root then judge tc pr w t != .disjoint
    else
      (decide (levelsOf w.steps < levelsOf t.steps) ||
        (!t.steps.isPrefixOf w.steps &&
          (pathDepthMayReach (fun m n => decide (m < n)) w.root w.steps t.steps || runAbove w.steps t.steps))) &&
        judge tc pr w { t with steps := takeLevels t.steps (levelsOf w.steps) } != .disjoint
  | .cover _ t s _, .cover _ u s' _ =>
    if t == u then
      (suffixMayReach (fun m n => decide (m < n)) s s' || runAbove s s') &&
        judgeSteps tc pr ⟨.binding "", []⟩ s (takeLevels s' (levelsOf s)) true != .disjoint
    else true
  | .cover a u s m, .path t =>
    !(a.root == t.root && t.steps.isPrefixOf a.steps) &&
      (judgeLoc tc pr (.cover a u s m) (.path t) != .disjoint)
  | w, t => judgeLoc tc pr w t != .disjoint

/-- Whether `c` may be `t` or a prefix of it, a consumption's or a release's
question [REF-2], depth compared as `mayProperPrefix` compares it. A cover's
target is neither where its anchor is below what `t` selects: `t`'s steps
start the anchor's and are fewer levels deep in storage. The steps alone do
not say so, since `x[lo..hi]` starts `x[lo..hi][i]` at the same level and a
reference parameter may start at elements its caller captured. -/
def mayPrefixOrSelf (tc : TypeCells Ty) (pr : Query Ty → Bool) : Loc Ty → Loc Ty → Bool
  | .path c, .path t =>
    if depthsUnknown c.root t.root then judge tc pr c t != .disjoint
    else
      (decide (levelsOf c.steps ≤ levelsOf t.steps) ||
        pathDepthMayReach (fun m n => decide (m ≤ n)) c.root c.steps t.steps) &&
        judge tc pr c { t with steps := takeLevels t.steps (levelsOf c.steps) } != .disjoint
  | .cover _ t s _, .cover _ u s' _ =>
    if t == u then
      suffixMayReach (fun m n => decide (m ≤ n)) s s' &&
        judgeSteps tc pr ⟨.binding "", []⟩ s (takeLevels s' (levelsOf s)) true != .disjoint
    else true
  | .cover a u s m, .path t =>
    !(a.root == t.root && t.steps.isPrefixOf a.steps && !a.hasDeref &&
        decide (levelsOf t.steps < levelsOf a.steps) &&
        !pathDepthMayReach (fun m n => decide (m ≤ n)) a.root a.steps t.steps) &&
      (judgeLoc tc pr (.cover a u s m) (.path t) != .disjoint)
  | c, t => judgeLoc tc pr c t != .disjoint

/-! ## Concretization -/

/-- The value each captured symbol was fixed to at its formation. -/
abbrev Valuation := Sym → Nat

/-- The place with steps appended. -/
def Place.below (p : Place) (s : List Nat) : Place := { p with path := p.path ++ s }

/-- The descriptor word `i` of the storage value at a place. -/
def wordAt (st : Store) (p : Place) (i : Nat) : Option Nat :=
  match st.get? (p.below [i]) with
  | some (.owned (.int _ _ n)) => some n.toNat
  | _ => none

/-- The slot places of logical offsets of the storage at `q`. -/
def slotPlaces (sub : Subscript) (q : Place) (head cap : Nat) (offs : List Nat) : List Place :=
  offs.map fun j => q.below (Layout.slotPath (sub.slot head cap j))

/-- The offsets from `lo` up to `hi`, `hi` excluded. -/
def offsets (lo hi : Nat) : List Nat := (List.range (hi - lo)).map (· + lo)

/-- What a step of a resolved place selects in the machine: one place, or
the elements of a range in logical order, below which a step is relative to
the range [OWN-7, line 8], with the range's base, the place its range step
applies to. -/
inductive Sel where
  | one (p : Place)
  | elems (base : RunBase) (es : List Place)

-- spec PRE-1 55d6688b3ba9e87f
/-- A map subscript uses the bytes themselves, independently of a scan
position, capacity or the presence of any other key. -/
def Place.entry (p : Place) (key : Prelude.MapKey) : Place :=
  p.below [Layout.slots, Sparse.index key]

def Sel.entries (map : Place) (keys : Prelude.KeySet) : Sel :=
  .elems map.keyedBase (keys.keys.map map.entry)

/-- A captured selector fixes a list of distinct places in insertion order.
The map remains the base even for an empty list. -/
def entriesAt (q : Place) (code : Nat) : Option Sel :=
  match Prelude.KeySet.capturedKeys code with
  | none => none
  | some keys =>
    let es := keys.map q.entry
    if es.Nodup then some (.elems q.keyedBase es) else none

/-- Capture a selection or a projection through an existing reference.
Changing from many elements to a single target retains the dependencies. -/
def Sel.capture (sel : Sel) (keys : List Place) : Held :=
  match sel with
  | .one q => .ref q keys
  | .elems base es => .range base es keys

/-- The machine's places a selection holds. -/
def Sel.places : Sel → List Place
  | .one p => [p]
  | .elems _ es => es

/-- The base of the elements a selection holds: the place its range step
applies to. -/
def Sel.base? : Sel → Option RunBase
  | .one _ => none
  | .elems b _ => some b

/-- The place from which the selection's next step takes a part or a slot. -/
def Sel.storage : Sel → Place
  | .one q => q
  | .elems q _ => q

/-- Outside a frozen object's value no place of the first selection covers the base of the second. -/
def Sel.missesBase (x y : Sel) : Prop :=
  ∀ w ∈ x.places, ∀ b ∈ y.base?, w.strikes b = false

/-- Two selections share no storage outside a frozen object's value. No place of one overlaps a place of the
other or covers the base its range starts from, which a range without
elements still names. -/
def Sel.beside (x y : Sel) : Prop :=
  (∀ w ∈ x.places, ∀ z ∈ y.places, w.clashes z = false) ∧ x.missesBase y ∧ y.missesBase x

/-- Whether a step selects a page from a paged window. -/
def StepR.isPage : StepR Ty → Bool
  | .page .. => true
  | _ => false

/-- An existing page capture starts at the same slot as a fresh selection
and may hold fewer slots after an end placement [REF-4, OP-10]. Other
steps require the same selection, including the base of an empty range. -/
def Sel.matchesCapture (walk : Sel) (steps : List (StepR Ty)) (ts : List Place)
    (base : Option RunBase) : Bool :=
  match walk with
  | .one q => ts == [q] && base.isNone
  | .elems b es =>
    (if steps.getLast?.any StepR.isPage && !b.keyed then !ts.isEmpty && ts.isPrefixOf es else ts == es) &&
      base == some b

/-- The captured selection keeps a single place or an ordered prefix
with the same base. Selected entries of a map are all there: a page capture
alone can hold fewer [REF-4, OP-10]. -/
def Sel.IsPrefix : Sel → Sel → Prop
  | .one p, .one q => p = q
  | .elems p xs, .elems q ys => p = q ∧ xs <+: ys ∧ (p.keyed = true → xs = ys)
  | _, _ => False

theorem Sel.IsPrefix.refl (x : Sel) : x.IsPrefix x := by
  cases x <;> simp [IsPrefix]

theorem Sel.IsPrefix.places_subset {x y : Sel} (h : x.IsPrefix y) : x.places ⊆ y.places := by
  cases x <;> cases y <;> simp only [IsPrefix, places] at h ⊢
  case one.one =>
    subst_vars
    exact fun _ hp => hp
  case elems.elems =>
    obtain ⟨rest, hr⟩ := h.2.1
    rw [← hr]
    intro p hp
    exact List.mem_append.mpr (.inl hp)

theorem Sel.IsPrefix.base_eq {x y : Sel} (h : x.IsPrefix y) : x.base? = y.base? := by
  cases x <;> cases y <;> simp_all [IsPrefix, base?]

omit [DecidableEq Ty] in
theorem Sel.matchesCapture_prefix {x walk : Sel} {steps : List (StepR Ty)}
    (h : walk.matchesCapture steps x.places x.base? = true) : x.IsPrefix walk := by
  cases x with
  | one p =>
    cases walk <;> simp_all [matchesCapture, places, base?, IsPrefix]
  | elems p xs =>
    cases walk with
    | one q => simp [matchesCapture, places, base?] at h
    | elems q ys =>
      have base : p = q := by simpa [matchesCapture, places, base?] using (Bool.and_eq_true_iff.mp h).2
      have kept := (Bool.and_eq_true_iff.mp h).1
      simp only [places] at kept
      refine ⟨base, ?_⟩
      by_cases last : (steps.getLast?.any StepR.isPage && !q.keyed) = true
      · have hp : (!xs.isEmpty && xs.isPrefixOf ys) = true := by simpa only [last, ite_true] using kept
        refine ⟨List.isPrefixOf_iff_prefix.mp (Bool.and_eq_true_iff.mp hp).2, fun keyed => ?_⟩
        rw [base] at keyed
        simp [keyed] at last
      · have eq : xs = ys := by simpa only [last, Bool.false_eq_true, ite_false, beq_iff_eq] using kept
        exact ⟨eq ▸ List.prefix_refl xs, fun _ => eq⟩

omit [DecidableEq Ty] in
theorem Sel.matchesCapture_self (x : Sel) (steps : List (StepR Ty))
    (nonempty : steps.getLast?.any StepR.isPage = true → x.places.isEmpty = false) :
    x.matchesCapture steps x.places x.base? = true := by
  cases x with
  | one => simp [matchesCapture, places, base?]
  | elems q es =>
    by_cases last : (steps.getLast?.any StepR.isPage && !q.keyed) = true
    · have h := nonempty (Bool.and_eq_true_iff.mp last).1
      change es.isEmpty = false at h
      simp only [matchesCapture, places, base?, last, ite_true]
      simp [h]
    · simp only [matchesCapture, places, base?, last, Bool.false_eq_true, ite_false]
      simp

/-- How a parameter receives its argument, or an expression gives a value
[FN-1]: an owned value, a reference, or a reference of either range-reference
kind [TYPE-8], which part L3 defines. -/
inductive PassMode where
  | owned
  | ref
  | rangeRef
  deriving DecidableEq, Repr

/-- The binding of an activation that holds the reference its reference
parameter `x` was passed on entry. The parameter's own binding is a reference
variable, which an assignment may rebind [REF-1], while a path rooted at the
parameter's target names what the caller passed. -/
def entryName (x : String) : String := s!"$in{x}"

/-- The machine's places a root selects: a binding's own place, the target
or elements a reference parameter was passed on entry (`entryName`), a
constant, or the state of the object an atomic statement holds, which the
statement's binding `x` names: the reference the statement wrote to `x` as it
began, from the handle it read then [SHARE-2]. -/
def rootSel (st : Store) (act : ActId) : SRoot → Option Sel
  | .binding x => some (.one (Place.binding act x))
  | .refParam x =>
    match st.root? (.binding act (entryName x)) with
    | some (.ref p _) => some (.one p)
    | some (.range b es _) => some (.elems b es)
    | _ => none
  | .constant c => some (.one ⟨.constant c, []⟩)
  | .state x =>
    match st.root? (.binding act x) with
    | some (.ref ⟨.state o, []⟩ _) => some (.one ⟨.state o, []⟩)
    | _ => none

/-- The slot places of a window's named part, from its `len`, `head` and
`cap`: `next` the slot at `len`, `last` the slot at `len - 1`, `filled` the
slots below `len` and `free` the slots from `len` up to `cap`. -/
def partOffsets (w : WinPart) (n c : Nat) : List Nat :=
  match w with
  | .next => if n < c then [n] else []
  | .last => if 0 < n then [n - 1] else []
  | .filled => offsets 0 n
  | .free => offsets n c

/-- The descriptor of the storage at a place: its `len`, `head` and `cap`. -/
def descriptor (st : Store) (q : Place) : Option (Nat × Nat × Nat) :=
  match wordAt st q Layout.len, wordAt st q Layout.head, wordAt st q Layout.cap with
  | some n, some h, some c => some (n, h, c)
  | _, _, _ => none

-- spec WIN-1 08ea06c4ed762eff
-- spec WIN-2 eb711f57bdc99c4e
-- spec REF-4 7eab24e2fdbcf082
/-- What one step selects from a selection. A subscript selects the element
at its logical offset, at the slot the type's subscript cell gives from the
stored `head` and `cap`, or the element of a range at that offset; a range its
elements from `lo` up to `hi`; a page the elements of its extent
`[k * B, min((k + 1) * B, len))` from the `len` read at formation, a
contiguous range of page k's initialized elements; `all` every element, in
segment order, the element total `cap` of a run of segments; a segment the offsets its extent gives; and a window's named
part the slots `partOffsets` gives. A referent step through a binding that
holds a reference selects what the reference holds, its place or its
elements, as [REF-1] replaces it by the path the variable names. Of the selected
entries of a map the length is at the map's number of their count
(`Layout.lengths`), and no range step forms among them, which lie in no run of
storage [REF-4]; the length of any other range has no place. So a question
about a written place, `cursor^.items` say, asks about the storage it selects
and not about the reference variable's own root. A content step selects the
value of the object the handle at the place names, a root of its own [EXEC-2,
SHARE-1]; that value holds no reference, so a referent step stays in it. -/
def selStep (tc : TypeCells Ty) (val : Valuation) (st : Store) : Sel → StepR Ty → Option Sel
  | .one q, .deref =>
    match st.get? q with
    | some (.ref p _) => some (.one (if q.root.isFrozen then q else p))
    | some (.range b es _) => some (if q.root.isFrozen then .one q else .elems b es)
    | _ => some (.one q)
  | s, .deref => some s
  | .one q, .field i => some (.one (q.below [i]))
  | .one q, .payload _ i => some (.one (q.below [i]))
  | .one q, .measure m => some (.one (q.below [m]))
  | .one q, .key i =>
    match st.get? q with
    | some (.owned (.agg _ _ _)) => some (.one (q.below [Layout.slots, val i]))
    | _ => none
  | .one q, .keys i =>
    match st.get? q with
    | some (.owned (.agg _ _ _)) => entriesAt q (val i)
    | _ => none
  | .one q, .index t i =>
    (descriptor st q).bind fun (_, h, c) =>
      (slotPlaces (tc.subscript t) q h c [val i]).head?.map Sel.one
  | .elems _ es, .index _ i => es[val i]?.map Sel.one
  | .one q, .range t lo hi =>
    (descriptor st q).map fun (_, h, c) =>
      .elems (q.run.advance (val lo)) (slotPlaces (tc.subscript t) q h c (offsets (val lo) (val hi)))
  | .elems b es, .range _ lo hi =>
    if b.keyed then none else some (.elems (b.advance (val lo)) ((es.drop (val lo)).take (val hi - val lo)))
  | .elems b es, .measure m =>
    if m == Layout.len && b.keyed then some (.one (b.below [Layout.lengths, es.length])) else none
  | .one q, .page t k =>
    (descriptor st q).map fun (n, h, c) =>
      let b := tc.pageSize t
      .elems (q.run.advance (val k * b)) (slotPlaces (tc.subscript t) q h c (offsets (val k * b) (min ((val k + 1) * b) n)))
  | .one q, .segAll t =>
    (descriptor st q).map fun (_, h, c) => .elems q.run (slotPlaces (tc.subscript t) q h c (offsets 0 c))
  | .one q, .segment t i =>
    match st.get? q, descriptor st q with
    | some (.owned v), some (_, h, c) =>
      (tc.segmentExtent t v (val i)).map fun (a, b) =>
        .elems (q.run.advance a) (slotPlaces (tc.subscript t) q h c (offsets a b))
    | _, _ => none
  | .one q, .part t w =>
    (descriptor st q).map fun (n, h, c) => .elems q.run (slotPlaces (tc.subscript t) q h c (partOffsets w n c))
  | .one q, .content =>
    match st.get? q with
    | some (.owned (.handle o)) => some (.one ⟨.frozen o, []⟩)
    | _ => none
  | _, _ => none

private theorem drop_prefix (n : Nat) {xs ys : List Place} (h : xs <+: ys) :
    xs.drop n <+: ys.drop n := by
  obtain ⟨extra, rfl⟩ := h
  induction n generalizing xs with
  | zero => exact ⟨extra, rfl⟩
  | succ n ih =>
    cases xs with
    | nil => exact ⟨extra.drop (n + 1), rfl⟩
    | cons x xs => exact ih (xs := xs)

private theorem take_prefix (n : Nat) {xs ys : List Place} (h : xs <+: ys) :
    xs.take n <+: ys.take n := by
  obtain ⟨extra, rfl⟩ := h
  induction n generalizing xs with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    cases xs with
    | nil => exact ⟨extra.take (n + 1), rfl⟩
    | cons x xs =>
      obtain ⟨tail, ht⟩ := ih (xs := xs)
      exact ⟨tail, congrArg (List.cons x) ht⟩

omit [DecidableEq Ty] in
/-- A successful unchecked step from a captured prefix stays in the
full walk. An unchecked slice can truncate at the captured end. -/
theorem selStep_prefix {tc : TypeCells Ty} {val : Valuation} {st : Store} {a : StepR Ty}
    {x walk y : Sel} (hp : x.IsPrefix walk) (hs : selStep tc val st x a = some y) :
    ∃ z, selStep tc val st walk a = some z ∧ y.IsPrefix z := by
  cases x with
  | one p =>
    cases walk with
    | elems => contradiction
    | one q => cases hp; exact ⟨y, hs, Sel.IsPrefix.refl y⟩
  | elems p xs =>
    cases walk with
    | one => contradiction
    | elems q ys =>
      obtain ⟨rfl, pref, all⟩ := hp
      cases keyed : p.keyed with
      | true =>
        cases all keyed
        exact ⟨y, hs, Sel.IsPrefix.refl y⟩
      | false =>
        cases a <;> try contradiction
        case deref =>
          cases hs
          exact ⟨.elems p ys, rfl, rfl, pref, all⟩
        case measure m => simp [selStep, keyed] at hs
        case index t i =>
          change xs[val i]?.map Sel.one = some y at hs
          cases hi : xs[val i]? with
          | none => rw [hi] at hs; contradiction
          | some w =>
            have ok := (List.getElem?_eq_some_iff.mp hi).1
            obtain ⟨extra, rfl⟩ := pref
            refine ⟨y, ?_, Sel.IsPrefix.refl y⟩
            simpa only [selStep, List.getElem?_append_left ok] using hs
        case range t lo hi =>
          simp only [selStep, keyed, Bool.false_eq_true, ite_false, Option.some.injEq] at hs
          subst y
          refine ⟨.elems (p.advance (val lo)) ((ys.drop (val lo)).take (val hi - val lo)), ?_, rfl,
            take_prefix _ (drop_prefix _ pref), fun k => ?_⟩
          · simp only [selStep, keyed, Bool.false_eq_true, ite_false]
          · rw [RunBase.advance_keyed, keyed] at k
            contradiction

/-- What a resolved place selects in a store, for activation `act`, under the
valuation of its captured symbols; `none` where some step finds no storage. -/
def concretize (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (p : RPlace Ty) :
    Option Sel :=
  p.steps.foldl (fun acc s => acc.bind fun sel => selStep tc val st sel s) (rootSel st act p.root)

/-- The places below which every step but a referent step from a selection
lands: those it selects, and for selected entries of a map also the map's
lengths, among which the length of the entries is, and is where they are
none. -/
def Sel.reach : Sel → List Place
  | .one p => [p]
  | .elems b es => if b.keyed then es ++ [b.below [Layout.lengths]] else es

theorem Sel.places_reach {x : Sel} {q : Place} (h : q ∈ x.places) : q ∈ x.reach := by
  cases x with
  | one p => exact h
  | elems b es =>
    have mem : q ∈ es := h
    by_cases k : b.keyed = true <;> simp [Sel.reach, k, mem]

/-- What an access through a selection may lie under: a write under a place it
selects, and a read also under the numbers of a map, where the length of
selected entries is (`Sel.reach`). No program writes a length [TYPE-2]. -/
def Sel.accessed (write : Bool) : Sel → List Place :=
  match write with
  | true => Sel.places
  | false => Sel.reach

/-- Whether a place lies under a selection: under one of its places, or, for
selected entries of a map, under one of the map's lengths, where the length of
the entries is, and is where there is no entry. -/
def Sel.holds (x : Sel) (q : Place) : Bool :=
  x.places.any (·.covers q) ||
    match x with
    | .one _ => false
    | .elems b _ => b.keyed && (b.below [Layout.lengths]).covers q && q != b.below [Layout.lengths]

/-- Whether a chain of at most `n` handles leads from the value at a place to
object `o`: a handle in it names `o`, or names an object from whose frozen value
a shorter chain does. Only a frozen object has a value at a root `.frozen`. -/
def leadsTo (st : Store) : Nat → Place → ObjId → Bool
  | 0, _, _ => false
  | n + 1, p, o =>
    match st.get? p with
    | some (.owned v) => v.handles.any fun x => x == o || leadsTo st n ⟨.frozen x, []⟩ o
    | _ => false

/-- Whether a place lies in the value of a frozen object that a chain of
handles leads to from the value at `p` [EXEC-2, SHARE-1]. A chain that meets no
object twice is no longer than the store has roots. -/
def Place.enters (st : Store) (p q : Place) : Bool :=
  match q.root with
  | .frozen o => leadsTo st (st.roots.length + 1) p o
  | _ => false

/-- Outside frozen values two selections are apart in everything a step reaches from them. No place
one reaches overlaps a place the other reaches or covers the base its range
starts from. The lengths of a map lie apart too where a selection holds
entries of it, so this says more than `Sel.beside`. -/
def Sel.Apart (x y : Sel) : Prop :=
  (∀ w ∈ x.reach, ∀ z ∈ y.reach, w.clashes z = false) ∧
    (∀ w ∈ x.reach, ∀ b ∈ y.base?, w.strikes b = false) ∧
    ∀ w ∈ y.reach, ∀ b ∈ x.base?, w.strikes b = false

theorem Sel.Apart.swap {x y : Sel} (h : x.Apart y) : y.Apart x := by
  refine ⟨fun b hb a ha => ?_, h.2.2, h.2.1⟩
  by_cases eq : a.root = b.root
  · simpa only [Place.clashes, Place.overlaps, eq, Bool.or_comm] using h.1 a ha b hb
  · simp [Place.clashes, Place.overlaps, Place.covers, eq, Ne.symm eq]

theorem Sel.Apart.beside {x y : Sel} (h : x.Apart y) : x.beside y :=
  ⟨fun w hw z hz => h.1 w (Sel.places_reach hw) z (Sel.places_reach hz),
    fun w hw => h.2.1 w (Sel.places_reach hw), fun w hw => h.2.2 w (Sel.places_reach hw)⟩

/-- Outside frozen values, the storage a step from the second selection starts at, its one place or
the base of its range, lies under nothing the first selects: under none of its
places, nor under the number of the entries of a map it selects. The elements
of a range are not asked of: they are places its own path selects. -/
def Sel.clears (x y : Sel) : Prop := y.storage.root.isFrozen = false → x.holds y.storage = false

/-- Whether a machine place is one that a location selects: one of a path's
places, or a place under what a cover's anchor selects (`Sel.holds`) or in a
frozen value reached from there (`Place.enters`) [REF-1]. -/
def concretizesB (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (l : Loc Ty)
    (q : Place) : Bool :=
  match l with
  | .path p => (((concretize tc val st act p).map Sel.places).getD []).contains q
  | .cover a _ _ _ => (concretize tc val st act a).any fun x => x.holds q || x.reach.any (Place.enters st · q)

/-- Whether some step leaves the storage a write may reach, the steps going on
from a selection: one that takes the length of selected elements, or one that
enters a frozen object's value. -/
def leavesStorage (tc : TypeCells Ty) (val : Valuation) (st : Store) : Option Sel → List (StepR Ty) → Bool
  | _, [] => false
  | o, s :: ss =>
    (match o, s with
     | _, .content => true
     | some (.elems ..), .measure _ => true
     | _, _ => false) || leavesStorage tc val st (o.bind fun x => selStep tc val st x s) ss

/-- Whether a machine place a location selects lies in storage a write may
reach: under a place its known path selects, by steps that take no length of
selected elements and enter no frozen object's value. Nothing writes either
[TYPE-2, SHARE-1]; a map's length lies beside the entries it counts. -/
def Loc.stored (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (l : Loc Ty) (q : Place) : Bool :=
  (((concretize tc val st act l.known).map Sel.places).getD []).any (·.covers q) &&
    !leavesStorage tc val st (rootSel st act l.known.root) l.known.steps

/-- A machine place is a concretization of a location. -/
def Concretizes (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (l : Loc Ty)
    (q : Place) : Prop :=
  concretizesB tc val st act l q = true

/-- The length of a selected storage or of a range's captured elements. -/
def Sel.len? (st : Store) : Sel → Option Nat
  | .one q => wordAt st q Layout.len
  | .elems _ es => some es.length

/-- A page selects an initialized part of a paged storage place. -/
def Sel.pageBound (tc : TypeCells Ty) (st : Store) (t : Ty) (k : Nat) : Sel → Bool
  | .one q =>
    let b := tc.pageSize t
    decide (0 < b) && (wordAt st q Layout.len).any (fun n => decide (k < pageCount b n))
  | .elems .. => false

/-- The `len` of the storage or range a place selects. -/
def lenOf (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (b : RPlace Ty) :
    Option Nat :=
  match concretize tc val st act b with
  | some (.one q) => wordAt st q Layout.len
  | some (.elems _ es) => some es.length
  | none => none

/-- The concrete test in a store, under a valuation. For an answer about
two paths, `Query.answerHolds` supplies the domain of the test. Two places are apart
when no place one selects overlaps a place the other selects, and no place
one selects covers the base of a range the other selects: a write that covers
a range's base ends the range (`rangePathEnds`) though it selects none of the
range's elements, an empty range's too. Selected entries of a map are compared
with the map's lengths too (`Sel.reach`). Each clause speaks of places outside
the value of a frozen object (`Place.clashes`, `Place.strikes`): two handles
may name one object, so two paths held apart may meet in its value, which no
step writes [SHARE-1]. The answer's ground is the function's
row, whose entries every caller compared as whole paths [EFF-5]. -/
def Query.holds (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) : Query Ty → Bool
  | .ne a b => val a != val b
  | .lt a b => decide (val a < val b)
  | .le a b => decide (val a ≤ val b)
  | .ltLen i b =>
    match lenOf tc val st act b with
    | some n => decide (val i < n)
    | none => false
  | .leLen i b =>
    match lenOf tc val st act b with
    | some n => decide (val i ≤ n)
    | none => false
  | .ltPageCount t i b => (concretize tc val st act b).any (Sel.pageBound tc st t (val i))
  | .pageFilled t k part b =>
    let first := val k * tc.pageSize t
    match part with
    | .index i => (lenOf tc val st act b).any fun n => decide (first + val i < n)
    | .upto hi => (lenOf tc val st act b).any fun n => decide (first + val hi ≤ n)
    | .whole held =>
      match concretize tc val st act b, concretize tc val st act held with
      | some (.one q), some (.elems base es) =>
        (descriptor st q).any fun (n, h, c) =>
          let page := slotPlaces (tc.subscript t) q h c (offsets first (first + tc.pageSize t))
          !(base == q && !es.isEmpty && es.isPrefixOf page) || decide (first + es.length ≤ n)
      | _, _ => false
  | .variant p v =>
    match concretize tc val st act p with
    | some (.one q) =>
      match st.get? q with
      | some (.owned (.agg _ t _)) => t == v
      | _ => false
    | _ => false
  | .apart p q =>
    let ps := ((concretize tc val st act p).map Sel.reach).getD []
    let qs := ((concretize tc val st act q).map Sel.reach).getD []
    (ps.all fun a => qs.all fun b => !a.clashes b) &&
      (ps.all fun a => !(((concretize tc val st act q).bind Sel.base?).any a.strikes)) &&
      (qs.all fun b => !(((concretize tc val st act p).bind Sel.base?).any b.strikes))

/-- Whether each subscript is below the bound its base supplies and each
range ends at or below the base's length, by `pr` [OP-4, REF-4].
Segment offsets use the segment count and page offsets the page count [TYPE-12]. -/
def boundedIn (pr : Query Ty → Bool) (p : RPlace Ty) : Bool :=
  (List.range p.steps.length).all fun n =>
    match p.steps[n]? with
    | some (.index _ i) | some (.segment _ i) => pr (.ltLen i (p.take n))
    | some (.range _ _ hi) => pr (.leLen hi (p.take n))
    | some (.page t i) => pr (.ltPageCount t i (p.take n))
    | _ => true

/-- At a length-based slot selection the slot map needs just the bound
on the descriptor. Occupancy of other slots is checked by value fit. -/
def Sel.lenShaped (tc : TypeCells Ty) (st : Store) (t : Ty) : Sel → Bool
  | .one q => !tc.segmented t && (descriptor st q).any fun (n, _, c) => decide (n ≤ c)
  | .elems .. => true

/-- Shape and order at this selection. For a run of segments the
descriptor's capacity counts elements. Empty segments are ordinary
extents, even when there are more segments than elements. -/
def Sel.stepShaped (tc : TypeCells Ty) (val : Valuation) (st : Store) (sel : Sel) : StepR Ty → Bool
  | .index t _ | .part t _ => sel.lenShaped tc st t
  | .range t lo hi => sel.lenShaped tc st t && decide (val lo ≤ val hi)
  | .page t _ => sel.lenShaped tc st t && decide (0 < tc.pageSize t)
  | .segment t i =>
    match sel with
    | .one q =>
      match st.get? q, descriptor st q with
      | some (.owned v), some (_, _, total) =>
        tc.segmented t && (tc.segmentExtent t v (val i)).any fun (lo, hi) => decide (lo ≤ hi ∧ hi ≤ total)
      | _, _ => false
    | .elems .. => false
  | .segAll t => tc.segmented t
  | _ => true

/-- The offset bound on the actual base [OP-4, REF-4]. A captured
range supplies its own length, including for a re-slice. -/
def Sel.stepBound (tc : TypeCells Ty) (val : Valuation) (st : Store) (sel : Sel) : StepR Ty → Bool
  | .index _ i | .segment _ i => (sel.len? st).any fun n => decide (val i < n)
  | .range _ _ hi => (sel.len? st).any fun n => decide (val hi ≤ n)
  | .page t i => sel.pageBound tc st t (val i)
  | _ => true

/-- Formation and replay check the same step in the store before it. -/
def formationStep (tc : TypeCells Ty) (val : Valuation) (st : Store) (sel : Sel)
    (s : StepR Ty) : Option Sel :=
  if sel.stepBound tc val st s && sel.stepShaped tc val st s then selStep tc val st sel s else none

omit [DecidableEq Ty] in
/-- A checked element or re-slice of the capture selects the same places
in the full walk. Its bound prevents truncation. -/
theorem formationStep_prefix {tc : TypeCells Ty} {val : Valuation} {st : Store} {a : StepR Ty}
    {x walk y : Sel} (hp : x.IsPrefix walk) (hd : a ≠ .deref)
    (hs : formationStep tc val st x a = some y) : formationStep tc val st walk a = some y := by
  cases x with
  | one p =>
    cases walk with
    | elems => contradiction
    | one q => cases hp; exact hs
  | elems p xs =>
    cases walk with
    | one => contradiction
    | elems q ys =>
      obtain ⟨rfl, ⟨extra, rfl⟩, all⟩ := hp
      cases keyed : p.keyed with
      | true =>
        rw [← all keyed]
        exact hs
      | false =>
        cases a <;> try contradiction
        case measure m => simp [formationStep, selStep, keyed] at hs
        case segment t i => simp [formationStep, Sel.stepShaped] at hs
        case segAll t => simp [formationStep, Sel.stepBound, Sel.stepShaped, selStep] at hs
        case index t i =>
          by_cases ok : val i < xs.length
          · have extended : val i < xs.length + extra.length := by omega
            simpa [formationStep, Sel.stepBound, Sel.stepShaped, Sel.lenShaped, Sel.len?,
              ok, extended, selStep, List.getElem?_append_left ok] using hs
          · simp [formationStep, Sel.stepBound, Sel.len?, ok] at hs
        case range t lo hi =>
          by_cases ok : val hi ≤ xs.length
          · have extended : val hi ≤ xs.length + extra.length := by omega
            by_cases order : val lo ≤ val hi
            · have drop : val lo ≤ xs.length := by omega
              have take : val hi - val lo ≤ (xs.drop (val lo)).length := by simp; omega
              simpa [formationStep, Sel.stepBound, Sel.stepShaped, Sel.lenShaped, Sel.len?,
                order, ok, extended, selStep, keyed, List.drop_append_of_le_length drop,
                List.take_append_of_le_length take] using hs
            · simp [formationStep, Sel.stepShaped, Sel.lenShaped, order] at hs
          · simp [formationStep, Sel.stepBound, Sel.len?, ok] at hs

/-- At each prefix the shape comes from the selection reached there.
A failed prefix supplies no selection to the overlap walk. -/
def shapedAlong (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (p : RPlace Ty) : Bool :=
  (List.range p.steps.length).all fun n =>
    match p.steps[n]? with
    | some s => (concretize tc val st act (p.take n)).all fun sel => sel.stepShaped tc val st s
    | none => true

/-- The exact path or a cover's anchor meets both the offset bounds and
the shape requirements of its selections in this store. -/
def Loc.boundedAt (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) (l : Loc Ty) : Bool :=
  boundedIn (fun q => q.holds tc val st act) l.known && shapedAlong tc val st act l.known

/-- What an affirmative answer promises. A row compares resolved paths
(`coversApart` excludes dereferences). It promises separation when both meet
their bounds and shapes. A ring's slot map can give an out-of-bounds index
the same slot as a live index. The covering entries themselves are compared
directly by `coveringPathsApart`. -/
def Query.answerHolds (tc : TypeCells Ty) (val : Valuation) (st : Store) (act : ActId) : Query Ty → Bool
  | .apart p q =>
    !(Loc.boundedAt tc val st act (.path p) && Loc.boundedAt tc val st act (.path q)) ||
      (Query.apart p q).holds tc val st act
  | q => q.holds tc val st act

omit [DecidableEq Ty] in
theorem Query.answer_of_holds {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId} {q : Query Ty}
    (h : q.holds tc val st act = true) : q.answerHolds tc val st act = true := by
  cases q <;> first | exact h | exact Bool.or_eq_true_iff.mpr (.inr h)

omit [DecidableEq Ty] in
theorem Query.answer_nonapart {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId} {q : Query Ty}
    (no : q.isApart = false) : q.answerHolds tc val st act = q.holds tc val st act := by
  cases q <;> first | rfl | cases no

omit [DecidableEq Ty] in
theorem Query.apart_of_bounded {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId} {p q : RPlace Ty}
    (h : (Query.apart p q).answerHolds tc val st act = true)
    (hp : Loc.boundedAt tc val st act (.path p) = true) (hq : Loc.boundedAt tc val st act (.path q) = true) :
    (Query.apart p q).holds tc val st act = true := by
  simpa [Query.answerHolds, hp, hq] using h

/-- The captured symbols a step of a resolved place names: a subscript's, a
segment's or a page's index, and a range's two ends. -/
def StepR.syms : StepR Ty → List Sym
  | .index _ i | .key i | .keys i | .segment _ i | .page _ i => [i]
  | .range _ lo hi => [lo, hi]
  | _ => []

/-- All captured symbols of a location [REF-1]. A cover records the anchor's
symbols and those of the projections from its selected target. -/
def Loc.syms : Loc Ty → List Sym
  | .path p => p.steps.flatMap StepR.syms
  | .cover a _ suf _ => a.steps.flatMap StepR.syms ++ suf.flatMap StepR.syms

/-- Whether parts hold only integer words. -/
def Parts.wordsOnly : Parts → Bool
  | .nil => true
  | .full (.int ..) rest => rest.wordsOnly
  | _ => false

/-- Whether the parts after a storage value's slots are those of its type:
none, for a storage whose `len` is at most its `cap`, which a type with no
window stores equal; or, for a run of segments, whose `len` counts segments
and `cap` elements, one aggregate of words, its boundaries [OP-13]. -/
def afterSlots (tc : TypeCells Ty) (t : Ty) (len cap : Int) : Parts → Bool
  | .nil => !tc.segmented t && (tc.window t || len == cap)
  | .full (.agg _ _ bounds) .nil => tc.segmented t && bounds.wordsOnly
  | _ => false

-- spec WIN-1 52d4f3ea111da7fb
-- spec WIN-1 a8f113fb095a55e0
-- spec WIN-1 a507234dfc3a8b6e
/-- Whether a storage value of type `t` has the shape of [WIN-1], but at the
slots `free` names, which may hold anything or nothing: of its `cap` logical
slots, the initialized storage is exactly the `len` from `head`, so `len` is
at most `cap`, each at the slot the subscript cell gives, and every other slot
holds no value. A type with no window stores `cap = len`, so each of its `len`
slots holds a value. A run of segments holds an element in each of its `cap`
slots (`filledEnd`), and its boundaries after them (`afterSlots`). The shape
is the whole state of the window: no slot carries a tag, and a slot at a
logical offset below `len` always holds a value. -/
def windowShapedExcept (tc : TypeCells Ty) (t : Ty) (v : Owned) (free : Nat → Bool) : Bool :=
  match v with
  | .agg _ _ (.full (.int _ _ len) (.full (.int _ _ cap) (.full (.int _ _ head)
      (.full (.agg _ _ slots) rest)))) =>
    let sub := tc.subscript t
    let filled := (offsets 0 (filledEnd tc t len.toNat cap.toNat)).map (sub.slot head.toNat cap.toNat)
    decide (slots.length = cap.toNat) && decide (filledEnd tc t len.toNat cap.toNat ≤ cap.toNat) &&
      afterSlots tc t len cap rest &&
      (List.range cap.toNat).all fun j =>
        free j ||
        match slots.get? j with
        | some (some _) => filled.contains j
        | some none => !filled.contains j
        | none => false
  | _ => false

/-- Whether a storage value of type `t` has the shape of [WIN-1]
(`windowShapedExcept`, no slot exempt). -/
def windowShaped (tc : TypeCells Ty) (t : Ty) (v : Owned) : Bool :=
  windowShapedExcept tc t v fun _ => false

/-- The paths of `ps` under part `i`, each relative to that part. -/
def pathsUnder (ps : List Path) (i : Nat) : List Path :=
  ps.filterMap fun p =>
    match p with
    | j :: rest => if j == i then some rest else none
    | [] => none

mutual
/-- The number of nodes of a value's tree. -/
def Owned.size : Owned → Nat
  | .agg _ _ ps => Parts.size ps + 1
  | .keyed s => Sparse.size s + 1
  | _ => 1

/-- The number of nodes of the trees parts hold. -/
def Parts.size : Parts → Nat
  | .nil => 0
  | .vacant r => Parts.size r + 1
  | .full v r => Owned.size v + Parts.size r + 1

/-- The nodes of the stored entries. A filled default counts as the largest,
so that an absent entry is smaller than what holds it. -/
def Sparse.size : Sparse → Nat
  | .nil (.map _) => 0
  | .nil (.filled _) => 4
  | .cell _ ps r => Parts.size ps + Sparse.size r + 1
end

/-- Whether parts, from part `i` on, are exactly one value fitting each type,
in order; a part at a path of `ps` may hold anything or nothing, and the parts
under it are judged with the paths of `ps` under it. -/
def partsFitF (fit : Ty → Owned → List Path → Bool) (ps : List Path) : Nat → List Ty → Parts → Bool
  | _, [], .nil => true
  | i, t :: ts, .full w rest =>
    ((pathsUnder ps i).contains [] || fit t w (pathsUnder ps i)) && partsFitF fit ps (i + 1) ts rest
  | i, _ :: ts, .vacant rest => (pathsUnder ps i).contains [] && partsFitF fit ps (i + 1) ts rest
  | _, _, _ => false

/-- Whether every slot, from slot `j` on, that holds a value holds one that
fits, a slot at a path of `ps` holding anything. -/
def slotsFitF (fit : Owned → List Path → Bool) (ps : List Path) : Nat → Parts → Bool
  | _, .nil => true
  | j, .vacant rest => slotsFitF fit ps (j + 1) rest
  | j, .full w rest =>
    ((pathsUnder ps j).contains [] || fit w (pathsUnder ps j)) && slotsFitF fit ps (j + 1) rest

/-- The implicit default is None, which the map case of fitsF checks once.
Only a pending destination can exempt a stored entry or its payload. -/
def Sparse.fits (fit : Owned → List Path → Bool) (holes : List Path) : Sparse → Nat → Bool
  | .nil numbers, _ => decide (numbers = .map false)
  | .cell gap ps tail, start =>
    let below := pathsUnder holes (start + gap)
    (below.contains [] || (match ps with
      | .nil => false
      | _ => fit (.agg false 1 ps) below)) && fits fit holes tail (start + gap + 1)

theorem Sparse.fits_numbers {fit : Owned → List Path → Bool} {holes : List Path} :
    ∀ (s : Sparse) (start : Nat), s.fits fit holes start = true → s.numbers = false
  | .nil _, _, h => by simpa [Sparse.fits, Sparse.numbers] using h
  | .cell _ _ tail, _, h => fits_numbers tail _ (Bool.and_eq_true_iff.mp h).2

/-- What an entry that is stored fits. -/
theorem Sparse.fits_find {fit : Owned → List Path → Bool} :
    ∀ (s : Sparse) (start i : Nat) (ps : Parts), s.fits fit [] start = true → s.find? i = some ps →
      ps ≠ .nil ∧ fit (.agg false 1 ps) [] = true
  | .nil _, _, _, _, _, found => by cases found
  | .cell gap qs tail, start, i, ps, h, found => by
    simp only [Sparse.fits, pathsUnder, List.filterMap_nil,
      show ([] : List Path).contains [] = false from rfl, Bool.false_or, Bool.and_eq_true] at h
    rw [Sparse.find?] at found
    split at found
    · cases found
    split at found
    · cases found
      cases qs with
      | nil => cases h.1
      | vacant | full => exact ⟨by simp, h.1⟩
    · exact Sparse.fits_find tail (start + gap + 1) _ ps h.2 found

/-- A complete map checks every logical entry, including each key outside
the finite support. A vacant cell cannot be hidden by the default. -/
theorem Sparse.fits_get {fit : Owned → List Path → Bool}
    (d : fit (.agg false 0 .nil) [] = true) :
    ∀ (s : Sparse) (start i : Nat), s.fits fit [] start = true →
      ∃ v, s.get i = some v ∧ fit v [] = true := by
  intro s start i h
  unfold Sparse.get
  rw [Sparse.fits_numbers s start h]
  cases found : s.find? i with
  | none => exact ⟨_, rfl, d⟩
  | some ps =>
    obtain ⟨ne, fits⟩ := Sparse.fits_find s start i ps h found
    cases ps with
    | nil => exact absurd rfl ne
    | vacant | full => exact ⟨_, rfl, fits⟩

/-- Whether a type is that of a keyed storage's entries [MAP-1]: an enum of an
empty variant and one with a payload, the values an entry can store
(`Sparse.pack`). -/
def TypeCells.entryType (tc : TypeCells Ty) (e : Ty) : Bool :=
  match tc.variants e with
  | [[], _ :: _] => true
  | _ => false

/-- Whether the three words a storage or a key set starts with are values of
the word's type [WIN-1, PRE-1]. -/
def wordsFit (tc : TypeCells Ty) : Parts → Bool
  | .full l (.full c (.full h _)) => tc.scalar tc.word l && tc.scalar tc.word c && tc.scalar tc.word h
  | _ => false

/-- Whether `ps` are `n + 1` boundaries, each a value of the word's type, none
below `low` or the one before it, and the last `total` [OP-13]. -/
def boundsUp (tc : TypeCells Ty) (total : Int) : Int → Nat → Parts → Bool
  | low, 0, .full (.int b s z) .nil => tc.scalar tc.word (.int b s z) && decide (low ≤ z) && z == total
  | low, n + 1, .full (.int b s z) rest =>
    tc.scalar tc.word (.int b s z) && decide (low ≤ z) && boundsUp tc total z n rest
  | _, _, _ => false

/-- Whether `ps` are the boundaries of `len` segments of `cap` elements
[OP-13]: one more than the segments, from 0 to the number of the elements, none
below the one before it. -/
def boundsFit (tc : TypeCells Ty) (len cap : Int) : Parts → Bool
  | .full (.int b s z) rest => z == 0 && boundsUp tc cap 0 len.toNat (.full (.int b s z) rest)
  | _ => false

/-- Whether what a storage of type `t` keeps beside its slots is its type's: a
head below the capacity, or 0, where the subscript reads one, and 0 where it
reads none [WIN-1]; the capacity the type names, where it names one [TYPE-12];
the slots and the boundaries nodes of the storage's own allocation; and
boundaries that are those of its segments (`boundsFit`). No slot is read. -/
def headerFits (tc : TypeCells Ty) (t : Ty) : Parts → Bool
  | .full (.int _ _ len) (.full (.int _ _ cap) (.full (.int _ _ head) (.full (.agg h k _) rest))) =>
    (!h && k == 0) && (head == 0 || (tc.subscript t).reads && decide (head < cap)) &&
      (tc.size t).all (fun n => cap == Int.ofNat n) &&
      match rest with
      | .full (.agg h k bounds) _ => (!h && k == 0) && boundsFit tc len cap bounds
      | _ => true
  | _ => false

/-- Whether the allocation flag and the tag of an aggregate node are of type
`t`: the type has a value; the node is an allocation
exactly for a `Box`, a map or a key set [STOR-3], a window or an
array being a node of what holds it; and its tag is 0 but in an enum. -/
def flagsFit (tc : TypeCells Ty) (t : Ty) (heap : Bool) (tag : Nat) : Bool :=
  !tc.noValue t && heap == (if (tc.elem t).isNone then tc.cell t || tc.keySet t else tc.keyed t) &&
    (tag == 0 || !(tc.variants t).isEmpty)

/-- Whether an aggregate node is one of type `t`: its flag and tag are
(`flagsFit`), and so are a storage's words (`headerFits`), a map's being judged
by its shape. -/
def nodeFits (tc : TypeCells Ty) (t : Ty) (heap : Bool) (tag : Nat) (parts : Parts) : Bool :=
  flagsFit tc t heap tag && ((tc.elem t).isNone || tc.keyed t || headerFits tc t parts)

omit [DecidableEq Ty] in
/-- A node that is no storage of slots is judged without its parts. -/
theorem nodeFits_parts {tc : TypeCells Ty} {t : Ty} {heap : Bool} {tag : Nat} {ps ps' : Parts}
    (h : ((tc.elem t).isNone || tc.keyed t) = true) : nodeFits tc t heap tag ps = nodeFits tc t heap tag ps' := by
  simp only [nodeFits, h, Bool.true_or]

omit [DecidableEq Ty] in
/-- A storage's node is judged without its slots. -/
theorem nodeFits_slots {tc : TypeCells Ty} {t : Ty} {heap sh : Bool} {tag st : Nat} {a b c : Owned} {xs ys rest : Parts} :
    nodeFits tc t heap tag (.full a (.full b (.full c (.full (.agg sh st xs) rest)))) =
      nodeFits tc t heap tag (.full a (.full b (.full c (.full (.agg sh st ys) rest)))) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Whether a value belongs to type `t`, over the parts the derived
walk visits, but at the machine paths `ps` under it, which may hold anything
or nothing: a primitive holds a scalar of its own type (`TypeCells.scalar`),
a type that names an object a handle,
a storage a window of [WIN-1]'s shape (`windowShapedExcept`) whose words are
values of the word's type (`wordsFit`) and of its type (`headerFits`) and whose initialized slots fit its
element type, or a map whose entries do, whose capacity is a value of the
word's type and whose lengths are as it was made with (`Layout.lengths`), a key set its keys, with
words of the word's type too, an enum the payload fields of the
variant its discriminant selects, in place, since only a box is an allocation
of its own [STOR-8], and a struct its fields, each part present and fitting
its type; and each aggregate a node of its type (`nodeFits`). A map's element type is an entry's (`TypeCells.entryType`), so every
value that fits it can be stored as one. Within a storage only a slot's path, or a path under
a slot, exempts: a path at the slots component or at a descriptor word
exempts nothing, neither being a typed position (`typeAtPath`), while a
place's fit (`exemptUnder`) exempts every place under a hole. The fuel is
the value's size, which every step down consumes. -/
def fitsF (tc : TypeCells Ty) : Nat → Ty → Owned → List Path → Bool
  | 0, _, _, _ => false
  | n + 1, t, v, ps =>
    if ps.contains [] then true else
    match v with
    | .int _ _ _ => tc.primitive t && tc.scalar t v
    | .float _ _ => tc.primitive t && tc.scalar t v
    | .unit => tc.primitive t && tc.scalar t v
    | .handle _ => tc.handle t
    | .keyed _ => false
    | .agg heap tag parts =>
      !tc.primitive t && !tc.handle t && ((tc.entryView t).isNone && nodeFits tc t heap tag parts) &&
      (match tc.elem t with
       | some e =>
         let sl := pathsUnder ps Layout.slots
         if tc.keyed t then
           match parts with
           | .full .unit (.full (.int 64 false cap) (.full .unit (.full (.keyed s) (.full (.keyed (.nil (.map true))) .nil)))) =>
             (decide (0 ≤ cap) && tc.scalar tc.word (.int 64 false cap)) && tc.entryType e && fitsF tc n e (.agg false 0 .nil) [] &&
               Sparse.fits (fitsF tc n e) sl s 0
           | _ => false
         else windowShapedExcept tc t v (fun j => (pathsUnder sl j).contains []) &&
           ((match parts with
            | .full _ (.full _ (.full _ (.full (.agg _ _ slots) _))) => slotsFitF (fitsF tc n e) sl 0 slots
            | _ => false) && wordsFit tc parts)
       | none =>
         match tc.variants t with
         | [] =>
           if tc.keySet t && (tc.fields t).isEmpty then
             parts.wordsOnly && ((Prelude.KeySet.ofOwned v).isSome && wordsFit tc parts)
           else partsFitF (fitsF tc n) ps 0 (tc.fields t) parts
         | vs =>
           !heap && match vs[tag]? with
           | some fs => partsFitF (fitsF tc n) ps 0 fs parts
           | none => false)

/-- Whether a value belongs to type `t` (`fitsF`): no value holds a
reference [EXEC-1], and a window's shape is its whole state [WIN-1]. -/
def fitsTy (tc : TypeCells Ty) (t : Ty) (v : Owned) : Bool :=
  fitsF tc (v.size + 1) t v []

/-- Whether a value belongs to type `t` but at the machine paths `ps`
under it, which may hold anything or nothing (`fitsF`): the parts of a value
that a pending step will write. -/
def fitsTyExcept (tc : TypeCells Ty) (t : Ty) (v : Owned) (ps : List Path) : Bool :=
  fitsF tc (v.size + 1) t v ps

/-- The paths, relative to place `q`, of the places of `holes` at or under
`q`, and the empty path where a place of `holes` is above `q`. -/
def exemptUnder (q : Place) (holes : List Place) : List Path :=
  holes.filterMap fun d =>
    if q.covers d then some (d.path.drop q.path.length) else if d.covers q then some [] else none

/-- The type of part `i` of a value `v` of type `t` that is no storage: a
field's type, or a payload field's of the variant `v` holds. -/
def partTy (tc : TypeCells Ty) (t : Ty) (v : Owned) (i : Nat) : Option Ty :=
  match v with
  | .agg _ tag _ =>
    let fs := match tc.variants t with
      | [] => tc.fields t
      | vs => (vs[tag]?).getD []
    fs[i]?
  | _ => none

/-- The type of the part at machine path `s` of a value `v` of type `t`: a
field's type, a payload field's of the variant `v` holds (`partTy`), and a
storage's element type through its slots; none where `v` has no such part.
A storage's descriptor words have none, for a typed position must tell a part
of a value, which a row may write, from a word of the same type, which it may
only read [TYPE-2]: a reference to a word is typed as one (`wordTyped`). A
physical route stays within one root, so it ends at a primitive or a handle
[TYPE-12]. A content step starts a new route at the object's root. -/
def typeAtPath (tc : TypeCells Ty) : Ty → Owned → Path → Option Ty
  | t, _, [] => some t
  | t, v, [i] =>
    if tc.primitive t || tc.handle t then none else
    match tc.elem t with
    | some _ => none
    | none => partTy tc t v i
  | t, v, i :: j :: rest =>
    if tc.primitive t || tc.handle t then none else
    match tc.elem t with
    | some e =>
      if i == Layout.slots then
        if rest.isEmpty then some e else (v.at? [i, j]).bind fun w => typeAtPath tc e w rest
      else none
    | none => (partTy tc t v i).bind fun ft => (v.at? [i]).bind fun w => typeAtPath tc ft w (j :: rest)

mutual
/-- The paths of the handles a value is or holds, in the order `Owned.handles`
gives them. -/
def Owned.handlePaths : Owned → List Path
  | .handle _ => [[]]
  | .agg _ _ ps => Parts.handlePaths 0 ps
  | .keyed s => Sparse.handlePaths 0 s
  | _ => []

/-- The paths of the handles parts hold, the first part being part `i`. -/
def Parts.handlePaths : Nat → Parts → List Path
  | _, .nil => []
  | i, .vacant r => Parts.handlePaths (i + 1) r
  | i, .full v r => (Owned.handlePaths v).map (i :: ·) ++ Parts.handlePaths (i + 1) r

/-- The paths of the handles a map's entries hold, counted from index `i`. -/
def Sparse.handlePaths : Nat → Sparse → List Path
  | _, .nil _ => []
  | i, .cell gap ps r => (Parts.handlePaths 0 ps).map ((i + gap) :: ·) ++ Sparse.handlePaths (i + gap + 1) r
end

/-- The type of the value a frozen handle of type `t` names [SHARE-1]. -/
def TypeCells.frozenType (tc : TypeCells Ty) (t : Ty) : Option Ty :=
  match tc.object t with
  | some (.frozen, u) => if tc.handle t then some u else none
  | _ => none

/-- The object of each handle of a frozen object that a value of type `t` is or
holds at a part of such a handle's type, with the type of the value it names
[SHARE-1]. -/
def frozenHandles (tc : TypeCells Ty) (t : Ty) (v : Owned) : List (ObjId × Ty) :=
  v.handlePaths.filterMap fun l =>
    match v.at? l, (typeAtPath tc t v l).bind tc.frozenType with
    | some (.handle o), some u => some (o, u)
    | _, _ => none

/-- The type of the value of frozen object `o`, found from the objects `hs`
with the types of their values: that of one of them, or the one a handle in
their values gives it, past at most `n` objects. -/
def contentTy (tc : TypeCells Ty) (st : Store) : Nat → List (ObjId × Ty) → ObjId → Option Ty
  | 0, _, _ => none
  | n + 1, hs, o => hs.findSome? fun (x, u) =>
      if x == o then some u else
      match st.root? (.frozen x) with
      | some (.owned v) => contentTy tc st n (frozenHandles tc u v) o
      | _ => none

omit [DecidableEq Ty] in
/-- A step of the walk leaves a type that is neither primitive nor a handle. -/
theorem typeAtPath_steps {tc : TypeCells Ty} {t e : Ty} {v : Owned} {i : Nat} {l : Path}
    (h : typeAtPath tc t v (i :: l) = some e) : (tc.primitive t || tc.handle t) = false := by
  cases hb : (tc.primitive t || tc.handle t)
  · rfl
  · cases l <;> simp [typeAtPath, hb] at h

omit [DecidableEq Ty] in
/-- A value of an aggregate shape fits no primitive or handle type. -/
theorem fitsTy_agg_steps {tc : TypeCells Ty} {t : Ty} {heap : Bool} {tag : Nat} {ps : Parts}
    (h : fitsTy tc t (.agg heap tag ps) = true) : (tc.primitive t || tc.handle t) = false := by
  simp only [fitsTy, fitsF, show ([] : List Path).contains [] = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  have hp := h.1.1
  have hh := h.1.2
  simp only [Bool.not_eq_true'] at hp hh
  simp [hp]

/-- The type a step selects from a place of type `t`: a field's, a payload
field's, an element's for an index or a part, the base's own for a range, a
page or a segment, whose subscripts select elements, the word type for a
measure, the referent type for a referent step, and for a content step the type
of the value a handle of a frozen object names. -/
def stepTy (tc : TypeCells Ty) (t : Ty) : StepR Ty → Option Ty
  | .deref => some t
  | .field i => (tc.fields t)[i]?
  | .payload v i => ((tc.variants t)[v]?).bind (·[i]?)
  | .index _ _ | .key _ => tc.elem t
  | .keys _ => some t
  | .part _ _ => tc.elem t
  | .range _ _ _ => some t
  | .segAll _ => some t
  | .segment _ _ => some t
  | .page _ _ => some t
  | .measure _ => some tc.word
  | .content => tc.frozenType t

/-- The type at the end of steps from a place of type `t`. -/
def stepsTy (tc : TypeCells Ty) (t : Ty) (s : List (StepR Ty)) : Option Ty :=
  s.foldl (fun o x => o.bind fun u => stepTy tc u x) (some t)

end Kernel
