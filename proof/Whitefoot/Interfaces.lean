module

public import Whitefoot.OwnStatements

/-!
# What part L6 reads of the parts not built yet

Chapter 9's judgments read a function's resolved body, the types of its
values and OWN-7's judgment of whether two places overlap. The parts that own
them are L2 (the construct table's cells), L3 (types) and L4 (places,
ownership, liveness). L6 states here the little it reads of each, and each
part gives it: the part that merges later makes its definitions produce
these, and the judgments of chapter 9 do not change. L2, L3 and L4 have
been built. An instance of `TypeSys` over L3's types gives what L6 reads of
them; L6 takes L4's roots of places (`SRoot`), a window's named parts
(`WinPart`), its overlap judgment itself (`judge`, through `OverlapAt`) and
the machine places of a resolved place (`selPlaces`). L2 gives the construct
table's rows, not chapter 9's view of a resolved body: that view is here
(`BodyView`), beside the view chapter 7 reads (L4's `Body`). For a written
program, `Prog`, `Boundary` and `BodyView` are read from part L13's record
view (a function's `DeclView.header` and `stmts`), with part L3's typing over
the same view, not off L2's derivation tree a second time, so the tree is
projected once and no written fact is held in two places; #762 writes that
reading and gives both views, with the map between their nodes, and proves
that they describe one program (`ViewsAgree`, `ViewsAgree.lean`). What L6 reads of the relation language, part L7, is in
`RelLink.lean`.
-/

@[expose] public section


namespace Kernel

-- spec EFF-1 6ab9bdbded5dc7ca
/-- One step of a path as its root's type reads it: a field selection, an
enum payload step, a measure, a window part [WIN-2], a page selection
[REF-4], or a whole-index or range position. A position names a value
parameter of type `u64` of the callable in a signature, and the caller's value at a call
(`subst` in `Calls.lean`); a signature holds no index expression. Which
written `.IDENT` step is a field, a measure or a window part is the reading
of the root's type, part L3's; the written form is `EffStep` (`Effects.lean`).
A bare root names the whole state its parameter supplies, and a path of
fields only that substate.

`below head holder` is no written step: it is the unknown descendant of
[REF-1]'s loop-header summary `R.**`. The steps before it are the summary's
known prefix, and those after it the suffix a checked projection keeps below
the current target of reference variable `holder`, the target it had as
control last arrived at loop head `head`: part L4's `Loc.cover`. -/
inductive RStep where
  | field (name : String)
  | payload (variant : String) (field : String)
  | measure (name : String)
  | part (p : WinPart)
  | page (pos : String)
  | index (pos : String)
  | range (lo hi : String)
  | below (head : Nat) (holder : String)
  deriving DecidableEq, Repr

namespace RStep

/-- Whether the step is the unknown descendant of a loop-header summary. -/
def isBelow : RStep → Bool
  | .below _ _ => true
  | _ => false

/-- Whether the step is a position: an index, a range or a page. -/
def isPosition : RStep → Bool
  | .index _ => true
  | .range _ _ => true
  | .page _ => true
  | _ => false

/-- The value names a position step names. -/
def names : RStep → List String
  | .index p => [p]
  | .range lo hi => [lo, hi]
  | .page p => [p]
  | _ => []

end RStep

/-- A place as a function's code names it: a root and the steps below it,
after ordinary place resolution [REF-1], the steps as the written path reads
them. The root is part L4's (`SRoot`): a reference parameter's target
(`refParam`), storage the activation owns (`binding`), a named constant, or
an object's state. At a call, a position step holds the caller's value the
position takes. -/
structure CodePath where
  root : SRoot
  steps : List RStep
  deriving DecidableEq, Repr

/-- One access a construct contributes to its function's row: a read, or a
write, which a consumption, a move out and a free count as [EFF-1]. -/
structure PathAccess where
  write : Bool
  path : CodePath
  deriving DecidableEq, Repr

/-- What chapter 9 reads at a program point of OWN-7's one judgment of
whether two places overlap, which part L4 defines (`judge`): the cells of the
type property table it reads (part L3 [TYPE-12]), the state's answers to its
questions at the point (parts L8 and L9), and the resolved place each path
chapter 9 compares there names, which place resolution gives (parts L2 and
L4 [REF-1]): its field, variant and measure names read by their types'
declarations, and each position's value the symbol the state captured for
it; a path with an unknown descendant (`RStep.below`) names that loop-header
summary's location, with the mark whether it crossed a measure (`Loc.cover`),
which the state holds and no written step shows. A path with no resolution is compared as overlapping
every place.
`opened` is the bindings of the atomic statements of the point's function,
wherever in its body they stand (part L4's `Body.atomicBinders`), each with
the declared type of its state: a root `.state x` is the state a statement of
that function opens only for an `x` of these. The reading of a body (#762) gives them. It is
the one judgment of overlap that every access, effect, validity, fact and
permission judgment asks; chapter 9 asks it of a call's compared pairs
[EFF-5] and has no overlap relation of its own. -/
structure OverlapAt (T : Type) where
  tc : TypeCells T
  pr : Query T → Bool
  resolve : CodePath → Option (Loc T)
  opened : List (String × T)

/-- The bindings of the atomic statements of the point's function. -/
def OverlapAt.openedNames {T : Type} (o : OverlapAt T) : List String := o.opened.map (·.1)

/-- Whether OWN-7's judgment proves two paths disjoint at the point. -/
def OverlapAt.disjoint {T : Type} [DecidableEq T] (o : OverlapAt T) (p q : CodePath) : Bool :=
  match o.resolve p, o.resolve q with
  | some p', some q' => judgeLoc o.tc o.pr p' q' == .disjoint
  | _, _ => false

/-- What a location selects in activation `act` of a store: a path what its
steps select from its root, and a loop-header summary what its suffix selects
from the current target of its reference variable, which `targets` gives: the
selection the variable held as the activation last arrived at the loop head. -/
def Loc.select {T : Type} [DecidableEq T] (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId)
    (targets : Nat × String → Option Sel) : Loc T → Option Sel
  | .path p => concretize tc val st act p
  | .cover _ t suffix _ => suffix.foldl (fun acc s => acc.bind fun sel => selStep tc val st sel s) (targets t)

/-- Whether every step of a list, each taken in turn from what the steps
before it select, starting at `sel`, meets the offset bound [OP-4, REF-4] and
the shape conditions (`Sel.stepShaped`) of the selection it steps from. -/
def stepsHeld {T : Type} [DecidableEq T] (tc : TypeCells T) (val : Valuation) (st : Store) :
    Sel → List (StepR T) → Bool
  | _, [] => true
  | sel, s :: ss =>
    sel.stepBound tc val st s && sel.stepShaped tc val st s &&
      match selStep tc val st sel s with
      | some x => stepsHeld tc val st x ss
      | none => true

/-- Whether a resolved place holds no referent step [REF-1] and its
subscripts, ranges and shapes are within bounds in a store (`boundsHold`,
`shapedAlong`), the conditions part L4's `OverlapSound` asks of a place. -/
def RPlace.heldAt {T : Type} [DecidableEq T] (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId)
    (p : RPlace T) : Bool :=
  !p.hasDeref && boundsHold tc val st act p && shapedAlong tc val st act p

/-- `RPlace.heldAt` of a location: of an exact path, and, of a loop-header
summary, of its known prefix and of its suffix from the current target. -/
def Loc.heldAt {T : Type} [DecidableEq T] (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId)
    (targets : Nat × String → Option Sel) : Loc T → Bool
  | .path p => p.heldAt tc val st act
  | .cover a t suffix _ =>
    a.heldAt tc val st act && !suffix.contains .deref && (targets t).all fun sel => stepsHeld tc val st sel suffix

/-- Whether a loop-header summary has a current target: a well-formed
selection within what its known prefix selects, the meaning of `R.**`
[REF-1]. An exact path has none to ask of. -/
def Loc.targetHeld {T : Type} [DecidableEq T] (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId)
    (targets : Nat × String → Option Sel) : Loc T → Bool
  | .path _ => true
  | .cover a t _ measured =>
    (targets t).any fun sel => sel.wellFormed && locSelects tc val st act (.cover a t [] measured) sel.places sel.base?

/-- Whether one location is where the path of another ends sooner: its path cut
short, or, of a loop-header summary, the known prefix cut short or the
suffix. -/
def Loc.CutOf {T : Type} : Loc T → Loc T → Prop
  | .path p', .path p => p'.root = p.root ∧ p'.steps <+: p.steps
  | .path p', .cover a _ _ _ => p'.root = a.root ∧ p'.steps <+: a.steps
  | .cover a' t' s' _, .cover a t s _ => a' = a ∧ t' = t ∧ s' <+: s
  | .cover .., .path _ => False

/-- What a path selects at the point, in activation `act` of a store, under
the valuation of its captured positions and the activation's current targets:
the selection of its resolution (`Loc.select`), and none for a path with no
resolution. -/
def OverlapAt.selected {T : Type} [DecidableEq T] (o : OverlapAt T) (val : Valuation) (st : Store) (act : ActId)
    (targets : Nat × String → Option Sel) (a : CodePath) : Option Sel :=
  (o.resolve a).bind (Loc.select o.tc val st act targets)

/-- The machine places a path names at the point, in activation `act` of a
store, under the valuation of its captured positions and the activation's
current targets: the places its resolution selects (`OverlapAt.selected`), several
for a range, a page or a window part, and none for a path with no resolution.
No other definition of part L6 gives a path's machine places. -/
def OverlapAt.places {T : Type} [DecidableEq T] (o : OverlapAt T) (val : Valuation) (st : Store) (act : ActId)
    (targets : Nat × String → Option Sel) (a : CodePath) : List Place :=
  ((o.selected val st act targets a).map Sel.places).getD []

/-- What EFF-5 reads of one position on a contract footprint path: the
values it stands for, terms over the callee's names, one for an index or a
page and two for a range, into which a call puts its arguments
(`footprint`); whether it depends on a clause-bound variable or the result;
whether it lies in a requirement; and whether it is formed by arithmetic from
literals, named constants, const generics and whole by-value parameters
alone. -/
structure PosFacts where
  values : List Term
  boundOrResult : Bool
  inRequirement : Bool
  closedArithmetic : Bool
  deriving BEq

/-- One step of a contract footprint path: a step with no position, or a
position step with what EFF-5 reads of it. -/
inductive FootStep where
  | plain (s : RStep)
  | position (s : RStep) (facts : PosFacts)
  deriving BEq

/-- One place a clause reads through reference parameter `param`, after
definitions expand [REL-1]. -/
structure FootRead where
  param : String
  steps : List FootStep
  deriving BEq

/-- The locations a path reaches at the point: what it resolves to, and, for a
read, the descriptor words that say which places those are
(`Loc.positionReads`), which an access through the path reads first and no row
names. A write reaches the path's own location alone. -/
def OverlapAt.reached {T : Type} (o : OverlapAt T) (write : Bool) (a : CodePath) : List (Loc T) :=
  match o.resolve a with
  | some l => l :: if write then [] else l.positionReads o.tc
  | none => []

/-- What chapter 9 reads of the types, which part L3 defines: the decoded
range of an integer type; the variants of an enum type; for the prelude's
success-or-failure enum [PRE-1], its success and failure types; and the type a
step selects from a place of a type, none where the type does not supply the
step [EFF-1, MSR-1, TYPE-10, WIN-2, REF-4], the reading of a path's steps by
its root's type. Types are compared by equality, with no conversion [TYPE-4].
Which values a type has is no part of it: chapter 9 takes chapter 7's judgment
of them (`fitsTy`), so the two chapters read one judgment. `L3.typeSys`
(`CellTypes.lean`) gives these over part L3's types from a program's own
declarations, its inventory read from part L13's record view by the reading of
a program (#762).

`invariantReads t x requirement` is every place the invariants type `t`
carries [INV-2] read of the referent of reference parameter `x`, where `x`'s
referent has type `t`: their reads as requirements, or as postconditions
[REL-3, EFF-5]. Part L11 defines the invariants a type carries, and
`carriedReads` (`RelLink.lean`) their reads; the reading of a program (#762)
gives it over the program's types. -/
class TypeSys (T : Type) where
  /-- The referent of an ordinary or paged range [REF-4]. A keyed
  selection [PRE-1] also has ordered elements but depends on its key set. -/
  rangeReferent : T → Bool
  intRange : T → Option (Int × Int)
  variants : T → Option (List String)
  resultParts : T → Option (T × T)
  step : T → RStep → Option T
  invariantReads : T → String → Bool → List FootRead

/-- The type a step selects from a place of part L3's type `t`, the
declarations being those of `inv`, read from L3's cells only; none where `t`
does not supply the step [EFF-1, MSR-1, TYPE-10, WIN-2, REF-4]. A field is
one of its struct's declared fields, and a payload field one of its
variant's, each at the type's arguments; a measure is one the type's Measures
cell names, the page count apart, whose path names the length's word [EFF-1,
OP-15]; an index selects as the Subscript cell says, an element, a whole
segment or an entry under a key of a key set [TYPE-12], and a range the range
reference the type forms; a page, where
the Subscript cell gives pages, selects a run of the elements; and a window
part, where the Measures cell gives both `len` and `cap` [WIN-1], selects an
element slot (`next`, `last`) or the run of the filled or free slots. A type
parameter supplies no step, so a source generic is no window parameter.
PRE-1's window parameter is the compiler's: the rows written over it, such as
`place_back`'s `writes(window.len), writes(window.next)`, are the operation
table's window rows (part L5's `WindowRow`), judged at each call at the
operand's concrete type [OP-10], so a reading that judges appendix A's
declarations reads that parameter at the operand's type and not as a type
parameter. A run, the referent of a parameter of either range-reference kind
[TYPE-8], supplies its length measure, an index and a range, and no capacity,
head, window part or page. No type supplies the unknown descendant of a
loop-header summary, so no row names one [EFF-1]. -/
def l3Step (inv : Inventory) : Ty → RStep → Option Ty
  | .param _, _ => none
  | _, .below _ _ => none
  -- spec EFF-1 716df975ff366d8c
  | .run p e, s =>
    match s with
    | .measure "len" => some Ty.u64
    | .index _ => some e
    | .range _ _ => rangeReference inv (.run p e)
    | _ => none
  | t, .field n =>
    match t, inv.declOf t with
    | .named _ ts cs fs, some d => (d.fields.find? (·.name == n)).map (·.ty.subst ts cs fs)
    | _, _ => none
  | t, .payload v n =>
    match t, inv.declOf t with
    | .named _ ts cs fs, some d =>
      ((d.variants.find? (·.name == v)).bind fun x => x.fields.find? (·.name == n)).map
        (·.ty.subst ts cs fs)
    | _, _ => none
  | t, .measure n => if (measuresOf inv t).any (fun m => m.name == n && m != .pageCount) then some Ty.u64 else none
  | t, .index _ =>
    match (rowOf inv t).parts, t with
    | .entriesReached, .named _ (v :: _) _ _ => some (Ty.option v)
    | _, _ =>
      if (rowOf inv t).subscript.contains .segmentOffset then (elementType inv t).map (Ty.run false)
      else if (rowOf inv t).subscript.any (· != .noSubscript) then elementType inv t else none
  | t, .range _ _ => rangeReference inv t
  | t, .page _ =>
    if (rowOf inv t).subscript.contains .page then (elementType inv t).map (Ty.run false) else none
  | t, .part w =>
    let names := (measuresOf inv t).map MeasureCell.name
    if names.contains "len" && names.contains "cap" then
      (match w with
       | .next | .last => elementType inv t
       | .filled | .free => (elementType inv t).map (Ty.run false))
    else none

/-- A label of a match arm [GRAM-12]: a variant, or an integer value. -/
inductive Label where
  | variant (name : String)
  | int (v : Int)
  deriving DecidableEq, Repr

/-- An argument of a call as the call site resolves it, after argument
evaluation [REF-1, OWN-1]: a reference argument and the path set it names,
or a by-value argument, with the place a move consumes or a copy reads (none
for a temporary), the places its offset atoms read, and the caller's value it
supplies, which an index name of the callee's row takes [EFF-5]. -/
inductive CallArg where
  | ref (paths : List CodePath)
  | byValue (move : Bool) (place : Option CodePath) (offsets : List CodePath) (value : String)
  deriving DecidableEq, Repr

/-- A call site: the callee its name resolves to, directly, through a named
member or through a function parameter [FN-3, FN-5], its arguments in
order, and whether it is a starting call, one whose construct-table row
starts a strand in its control column (L2 [GRAM-13, WAIT-3]). A call through
a function parameter or a member names the instantiated formal, whose
boundary is the program's function of that name. -/
structure CallSite where
  callee : String
  args : List CallArg
  starts : Bool := false
  /-- Each key set a reference argument depends on [PRE-1], by argument index
  and resolved path. A reference received at entry retains its caller's sets,
  which no path of this function names. -/
  selectors : List (Nat × CodePath) := []
  /-- Places read by offset or endpoint atoms in a borrow at this call. -/
  borrowOffsets : List (Nat × CodePath) := []
  /-- An in-place call takes only the updated place from its first argument. -/
  updates : Bool := false
  /-- The selected implementation when the call is judged by a formal [FN-5]. -/
  implementation : Option String := none
  deriving DecidableEq, Repr

/-- Chapter 7 numbers the function that runs. Chapter 9 looks up `callee`. -/
def CallSite.targetName (site : CallSite) : String :=
  site.implementation.getD site.callee

def CallSite.withTarget (site : CallSite) (target : String) : CallSite :=
  { site with implementation := if target = site.callee then none else some target }

theorem CallSite.targetName_withTarget (site : CallSite) (target : String) :
    (site.withTarget target).targetName = target := by
  by_cases h : target = site.callee <;> simp [withTarget, targetName, h]

/-- The targets and evaluated offset reads of an exchange, by argument. -/
structure ExchangeOperands where
  targets : List (List CodePath)
  offsets : List (Nat × CodePath)

/-- What the parts that own them give of a call marked as a guaranteed
self-tail transfer [FN-10]: whether it is the sole expression of a return
statement and its callee resolves directly to the enclosing function at that
function's own generic arguments (L2, L3 [FN-6]); each still-live owned
binding, the parameters included, with whether it admits its ordinary scope
release [PROV-6]; each live valid reference binding with the bindings its
paths are rooted at; and the bindings whose release is nonempty [STOR-3]
(L4). -/
structure TailFacts where
  soleReturn : Bool
  directSelf : Bool
  liveOwned : List (String × Bool)
  liveRefs : List (String × List String)
  nonemptyRelease : List String
  deriving DecidableEq, Repr

/-- A node of a resolved body that chapter 9 judges. -/
inductive NodeView (T : Type) where
  /-- A call, binding `dests` results. -/
  | call (site : CallSite) (dests : Nat)
  /-- A return statement with the mode and type of each written expression. -/
  | ret (written : List (PassMode × T))
  /-- A return whose sole expression is a call marked as a guaranteed
  self-tail transfer [GRAM-5]. -/
  | tail (site : CallSite) (facts : TailFacts)
  /-- The forwarding construct [GRAM-4], its operand's mode and type. -/
  | propagate (mode : PassMode) (operand : T)
  /-- A match over a scrutinee of a type, its labeled arms' labels in order,
  and whether it ends in an else arm [GRAM-12]. -/
  | matchOn (scrutinee : T) (arms : List (List Label)) (hasElse : Bool)
  /-- Any other node. -/
  | other

/-- The call a node makes: a call's, or a self-tail transfer's, which is
judged as every call is [FN-10, EFF-5]. -/
def NodeView.callSite? {T : Type} : NodeView T → Option CallSite
  | .call site _ => some site
  | .tail site _ => some site
  | _ => none

-- spec FN-11 5e7986c55ecd9df1
-- spec FN-11 75ae4118c91fcb74
-- spec FN-11 f2326bf41c82611e
-- spec FN-11 a6ebd20dcfd77e88
/-- A function's resolved body, as the reading of a written program from part
L13's record view (a function's `DeclView.stmts`, with part L3's typing over
the view; #762) gives it: its nodes, numbered; its
statements in the deterministic traversal order of [DIAG-4]; its entry, its
normal exit and its return sink; the structural normal-control edges, those
the Control cells of the construct table give [GRAM-13] (a statement's
normal successor is the entry of its next sibling statement, or its block's
normal exit when none follows; a block's entry reaches its first statement,
or its normal exit when it holds none; the body's normal exit has none); and
each node's contribution by the Declared effect cells. A node that forms a
reference through a subscript of a ring contributes a read of the place it names
[REF-1], and one that forms `&s^.all` or a segment's reference the read of the
length it captures [REF-4]. The edges are
structural: no constant evaluation, proof or backend reachability removes
one, and a call with a normal result edge keeps it, so a call never proves
divergence or stands for a return. The graph, its nodes and their identities
are the source's, kept even where one concrete instance is proved uninhabited
[STATE-1], which changes only that instance's disposition and lowering.
`vertices` is the number of the graph's vertices: the nodes, and every vertex
numbered apart from them (the body's entry, normal exit and return sink where
they are not nodes, and each block's entry and normal exit [FN-11]). Every
vertex, and so every target of `succ`, is numbered below it
(`BodyView.numbered`). -/
structure BodyView (T : Type) where
  nodes : List (NodeView T)
  statements : List Nat
  entry : Nat
  normalExit : Nat
  returnSink : Nat
  vertices : Nat
  succ : Nat → List Nat
  contributes : Nat → List PathAccess
  /-- At each node, private occurrence names for repeated captures of an
  entry value and the corresponding formal. Only EFF-2 uses this table. -/
  aliases : List (Nat × List (String × String)) := []
  /-- Exchanges retain their operand evaluations without becoming boundary calls. -/
  exchanges : List (Nat × ExchangeOperands) := []

/-- The node a body numbers `i`. -/
def BodyView.node {T : Type} (b : BodyView T) (i : Nat) : NodeView T :=
  b.nodes.getD i .other

/-- The paths node `i` of a body names: those it contributes, and those its
call names, its reference arguments', the places its by-value arguments
consume or read, and the key sets its arguments depend on. -/
def BodyView.pathsAt {T : Type} (b : BodyView T) (i : Nat) : List CodePath :=
  (b.contributes i).map (·.path) ++
    match (b.node i).callSite? with
    | some site =>
      site.args.flatMap (fun
        | .ref paths => paths
        | .byValue _ place offsets _ => place.toList ++ offsets) ++ site.selectors.map (·.2)
    | none => []

/-- Whether a body's vertices are numbered below its count (`vertices`): its
entry is, and so is every target of `succ` of a vertex below the count. The
search for the vertices the entry reaches closes within `vertices` rounds
only on a numbered view (`reachableVertices`); `ControlCellsStructural` asks it of
every body, and the count is part L2's structural graph's [GRAM-13, FN-11],
which the reading of a body (#762) gives. -/
def BodyView.numbered {T : Type} (b : BodyView T) : Bool :=
  b.entry < b.vertices && (List.range b.vertices).all fun v => (b.succ v).all (· < b.vertices)

end Kernel
