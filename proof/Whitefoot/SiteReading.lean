import Whitefoot.ReferenceFlow
import Whitefoot.SiteCells
import Whitefoot.Concurrency
import Whitefoot.Places

/-!
# What a member of an overlap site accesses (PAR-1, PAR-2)

This file reads, from a source's derivation tree, the view of a member that
the judgments of `Permission.lean` take (`Member`): of one statement of a
block, or of one iteration of a counted loop (`SoloMember`). Its accesses are
those of every statement in it, each by the construct table [GRAM-13]: for each
node, the own accesses of the one row its form selects, through the row's
parallel-footprint column, so that a value read from a place is a read of that
place, a `move` a write of the place it consumes, a binding's declaration a
write of it, and a borrow and a literal no access; and, at a call of a function
of the source, the callee's declared effect row with each entry's reference
parameter replaced by the place its actual refers to [EFF-5]. Where that
column says that the footprint is told elsewhere, a conditional's and a counted
loop's is that of their parts, and every other such node is an unresolved
write. Evaluating a statement's own operands is part of that statement [PAR-1].

A place is resolved (`placesAt`) to a binding or to a reference parameter's
target with field and element steps. A reference variable stands for each place
it may refer to at the statement (`RefFlow`), and an access through it is one of
each [REF-1, OWN-7]. An element's offset is
a symbol, whose meaning the place keeps beside it (`SiteOffset`): a literal, the
value a binding holds where the statement that evaluates it begins, one that
the formation of a reference declared outside the member captured, or one of the
target a variable has at a loop's header. A place
this file does not resolve, and an effect entry with a path below its parameter,
give an access with no place, which overlaps every place [PAR-1], so what is
not read here is refused, never permitted.

Where the reading is given cells that a site's members may accumulate
(`MemberCtx.cells`), each access that may reach one is told as [PAR-4] judges
it: a write that accumulates it, with the read of the same place's old value,
which may come through the member's temporaries (`CellValue`), a write that a
called function's body makes (`bodyUses`), and any other access, of a whole that
holds the cell too, as one that does not. Forming a reference to such a cell is
an access too, unless each use of the reference is told by itself
(`MemberCtx.followed`), and so is what may reach it unseen: an access with no
place, and a reference variable of the function that the member names
(`outerRefs`), but for a parameter no assignment rebinds, whose referent is of
another activation.

A call boundary excludes one-word cells [TYPE-12] for known scalars and
fixed arrays of scalars, or when the instantiated signature and its type
arguments pass the cell checks in `boundaryNodesOf`. A typed field selection
uses the declaration at the base's actual type. Effect paths and selections
with no base type use a field name only where one struct declares it and
it names no measure. Unresolved handle containment bars overlap.
Element steps cover arrays, contiguous ranges and runs that may cross pages.
-/

namespace Kernel

-- Two accesses, and two members, compared field by field: the judges look a
-- member up among those whose obligations are not proved.
deriving instance DecidableEq for FootAccess
deriving instance DecidableEq for Member

/-! ## Places -/

/-- Whether the member's own run reads an offset; any other is what
it is at its launch. -/
def SiteOffset.isRead : SiteOffset → Bool
  | .value .. => true
  | _ => false

/-- A place a site's view names: a root and its steps, a binding by the name
its binder has on the machine (`binderName`), or a current target with the steps below it. The symbol `Sym.at i` in its
steps is its offset number `i`. It says too where the access is made, since two
members' places are compared in what each has established there [PAR-1]: the
function, the position `here` of the statement, and the members the statement
lies in, the outermost first, of which the first `depth` are those the site lies
in, the next is the site's own and the rest are of sites granted inside it.
`withheld` is what the site's own member does not know, where it is judged though
some obligation of it is not proved [PAR-3]. `mayHold` says that a value of the place may
hold a shared handle. -/
structure SitePlace extends TargetPlace where
  fn : String := ""
  path : List SoloMember := []
  depth : Nat := 0
  here : SPos := []
  mayHold : Bool := false
  /-- For an accumulating call through a container, the actual argument
  the declared row names, before selecting the part accumulated. -/
  argument : Option (RPlace String × List SiteOffset) := none
  withheld : Withheld := {}
  deriving DecidableEq, Repr

/-- What a place names, whoever accesses it: its root and steps, its offsets, any
current target and the function they are of. -/
def SitePlace.storage (p : SitePlace) : TargetPlace × String := (p.toTargetPlace, p.fn)

/-- A binding as a place, of a type that holds no shared handle. -/
def SitePlace.binding (r : String) : SitePlace := { place := ⟨.binding r, []⟩ }

/-- The shape of a place with these offsets: a step this file does not resolve
may select any part. -/
def cellShapeOf (place : RPlace String) (offsets : List SiteOffset) (ty : Option CellTy := none) : CellShape where
  root := place.root
  steps := place.steps.map fun
    | .field i => .field i
    | .measure _ => .length
    | .index _ (.at k) =>
      match offsets[k]? with
      | some (.lit n) => .at n
      | _ => .any
    | _ => .any
  ty := if place.steps.contains (.measure Layout.len) then none else ty

def ResolvedPlace.shape (q : ResolvedPlace) : CellShape := cellShapeOf q.place q.offsets (q.ty.bind cellTy?)

def SitePlace.shape (p : SitePlace) : CellShape := cellShapeOf p.place p.offsets

/-- What holds every place of a cell: its root, whole. -/
def CellShape.whole (s : CellShape) : ResolvedPlace :=
  { place := ⟨s.root, []⟩, ty := if s.steps.isEmpty then s.ty.map fun t => .owned t.ty else none }

/-- Bounds for one occurrence of an offset. The states are those of the
member alone, at the original evaluation of the subscript. In particular
there is no assumption that two uses are by distinct iterations. -/
def siteBounds (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember) (w : Withheld) :
    SiteOffset → Option Itv :=
  let bounds := Thunk.mk fun _ =>
    let code := withheldCode prm src f path w
    (statesOf code (siteDerivationFor src code)).map fun (pt, st) =>
      (pt, Thunk.mk fun _ => st.roots.map fun (r, ver) =>
        (r, Thunk.mk fun _ => (st.valueOf ver).bind fun v =>
          match st.litIndex v with
          | some n => some (Itv.single n)
          | none => basisInterval st v .u64))
  fun o => match o with
    | .lit n => some (Itv.single n)
    | .captured .. | .header .. => none
    | .value r p => do
      let atPoint ← bounds.get.lookup { fn := f.name, pos := p }
      let interval ← atPoint.get.lookup r
      interval.get

/-- The free coordinates of an access covered by a shape. Literal steps
of the shape consume an offset but do not contribute to the machine key. -/
def keyBounds (bound : SiteOffset → Option Itv) : List CellStep → List SiteOffset → Option KeyRegion
  | [], [] => some []
  | .field _ :: ss, os => keyBounds bound ss os
  | .at _ :: ss, _ :: os => keyBounds bound ss os
  | .any :: ss, o :: os => do
    let b ← bound o
    return b :: (← keyBounds bound ss os)
  | _, _ => none

/-- What the reading of a member's accesses takes besides its function's: the
member, those it lies in, the outermost first, and what each reference variable
may refer to with offsets read at this member's boundary.
Cells are disjoint shapes. `lent` lists bindings the member borrows. `kept` lists the temporaries followed and `held` their
values relative to each cell at each statement (`heldOf`). -/
structure MemberCtx extends FnReads where
  outer : List SoloMember
  member : SoloMember
  /-- The function's table, shared with the ledger for all outside variables. -/
  flow : RefFlow
  /-- Only a reference declared inside needs the member's choice of holder. -/
  innerFlow : Thunk RefFlow
  within : List (List SoloMember) := []
  withheld : Withheld := {}
  cells : List CellShape := []
  lent : List String := []
  kept : List String := []
  held : List (Option HeldStates) := []
  bound : SiteOffset → Option Itv

/-- The members the statement at a position lies in, the outermost first: the
longest of the paths granted inside the member that lead to it, and the member's
own where none does. -/
def MemberCtx.pathAt (c : MemberCtx) (p : SPos) : List SoloMember :=
  (c.within.filter fun path => path.getLast?.any fun m => m.region.isPrefixOf p).foldl
    (fun best path => if best.length < path.length then path else best) (c.outer ++ [c.member])

/-- Whether a type is known to hold no shared handle. -/
def handleFree (src : Source) : MT → Bool
  | .owned (.int ..) | .owned .unit => true
  | .owned t => t == Ty.bool || t == exitStatusTy || (SiteTypes.read src).sharedFree t
  | _ => false

/-- Whether a step is a field's or one element's. -/
def isPlain : StepR String → Bool
  | .field _ => true
  | .measure m => m == Layout.len
  | .index t _ => (siteRangeKind t).isSome
  | _ => false

/-- Whether a step selects a field, an element or a range of an array or run. -/
def isKept : StepR String → Bool
  | .range t _ _ => (siteRangeKind t).isSome
  | s => isPlain s

/-- Whether an entry of an effect row names a path at or above the steps
`steps` below the reference parameter `x`. A path that writes another step than
a field's names none here. -/
def EffectEntry.covers (src : Source) (e : EffectEntry) (x : String) (steps : List (StepR String)) : Bool :=
  let field := fun (s : Tree) =>
    match s.kids with
    | [.leaf _, .leaf y] => (fieldIndex src y.text).map fun i => (StepR.field i : StepR String)
    | _ => none
  e.param == x && (e.steps.mapM field).any fun above => above.isPrefixOf steps

/-- Whether the function two places are of keeps them apart by its effect row:
they are below two of its reference parameters, and the row names a path at or
above each, one of them by a write. Every caller has then proved the two paths
disjoint [OWN-7, EFF-5]. A current target names no such path. -/
def rowSeparates (src : Source) (p q : SitePlace) : Bool :=
  p.current.isNone && q.current.isNone && p.place.steps.all isKept && q.place.steps.all isKept &&
    match p.place.root, q.place.root, src.fnDecl? p.fn with
    | .refParam x, .refParam y, some d =>
      let names := fun (written : Bool) (z : String) (r : SitePlace) =>
        (rowEntries d).any fun e => (e.writes || !written) && e.covers src z r.place.steps
      p.fn == q.fn && x != y && ((names true x p && names false y q) || (names false x p && names true y q))
    | _, _, _ => false

/-- Whether a step selects a run of elements. -/
def selectsRun : StepR String → Bool
  | .range .. => true
  | _ => false

namespace MemberCtx

variable (c : MemberCtx)

/-- A place that a reference variable refers to inside the member, as the member's
launch names its offsets. One that a formation captured is the one the last of
its holders declared outside the member keeps, or, of a reference the member
forms itself, one of its own. The member finds no target at the header of a
loop of its own (#2209). -/
def fromOutside (q : TargetPlace) : Option TargetPlace :=
  let own := fun (loop : SPos) => c.member.region.isPrefixOf loop
  if (q.offsets.any fun o => match o with | .header loop .. => own loop | _ => false) ||
      q.current.any (fun t => own t.loop) then none
  else some q

/-- Outside references use exactly the table followed by the execution.
An inside copy needs the last holder that was present at launch. -/
def targetsAt (n : FlowNode) (r : String) : List (Option TargetPlace) :=
  let w := if c.inner.contains r then c.innerFlow.get else c.flow
  w.targetsAt n r

/-- The places a `place` node at a position may name: one, or, through a
reference variable, one for each target the variable may have there
(`MemberCtx.targetsAt`), none standing for one this reading does not resolve. What
a `match` or an atomic statement binds has none (#2208). -/
def placesAt (p : SPos) (t : Tree) (entry : Bool := c.toFnReads.entryOffsets p) : List (Option ResolvedPlace) :=
  match through? c.f p t with
  | some r => (c.targetsAt (p, 0) r).map fun q => c.readFrom p t (q.bind c.fromOutside) entry
  | none => [c.readFrom p t none entry]

/-- Reduction needs one definite path, with each index known literally or
read by the member. Ordinary accesses keep every alternative, including
unresolved ones. A current target or an offset captured outside the member
does not identify the same element at the read and the write here. -/
def uniquePlace : List (Option ResolvedPlace) → Option ResolvedPlace
  | [some q] =>
    if q.current.isNone && !q.place.steps.any selectsRun &&
        q.offsets.all (fun o => match o with | .lit _ | .value .. => true | _ => false) then some q
    else none
  | _ => none

def placeAt (p : SPos) (t : Tree) : Option ResolvedPlace := uniquePlace (c.placesAt p t)

/-- A resolved place as a view names it, for an access of the statement at a
position. -/
def name (p : SPos) (q : ResolvedPlace) : SitePlace :=
  { toTargetPlace := q.toTargetPlace, fn := c.f.name, path := c.pathAt p, depth := c.outer.length,
    here := p, mayHold := !q.ty.any (handleFree c.src), withheld := c.withheld }

/-- An access stays ordinary only if every possible selection is outside
every region. Prefixes and unclassified offsets still meet the cell. -/
def outside (s : CellShape) (q : ResolvedPlace) : Bool :=
  s.keys.isSome && s.covers q.shape && (keyBounds c.bound s.steps q.offsets).any s.excludesKeys

/-- The number of the cell a place may lie in, or hold a place of, if any. -/
def cellOf (q : ResolvedPlace) : Option Nat :=
  c.cells.findIdx? fun s => s.meets q.shape && !c.outside s q

def selected (s : CellShape) (q : ResolvedPlace) : Bool :=
  s.keys.isNone || (keyBounds c.bound s.steps q.offsets).any s.containsKeys

/-- The number of the cell a place is one of the places of, if any. -/
def partOf (q : ResolvedPlace) : Option Nat :=
  (c.cellOf q).filter fun i => (c.cells[i]?).any fun s => s.covers q.shape && c.selected s q

/-- The cell a place is one of the places of, or holds each place of below steps
of these forms, by its number, with those steps, if any. -/
def holdsCell (q : ResolvedPlace) : Option (Nat × List CellStep) :=
  (c.cellOf q).bind fun i => (c.cells[i]?).bind fun s =>
    if c.selected s q && q.shape.steps.length ≤ s.steps.length &&
        ({ s with steps := s.steps.take q.shape.steps.length } : CellShape).covers q.shape then
      some (i, s.steps.drop q.shape.steps.length)
    else none

/-- An access of use `u` as one of cell `i` that does not accumulate it. -/
def otherUse (i : Nat) (u : Use) : Use := if u.writes then .markWrite i "" false else .cellRead i false

/-- Whether a place's cell has no step below its root, so that each access of it
is told of the root whole. -/
def ofWhole (q : ResolvedPlace) : Bool := ((c.cellOf q).bind (c.cells[·]?)).any (·.steps.isEmpty)

/-- An access of a resolved place, the member's own where its root is a
binding declared inside the member. One of a cell is told as an access that
does not accumulate it, at the place it names. -/
def access (p : SPos) (u : Use) (q : ResolvedPlace) : FootAccess SitePlace :=
  { use := ((c.cellOf q).map fun i => otherUse i u).getD u,
    place := some (if c.ofWhole q then c.name p { q with place := ⟨q.place.root, []⟩, offsets := [], current := none } else c.name p q),
    own := match q.place.root with
      | .binding r => c.inner.contains r
      | _ => false }

end MemberCtx

/-! ## Accesses -/

/-- An access whose place is not resolved, a write: it conflicts with every
access of another member [PAR-1]. -/
def unresolvedWrite : FootAccess SitePlace := { use := .write, place := none }

/-- The use a parallel-footprint entry of the access table gives: a read, or
a write, a consumption counting as one [GRAM-13, PAR-1]. -/
def footUse : AccessKind → Use
  | .read => .read
  | _ => .write

/-- An own access of a node that names no place this file resolves: its
use, and no place, so that it overlaps every place [PAR-1]. -/
def unplaced (k : AccessKind) : List (FootAccess SitePlace) := [{ use := footUse k, place := none }]

/-- The class of a callee, which selects among the rows of `call`; none for
a callee that selects no row. -/
def calleeClass? : Callee → Option CalleeClass
  | .function _ => some .function
  | .operation _ => some .operation
  | .construction _ _ => some .construction
  | .exchange => some .exchange
  | _ => none

/-- The kinds of the parallel footprint of the own accesses of the one row of
the construct table a node takes [GRAM-13]; none when it takes no row, or
more than one, or one whose parallel-footprint column differs. -/
def ownKinds (cls : CalleeClass) (n : Tree) : Option (List AccessKind) :=
  match rowsOf cls n with
  | [r] =>
    match r.footprint with
    | .fromAccesses => some (r.own.filterMap TableAccess.footprint)
    | .differs _ => none
  | _ => none

/-- The accesses of a node's own footprint, each as `give` makes it from its
kind; an unresolved write when the node's row gives no footprint. -/
def kindsAt (ks : Option (List AccessKind)) (give : AccessKind → List (FootAccess SitePlace)) :
    List (FootAccess SitePlace) :=
  match ks with
  | some ks => ks.flatMap give
  | none => [unresolvedWrite]

/-- The named arguments of a call of function `g`, each by the parameter it
is passed to. -/
def namedArgs (g : SourceFn) (kids : List Tree) : List (String × Tree) :=
  ((callArgs kids).zip g.params).map fun ((n, a), p) => (n.getD p, a)

/-- Whether a node writes what its form proves and nothing that runs: it is
erased before lowering. -/
def isProofNode (p : String) : Bool :=
  ["invariant_stmt", "header_invariant", "apart_clause", "proof_use"].contains p

/-- Whether a child of a node of production `p` is a statement of a block, or
the conditional in the else position of a chain, which is a block of its own:
each has a position of its own. -/
def isNested (p : String) (k : Tree) : Bool :=
  k.prod == "stmt" || ((p == "if_stmt" || p == "value_if") && (k.prod == "if_stmt" || k.prod == "value_if"))

namespace MemberCtx

variable (c : MemberCtx)

/-- The statement at a position. -/
def stmt? (p : SPos) : Option Tree := (stmtAt c.f.body p).map (·.stmt)

/-- The nodes of each of the member's statements of its own, each with the
statement's position. -/
def nodes : List (SPos × Tree) := c.member.statementNodes c.f

/-- Only a declaration with a single initializer can discharge the borrow
at its formation. Deliveries and rebindings keep the ordinary read. -/
def formedFrom (r : String) : Option (SPos × Tree) :=
  (fnPositions c.f).findSome? fun p =>
    if !(declaredBy c.f p).contains r then none
    else (c.formsAt p).bind fun (_, t) => t.map (p, ·)

/-- The binding a `pbase` node at a position names. -/
def baseAt (p : SPos) : Tree → Option String
  | .node "pbase" [.leaf x] => List.lookup x.text (scopeAt c.f p)
  | _ => none

/-- The bindings the member borrows, whole or a part, but for those it only
goes through. -/
def borrows : List String :=
  c.nodes.filterMap fun
    | (p, .node "borrow_expr" [_, .node "place" (b :: rest)]) => if rest.head?.any isReferentStep then none else c.baseAt p b
    | _ => none

/-- The bindings the member's assignments write whole. -/
def assigns : List String :=
  c.nodes.filterMap fun
    | (p, .node "set_stmt" (_ :: .node "place" [b] :: _)) => c.baseAt p b
    | _ => none

/-- The number of times the member names the reference `r` in a use that is
told by itself: to go through it, or as an argument of a call of a function of
the source, whose effect row says what is reached. -/
def toldUses (r : String) : Nat :=
  (c.nodes.map fun (p, n) =>
    match n with
    | .node "place" (b :: s :: _) => if isReferentStep s && c.baseAt p b == some r then 1 else 0
    | .node "call" ck =>
      match resolveCall c.prm c.src n with
      | .function _ => ((callArgs ck).filter fun (_, a) =>
        match a.kids with
        | [.node "place" [b]] => c.baseAt p b == some r
        | _ => false).length
      | _ => 0
    | _ => 0).sum

/-- Whether everything done through a reference the member forms is told where
it is done, so that forming it reads nothing of what it leads to: each use of
the reference is told by itself, and none of the offsets of the place it leads
to is given another value in the member, so that they select the same place where
they are written again. -/
def followed (r : String) : Bool :=
  c.inner.contains r && !rebindsRoot c.f (fnPositions c.f) r &&
    (((c.formedFrom r).bind fun (q, t) => c.placeAt q t).any fun z =>
      z.offsets.all fun o => !o.isOf (c.assigns ++ c.borrows)) &&
    (c.nodes.filter fun (p, n) => c.baseAt p n == some r).length == c.toldUses r

/-- Whether the statement at a position forms a reference that is followed. -/
def formsFollowed (p : SPos) : Bool :=
  (declaredBy c.f p).any fun r => (c.formedFrom r).any (·.1 == p) && c.followed r

/-- An access of use `u` of the place a `place` node names. A place this
file does not resolve has no place, and the evaluation of its steps, which
may read, adds a read with no place. -/
def placeAccess (p : SPos) (entry : Bool) (u : Use) (t : Tree) : List (FootAccess SitePlace) :=
  (c.placesAt p t entry).flatMap fun
    | some q => [c.access p u q]
    | none => [{ use := u, place := none }, { use := .read, place := none }]

/-- The variable a place is reached through, a place of its own that each use
of its name reads [PAR-1]. -/
def throughRead (p : SPos) (t : Tree) : List (FootAccess SitePlace) :=
  match t.kids with
  | .node "pbase" [.leaf x] :: s :: _ =>
    if isReferentStep s then
      match List.lookup x.text (scopeAt c.f p) with
      | some r => [c.access p .read { place := ⟨.binding r, []⟩, ty := c.tys.lookup r }]
      | none => [{ use := .read, place := none }]
    else []
  | _ => []

/-- What the evaluation of a borrowed place reads besides its offsets: the
variable it goes through [GRAM-13], and a read with no place for one this file
does not resolve. A borrow of a cell counts as a read of it where what the
reference reaches is not followed; one that a call passes on directly is not
asked for here (`evaluatedKids`). -/
def borrowAccess (p : SPos) (entry : Bool) (t : Tree) : List (FootAccess SitePlace) :=
  (c.placesAt p t entry).flatMap fun
    | some q => if (c.cellOf q).isSome && !c.formsFollowed p then [c.access p .read q] else []
    | none => [{ use := .read, place := none }]

/-- The places an argument atom may refer to: the one it borrows, or those the
reference it names may. -/
def referredPlaces (p : SPos) (entry : Bool) (a : Tree) : List (Option ResolvedPlace) :=
  match a.kids with
  | [.node "borrow_expr" [_, t]] => c.placesAt p t entry
  | [.node "place" [.node "pbase" [.leaf x]]] => c.placesAt p (referentPlaceOf x) entry
  | _ => [none]

def referredPlace (p : SPos) (entry : Bool) (a : Tree) : Option ResolvedPlace :=
  uniquePlace (c.referredPlaces p entry a)

/-- Whether an argument passes a cell on: it borrows a place of one or a whole
that holds each of them, or it is a reference parameter that leads to such a
place or a reference the member formed of one, whose uses are all told
(`followed`). -/
def passes (p : SPos) (entry : Bool) (a : Tree) : Bool :=
  ((c.referredPlace p entry a).bind c.holdsCell).isSome &&
    match a.kids with
    | [.node "borrow_expr" _] => true
    | [.node "place" [b]] => (c.baseAt p b).any fun r => c.f.refParams.contains r || c.followed r
    | _ => false

/-- A place's offsets, as a tree of its steps alone. -/
def stepsOf (t : Tree) : Tree := .node "steps" (t.kids.drop 1)

/-- What an argument that passes a cell on evaluates: the offsets of the place
it borrows. -/
def passedSteps (a : Tree) : Tree :=
  match a.kids with
  | [.node "borrow_expr" [_, t]] => stepsOf t
  | _ => .node "steps" []

/-- The parts of a call of a function of the source that are evaluated for a
value: all but the arguments that pass a cell on, of which the callee's row
tells what is reached [EFF-5], since a function returns no reference
[REF-3]; of those, the offsets. -/
def evaluatedKids (p : SPos) (entry : Bool) (kids : List Tree) : List Tree :=
  kids.map fun
    | .node "fieldinit_list" fs => .node "fieldinit_list" (fs.map fun
      | .node f [x, y, a] => .node f [x, y, if c.passes p entry a then passedSteps a else a]
      | k => k)
    | k => k

/-- The variables through which a call's arguments that pass a cell on name
it. -/
def passedThrough (p : SPos) (entry : Bool) (args : List (String × Tree)) : List (FootAccess SitePlace) :=
  args.flatMap fun (_, a) =>
    match a.kids with
    | [.node "borrow_expr" [_, t]] => if c.passes p entry a then c.throughRead p t else []
    | _ => []

/-- The places a call accumulates below the argument it receives. An
index computed by the callee takes a symbol beyond the caller's offsets:
`SiteValue` allows it any value. Literal subscripts are fixed. The argument
itself is retained for the overlap judgment of the declared row. -/
def projectArgument (q : SitePlace) (steps : List CellStep) : SitePlace :=
  let literals := steps.filterMap fun
    | .at n => some n
    | _ => none
  let path : List (StepR String) := steps.zipIdx.map fun (step, i) =>
    match step with
    | .field f => StepR.field f
    | .length => .measure Layout.len
    | .at n => .index arrayCell (.at (q.offsets.length + literals.idxOf n))
    | .any => .index arrayCell (.at (q.offsets.length + literals.length + i))
  { q with
    place := ⟨q.place.root, q.place.steps ++ path⟩
    offsets := q.offsets ++ literals.map SiteOffset.lit
    argument := some (q.place, q.offsets) }

/-- Mark the write with the part of the parameter it accumulates [PAR-4].
When the argument is itself the cell the call needs no projection. -/
def callAccess (p : SPos) (u : Use) (q : ResolvedPlace) (i : Nat) (g : String) (x : ParamPart) : FootAccess SitePlace :=
  let a := c.access p u q
  { a with
    use := .callWrite i g x
    place := if c.ofWhole q || x.steps.isEmpty then a.place else a.place.map (projectArgument · x.steps) }

/-- The callee's effect row with each entry's reference parameter replaced by
each place its actual may refer to [EFF-5]; an entry whose actual refers to no
resolved place, or whose path selects below the parameter, has no place. A
write of a cell the call passes on is one the callee's body makes, which says
whether it accumulates what lies below the parameter by the same steps
(`bodyUses`). -/
def calleeRow (p : SPos) (entry : Bool) (name : String) (args : List (String × Tree)) : List (FootAccess SitePlace) :=
  match c.src.fnDecl? name with
  | none => [unresolvedWrite]
  | some d =>
    (rowEntries d).flatMap fun e =>
      let u : Use := if e.writes then .write else .read
      let places := if e.below then [none] else ((args.lookup e.param).map (c.referredPlaces p entry)).getD [none]
      places.map fun
        | some q =>
          match c.cellOf q with
          | some i =>
            if e.writes && (args.lookup e.param).any (c.passes p entry) then
              c.callAccess p u q i name ⟨e.param, ((c.holdsCell q).map (·.2)).getD []⟩
            else c.access p u q
          | none => c.access p u q
        | none => { use := u, place := none }

-- spec PAR-1 6fac68b2e90805a0
/-- The reads of the key sets on which the references passed to a call's
reference parameters depend [PRE-1]: none for a reference to a resolved place,
which selects no entry of a map, and for any other argument a read with
no place. -/
def dependencyReads (p : SPos) (entry : Bool) (g : SourceFn) (args : List (String × Tree)) : List (FootAccess SitePlace) :=
  (args.filter fun (x, a) => g.refParams.contains x && (c.referredPlaces p entry a).any (·.isNone)).map
    fun _ => { use := .read, place := none }

/-- The write of each binding the statement at a position declares. -/
def declares (p : SPos) (k : AccessKind) : List (FootAccess SitePlace) :=
  match declaredBy c.f p with
  | [] => unplaced k
  | rs => rs.map fun r =>
    { c.access p (footUse k) { place := ⟨.binding r, []⟩, ty := c.tys.lookup r } with
      defines := !c.inner.contains r }

/-- The accesses of the nodes of a statement's tree that no statement it nests
holds, through the construct table's parallel-footprint column [GRAM-13,
PAR-1]. An `atom` is a literal, a `move` of a place, a borrow or a place: each
takes its own row, a place's row only as the atom's last alternative, and the
place a `move` consumes or a borrow names adds no row of its own; its offsets,
and the variable it is reached through, are read. A `move` out of a part is an
access of the whole owner [WIN-3], which this file does not resolve. An
assignment's own access is of its target, and a binding statement's of what it
declares (`declares`). A call takes the row its callee's class selects and,
when it calls a function of the source, that function's effect row at its
actuals [EFF-5] and the reads of the key sets its reference arguments depend on
(`dependencyReads`). A call of a function with no source body gives a write with
no place, though its declared row names what it writes (#2166). Any other node
takes its own row's accesses, which have no place (`unplaced`), and its
children's; a node whose row gives no footprint gives a write with no place. `fuel` bounds the depth.

`entry` says no call can have changed a binding since statement entry.
Arguments are atoms, evaluated before the callee runs [GRAM-5, GRAM-13].
An assignment selects its target after its right side [SET-1], and a return
list evaluates its expressions in order (`listRow`), so only through the first
possibly effectful call can those expressions use entry offsets. -/
def treeAccesses (p : SPos) : Nat → Bool → Tree → List (FootAccess SitePlace)
  | 0, _, _ => [unresolvedWrite]
  | _ + 1, _, .leaf _ => []
  | fuel + 1, entry, .node prod kids =>
    let n := Tree.node prod kids
    let visit := fun (before : Bool) (ks : List Tree) =>
      ks.flatMap fun k => if isNested prod k then [] else treeAccesses p fuel before k
    let evaluated := fun (before : Bool) (t : Tree) => c.throughRead p t ++ visit before t.kids
    if isProofNode prod then []
    else if prod == "atom" then
      match kids with
      | [.leaf _] => kindsAt (ownKinds .function n) unplaced
      | [.leaf _, t] =>
        kindsAt (ownKinds .function n) (fun k =>
            if t.kids.length == 1 then c.placeAccess p entry (footUse k) t else unplaced k) ++
          evaluated entry t
      | [.node "borrow_expr" [b, t]] =>
        kindsAt (ownKinds .function (.node "borrow_expr" [b, t])) unplaced ++ c.borrowAccess p entry t ++ evaluated entry t
      | [t] =>
        if t.prod == "place" then
          kindsAt (ownKinds .function t) (fun k => c.placeAccess p entry (footUse k) t) ++ evaluated entry t
        else [unresolvedWrite]
      | _ => [unresolvedWrite]
    else if prod == "call" then
      let callee := resolveCall c.prm c.src n
      let own := match calleeClass? callee with
        | some cls => kindsAt (ownKinds cls n) unplaced
        | none => [unresolvedWrite]
      let row := match callee with
        | .function name =>
          match c.src.fn? name with
          | some g => c.calleeRow p entry name (namedArgs g kids) ++ c.dependencyReads p entry g (namedArgs g kids) ++
              c.passedThrough p entry (namedArgs g kids)
          | none => [unresolvedWrite]
        | _ => []
      let evaluated := match callee with
        | .function _ => c.evaluatedKids p entry kids
        | _ => kids
      own ++ row ++ visit entry evaluated
    else if prod == "set_stmt" then
      match kids with
      | s :: t :: rest =>
        let target := entry && !callsOut c.prm c.src n
        kindsAt (ownKinds .function (.node prod (s :: t :: rest))) (fun k => c.placeAccess p target (footUse k) t) ++
          evaluated target t ++ visit entry rest
      | _ => [unresolvedWrite]
    else if prod == "ordinary_let_rhs" then kindsAt (ownKinds .function n) (c.declares p) ++ visit entry kids
    else if prod == "value_if" then c.declares p .write ++ visit entry kids
    else if prod == "if_stmt" || prod == "for_stmt" then visit entry kids
    else
      let children :=
        if prod == "return_stmt" then
          let cut := kids.findIdx (callsOut c.prm c.src) + 1
          visit entry (kids.take cut) ++ visit false (kids.drop cut)
        else visit entry kids
      match formOf n with
      | none => children
      | some _ => kindsAt (ownKinds .function n) unplaced ++ children

/-- The accesses of the statement at a position, those of the statements it
nests apart, each access of a cell told as one that does not accumulate it but a
write a callee's body makes. -/
def plainAccesses (p : SPos) (s : Tree) : List (FootAccess SitePlace) :=
  c.treeAccesses p ((s.tokens.length + 1) * 128) true s

/-! ## What a member's temporaries hold of a cell

The judgment asks whether a value read from a cell reaches only the member's
accumulating writes, as their old value [PAR-4]. So for each cell this file
follows, along the member's control flow, what each of the member's own
temporaries holds of it (`CellValue`), by one forward pass that a check on every
control edge confirms (`holdsAlong`). What a statement does with such a value is
then read at that statement alone. -/

/-- The bindings a tree's nodes name where they run, by their names on the
machine: a proof form's names are erased. -/
def namedIn (p : SPos) (t : Tree) : List String :=
  (ownBases t true).filterMap fun x => List.lookup x (scopeAt c.f p)

/-- The parts of an expression of the statement at a position that are evaluated
for a value: all of it, but for what a call passes a cell on by and for the place
a followed reference is formed of, of which only the offsets are. -/
def evaluated (p : SPos) (e : Tree) : List Tree :=
  match e with
  | .node "expr" [.node "call" ck] =>
    match resolveCall c.prm c.src (.node "call" ck) with
    | .function _ => c.evaluatedKids p true ck
    | _ => [e]
  | .node "expr" [.node "atom" [.node "borrow_expr" [_, t]]] => if c.formsFollowed p then [stepsOf t] else [e]
  | _ => [e]

/-- The type of the cell numbered `i`. -/
def cellType (i : Nat) : Option CellTy := (c.cells[i]?).bind (·.ty)

/-- What a resolved place holds of cell `i`; none where that is not known, as of
a whole that holds the cell, or of a place that a value of the cell selects. -/
def heldBy (i : Nat) (σ : HeldState) (q : ResolvedPlace) : Option CellValue :=
  if q.offsets.any (·.isOf (σ.map (·.1))) then none
  else if c.partOf q == some i then some (.old q.offsets)
  else
    match q.place with
    | ⟨.binding x, []⟩ => some (σ.held x)
    | _ => none

/-- What an atom that reads a place reads of cell `i`; none for any other
atom. -/
def atomHolds (i : Nat) (σ : HeldState) (p : SPos) (a : Tree) : Option CellValue :=
  match a.kids with
  | [.node "place" ks] => (c.placeAt p (.node "place" ks)).bind (c.heldBy i σ)
  | _ => none

/-- Every possible target must be resolved and independent. A reference
may also lead to a temporary holding a value of this cell. -/
def independent (i : Nat) (σ : HeldState) (places : List (Option ResolvedPlace)) : Bool :=
  !places.isEmpty && places.all fun target => target.any fun q =>
    !(c.cells[i]?).any (fun s => s.meets q.shape && !c.outside s q) &&
      match q.place with
      | ⟨.binding x, []⟩ => σ.held x == .clean
      | _ => true

/-- Whether something in the trees `ts` names a binding that holds something of
cell `i`, or a place that may reach the cell, as one that is not resolved
may. -/
def touched (i : Nat) (σ : HeldState) (p : SPos) (ts : List Tree) : Bool :=
  ts.any fun t => (c.namedIn p t).any (fun x => σ.held x != .clean) ||
    (ownNodes true ((t.tokens.length + 1) * 128) t).any fun n =>
      n.prod == "place" && !c.independent i σ (c.placesAt p n true)

/-- An expression that is a row with an accumulation identity over the present
value of a cell's place and an operand that names nothing of the cell: the atom
that reads the value, whether it comes first, the operand, and the offsets of the
place. -/
structure RowOver where
  row : String
  how : CellBy
  left : Bool
  value : Tree
  operand : Tree
  at_ : List SiteOffset

/-- The row over the present value of cell `i` that an expression is, if it is
one, where the temporaries hold `σ`. -/
def rowOver? (i : Nat) (σ : HeldState) (p : SPos) (e : Tree) : Option RowOver :=
  (binaryRow? c.prm c.src e).bind fun (row, a, b) =>
    match OpFamily.ofSpelling? row, c.cellType i with
    | some (.op o), some t =>
      let over := fun (value operand : Tree) =>
        match c.atomHolds i σ p value with
        | some (.old at_) => if c.touched i σ p [operand] then none else some at_
        | _ => none
      if (CellBy.op o t).family?.isNone then none
      else
        match over a b, over b a with
        | some at_, _ => some { row, how := .op o t, left := true, value := a, operand := b, at_ }
        | none, some at_ => some { row, how := .op o t, left := false, value := b, operand := a, at_ }
        | none, none => none
    | _, _ => none

/-- What the value of an expression is of cell `i`, where the temporaries hold
`σ`: clean where it names nothing of the cell, what a place holds, or the
result of a row with an accumulation identity over the present value and an
operand that names nothing of the cell, in either order. None for any other
use. -/
def valueAt (i : Nat) (σ : HeldState) (p : SPos) (e : Tree) : Option CellValue :=
  if !c.touched i σ p (c.evaluated p e) then some .clean
  else
    match e.kids with
    | [.node "atom" ks] => c.atomHolds i σ p (.node "atom" ks)
    | _ => (c.rowOver? i σ p e).map fun over => .result over.how over.at_

/-- The place a statement gives the value of an expression, an assignment its
target and a `let` its binding, and the expression. -/
def assigned? (p : SPos) (n : Tree) : Option (ResolvedPlace × Tree) :=
  match n with
  | .node "set_stmt" (.leaf _ :: t :: rest) =>
    (rest.find? (·.prod == "expr")).bind fun e => (c.placeAt p t).map (·, e)
  | .node "let_stmt" [.leaf _, .leaf _, .leaf _, .node "ordinary_let_rhs" [e, .leaf _]] =>
    match declaredBy c.f p with
    | [r] => if e.prod == "expr" then some ({ place := ⟨.binding r, []⟩, ty := c.tys.lookup r }, e) else none
    | _ => none
  | _ => none

/-- The temporary whose value is followed that a place is, if it is one. -/
def keptAt (q : ResolvedPlace) : Option String :=
  match q.place with
  | ⟨.binding x, []⟩ => if c.kept.contains x then some x else none
  | _ => none

/-- The bindings the statement at a position may give another value: the one it
assigns whole, those it declares, those its blocks bind as control enters them,
as a counted loop's binder at each of its steps, and those the member borrows,
which any write through a reference may change. -/
def changes (p : SPos) : List String :=
  (match (c.stmt? p).bind (c.assigned? p) with
    | some ({ place := ⟨.binding x, []⟩, .. }, _) => [x]
    | _ => []) ++ declaredBy c.f p ++
  ((stmtAt c.f.body p).toList.flatMap fun s => (List.range (blocksOf s).length).flatMap fun k =>
    (bindsIn s k).map (binderName · (p ++ [k]))) ++ c.lent

/-- Whether a statement writes cell `i`, itself or by a call. -/
def writesCell (i : Nat) (p : SPos) : Bool :=
  (c.stmt? p).any fun s => (c.plainAccesses p s).any fun a => a.use.writes && a.use.cell? == some i

/-- Writes in the family, including the full declared target of calls. -/
def cellWrites (i : Nat) (p : SPos) : List (FootAccess SitePlace) :=
  ((c.stmt? p).toList.flatMap (c.plainAccesses p)).filter fun a =>
    a.use.writes && a.use.cell? == some i

/-- A saved value survives an intervening write only when the selected
elements are apart on at least one axis. Use the offsets of the read where
it occurred. -/
def survivesWrites (i : Nat) (writes : List (FootAccess SitePlace)) (v : CellValue) : Bool :=
  (c.cells[i]?).any fun s =>
    (keyBounds c.bound s.steps v.offsets).any fun old =>
      !writes.isEmpty && writes.all fun a => a.place.any fun q =>
        q.argument.isNone && s.covers q.shape &&
        (keyBounds c.bound s.steps q.offsets).any (KeyRegion.apart old)

def afterWrites (i : Nat) (p : SPos) (σ : HeldState) : HeldState :=
  if σ.isEmpty then σ else
  let writes := c.cellWrites i p
  σ.map fun (x, v) => (x, if c.survivesWrites i writes v then v else .varied)

/-- At the actual offsets covered by the read and write bounds, no write
that preserves the temporary can select the key of the saved value. -/
theorem survivingKeysDiffer {i : Nat} {writes : List (FootAccess SitePlace)} {v : CellValue}
    {a : FootAccess SitePlace} {q : SitePlace} {s : CellShape} {old new : KeyRegion} {k l : Path}
    (safe : c.survivesWrites i writes v = true) (mem : a ∈ writes) (place : a.place = some q)
    (cell : c.cells[i]? = some s)
    (readAt : keyBounds c.bound s.steps v.offsets = some old)
    (writeAt : keyBounds c.bound s.steps q.offsets = some new)
    (readKey : KeyRegion.admits old k = true) (writeKey : KeyRegion.admits new l = true) : k ≠ l := by
  simp only [survivesWrites, cell, Option.any_some, readAt, Bool.and_eq_true] at safe
  have h := List.all_eq_true.mp safe.2 a mem
  simp only [place, Option.any_some, writeAt, Bool.and_eq_true] at h
  intro eq
  subst l
  have miss := KeyRegion.excluded h.2 writeKey
  rw [readKey] at miss
  cases miss

/-- A declaration replaces the previous binding. The assigned value was
evaluated before the write. An offset given a new value still invalidates
the saved value even when the written element is apart. -/
def after (i : Nat) (written : Bool) (p : SPos) (σ : HeldState) : HeldState :=
  let rest : HeldState := (if written then c.afterWrites i p σ else σ).filter fun x => !(declaredBy c.f p).contains x.1
  let given : HeldState := match (c.stmt? p).bind (c.assigned? p) with
    | some (q, e) => match c.keptAt q with
      | some x => rest.put x ((c.valueAt i σ p e).getD .varied)
      | none => rest
    | none => rest
  given.moved (c.changes p)

/-- Where control may go from the statement at a position, by the edges of the
construct table [GRAM-13]: into each of its blocks, and past it where it may
run none; a break past its loop, a continue back to its loop, and a delivery
past its initializer. -/
def goesTo (p : SPos) : List (Option (SPos × Nat)) :=
  match c.stmt? p with
  | none => []
  | some s =>
    let blocks := (blocksOf s).length
    if s.prod == "return_stmt" then []
    else if s.prod == "break_stmt" then [(enclosingLoop c.f.body p (labelOf s.kids)).bind (following c.f.body)]
    else if s.prod == "continue_stmt" then
      [(enclosingLoop c.f.body p (labelOf s.kids)).bind fun q =>
        if (c.stmt? q).any (·.prod == "loop_stmt") then enter c.f.body q 0 else some (q, 3)]
    else if s.prod == "give_stmt" then [(enclosingInit c.f.body p).bind fun q => following c.f.body q.1]
    else (List.range blocks).map (enter c.f.body p) ++
      if s.prod == "loop_stmt" || 2 ≤ blocks then [] else [following c.f.body p]

/-- The statement of the member that control reaches at a point: none outside
the member, and `some none` at a point this pass does not follow, where a
starting call is joined or an atomic statement ends. -/
def reaches (t : Option (SPos × Nat)) : Option (Option SPos) :=
  t.bind fun (q, phase) =>
    if !c.member.region.isPrefixOf q then none
    else if phase == 0 then some (some q)
    else if (phase == 3 && (c.stmt? q).any (·.prod == "for_stmt")) ||
        (phase == emptyBodyPhase && (c.stmt? q).any (·.prod == "loop_stmt")) then some (some q)
    else some none

/-- Where the member begins. -/
def entry : Option (SPos × Nat) :=
  match c.member with
  | .iteration l => enter c.f.body l 0
  | .statement _ [] => resumeAt c.f.body 8 [] 0
  | .statement _ here => some (here, 0)

/-- The states after one more pass over the member's statements in order, each
statement's state met with what the statements before it on an edge leave. -/
def holdsOnce (i : Nat) (written : List SPos) (states : HeldStates) : HeldStates :=
  (c.member.positions c.f).foldl (init := states) fun states p =>
    match states.lookup p with
    | none => states
    | some σ =>
      let τ := c.after i (written.contains p) p σ
      ((c.goesTo p).filterMap c.reaches).foldl (init := states) fun states q =>
        match q with
        | none => states
        | some q =>
          (q, match states.lookup q with
            | some ρ => HeldState.meet ρ τ
            | none => τ) :: states.filter (·.1 != q)

/-- `holdsOnce` until nothing changes. A temporary's state changes at most
once, to varied, so `fuel` of one pass for each and each statement is enough;
nothing rests on that, since `holdsAlong` checks the result. -/
def holdsFrom (i : Nat) (written : List SPos) : Nat → HeldStates → HeldStates
  | 0, states => states
  | fuel + 1, states =>
    let next := c.holdsOnce i written states
    if next.all fun (p, σ) => states.lookup p == some σ then states else holdsFrom i written fuel next

/-- Whether the states hold along the member's control flow: where it begins
nothing is held, and each edge from a statement with a state arrives at one whose
state claims no more than what the first leaves. -/
def holdsAlong (i : Nat) (states : HeldStates) : Bool :=
  let arrives := fun (t : Option (SPos × Nat)) (τ : HeldState) =>
    match c.reaches t with
    | none => true
    | some q => (q.bind fun q => states.lookup q).any fun (ρ : HeldState) => c.kept.all fun x => ρ.held x == τ.held x || ρ.held x == .varied
  arrives c.entry [] && states.all fun (p, σ) =>
    states.lookup p != some σ || (c.goesTo p).all fun t => arrives t (c.after i (c.writesCell i p) p σ)

/-- Every incoming edge must deliver the claimed value, including its
original offsets. A meet cannot reinstate a value spoiled on one edge. -/
theorem heldOnEdge {states : HeldStates} {p q : SPos} {σ ρ : HeldState} {i : Nat}
    {t : Option (SPos × Nat)} {x : String}
    (checked : c.holdsAlong i states = true) (source : (p, σ) ∈ states)
    (before : states.lookup p = some σ) (edge : t ∈ c.goesTo p)
    (target : c.reaches t = some (some q)) (afterEdge : states.lookup q = some ρ)
    (kept : x ∈ c.kept) (known : ρ.held x ≠ .varied) :
    ρ.held x = (c.after i (c.writesCell i p) p σ).held x := by
  unfold holdsAlong at checked
  have step := List.all_eq_true.mp ((Bool.and_eq_true ..).mp checked).2 (p, σ) source
  simp only [before, bne_self_eq_false, Bool.false_or] at step
  have arrived := List.all_eq_true.mp step t edge
  simp only [target, Option.bind_some, afterEdge, Option.any_some] at arrived
  have result := List.all_eq_true.mp arrived x kept
  simpa [beq_iff_eq, known] using result

/-- What the member's temporaries hold of cell `i` at each of its statements
that control reaches; none where that does not hold along every edge. A member
with no temporary has one state everywhere. -/
def heldOf (i : Nat) : Option HeldStates :=
  let positions := c.member.positions c.f
  if c.kept.isEmpty then some (positions.map (·, []))
  else
    let written := positions.filter (c.writesCell i)
    let start : HeldStates := match c.reaches c.entry with
      | some (some q) => [(q, [])]
      | _ => []
    let states := c.holdsFrom i written (positions.length * (c.kept.length + 1) + 1) start
    if c.holdsAlong i states then some states else none

/-- The temporaries whose values are followed: the bindings of an integer type
or of `Bool` that a `let` inside the member declares and nothing in it borrows,
since a reference could read one later. -/
def temporaries : List String :=
  let positions := c.member.positions c.f
  let borrowed := positions.flatMap fun p =>
    match c.stmt? p with
    | none => []
    | some s => s.own.flatMap fun
      | .node "borrow_expr" [_, t] => c.namedIn p t
      | _ => []
  ((positions.filter (· != c.member.region)).flatMap (declaredBy c.f)).filter fun x =>
    ((c.tys.lookup x).bind cellTy?).isSome && !borrowed.contains x

/-- The reading with these cells, their temporaries followed. -/
def withCells (cells : List CellShape) : MemberCtx :=
  let c := { c with cells, lent := if cells.isEmpty then [] else c.borrows,
                    kept := if cells.isEmpty then [] else c.temporaries, held := [] }
  { c with held := (List.range cells.length).map c.heldOf }

/-- The reading of a member of a site, whose members may accumulate `cells`. -/
def of (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (m : SoloMember)
    (cells : List CellShape := []) (within : List (List SoloMember) := []) (withheld : Withheld := {}) : MemberCtx :=
  let fn := FnReads.of prm src f
  let c := { fn with inner := declaredInside m f }
  withCells { toFnReads := c, outer, within, withheld, member := m, flow := .of fn,
              innerFlow := .mk fun _ => .of c, bound := siteBounds prm src f (outer ++ [m]) withheld } cells

/-- Follow the parameter projection in the same instantiated field order
as the member's ordinary accesses. Both array forms have reduction keys. -/
def siteTyBelow (src : Source) : MT → List CellStep → Option MT
  | t, [] => some t
  | .owned u, .field i :: rest =>
    (((SiteTypes.read src).cellsOf.cells.fields u)[i]?).bind fun v => siteTyBelow src (.owned v) rest
  | _, .field _ :: _ | _, .length :: _ => none
  | t, _ :: rest => (siteElement? t).bind fun x => siteTyBelow src (.owned x) rest

/-- The reading of a function's whole body, whose cell is the part `x` of what a
reference parameter leads to. -/
def body (prm : RowParams) (src : Source) (f : SourceFn) (x : ParamPart) : MemberCtx :=
  let c := MemberCtx.of prm src f [] (.statement [] [])
  let ty := match c.tys.lookup x.param with
    | some (.ref (.one u)) => (siteTyBelow src (.owned u) x.steps).bind cellTy?
    | _ => none
  c.withCells [{ x.shape with ty }]

/-- What the temporaries hold of cell `i` before the statement at a position;
none where that is not known. -/
def stateAt (i : Nat) (p : SPos) : Option HeldState := ((c.held[i]?).bind id).bind (·.lookup p)

/-! ## The view of a member -/

/-- What a statement does with the value of a cell [PAR-4]: `how` it
accumulates the cell, or none where it takes the present value or a result over
it into a temporary; and whether the value it gives names nothing of another
cell. -/
structure Accumulation where
  cell : Nat
  how : Option CellBy
  clean : Bool

/-- What a statement that gives a place a value does with cell `i`: accumulates
it, by a constant or by a row over the value of the same place, or takes its
value into a temporary. -/
def accumulatesCell (p : SPos) (n : Tree) (i : Nat) : Option Accumulation :=
  (c.stateAt i p).bind fun σ =>
    (c.assigned? p n).bind fun (q, e) =>
      let clean := (List.range c.cells.length).all fun j =>
        j == i || (c.stateAt j p).any fun τ => !c.touched j τ p (c.evaluated p e)
      if c.partOf q == some i then
        if n.prod != "set_stmt" then none
        else
          match constant? c.prm c.src e, c.valueAt i σ p e with
          | some v, _ => (c.cellType i).map fun _ => { cell := i, how := some (.mark v), clean }
          | none, some (.result how at_) =>
            if at_.map (·.still) == q.offsets.map (·.still) then some { cell := i, how := some how, clean } else none
          | _, _ => none
      else
        match c.keptAt q, c.valueAt i σ p e with
        | some _, some (.old _) | some _, some (.result _ _) => some { cell := i, how := none, clean }
        | _, _ => none

/-- What a statement does with the value of each of the cells. -/
def accumulates (p : SPos) (n : Tree) : List Accumulation :=
  (List.range c.cells.length).filterMap (c.accumulatesCell p n)

/-- The operands beside the present value of a cell in the statements that
accumulate it or keep a result over it. -/
def operandsAt (p : SPos) (n : Tree) : List Tree :=
  (List.range c.cells.length).filterMap fun i =>
    (c.accumulatesCell p n i).bind fun _ => (c.stateAt i p).bind fun σ =>
      (c.assigned? p n).bind fun (_, e) => (c.rowOver? i σ p e).map (·.operand)

/-- Whether a statement uses what a temporary holds of cell `i` otherwise than
[PAR-4] lets it: it names one, and neither accumulates the cell by its value nor
only keeps the value in a temporary, which may copy one that a write of the cell
has left behind. One that selects the place an assignment writes is such a use. -/
def misuses (p : SPos) (n : Tree) (i : Nat) : Bool :=
  (c.stateAt i p).any fun σ =>
    match c.assigned? p n with
    | none => (c.namedIn p n).any fun x => σ.held x != .clean
    | some (q, e) =>
      let kept := (c.keptAt q).isSome
      q.offsets.any (·.isOf (σ.map (·.1))) ||
        match c.valueAt i σ p e with
        | some .clean => false
        | some (.result _ _) => !(kept || c.partOf q == some i) || !(c.accumulatesCell p n i).any (·.clean)
        | some _ => !kept
        | none => true

/-- An access of a statement that accumulates a cell or keeps its value, told as
such: its write of the cell, and its read of the present value, which reaches
that write or that temporary alone. -/
def Accumulation.tell (x : Accumulation) (a : FootAccess SitePlace) : FootAccess SitePlace :=
  match a.use with
  | .markWrite i _ _ =>
    match x.how with
    | none => a
    | some how =>
      if i == x.cell then
        { a with use := match how with
            | .op _ _ => .opWrite i how.key true x.clean
            | .mark _ => .markWrite i how.key true }
      else a
  | .cellRead i _ => if i == x.cell then { a with use := .cellRead i true } else a
  | _ => a

/-- A read of cell `i`, whose shape is `s`, at every place of it, whose value may
reach anything. -/
def otherRead (i : Nat) (s : CellShape) : FootAccess SitePlace :=
  { use := .cellRead i false, place := some (c.name c.member.region s.whole),
    own := match s.root with
      | .binding r => c.inner.contains r
      | _ => false }

/-- The reference variables declared outside the member that it names, but for a
reference parameter no assignment rebinds, whose referent the caller passed: it
is no binding of this activation. -/
def outerRefs : List String :=
  (c.nodes.filterMap fun
    | (p, .node "pbase" [.leaf x]) => List.lookup x.text (scopeAt c.f p)
    | _ => none).filter fun r =>
      !c.inner.contains r && isReference c.f ((fnPositions c.f).length + 1) r &&
        !(c.f.refParams.contains r && !rebindsRoot c.f (fnPositions c.f) r)

/-- The accesses of the statement at a position, those of the statements it
nests apart, those of a cell told as the statement accumulates it or keeps its
value (`Accumulation.tell`), and a read of each cell whose value the statement
takes from a temporary for another use (`misuses`), which it alone tells. -/
def statementAccesses (p : SPos) : List (FootAccess SitePlace) :=
  match c.stmt? p with
  | some s =>
    (c.accumulates p s).foldl (fun l x => l.map x.tell) (c.plainAccesses p s) ++
      (c.cells.zipIdx.filter fun (_, i) => c.misuses p s i).map fun (s, i) => c.otherRead i s
  | none => [unresolvedWrite]

/-- Every access of the member's statements. -/
def accesses : List (FootAccess SitePlace) := (c.member.positions c.f).flatMap c.statementAccesses

/-- Whether the member contains a waiting step [WAIT-1]: an atomic statement, a
call of a function that waits, a starting call, or a statement inside it that
names the result of one started before the member, which joins it [WAIT-3].
The join a run's own statement makes comes before that statement, in the
starting strand (`runLength`). -/
def waits : Bool :=
  c.nodes.any (fun (_, n) =>
    n.prod == "atomic_stmt" || (n.prod == "call" && (hasLeaf n.kids "spawn" ||
      match resolveCall c.prm c.src n with
      | .function g => (c.src.fn? g).any (·.waits)
      | .external _ => (instanceAt c.prm c.f.name n).all (·.waits)
      | _ => false))) ||
    (fnPositions c.f).any fun q =>
      match (stmtAt c.f.body q).bind spawnBinding? with
      | some (x, _) => (c.member.positions c.f).any fun p =>
        p != c.member.region && (stmtAt c.f.body p).any fun s =>
          (ownBases s.stmt true).contains x && (scopeAt c.f p).lookup x == some (binderName x q)
      | none => false

def leaves : Bool := c.member.leaves c.f

end MemberCtx

/-- The tokens of each parameter and result type, without a leading `&`.
Keep even the declarations whose type cannot be read. -/
def declTypes (d : Tree) : List (List String) :=
  let typeTokens := fun (n : Tree) =>
    match (n.tokens.drop 2).map (·.text) with
    | "&" :: ts => ts
    | ts => ts
  let params : List Tree := match d.kids.find? (·.prod == "param_list") with
    | some pl => pl.kids.filter (·.prod == "param")
    | none => []
  (params ++ d.kids.filter (·.prod == "result_binding")).map typeTokens

/-- A scalar, or a fixed array whose elements are scalars, reaches no
one-word cell [TYPE-12]. An unread type gives no such assurance. -/
def boundaryFree (src : Source) (ts : List String) : Bool :=
  (secondCaseTyOf src ts).any fun t =>
    scalar t || (arrayOf? (.owned t)).any fun a => scalar a.1
where
  scalar : Ty → Bool
    | .int .. | .unit => true
    | t => t == Ty.bool

/-- The boundary nodes of a call of function `name` that part L3's
shared-access cell would judge [TYPE-12], standing in: one type node unless
every parameter and result is known to reach no one-word cell. -/
def boundaryNodesOf (src : Source) (name : String) : List BNode :=
  match src.fnDecl? name with
  | some decl =>
    if (declTypes decl).all (boundaryFree src) then [] else
      let d := SiteTypes.read src
      let safe := (d.signatures.lookup name).any fun sig =>
        (sig.params ++ sig.results).all fun (_, t) =>
          t.referent?.any fun u => d.freeOf .oneWordCell u && u.withArgs.all fun v =>
            match v with
            | .named _ _ _ fs => fs.isEmpty && d.freeOf .oneWordCell v
            | .param _ => false
            | _ => true
      if safe then [] else [.type 0]
  | none => [.type 0]

namespace MemberCtx

variable (c : MemberCtx)

/-- The boundaries of the member's calls. A function the rows carry out as an
operation is declared by the prelude or the host, and its operands and result
here hold no cell. -/
def boundaries : List BNode :=
  c.nodes.flatMap fun (_, n) =>
    if n.prod != "call" then []
    else
      match resolveCall c.prm c.src n with
      | .function g => boundaryNodesOf c.src g
      | .operation _ | .construction _ _ => []
      | _ => [.type 0]

/-- Whether the member writes nothing that owes an obligation [DER-1]: no
operation but by a row whose Domain is always [OP-17], no subscript or payload,
no proof, and no call but of such a row, a prelude Bool constructor or a
function of the source whose declaration has no requirement: a postcondition is the callee's
to prove and no obligation of the call [CALL-6]. -/
def owesNothing : Bool :=
  c.nodes.all fun (_, n) =>
    !(isProofNode n.prod || ["psuffix", "truth_apply", "propagate_let_rhs"].contains n.prod) &&
      (match n with
        | .node "infix_tail" (op :: _) => opRowTotal [] (String.join (op.tokens.map (·.text))) []
        | _ => true) &&
      (n.prod != "call" ||
        match resolveCall c.prm c.src n with
        | .function g => (c.src.fnDecl? g).any fun d =>
          !(d.kids.any fun k => k.prod == "contract_block" && hasNode k.kids "requires_clause")
        | .operation row => (callTargs n.kids).isEmpty && opRowTotal [] row []
        | .construction tag fields => boolConstruction c.src n tag fields
        | _ => false)

/-- Whether every obligation of the member is proved: it owes none, or the one
derivation derives each in the state [PAR-1] and [PAR-2] give it. An obligation
inside a site granted in the member is asked again of that site's own member,
which knows less there. -/
def proved : Bool :=
  let d := SiteTypes.read c.src
  d.ready c.f.name && ((d.signatures.isEmpty && c.owesNothing) ||
    c.member.owesNothing c.prm c.src c.f (soloCode c.prm c.src c.f (c.outer ++ [c.member])))

/-- Whether a statement of a run binds a reference variable that outlives it:
it declares one, or assigns or delivers to one declared outside, or a variable whose type is
not known. The machine takes a reference a member forms to be of its own
activation (`RowEvent.validOrigin`), so such a statement is no member here;
#2116 admits it. A reference declared inside the member is its own. -/
def bindsReference : Bool :=
  let outlives := fun (r : String) => !c.inner.contains r &&
    match c.tys.lookup r with
    | some (.owned _) => false
    | _ => true
  ((c.member.positions c.f).any fun p =>
    (declaredBy c.f p).any outlives ||
      match c.stmt? p with
      | some (.node "set_stmt" (_ :: .node "place" [.node "pbase" [.leaf x]] :: _)) =>
        ((scopeAt c.f p).lookup x.text).all outlives
      | _ => false) || (c.member.positions c.f).any fun p =>
        (c.formsAt p).any fun (r, _) => p == c.member.region || !c.inner.contains r

/-- A read of each cell, where the member may reach one unseen: through an
access with no place, through a reference variable declared outside it, or
through a run whose relative offset is not a step of a cell shape; and of
a cell whose temporaries are not followed. -/
def unseen : List (FootAccess SitePlace) :=
  if c.cells.isEmpty then []
  else if c.accesses.any (·.place.isNone) || !c.outerRefs.isEmpty ||
      c.accesses.any (fun a => a.place.any fun q =>
        q.place.steps.any selectsRun && c.cells.any (·.meets q.shape)) then
    c.cells.zipIdx.map fun (s, i) => c.otherRead i s
  else (c.cells.zipIdx.filter fun (_, i) => ((c.held[i]?).bind id).isNone).map fun (s, i) => c.otherRead i s

/-- Whether the value an assignment gives can be a contribution to a cell: a
constant, a row over two atoms, or what one of the member's temporaries holds.
Any other expression is no accumulation (`accumulatesCell`), whatever the cell,
so its target needs no judgment of one. -/
def mayContribute (p : SPos) (e : Tree) : Bool :=
  (constant? c.prm c.src e).isSome || (binaryRow? c.prm c.src e).isSome ||
    match e.kids with
    | [.node "atom" [.node "place" ks]] => (c.placeAt p (.node "place" ks)).any fun q =>
        match q.place with
        | ⟨.binding x, []⟩ => c.temporaries.contains x
        | _ => false
    | _ => false

/-- The shapes of the places of a cell's type that a node of the member names where
it may accumulate one: the target of an assignment that may contribute
(`mayContribute`), and what a call of a function of the
source is passed a reference to, or the parts of it that `below` says that
function may write below that parameter. -/
def mayCell (below : String → String → List CellShape) (p : SPos) (n : Tree) : List CellShape :=
  match n with
  | .node "set_stmt" (_ :: t :: rest) =>
    if (rest.find? (·.prod == "expr")).any (c.mayContribute p) then
      ((c.placeAt p t).toList.map (·.shape)).filter (·.ty.isSome)
    else []
  | .node "call" ck =>
    match resolveCall c.prm c.src n with
    | .function name =>
      match c.src.fn? name with
      | none => []
      | some g => (namedArgs g ck).flatMap fun (x, a) => (c.referredPlace p true a).toList.flatMap fun q =>
          if q.shape.ty.isSome then [q.shape]
          else (below name x).map fun s => { q.shape with steps := q.shape.steps ++ s.steps, ty := s.ty }
    | _ => []
  | _ => []

/-- A call access can designate one family below a parameter. Summarize
each function from the previous round instead of following every path of
calls to the same write. A parameter with disjoint candidate families
cannot supply a single projection. The judgment of the whole body still
checks every use, including calls that supplied no candidate. -/
def writtenBelow (prm : RowParams) (src : Source) (depth : Nat) (g x : String) : List CellShape :=
  let bodies := (src.fns.filter fun f => !f.refParams.isEmpty).map fun f =>
    MemberCtx.of prm src f [] (.statement [] [])
  let lookup := fun (table : List (String × List CellShape)) (name param : String) =>
    ((table.lookup name).getD []).filter fun s => s.root == .refParam param
  let table := (List.range depth).foldl (fun prev _ => bodies.map fun b =>
    let writes := (b.nodes.flatMap fun (p, n) => b.mayCell (lookup prev) p n).eraseDups
    let parts := b.f.refParams.filterMap fun param =>
      match CellShape.joined (writes.filter fun s => s.root == .refParam param) with
      | [s] => some s
      | _ => none
    (b.f.name, parts)) []
  lookup table g x

/-- The root must be visible at the use and available at launch. A range
parameter does not supply the single place a launch needs. -/
def inScope (p : SPos) (r : String) : Bool := (scopeAt c.f p).any (·.2 == r)

def eligibleRoot (p : SPos) : SRoot → Bool
  | .binding r => c.inScope p r && !c.inner.contains r
  | .refParam r => c.inScope p r && (!c.f.rangeParams.contains r && !rebindsRoot c.f (fnPositions c.f) r)
  | _ => false

/-- The shapes of the places of a cell's type below a root outside the member
that it may accumulate. -/
def candidates : List CellShape :=
  c.nodes.flatMap fun (p, n) => (c.mayCell (writtenBelow c.prm c.src (c.src.fns.length + 1)) p n).filter fun s =>
    c.eligibleRoot p s.root

/-- The place of a cell's type an assignment gives a constant, with the
constant. -/
def markAt (p : SPos) (n : Tree) : Option (ResolvedPlace × Owned) :=
  match n with
  | .node "set_stmt" (_ :: t :: rest) =>
    (rest.find? (·.prod == "expr")).bind fun e => (c.placeAt p t).bind fun q =>
      if q.shape.ty.isSome then (constant? c.prm c.src e).map (q, ·) else none
  | _ => none

/-- The constants the member's statements give a place of a shape. -/
def marksOf (s : CellShape) : List Owned :=
  (c.member.positions c.f).filterMap fun p =>
    ((c.stmt? p).bind (c.markAt p)).bind fun (q, v) => if s.covers q.shape && c.selected s q then some v else none

/-- The member's view. -/
def view : Member SitePlace :=
  { accesses := c.accesses ++ c.unseen, mayWait := c.waits, calls := c.boundaries, leaves := c.leaves }

end MemberCtx

/-- The view of a member of a site, inside the members `outer`, with whether
its obligations are proved, where the members may accumulate `cells`. A
statement of a run that moves a part out of a
binding (`partMove?`), whose owner the machine ends in a row of its own [WIN-3],
or that binds a reference variable (`MemberCtx.bindsReference`) has none. Nor
has an invariant: it is erased [GRAM-13], so control never reaches it and a run
that began with one would not be launched. `within` lists the paths of members
granted inside this one. -/
def memberOf (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (m : SoloMember)
    (cells : List CellShape := []) (within : List (List SoloMember) := []) : Option (Member SitePlace × Bool) :=
  let c := MemberCtx.of prm src f outer m cells within
  match m with
  | .statement _ p =>
    match posInfo f p with
    | none => none
    | some pi =>
      if (partMove? pi.scope pi.stmt).isSome || (c.bindsReference || pi.stmt.prod == "invariant_stmt") then none
      else some (c.view, c.proved)
  | .iteration _ => if c.bindsReference then none else some (c.view, c.proved)

/-! ## What a callee does with a reference parameter's referent -/

/-- Check the operand against the other writable parameters as well.
A caller may give them cells, including projections below the argument. -/
def MemberCtx.mixedOperands (c : MemberCtx) (x : ParamPart) : Bool :=
  match c.src.fnDecl? c.f.name with
  | none => true
  | some d =>
    let others := c.f.refParams.filter fun y =>
      y != x.param && (rowEntries d).any (fun e => e.param == y && e.writes)
    if others.isEmpty then false else
      let parts := c.candidates.filter fun s =>
        match s.root with
        | .refParam y => others.contains y
        | _ => false
      let together := c.withCells (c.cells ++ CellShape.joined parts)
      (c.member.positions c.f).any fun p =>
        (c.stmt? p).any fun n => (together.accumulatesCell p n 0).any fun a => !a.clean

/-- Through a call [PAR-4] restricts reads and writes of the entire referent.
An access of a sibling part is neither an accumulation nor a read of an old
value. A length whose descriptor is outside the cell is an ordinary
read. All operation cells this reading admits are integers or Bool, so
neither their type nor a part of it has a measure. -/
def BodyUse.ofAccess (param : String) (a : FootAccess SitePlace) : Option BodyUse :=
  match a.place, a.use with
  | none, _ => some .other
  | _, .opWrite _ row old clean => some (.op row old clean)
  | _, .cellRead _ old => some (.oldRead old)
  | _, .callWrite _ h y => some (.call h y)
  | _, .markWrite .. => some .other
  | some q, .read =>
    if q.place.root != .refParam param then none
    else if q.place.steps.getLast? == some (.measure Layout.len) then some (.measureRead false)
    else some .other
  | some q, _ => if q.place.root == .refParam param then some .other else none

/-- What the body of the function named `g` does with the part `x` of what a
reference parameter leads to [PAR-4]. Its other parameters hold nothing of it: a
call that also gives a reference to the cell under another one tells that one's
entries of the row as reads or writes of the cell. A write of a constant counts
as another use (#2157), as does an access with no place, a rebinding of the
parameter or a tail transfer out of the body. -/
def bodyUses (prm : RowParams) (src : Source) (g : String) (x : ParamPart) : List BodyUse :=
  match src.fn? g with
  | none => [.other]
  | some f =>
    let c := MemberCtx.body prm src f x
    if !f.refParams.contains x.param || c.mixedOperands x || rebindsRoot f (fnPositions f) x.param ||
        c.nodes.any (fun (_, n) => n.prod == "call" && hasLeaf n.kids "musttail") then [.other]
    else c.view.accesses.filterMap (BodyUse.ofAccess x.param)

end Kernel
