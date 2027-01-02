module

public import Whitefoot.ReferenceFlow
public import Whitefoot.SiteCells
public import Whitefoot.Concurrency
public import Whitefoot.Places

/-!
# What a member of an overlap site accesses (PAR-1, PAR-2)

This file reads, from a source's derivation tree, the view of a member that
the judgments of `Permission.lean` take (`Member`): of one statement of a
block, or of one iteration of a counted loop (`SoloMember`). Its accesses are
those of every statement in it, each by the construct table [GRAM-13]: for each
node, the own accesses of the one row its form selects, through the row's
parallel-footprint column, so that a value read from a place is a read of that
place, a `move` a write of the place it consumes, a binding's declaration a
write of it, and a borrow and a literal no access; and, for a source or linked call, the
callee's declared effect row with each entry's reference
parameter replaced by the place its actual refers to [EFF-5]. Where that
column says that the footprint is told elsewhere, conditionals, local Result dispatches and
counted loops take the accesses of their parts, and every other such node is an unresolved
write. Evaluating a statement's own operands is part of that statement [PAR-1].

A place is resolved (`placesAt`) to a binding or to a reference parameter's
target with field and element steps. A reference variable stands for each place
it may refer to at the statement (`RefFlow`), and an access through it is one of
each [REF-1, OWN-7]. An element's offset is
a symbol, whose meaning the place keeps beside it (`SiteOffset`): a literal, the
value a binding holds where the statement that evaluates it begins, one that
the formation of a reference declared outside the member captured, or one of the
target a variable has at a loop's header. A place
this file does not resolve and an unread effect selector give an access
with no place, which overlaps every place [PAR-1], so what is
not read here is refused, never permitted.

Where the reading is given bindings that a site's members may accumulate
(`MemberCtx.cells`), each access of one is told as [PAR-4] judges it: a write
that accumulates it, with the read of its old value, which may come through the
member's temporaries (`CellValue`), a write that a called function's body
makes (`bodyUses`), and any
other access as one that does not. Forming a reference to such a binding is an
access too, and so is what may reach it unseen: an access with no place, and a
reference variable of the function that the member names (`outerRefs`), but for
a parameter no assignment rebinds, whose referent is of another activation.

A call boundary excludes one-word cells [TYPE-12] for known scalars and
fixed arrays of scalars, or when the instantiated signature and its type
arguments pass the cell checks in `boundaryNodesOf`. A typed field selection
uses the declaration at the base's actual type. Effect paths and selections
with no base type use a field name only where one struct declares it and
it names no measure. Unresolved handle containment bars overlap.
Element steps cover arrays, contiguous ranges and runs that may cross pages.
-/

@[expose] public section


namespace Kernel

-- Two accesses, and two members, compared field by field: the judges look a
-- member up among those whose obligations are not proved.
deriving instance DecidableEq for FootAccess
deriving instance DecidableEq for Member

/-! ## Places -/

/-- Whether a statement evaluates the offset directly. -/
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
  withheld : Withheld := {}
  deriving DecidableEq, Repr

/-- What a place names, whoever accesses it: its root and steps, its offsets, any
current target and the function they are of. -/
def SitePlace.storage (p : SitePlace) : TargetPlace × String := (p.toTargetPlace, p.fn)

/-- The same header may be inside an outer member and already reached
at an inner launch. Only the member at this site's depth decides. -/
def SitePlace.localHeader (p : SitePlace) (loop : SPos) : Bool :=
  p.path[p.depth]?.any fun m => m.region.isPrefixOf loop

def SitePlace.localOffset (p : SitePlace) : SiteOffset → Bool
  | .header loop .. => p.localHeader loop
  | o => o.isRead

def SitePlace.localCover (p : SitePlace) : Bool :=
  p.current.any fun t => p.localHeader t.loop

/-- A binding as a place, of a type that holds no shared handle. -/
def SitePlace.binding (r : String) : SitePlace := { place := ⟨.binding r, []⟩ }

/-- The last write and the outermost loop containing it that has since
entered another iteration. The entry value has no write in the member. -/
abbrev WriteOrigin := Option (SPos × Option SPos)

/-- The possible origins before each reachable statement or loop update. -/
abbrev WriteOrigins := List ((SPos × Nat) × List WriteOrigin)

structure WriteAnalysis where
  origins : WriteOrigins
  takes : List (SPos × Nat)
  /-- Points that can reach a write taking the current value before it is
  overwritten. -/
  takenLater : List (SPos × Nat)

/-- A site granted inside a member, as the reading of that member takes it:
where its first statement stands, the members it lies in, the outermost first,
its own members, and the cells its join combines, each with the row's key
(`CellBy.key`) where that is by an operation, and with none where it is by a mark. -/
structure InnerSite where
  first : SPos
  outer : List SoloMember := []
  members : List SoloMember := []
  joins : List (String × Option String) := []
  deriving DecidableEq, Repr

/-- The whole path that leads to each member of the site. -/
def InnerSite.paths (s : InnerSite) : List (List SoloMember) := s.members.map fun m => s.outer ++ [m]

/-- The reference variables declared outside a member that it may bind, of those
in `outside`: what a statement of a run declares, which the statements after it
name, and what a statement at or below `region` assigns. -/
def boundRefs (f : SourceFn) (region : SPos) (outside : List String) : List String :=
  let names := (fnPositions f).filterMap fun q => do
    guard (region.isPrefixOf q)
    let b ← sourceBindingAt f q
    guard (b.declaration.all (· == region))
    return b.name
  names.eraseDups.filter fun n => outside.contains n && isReference f ((fnPositions f).length + 1) n

/-- What the reading of a member's accesses takes besides its function's: the
member, those it lies in, the outermost first, and what each reference variable
may refer to with offsets read at this member's boundary.
Cells are bindings, or in a callee's whole body (`through`), the referents of
reference parameters. `kept` lists the temporaries followed and `held` their
values relative to each cell at each statement (`heldOf`). -/
structure MemberCtx extends FnReads where
  outer : List SoloMember
  member : SoloMember
  /-- The function's table, shared with the ledger for all outside variables. -/
  flow : RefFlow
  /-- Only a reference declared inside needs the member's choice of holder. -/
  innerFlow : Thunk RefFlow
  within : List InnerSite := []
  withheld : Withheld := {}
  /-- The bindings the site may accumulate, in cell order. -/
  cells : List String := []
  through : Bool := false
  kept : List String := []
  held : List (Option HeldStates) := []
  writes : List (Thunk WriteAnalysis) := []

/-- The members the statement at a position lies in, the outermost first: the
longest of the paths granted inside the member that lead to it, and the member's
own where none does. -/
def MemberCtx.pathAt (c : MemberCtx) (p : SPos) : List SoloMember :=
  ((c.within.flatMap InnerSite.paths).filter fun path => path.getLast?.any fun m => m.region.isPrefixOf p).foldl
    (fun best path => if best.length < path.length then path else best) (c.outer ++ [c.member])

/-- Whether a type is known to hold no shared handle. -/
def handleFree (src : Source) : MT → Bool
  | .owned (.int ..) | .owned .unit => true
  | .owned t => t == Ty.bool || t == exitStatusTy || (SiteTypes.read src).sharedFree t
  | _ => false

/-- Whether a step is a field's or one element's. -/
def isPlain : StepR String → Bool
  | .field _ => true
  | .index t _ => (siteRangeKind t).isSome
  | _ => false

/-- A resolved payload stays below its row cover like a field. This does
not separate different variants of the same enum [OWN-7, EFF-5]. -/
def isKept : StepR String → Bool
  | .payload .. => true
  | .range t _ _ => (siteRangeKind t).isSome
  | s => isPlain s

/-- The field path of an effect entry the site reading can use as a cover. -/
def EffectEntry.fieldPath? (src : Source) (e : EffectEntry) : Option (List (StepR String)) :=
  let field := fun (s : Tree) =>
    match s.kids with
    | [.leaf _, .leaf y] => (fieldIndex src y.text).map fun i => (StepR.field i : StepR String)
    | _ => none
  e.steps.mapM field

/-- Whether an entry of an effect row names a path at or above the steps
`steps` below the reference parameter `x`. A path that writes another step than
a field's names none here. -/
def EffectEntry.covers (src : Source) (e : EffectEntry) (x : String) (steps : List (StepR String)) : Bool :=
  e.param == x && (e.fieldPath? src).any fun above => above.isPrefixOf steps

/-- A descendant of an enclosing field may depend on the window
header. Such a step needs a second coverage check during the call. -/
def comparableStep : StepR String → Bool
  | .measure _ | .part .. => true
  | s => isKept s

def SitePlace.widened (p : SitePlace) : SitePlace :=
  { p with place := p.place.duringCall }

/-- Whether the function two places are of keeps them apart by its effect row:
they are below two of its reference parameters, and the row names a path at or
above each, one of them by a write. Every caller has then proved the two paths
disjoint [OWN-7, EFF-5]. A current target names no such path. -/
def rowCoversApart (src : Source) (p q : SitePlace) : Bool :=
  p.current.isNone && q.current.isNone && p.place.steps.all comparableStep && q.place.steps.all comparableStep &&
    match p.place.root, q.place.root, src.fnDecl? p.fn with
    | .refParam x, .refParam y, some d =>
      let names := fun (written : Bool) (z : String) (r : SitePlace) =>
        (rowEntries d).any fun e => (e.writes || !written) && e.covers src z r.place.steps
      p.fn == q.fn && x != y && ((names true x p && names false y q) || (names false x p && names true y q))
    | _, _, _ => false

def rowSeparates (src : Source) (p q : SitePlace) : Bool :=
  rowCoversApart src p q && rowCoversApart src p.widened q.widened

/-- Whether a step selects a run of elements. -/
def selectsRun : StepR String → Bool
  | .range .. => true
  | _ => false

namespace MemberCtx

variable (c : MemberCtx)

/-- Only an outside header can supply a target at launch. Accesses within
the member also have its own headers, read from the member's solo run. -/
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
(`MemberCtx.targetsAt`), none standing for one this reading does not resolve. Arm and state
bindings have the scoped names of the block they enter. -/
def placesAt (p : SPos) (t : Tree) (entry : Bool := c.toFnReads.entryOffsets p) : List (Option ResolvedPlace) :=
  match through? c.f p t with
  | some r => (c.targetsAt (p, 0) r).map fun q => c.readFrom p t q entry
  | none => [c.readFrom p t none entry]

/-- A resolved place as a view names it, for an access of the statement at a
position. -/
def name (p : SPos) (q : ResolvedPlace) : SitePlace :=
  -- Rebinding writes the name alone. The referent may itself hold handles.
  let reference := match q.place with
    | ⟨.binding r, []⟩ => q.current.isNone && (c.tys.lookup r matches some (.ref _))
    | _ => false
  { toTargetPlace := q.toTargetPlace, fn := c.f.name, path := c.pathAt p, depth := c.outer.length,
    here := p, mayHold := !reference && !q.ty.any (handleFree c.src), withheld := c.withheld }

/-- The root of the cell of name `r`. -/
def cellRoot (r : String) : SRoot := if c.through then .refParam r else .binding r

/-- The number of the cell a place is of, if any. -/
def cellOf (q : ResolvedPlace) : Option Nat :=
  match q.place.root with
  | .binding r => if c.through then none else c.cells.findIdx? (· == r)
  | .refParam r => if c.through then c.cells.findIdx? (· == r) else none
  | _ => none

/-- The cell of name `r` as a place. -/
def cellPlace (r : String) : ResolvedPlace := { place := ⟨c.cellRoot r, []⟩, ty := c.tys.lookup r }

/-- The root a `place` node names whole, if it names one whole. -/
def wholeAt (p : SPos) (t : Tree) : Option SRoot :=
  match c.placesAt p t with
  | [some q] => if q.current.isNone && q.place.steps.isEmpty then some q.place.root else none
  | _ => none

/-- The cell a whole root is, if any. -/
def isCell (r : SRoot) : Option Nat := c.cellOf { place := ⟨r, []⟩ }

/-- An access of use `u` as one of cell `i` that does not accumulate it. -/
def otherUse (i : Nat) (u : Use) : Use := if u.writes then .markWrite i "" false else .cellRead i false

/-- Whether a resolved place is the member's own: its root is a binding declared
inside the member. -/
def isOwn (q : ResolvedPlace) : Bool :=
  match q.place.root with
  | .binding r => c.inner.contains r
  | _ => false

/-- An access of a resolved place, the member's own where its root is a
binding declared inside the member. One of a cell is told as an access that
does not accumulate it, of the whole cell. -/
def access (p : SPos) (u : Use) (q : ResolvedPlace) : FootAccess SitePlace :=
  { use := ((c.cellOf q).map fun i => otherUse i u).getD u,
    place := some (if (c.cellOf q).isSome then c.name p { q with place := ⟨q.place.root, []⟩, offsets := [], current := none } else c.name p q),
    own := c.isOwn q }

/-- What the join of the site `s`, inside the member, accesses of the binding `r`,
whether or not a member of that site contributed [WAIT-2]. By the row `key` it
reads and writes the binding. A mark's join reads the copies of its members, each
of which stands for the binding, and is told that read alone: it writes only where
some member marked its copy, and the marking statement is told. The place is
compared where the site's first statement begins and in the members the site lies
in: a run's first statement is also the region of the run's own first member, which
`pathAt` would name. Where the member's own site accumulates `r` too, the join
combines the member's copy by the inner row. [PAR-1] does not list these accesses,
so the reading permits less than its text can be read to permit. -/
def joinAccess (s : InnerSite) (r : String) (key : Option String) : List (FootAccess SitePlace) :=
  let q : ResolvedPlace := { place := ⟨.binding r, []⟩, ty := c.tys.lookup r }
  let place := some { c.name s.first q with path := s.outer }
  { use := ((c.cellOf q).map fun i => Use.cellRead i true).getD .read, place, own := c.isOwn q } ::
    match key with
    | some key =>
      [{ use := ((c.cellOf q).map fun i => Use.opWrite i key true true).getD .write, place, own := c.isOwn q }]
    | none => []

/-- The accesses that the joins of the sites launched at a position make. -/
def joinAccesses (p : SPos) : List (FootAccess SitePlace) :=
  (c.within.filter (·.first == p)).flatMap fun s => s.joins.flatMap fun d => c.joinAccess s d.1 d.2

/-- Those of every site inside the member. -/
def joins : List (FootAccess SitePlace) := (c.member.positions c.f).flatMap c.joinAccesses

/-- A site launched at the position combines cell `i` at its join. -/
def JoinsAt (p : SPos) (i : Nat) : Prop :=
  ∃ s ∈ c.within, s.first = p ∧ ∃ d ∈ s.joins, c.cellOf { place := ⟨.binding d.1, []⟩ } = some i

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
  | .function _ | .external _ => some .function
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

/-- A range's length was captured at formation [REF-4, OP-15].
`throughRead` lists the holder read by the row's `withCount`. -/
def capturedLength (p : SPos) (t : Tree) : Bool :=
  match measured? c.prm c.src t with
  | some (b, .elements) =>
    b.kids.length == 2 && (through? c.f p b).any fun r =>
      (c.tys.lookup r matches some (.ref (.run ..)))
  | _ => false

/-- An access of use `u` of each place a `place` node may name. A place this
file does not resolve has no place, and the evaluation of its steps, which
may read, adds a read with no place. -/
def placeAccess (p : SPos) (entry : Bool) (u : Use) (t : Tree) : List (FootAccess SitePlace) :=
  if u == .read && c.capturedLength p t then []
  else (c.placesAt p t entry).flatMap fun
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
does not resolve. A borrow of a cell counts as a read of it, since what the
reference reaches is not followed; one that a call passes on directly is not
asked for here (`evaluatedKids`). -/
def borrowAccess (p : SPos) (entry : Bool) (t : Tree) : List (FootAccess SitePlace) :=
  (c.placesAt p t entry).flatMap fun
    | some q => if (c.cellOf q).isSome then [c.access p .read q] else []
    | none => [{ use := .read, place := none }]

/-- The places an argument atom may refer to: the one it borrows, or those the
reference it names may. -/
def referredPlaces (p : SPos) (entry : Bool) (a : Tree) : List (Option ResolvedPlace) :=
  match a.kids with
  | [.node "borrow_expr" [_, t]] => c.placesAt p t entry
  | [.node "place" [.node "pbase" [.leaf x]]] => c.placesAt p (referentPlaceOf x) entry
  | _ => [none]

/-- Whether an argument passes a whole cell on: it borrows one, or in a
callee's body it is the reference parameter that leads to one. A reference
variable formed from a cell is no such argument. -/
def passes (p : SPos) (a : Tree) : Bool :=
  match a.kids with
  | [.node "borrow_expr" [_, t]] => ((c.wholeAt p t).bind c.isCell).isSome
  | [.node "place" [.node "pbase" [.leaf x]]] =>
    c.through && (List.lookup x.text (scopeAt c.f p)).any fun r =>
      c.cells.contains r && !rebindsRoot c.f (fnPositions c.f) r
  | _ => false

/-- The parts of a call of a function of the source that are evaluated for a
value: all but the arguments that pass a cell on, of which the callee's row
tells what is reached [EFF-5], since a function returns no reference
[REF-3]. -/
def evaluatedKids (p : SPos) (kids : List Tree) : List Tree :=
  kids.map fun
    | .node "fieldinit_list" fs => .node "fieldinit_list" (fs.filter fun
      | .node _ [_, _, a] => !c.passes p a
      | _ => true)
    | k => k

/-- The callee's effect row with each entry's reference parameter replaced by
each place its actual may refer to [EFF-5]; an entry whose actual refers to no
resolved place, or whose path selects below the parameter, has no place. A
write of a cell the call passes on is one the callee's body makes, which says
whether it accumulates (`bodyUses`). -/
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
            if e.writes && (args.lookup e.param).any (c.passes p) then
              { c.access p u q with use := .callWrite i name e.param }
            else c.access p u q
          | none => c.access p u q
        | none => { use := u, place := none }

-- spec PAR-1 6fac68b2e90805a0
/-- The reads of the key sets on which the references passed to a call's
reference parameters depend [PRE-1]: none for a reference to a resolved place,
which selects no entry of a map, and for any other argument a read with
no place. -/
def dependencyReads (p : SPos) (entry : Bool) (refs : List String) (args : List (String × Tree)) : List (FootAccess SitePlace) :=
  (args.filter fun (x, a) => refs.contains x && (c.referredPlaces p entry a).any (·.isNone)).map
    fun _ => { use := .read, place := none }

/-- A supplied row is read under the occurrence's concrete substitution. -/
def linkedAt? (n : Tree) : Option LinkedDecl := do
  let t ← instanceAt c.prm c.f.name n
  let d ← c.src.linked.lookup t.name
  guard (d.waits == t.waits && d.params.map (fun (x, mode, _) => (x, mode)) == t.params)
  guard (d.params.length == (callArgs n.kids).length)
  match t.kind with
  | .host fn writes _ =>
    guard (d.operation.isNone && d.hostName == some fn && writes == (d.effects.filter Prod.fst).map (·.2.1))
  | .supplied _ => guard d.operation.isSome
  return d

/-- The descriptor word or part named by a supplied declaration. Retain
the element type for the shared-handle check on a selected slot. -/
def selectedRegion (r : RowRegion) (q : ResolvedPlace) : Option ResolvedPlace := do
  guard (r.path.isEmpty && r.suffix.isEmpty)
  match r.selection with
  | .whole => return q
  | .measure m =>
    let ty ← q.ty
    let word ← ((SiteTypes.read c.src).cellsOf.measureCell ty m).bind MeasureCell.part
    return q.step (.measure word) [] (some (.owned Ty.u64))
  | .window part =>
    let some (.owned (.named (.prelude shape) [elem] _ _)) := q.ty | none
    guard (shape == "Slots" || shape == "Ring" || shape == "Paged")
    let w ← match part with
      | "next" => some WinPart.next
      | "last" => some WinPart.last
      | "filled" => some WinPart.filled
      | "free" => some WinPart.free
      | _ => none
    return q.step (.part shape w) [] (some (.owned elem))
  | _ => none

def linkedRow (p : SPos) (entry : Bool) (n : Tree) : List (FootAccess SitePlace) :=
  match c.linkedAt? n with
  | none => [unresolvedWrite]
  | some d =>
    let args := (d.params.zip (callArgs n.kids)).map fun (param, arg) => (param.1, arg.2)
    let refs := d.params.filterMap fun (x, mode, _) => if mode == .owned then none else some x
    let effects := d.effects.flatMap fun (writes, x, r) =>
      let u : Use := if writes then .write else .read
      let targets := ((args.lookup x).map (c.referredPlaces p entry)).getD [none]
      (targets.map fun t => t.bind (c.selectedRegion r)).map fun
        | some q => c.access p u q
        | none => { use := u, place := none }
    effects ++ c.dependencyReads p entry refs args

/-- The entries of the row of the function a call runs, as a formal's are given:
those with a place of their own. -/
def ownEntries (n : Tree) : List (Bool × Nat × RowRegion) :=
  match resolveCall c.prm c.src n with
  | .function name =>
    match c.src.fn? name, c.src.fnDecl? name with
    | some g, some d => (rowEntries d).filterMap fun e =>
      if e.below then none else (g.params.findIdx? (· == e.param)).map (e.writes, ·, { path := [] })
    | _, _ => []
  | .external _ =>
    match c.linkedAt? n with
    | some d => d.effects.filterMap fun (writes, x, r) => (d.params.findIdx? (·.1 == x)).map (writes, ·, r)
    | none => []
  | _ => []

/-- What the row of the formal a call goes through adds to that of the function
it runs: the function bound to a formal reaches no more [FN-4], so the two
together are the formal's [FN-5, EFF-5]. -/
def formalRow (p : SPos) (entry : Bool) (n : Tree) : List (FootAccess SitePlace) :=
  ((((formalCallee c.prm c.f.name n).map (·.row)).getD []).filter fun e => !(c.ownEntries n).contains e).flatMap
    fun (writes, k, r) =>
      let u : Use := if writes then .write else .read
      let targets := (((callArgs n.kids)[k]?).map fun a => c.referredPlaces p entry a.2).getD [none]
      (targets.map fun t => t.bind (c.selectedRegion r)).map fun
        | some q => c.access p u q
        | none => { use := u, place := none }

/-- The write of each binding the statement at a position declares. -/
def declares (p : SPos) (k : AccessKind) : List (FootAccess SitePlace) :=
  match declaredBy c.f p with
  | [] => unplaced k
  | rs => rs.map fun r =>
    { c.access p (footUse k) { place := ⟨.binding r, []⟩, ty := c.tys.lookup r } with
      defines := !c.inner.contains r }

/-- Borrowing the scrutinee alone does not read its tag. Dispatch does. -/
def dispatchTag (p : SPos) (entry : Bool) (kids : List Tree) : List (FootAccess SitePlace) :=
  match (kids.find? (·.prod == "expr")).map Tree.kids with
  | some [Tree.node "atom" [Tree.node "borrow_expr" [_, t]]] => c.placeAccess p entry .read t
  | _ => []

/-- Each arm writes only its own scoped bindings. -/
def armWrites (p : SPos) (n : Tree) : List (FootAccess SitePlace) :=
  (armsOf n).zipIdx.flatMap fun (arm, i) =>
    (armBinders arm).map fun (_, x) =>
      let r := binderName x (p ++ [i])
      c.access p .write { place := ⟨.binding r, []⟩, ty := c.tys.lookup r }

/-- The accesses of the nodes of a statement's tree that no statement it nests
holds, through the construct table's parallel-footprint column [GRAM-13,
PAR-1]. An `atom` is a literal, a `move` of a place, a borrow or a place: each
takes its own row, a place's row only as the atom's last alternative, and the
place a `move` consumes or a borrow names adds no row of its own; its offsets,
and the variable it is reached through, are read. A `move` out of a part is an
access of the whole owner [WIN-3], which this file does not resolve. An
assignment's own access is of its target, and a binding statement's of what it
declares (`declares`). A call takes the row its callee's class selects and,
when it calls a function, that function's effect row at its
actuals [EFF-5], what the row of a formal it goes through adds (`formalRow`) and
the reads of the key sets its reference arguments depend on
(`dependencyReads`). A missing declaration gives a write with no place. Any other node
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
          | some g => c.calleeRow p entry name (namedArgs g kids) ++ c.dependencyReads p entry g.refParams (namedArgs g kids)
          | none => [unresolvedWrite]
        | .external _ => c.linkedRow p entry n
        | _ => []
      let row := row ++ c.formalRow p entry n
      let evaluated := match callee with
        | .function _ => c.evaluatedKids p kids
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
    else if prod == "value_match" || prod == "match_stmt" then
      let result := if prod == "value_match" then c.declares p .write else []
      result ++ c.armWrites p n ++ c.dispatchTag p entry kids ++ visit entry kids
    else if prod == "value_if" then c.declares p .write ++ visit entry kids
    else if prod == "if_stmt" || prod == "for_stmt" then
      visit entry kids
    else
      let children :=
        if prod == "return_stmt" then
          let cut := kids.findIdx (callsOut c.prm c.src) + 1
          visit entry (kids.take cut) ++ visit false (kids.drop cut)
        else visit entry kids
      match formOf n with
      | none => children
      | some _ => kindsAt (ownKinds .function n) unplaced ++ children

/-- The statement at a position. -/
def stmt? (p : SPos) : Option Tree := (stmtAt c.f.body p).map (·.stmt)

/-- The accesses of the statement at a position, those of the statements it
nests apart, each access of a cell told as one that does not accumulate it but a
write a callee's body makes. -/
def plainAccesses (p : SPos) (s : Tree) : List (FootAccess SitePlace) :=
  c.treeAccesses p ((s.tokens.length + 1) * 128) true s

/-! ## What a member's temporaries hold of a cell

To judge the member's reads under [PAR-4], the forward analysis follows what
each temporary holds of the cell (`CellValue`). It checks the result at every
control edge (`holdsAlong`). The accumulation analysis then uses these facts
at each statement. -/

/-- The bindings a tree's nodes name where they run, by their names on the
machine: a proof form's names are erased. -/
def namedIn (p : SPos) (t : Tree) : List String :=
  (ownBases t true).filterMap fun x => List.lookup x (scopeAt c.f p)

/-- The type of the cell numbered `i`. -/
def cellType (i : Nat) : Option CellTy :=
  (c.cells[i]?).bind fun r =>
    match c.through, c.tys.lookup r with
    | true, some (.ref (.one u)) => cellTy? (.owned u)
    | false, some t => cellTy? t
    | _, _ => none

/-- What a whole place holds of cell `i`. -/
def heldBy (i : Nat) (σ : HeldState) (r : SRoot) : CellValue :=
  if c.isCell r == some i then .old
  else
    match r with
    | .binding x => σ.held x
    | _ => .clean

/-- What an atom that reads a whole place reads of cell `i`; none for any other
atom. -/
def atomHolds (i : Nat) (σ : HeldState) (p : SPos) (a : Tree) : Option CellValue :=
  match a.kids with
  | [.node "place" ks] => (c.wholeAt p (.node "place" ks)).map (c.heldBy i σ)
  | _ => none

/-- Check the evaluated places, including those in offsets. Copying a reference
reads its binding, dereferencing a copy reads the resolved target. For a call,
the substituted row separately accounts for the referents passed on.
These are operands of an assignment or initializer, evaluated before any
call on its right side can change an offset. -/
def independent (i : Nat) (σ : HeldState) (p : SPos) (e : Tree) : Bool :=
  let evaluated := match e with
    | .node "expr" [.node "call" ck] =>
      match resolveCall c.prm c.src (.node "call" ck) with
      | .function _ => c.evaluatedKids p ck
      | _ => [e]
    | _ => [e]
  evaluated.all fun t =>
    (c.namedIn p t).all (fun x => σ.held x == .clean && (c.through || c.cells[i]? != some x)) &&
    (ownNodes true ((t.tokens.length + 1) * 128) t).all fun n =>
      n.prod != "place" ||
        let places := c.placesAt p n true
        !places.isEmpty && places.all fun target => target.any fun q => c.heldBy i σ q.place.root == .clean

/-- An expression that is a row with an accumulation identity over the present
value of a cell and an operand that names nothing of the cell: the atom that
reads the value, whether it comes first, and the operand. -/
structure RowOver where
  row : String
  how : CellBy
  left : Bool
  value : Tree
  operand : Tree

/-- The row over the present value of cell `i` that an expression is, if it is
one, where the temporaries hold `σ`. -/
def rowOver? (i : Nat) (σ : HeldState) (p : SPos) (e : Tree) : Option RowOver :=
  (binaryRow? c.prm c.src e).bind fun (row, a, b) =>
    match OpFamily.ofSpelling? row, c.cellType i with
    | some (.op o), some t =>
      let over := fun (value operand : Tree) => c.atomHolds i σ p value == some .old && c.independent i σ p operand
      if (CellBy.op o t).family?.isNone then none
      else if over a b then some { row, how := .op o t, left := true, value := a, operand := b }
      else if over b a then some { row, how := .op o t, left := false, value := b, operand := a }
      else none
    | _, _ => none

/-- What the value of an expression is of cell `i`, where the temporaries hold
`σ`: clean where it names nothing of the cell, what a whole place holds, or the
result of a row with an accumulation identity over the present value and an
operand that names nothing of the cell, in either order. None for any other
use. -/
def valueAt (i : Nat) (σ : HeldState) (p : SPos) (e : Tree) : Option CellValue :=
  if c.independent i σ p e then some .clean
  else
    match e.kids with
    | [.node "atom" ks] => c.atomHolds i σ p (.node "atom" ks)
    | _ => (c.rowOver? i σ p e).map fun over => .result over.how

/-- The whole place a statement gives the value of an expression, an assignment
its target and a `let` its binding, and the expression. -/
def assigned? (p : SPos) (n : Tree) : Option (SRoot × Tree) :=
  match n with
  | .node "set_stmt" (.leaf _ :: t :: rest) =>
    (rest.find? (·.prod == "expr")).bind fun e => (c.wholeAt p t).map (·, e)
  | .node "let_stmt" [.leaf _, .leaf _, .leaf _, .node "ordinary_let_rhs" [e, .leaf _]] =>
    match declaredBy c.f p with
    | [r] => if e.prod == "expr" then some (.binding r, e) else none
    | _ => none
  | _ => none

/-- Whether a statement writes cell `i`, itself or by a call. -/
def writesCell (i : Nat) (p : SPos) : Bool :=
  (c.stmt? p).any fun s => (c.plainAccesses p s).any fun a => a.use.writes && a.use.cell? == some i

/-- What the temporaries hold of cell `i` after the statement at a position,
where they held `σ` before it and it writes the cell or not (`written`): the
write leaves nothing equal to the present value, what the statement declares is
new, and the temporary it assigns holds the value, which is evaluated before the
write. -/
def after (i : Nat) (written : Bool) (p : SPos) (σ : HeldState) : HeldState :=
  let rest : HeldState := (if written then σ.spoil else σ).filter fun x => !(declaredBy c.f p).contains x.1
  match (c.stmt? p).bind (c.assigned? p) with
  | some (.binding x, e) => if c.kept.contains x then rest.put x ((c.valueAt i σ p e).getD .varied) else rest
  | _ => rest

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

/-! ## Which writes left the value of a cell -/

/-- What the temporaries hold of cell `i` before the statement at a position;
none where that is not known. -/
def stateAt (i : Nat) (p : SPos) : Option HeldState := ((c.held[i]?).bind id).bind (·.lookup p)

/-- The right-hand side of a write that takes the cell's current value. -/
def takingExpr (i : Nat) (p : SPos) : Option Tree := do
  let σ ← c.stateAt i p
  let n ← c.stmt? p
  let (r, e) ← c.assigned? p n
  if n.prod == "set_stmt" && c.isCell r == some i && (constant? c.prm c.src e).isNone then
    match c.valueAt i σ p e with
    | some (.result _) => some e
    | _ => none
  else none

/-- The trip count when the two bounds of a counted loop are literals. -/
def literalTrips (p : SPos) : Option Nat := do
  let n ← c.stmt? p
  let binding ← n.kids.find? (·.prod == "for_binding")
  let [lo, hi] := binding.kids.filter (·.prod == "atom") | none
  let bound := fun (a : Tree) => constant? c.prm c.src (.node "expr" [a])
  let some (.int 64 false l) := bound lo | none
  let some (.int 64 false h) := bound hi | none
  return (h - l).toNat

/-- A counted loop's update can leave the loop or enter a new iteration.
Keep that point separate from the header's initial test. Ordinary loops go
directly back to their first body statement. -/
def originEdges (point : SPos × Nat) : List ((SPos × Nat) × Option SPos) :=
  let (p, phase) := point
  let body := c.f.body
  let edge := fun (t : Option (SPos × Nat)) (nextIteration : Option SPos) => do
    let dest ← t
    let some _ ← c.reaches t | none
    let loop := nextIteration.orElse fun _ =>
      (enclosing dest.1).find? fun q =>
        q.isPrefixOf p && q != p && (c.stmt? q).any (·.prod == "loop_stmt") &&
          enter body q 0 == t
    return (dest, loop)
  let trips := c.literalTrips p
  if phase == 3 then
    [if trips.any (fun n => decide (n ≤ 1)) then none else edge (enter body p 0) (some p),
      edge (following body p) none].filterMap id
  else
    match trips with
    | some 0 => (edge (following body p) none).toList
    | some (_ + 1) => (edge (enter body p 0) none).toList
    | none => (c.goesTo p).filterMap fun t => edge t none

/-- The writes of cell `i` that may have written the value it holds before each
point of the member that control reaches. Entering another iteration marks
writes from an earlier iteration of that loop, while leaving a loop keeps the
origin as it was at its update. Each pass adds the origins arriving along the
edges, stopping at a pass that adds nothing. -/
def writeAnalysis (i : Nat) : WriteAnalysis :=
  let positions := c.member.positions c.f
  let points := positions.flatMap fun p =>
    if (c.stmt? p).any (·.prod == "for_stmt") then [(p, 0), (p, 3)] else [(p, 0)]
  let edges : List ((SPos × Nat) × Bool × List ((SPos × Nat) × Option SPos)) := points.map fun point =>
    (point, point.2 == 0 && c.writesCell i point.1, c.originEdges point)
  let cross := fun (loop : SPos) (origin : WriteOrigin) =>
    match origin with
    | some (p, previous) =>
      if loop.isPrefixOf p && !previous.any (fun prior : SPos => prior.isPrefixOf loop) then some (p, some loop)
      else origin
    | none => none
  let step := fun (states : WriteOrigins) =>
    edges.foldl (init := states) fun states (p, written, targets) =>
      match states.lookup p with
      | none => states
      | some here =>
        let out := if written then [some (p.1, none)] else here
        targets.foldl (init := states) fun states (q, nextIteration) =>
          let old := (states.lookup q).getD []
          let arrivals := match nextIteration with
            | some loop => (out.map (cross loop)).eraseDups
            | none => out
          let added := arrivals.filter fun w => !old.contains w
          if added.isEmpty then states else (q, old ++ added) :: states.filter (·.1 != q)
  let rec close : Nat → WriteOrigins → WriteOrigins
    | 0, states => states
    | fuel + 1, states =>
      let next := step states
      if next == states then states else close fuel next
  let start : WriteOrigins := match c.entry, c.reaches c.entry with
    | some point, some (some _) => [(point, [none])]
    | _, _ => []
  let taking : List ((SPos × Nat) × Tree) := positions.filterMap fun p =>
    (c.takingExpr i p).map ((p, 0), ·)
  let takes := taking.map (·.1)
  let rec takenFrom : Nat → List (SPos × Nat) → List (SPos × Nat)
    | 0, found => found
    | fuel + 1, found =>
      let next := edges.foldr (init := found) fun (p, written, targets) acc =>
        let reachesTake := targets.any fun (q, nextIteration) =>
          nextIteration.isNone && acc.contains q
        if !written && !acc.contains p && reachesTake then p :: acc else acc
      if next == found then found else takenFrom fuel next
  let takenLater := takenFrom points.length takes
  let inputs := fun (p : SPos) (σ : HeldState) (e : Tree) =>
    (c.namedIn p e).filter fun x =>
      match σ.held x with
      | .old | .result _ => true
      | _ => false
  -- Follow the temporaries a taking write actually uses. On an assignment,
  -- the demand for the destination reaches its operands and never its old
  -- binding, which could hold a value from the previous iteration.
  let transfers := edges.map fun (point, written, targets) =>
    let (p, phase) := point
    let state := if phase == 0 then c.stateAt i p else none
    let seed := (state.bind fun σ => (taking.lookup point).map (inputs p σ)).getD []
    let assigned := state.bind fun σ => do
      let n ← c.stmt? p
      let (.binding x, e) ← c.assigned? p n | none
      if !c.kept.contains x then none
      else
        match c.valueAt i σ p e with
        | some .old | some (.result _) => some (x, some (inputs p σ e))
        | _ => some (x, none)
    (point, written, targets.map Prod.fst, seed, assigned)
  let demandAfter := fun (demands : List ((SPos × Nat) × List String)) (targets : List (SPos × Nat)) =>
    targets.flatMap fun q => (demands.lookup q).getD []
  let rec closeDemands : Nat → List ((SPos × Nat) × List String) → List ((SPos × Nat) × List String)
    | 0, demands => demands
    | fuel + 1, demands =>
      let next := transfers.foldr (init := demands) fun (point, written, targets, seed, assigned) acc =>
        let after := if written then [] else demandAfter acc targets
        let before := match assigned with
          | none => after
          | some (x, deps) => after.filter (· != x) ++ if after.contains x then deps.getD [] else []
        let old := (acc.lookup point).getD []
        let added := ((seed ++ before).filter fun x => !old.contains x).eraseDups
        if added.isEmpty then acc else (point, old ++ added) :: acc.filter (·.1 != point)
      if next == demands then demands else closeDemands fuel next
  let demands := closeDemands (points.length * c.kept.length + 1) []
  let carriedReads := transfers.filterMap fun (point, written, targets, _, assigned) =>
    match assigned with
    | some (x, some []) =>
      if !written && (demandAfter demands targets).contains x then some point else none
    | _ => none
  -- Each write has one fresh origin and at most one for each enclosing loop.
  { origins := close (points.length * (positions.length * (positions.length + 1) + 1) + 1) start
    takes
    takenLater := takenLater ++ carriedReads }

/-- The reading with these cells, their temporaries and possible last writes
shared by every query about the same cell. -/
def withCells (cells : List String) : MemberCtx :=
  let c := { c with cells, kept := if cells.isEmpty then [] else c.temporaries, held := [], writes := [] }
  let indices := List.range cells.length
  let c := { c with held := indices.map c.heldOf }
  { c with writes := indices.map fun i => .mk fun _ => c.writeAnalysis i }

/-- The reading of a member of a site, whose members may accumulate the
bindings `cells`. -/
def of (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (m : SoloMember)
    (cells : List String := []) (within : List InnerSite := []) (withheld : Withheld := {}) : MemberCtx :=
  let fn := FnReads.of prm src f
  let c := { fn with inner := declaredInside m f }
  withCells { toFnReads := c, outer, within, withheld, member := m, flow := .of fn, innerFlow := .mk fun _ => .of c } cells

/-- The reading of a function's whole body, whose cell is what its reference
parameter `x` leads to. -/
def body (prm : RowParams) (src : Source) (f : SourceFn) (x : String) : MemberCtx :=
  let c := MemberCtx.of prm src f [] (.statement [] [])
  withCells { c with through := true } [x]

/-! ## The view of a member -/

/-- What a statement does with the value of a cell [PAR-4]: `how` it
accumulates the cell, or none where it takes the present value or a result over
it into a temporary; and whether the value it gives names nothing of another
cell. -/
structure Accumulation where
  cell : Nat
  how : Option CellBy
  clean : Bool
  /-- Whether the value the statement reads of the cell is the old value an
  accumulating write of it takes [PAR-4]. -/
  taken : Bool := true

/-- Whether the value cell `i` holds before the statement at a position is an old
value an accumulating write of the member takes. A later write can take a saved
value across an iteration edge. Across branches, compare the possible origins
with those at one accumulating write, including their loop iterations. -/
def valueTaken (i : Nat) (p : SPos) : Bool :=
  (c.writes[i]?).any fun analysis =>
    let a := analysis.get
    (a.origins.lookup (p, 0)).any fun here =>
      a.takenLater.contains (p, 0) ||
        a.takes.any fun q => (a.origins.lookup q).any fun there => here.all there.contains

/-- What a statement that gives a whole place a value does with cell `i`:
accumulates it, by a row or a constant, or takes its value into a temporary. -/
def accumulatesCell (p : SPos) (n : Tree) (i : Nat) : Option Accumulation :=
  (c.stateAt i p).bind fun σ =>
    (c.assigned? p n).bind fun (r, e) =>
      let clean := (List.range c.cells.length).all fun j =>
        j == i || (c.stateAt j p).any fun τ => c.independent j τ p e
      if c.isCell r == some i then
        if n.prod != "set_stmt" then none
        else
          match constant? c.prm c.src e, c.valueAt i σ p e with
          | some v, _ => (c.cellType i).map fun _ => { cell := i, how := some (.mark v), clean }
          | none, some (.result how) => some { cell := i, how := some how, clean }
          | _, _ => none
      else
        match r, c.valueAt i σ p e with
        | .binding x, some .old =>
          if c.kept.contains x then some { cell := i, how := none, clean, taken := c.valueTaken i p } else none
        | .binding x, some (.result _) =>
          if c.kept.contains x then some { cell := i, how := none, clean, taken := c.valueTaken i p } else none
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
has left behind. -/
def misuses (p : SPos) (n : Tree) (i : Nat) : Bool :=
  (c.stateAt i p).any fun σ =>
    match c.assigned? p n with
    | none => (c.namedIn p n).any fun x => σ.held x != .clean
    | some (r, e) =>
      let kept := match r with
        | .binding x => c.kept.contains x
        | _ => false
      match c.valueAt i σ p e with
      | some .clean => false
      | some (.result _) =>
        !(kept || c.isCell r == some i) || !(c.accumulatesCell p n i).any (·.clean)
      | some _ => !kept
      | none => true

/-- An access of a statement that accumulates a cell or keeps its value, told as
such: its write of the cell, and its read of the present value, which reaches
that write or that temporary alone and is one an accumulating write takes. -/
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
  | .cellRead i _ => if i == x.cell && x.taken then { a with use := .cellRead i true } else a
  | _ => a

/-- A read of the cell of name `r` whose value may reach anything. -/
def otherRead (r : String) : FootAccess SitePlace := c.access c.member.region .read (c.cellPlace r)

/-- The nodes of each of the member's statements of its own, each with the
statement's position. -/
def nodes : List (SPos × Tree) := c.member.statementNodes c.f

/-- The reference variables declared outside the member that it names, but for a
reference parameter no assignment rebinds, whose referent the caller passed: it
is no binding of this activation. -/
def outerRefs : List String :=
  (namedBases c.f c.nodes).filter fun r =>
      !c.inner.contains r && isReference c.f ((fnPositions c.f).length + 1) r &&
        !(c.f.refParams.contains r && !rebindsRoot c.f (fnPositions c.f) r)

/-- The accesses of the statement at a position, those of the statements it
nests apart, those of a cell told as the statement accumulates it or keeps its
value (`Accumulation.tell`), a read of each cell whose value the statement
takes from a temporary for another use (`misuses`), which it alone tells, and
what the joins of the sites launched at the statement access (`joinAccesses`). -/
def statementAccesses (p : SPos) : List (FootAccess SitePlace) :=
  match c.stmt? p with
  | some s =>
    (c.accumulates p s).foldl (fun l x => l.map x.tell) (c.plainAccesses p s) ++
      (((c.cells.zipIdx.filter fun (_, i) => c.misuses p s i).map fun (r, _) => c.otherRead r) ++
        c.joinAccesses p)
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
      | .function g => judgedWaits c.prm c.f.name n ((c.src.fn? g).any (·.waits))
      | .external _ => judgedWaits c.prm c.f.name n ((instanceAt c.prm c.f.name n).all (·.waits))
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
def standaloneBoundaries : List BNode :=
  c.nodes.flatMap fun (_, n) =>
    if n.prod != "call" then []
    else
      match resolveCall c.prm c.src n with
      | .function g => boundaryNodesOf c.src g
      | .external _ =>
        let d := SiteTypes.read c.src
        let safe := (c.linkedAt? n).any fun decl =>
          (decl.params.map (·.2.2) ++ decl.results).all fun t =>
            d.freeOf .oneWordCell t && t.withArgs.all fun v =>
              match v with
              | .named _ _ _ fs => fs.isEmpty && d.freeOf .oneWordCell v
              | .param _ => false
              | _ => true
        if safe then [] else [.type 0]
      | .operation _ | .construction _ _ => []
      | _ => [.type 0]

/-- Resolved callables in statement order, a call through a formal giving the
formal. Operations and constructors have no declared call boundary. -/
def boundaryNames : List String :=
  (c.nodes.filterMap fun (_, n) =>
    if n.prod != "call" then none else
      match resolveCall c.prm c.src n with
      | .function g => some (judgedCallee c.prm c.f.name n g)
      | .external _ =>
        some (judgedCallee c.prm c.f.name n ((instanceAt c.prm c.f.name n).map (·.name) |>.getD ""))
      | .operation _ | .construction _ _ => none
      | _ => some "").eraseDups

def boundaries : List BNode :=
  match c.prm.boundaries with
  | none => c.standaloneBoundaries
  | some graph => c.boundaryNames.map fun name =>
    match graph.names.findIdx? (· == name) with
    | some i => .callable i
    | none => .type graph.words.length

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

/-- The output list the member's return row will use. -/
def outputs : List String :=
  boundRefs c.f c.member.region (scopeOfPoint c.f c.member.region 0)

/-- Every outlasting formation has a recipient. In particular a bare
assignment of unknown type cannot silently become a write of owned data. -/
def outputsKnown : Bool :=
  (c.member.positions c.f).all fun p =>
    let known := fun r => c.inner.contains r || (c.tys.lookup r matches some (.owned _)) ||
      ((c.tys.lookup r matches some (.ref _)) && c.outputs.contains r)
    (declaredBy c.f p).all known &&
      (c.formsAt p).all (fun b => known b.1) &&
      match c.stmt? p with
      | some (.node "set_stmt" (_ :: .node "place" [.node "pbase" [.leaf x]] :: _)) =>
        ((scopeAt c.f p).lookup x.text).any known
      | _ => true

/-- Whether an iteration binds a reference variable that outlives it: it
assigns or delivers to one declared outside, or to a variable whose type is not
known. Two iterations could each bind it, so a loop whose body does has no site
[PAR-2]. A reference declared inside the iteration is its own. -/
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
access with no place, or through a reference variable declared outside it; and of
a cell whose temporaries are not followed. -/
def unseen : List (FootAccess SitePlace) :=
  if c.cells.isEmpty then []
  else if c.accesses.any (·.place.isNone) || !c.outerRefs.isEmpty then c.cells.map c.otherRead
  else (c.cells.zipIdx.filter fun (_, i) => ((c.held[i]?).bind id).isNone).map fun (r, _) => c.otherRead r

/-- The bindings a node of the member names whole where it may accumulate one:
an assignment's target, and what a call of a function of the source borrows for
an argument. -/
def mayCell (n : Tree) : List String :=
  match n with
  | .node "set_stmt" (_ :: .node "place" [.node "pbase" [.leaf x]] :: _) => [x.text]
  | .node "call" ck =>
    match resolveCall c.prm c.src n with
    | .function _ => (callArgs ck).filterMap fun (_, a) =>
      match a.kids with
      | [.node "borrow_expr" [_, .node "place" [.node "pbase" [.leaf x]]]] => some x.text
      | _ => none
    | _ => []
  | _ => []

/-- The bindings of a cell's type declared outside the member that it may
accumulate, by their names on the machine. -/
def candidates : List String :=
  c.nodes.flatMap fun (p, n) => (mayCell c n).filterMap fun x =>
    (List.lookup x (scopeAt c.f p)).bind fun r =>
      if c.inner.contains r || ((c.tys.lookup r).bind cellTy?).isNone then none else some r

/-- The binding an assignment gives a constant, with the constant. -/
def markAt (p : SPos) (n : Tree) : Option (String × Owned) :=
  (wholeSet? n).bind fun (x, e) =>
    (List.lookup x (scopeAt c.f p)).bind fun r =>
      ((c.tys.lookup r).bind cellTy?).bind fun _ => (constant? c.prm c.src e).map (r, ·)

/-- The constants the member's statements give the binding `r`. -/
def marksOf (r : String) : List Owned :=
  (c.member.positions c.f).filterMap fun p =>
    ((c.stmt? p).bind (c.markAt p)).bind fun (x, v) => if x == r then some v else none

/-- The member's view. -/
def view : Member SitePlace :=
  { accesses := c.accesses ++ c.unseen, mayWait := c.waits, calls := c.boundaries, leaves := c.leaves }

end MemberCtx

/-- The view of a member of a site, inside the members `outer`, with whether
its obligations are proved, where the members may accumulate `cells`. A
statement of a run that moves a part out of a
binding (`partMove?`), whose owner the machine ends in a row of its own [WIN-3],
or that may bind a reference the list it hands back does not have
(`MemberCtx.outputsKnown`) has none. Nor has an iteration that binds one
declared outside it, nor an invariant: it is erased [GRAM-13], so control never
reaches it and a run that began with one would not be launched. `within` lists the sites granted
inside this member. -/
def memberOf (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (m : SoloMember)
    (cells : List String := []) (within : List InnerSite := []) : Option (Member SitePlace × Bool) :=
  let c := MemberCtx.of prm src f outer m cells within
  match m with
  | .statement _ p =>
    match posInfo f p with
    | none => none
    | some pi =>
      if (partMove? pi.scope pi.stmt).isSome || (!c.outputsKnown || pi.stmt.prod == "invariant_stmt") then none
      else some (c.view, c.proved)
  | .iteration _ => if c.bindsReference then none else some (c.view, c.proved)

/-! ## What a callee does with a reference parameter's referent -/

/-- A parameter summary cannot know which other writable scalar parameters
also receive cells. Check its operations against all of them together. -/
def MemberCtx.mixedOperands (c : MemberCtx) (x : String) : Bool :=
  match c.src.fnDecl? c.f.name with
  | none => true
  | some d =>
    let others := c.f.refParams.filter fun y =>
      y != x && (rowEntries d).any (fun e => e.param == y && e.writes) &&
      match c.tys.lookup y with
      | some (.ref (.one u)) => (cellTy? (.owned u)).isSome
      | _ => false
    if others.isEmpty then false else
      let together := c.withCells (x :: others)
      (c.member.positions c.f).any fun p =>
        (c.stmt? p).any fun n => (together.accumulatesCell p n 0).any fun a => !a.clean

/-- What the body of the function named `g` does with what its reference
parameter `x` leads to [PAR-4]. Its other parameters hold nothing of it: a call
that also gives a reference to the cell under another one tells that one's
entries of the row as reads or writes of the cell. A write of a constant counts
as another use (#2157), and so does everything of a body that this file does not
follow: one with an access of no place, one that gives `x` another referent, and
one that a tail transfer leaves. -/
def bodyUses (prm : RowParams) (src : Source) (g x : String) : List BodyUse :=
  match src.fn? g with
  | none => [.other]
  | some f =>
    let c := MemberCtx.body prm src f x
    if !f.refParams.contains x || c.mixedOperands x || rebindsRoot f (fnPositions f) x ||
        c.nodes.any (fun (_, n) => n.prod == "call" && hasLeaf n.kids "musttail") then [.other]
    else
      c.view.accesses.filterMap fun a =>
        match a.place, a.use with
        | none, _ => some .other
        | _, .opWrite _ row old clean => some (.op row old clean)
        | _, .cellRead _ old => some (.oldRead old)
        | _, .callWrite _ h y => some (.call h y)
        | _, .markWrite .. => some .other
        | _, _ => none

end Kernel
