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

Where the reading is given bindings that a site's members may accumulate
(`MemberCtx.cells`), each access of one is told as [PAR-4] judges it: a write
that accumulates it (`cellWrite?`), with the read of its old value, and any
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
  withheld : Withheld := {}
  deriving DecidableEq, Repr

/-- What a place names, whoever accesses it: its root and steps, its offsets, any
current target and the function they are of. -/
def SitePlace.storage (p : SitePlace) : TargetPlace × String := (p.toTargetPlace, p.fn)

/-- A binding as a place, of a type that holds no shared handle. -/
def SitePlace.binding (r : String) : SitePlace := { place := ⟨.binding r, []⟩ }

/-- What the reading of a member's accesses takes besides its function's: the
member, those it lies in, the outermost first, and what each reference variable
may refer to with offsets read at this member's boundary. -/
structure MemberCtx extends FnReads where
  outer : List SoloMember
  member : SoloMember
  /-- The function's table, shared with the ledger for all outside variables. -/
  flow : RefFlow
  /-- Only a reference declared inside needs the member's choice of holder. -/
  innerFlow : Thunk RefFlow
  within : List (List SoloMember) := []
  withheld : Withheld := {}
  /-- The bindings the site may accumulate, in cell order. -/
  cells : List String := []

def MemberCtx.of (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (m : SoloMember)
    (cells : List String := []) (within : List (List SoloMember) := []) (withheld : Withheld := {}) : MemberCtx :=
  let fn := FnReads.of prm src f
  let c := { fn with inner := declaredInside m f }
  { toFnReads := c, outer, cells, within, withheld, member := m, flow := .of fn, innerFlow := .mk fun _ => .of c }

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
  | .index t _ => (siteRangeKind t).isSome
  | _ => false

/-- Whether a step selects a field, an element or a range of an array or run. -/
def isKept : StepR String → Bool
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

/-- A resolved place as a view names it, for an access of the statement at a
position. -/
def name (p : SPos) (q : ResolvedPlace) : SitePlace :=
  { toTargetPlace := q.toTargetPlace, fn := c.f.name, path := c.pathAt p, depth := c.outer.length,
    here := p, mayHold := !q.ty.any (handleFree c.src), withheld := c.withheld }

/-- The number of the cell a place is of, if any. -/
def cellOf (q : ResolvedPlace) : Option Nat :=
  match q.place.root with
  | .binding r => c.cells.findIdx? (· == r)
  | _ => none

/-- An access of use `u` as one of cell `i` that does not accumulate it. -/
def otherUse (i : Nat) (u : Use) : Use := if u.writes then .markWrite i "" false else .cellRead i false

/-- An access of a resolved place, the member's own where its root is a
binding declared inside the member. One of a cell is told as an access that
does not accumulate it, of the whole cell. -/
def access (p : SPos) (u : Use) (q : ResolvedPlace) : FootAccess SitePlace :=
  { use := ((c.cellOf q).map fun i => otherUse i u).getD u,
    place := some (if (c.cellOf q).isSome then c.name p { q with place := ⟨q.place.root, []⟩, offsets := [], current := none } else c.name p q),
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

/-- An access of use `u` of each place a `place` node may name. A place this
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
does not resolve. A borrow of a cell counts as a read of it, since what the
reference reaches is not followed. -/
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

/-- The callee's effect row with each entry's reference parameter replaced by
each place its actual may refer to [EFF-5]; an entry whose actual refers to no
resolved place, or whose path selects below the parameter, has no place. -/
def calleeRow (p : SPos) (entry : Bool) (name : String) (args : List (String × Tree)) : List (FootAccess SitePlace) :=
  match c.src.fnDecl? name with
  | none => [unresolvedWrite]
  | some d =>
    (rowEntries d).flatMap fun e =>
      let u : Use := if e.writes then .write else .read
      let places := if e.below then [none] else ((args.lookup e.param).map (c.referredPlaces p entry)).getD [none]
      places.map fun
        | some q => c.access p u q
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

/-- A write of a cell that accumulates it [PAR-4]: the cell's number, how, and
whether the statement reads the old value once and its other operand names no
cell. -/
structure Accumulation where
  cell : Nat
  how : CellBy
  old : Bool
  clean : Bool

/-- The binding, by its name on the machine, that a statement at a position
writes by a form that accumulates it, how, and the operand beside its old
value. -/
def cellWriteAt (p : SPos) (n : Tree) : Option (String × CellBy × Option Tree) :=
  (wholeSet? n).bind fun (x, e) =>
    (List.lookup x (scopeAt c.f p)).bind fun r =>
      ((c.tys.lookup r).bind cellTy?).bind fun t =>
        (cellWrite? c.prm c.src t x e).map fun (how, operand) => (r, how, operand)

/-- The bindings a tree at a position names. -/
def namedIn (p : SPos) (t : Tree) : List String :=
  t.subtrees.filterMap fun
    | .node "pbase" [.leaf y] => List.lookup y.text (scopeAt c.f p)
    | _ => none

/-- The accumulation a statement makes of one of the cells, if it makes one. -/
def accumulates (p : SPos) (n : Tree) : Option Accumulation :=
  (c.cellWriteAt p n).bind fun (r, how, operand) =>
    (c.cells.findIdx? (· == r)).map fun i =>
      let named := operand.toList.flatMap (c.namedIn p)
      { cell := i, how, old := operand.isSome && !named.contains r, clean := !named.any c.cells.contains }

/-- An access of a statement that accumulates a cell, told as such: its write of
the cell, and its read of the old value, which reaches that write alone. -/
def Accumulation.tell (x : Accumulation) (a : FootAccess SitePlace) : FootAccess SitePlace :=
  match a.use with
  | .markWrite i _ _ =>
    if i == x.cell then
      { a with use := match x.how with
          | .op _ _ => .opWrite i x.how.key true x.clean
          | .mark _ => .markWrite i x.how.key true }
    else a
  | .cellRead i _ => if i == x.cell && x.old then { a with use := .cellRead i true } else a
  | _ => a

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
          | some g => c.calleeRow p entry name (namedArgs g kids) ++ c.dependencyReads p entry g (namedArgs g kids)
          | none => [unresolvedWrite]
        | _ => []
      own ++ row ++ visit entry kids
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

/-! ## The view of a member -/

/-- The statement at a position. -/
def stmt? (p : SPos) : Option Tree := (stmtAt c.f.body p).map (·.stmt)

/-- The nodes of each of the member's statements of its own, each with the
statement's position. -/
def nodes : List (SPos × Tree) := c.member.statementNodes c.f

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
nests apart. One that accumulates a cell tells its accesses of it so
(`Accumulation.tell`), and it alone. -/
def statementAccesses (p : SPos) : List (FootAccess SitePlace) :=
  match c.stmt? p with
  | some s =>
    let own := c.treeAccesses p ((s.tokens.length + 1) * 128) true s
    match c.accumulates p s with
    | some x => own.map x.tell
    | none => own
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
access with no place, or through a reference variable declared outside it. -/
def unseen : List (FootAccess SitePlace) :=
  if c.cells.isEmpty then []
  else if c.accesses.any (·.place.isNone) || !c.outerRefs.isEmpty then
    c.cells.map fun r => c.access c.member.region .read { place := ⟨.binding r, []⟩, ty := c.tys.lookup r }
  else []

/-- The bindings declared outside the member that a statement of it writes by a
form that accumulates one, each with how. -/
def cellWrites : List (String × CellBy) :=
  (c.member.positions c.f).filterMap fun p =>
    (c.stmt? p).bind fun s => (c.cellWriteAt p s).bind fun (r, how, _) =>
      if c.inner.contains r then none else some (r, how)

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
    (cells : List String := []) (within : List (List SoloMember) := []) : Option (Member SitePlace × Bool) :=
  let c := MemberCtx.of prm src f outer m cells within
  match m with
  | .statement _ p =>
    match posInfo f p with
    | none => none
    | some pi =>
      if (partMove? pi.scope pi.stmt).isSome || (c.bindsReference || pi.stmt.prod == "invariant_stmt") then none
      else some (c.view, c.proved)
  | .iteration _ => if c.bindsReference then none else some (c.view, c.proved)

end Kernel
