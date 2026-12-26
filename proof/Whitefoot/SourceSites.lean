import Whitefoot.Rows
import Whitefoot.Concurrency
import Whitefoot.Places

/-!
# Overlap sites of a source, derived by the permission judgment (PAR-1)

The construct table's rows (`Rows.lean`) run a source's statements one after
another. This file reads, from a source's derivation tree, the view of each
call statement that the judgment of [PAR-1] reads (`Member`, in
`Permission.lean`). It derives sites from permitted runs of adjacent calls
in one block whose normal successors lead directly from one member to the
next (`sitesOf`). A join required between calls runs in the starting strand
[WAIT-3]. The resulting code (`SiteCode`) runs each such run as one overlap
site and uses the construct table's row at other points. Whether the
implementation takes a site's permission is a machine input (`Env.overlap`).
The code without sites runs the same source statement by statement.

A member's accesses are read from its whole statement, by the construct
table [GRAM-13]: for each node, the own accesses of the one row its form
selects, through the row's parallel-footprint column, so that a value read
from a place is a read of that place, a `move` a write of the place it
consumes, and a borrow and a literal no access; and, at a call of a function
of the source, the callee's declared effect row with each entry's reference
parameter replaced by the place its actual borrows [EFF-5]. A reference
passed on may depend on key sets, which naming it reads [PRE-1]; which ones
this file does not follow, so such an argument reads a place it does not
resolve. Evaluating a
statement's own arguments is part of that statement [PAR-1]. Each member
runs the ordinary call row with the caller's bindings in the store at the
member's step. Ignoring an argument read could permit a race with a
sibling's write.
This file resolves a place only as a binding of the body with no step; a
place it does not resolve, a node that selects no row or whose row's
parallel-footprint column differs, and an effect entry with a path below its
parameter give an access with no place, which overlaps every place
[PAR-1], so what is not read here is refused, never permitted. Two resolved
places are compared by the one overlap judgment, `overlapsR` [OWN-7].

The sites derived here hold only call statements. The launch supplies
their entry points and private references to the bindings their operands
name. Overlap of other statements under PAR-1 is outside this derivation.

The parts of the model this reads that are not built yet stand in here, each
on the side that refuses more: a member's obligations [DER-1] are proved only
when its callee has no requirement and its arguments select no step, which part
L9 replaces; a call's boundary reaches a one-word cell [TYPE-12] unless every
parameter and result type of its callee is a scalar, which part L3 replaces;
and the derivation's answers to the overlap judgment's questions (`Query`)
are all no. The views (`SiteCode.views`) and the places they stand for
(`siteDenotes`) are right for sites the entry's first activation reaches
once each, in their order in the source.
-/

namespace Kernel

-- Two accesses, and two members, compared field by field: the judgment
-- looks a member up among those whose obligations the stand-in leaves
-- unproved.
deriving instance DecidableEq for FootAccess
deriving instance DecidableEq for Member

/-! ## A call statement's view -/

/-- A place a site's view names: a root and its steps, a binding by the name
its binder has on the machine (`binderName`). -/
abbrev SitePlace := RPlace String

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

/-- The binding a `place` node names, when it is a binding of the scope with
no step. -/
def resolvedPlace (scope : List (String × String)) (p : Tree) : Option SitePlace :=
  match p.kids with
  | [.node "pbase" [.leaf x]] => (List.lookup x.text scope).map fun r => ⟨.binding r, []⟩
  | _ => none

/-- An access of use `u` of the place a `place` node names. A place this
file does not resolve has no place, and the evaluation of its steps, which
may read, adds a read with no place. -/
def placeAccess (scope : List (String × String)) (u : Use) (p : Tree) : List (FootAccess SitePlace) :=
  match resolvedPlace scope p with
  | some q => [{ use := u, place := some q }]
  | none => [{ use := u, place := none }, { use := .read, place := none }]

/-- What the evaluation of a borrowed place reads: nothing for a resolved
place [GRAM-13], a read with no place for one with steps. -/
def borrowAccess (scope : List (String × String)) (p : Tree) : List (FootAccess SitePlace) :=
  match resolvedPlace scope p with
  | some _ => []
  | none => [{ use := .read, place := none }]

/-- The place an argument atom borrows, when it is a borrow of a resolved
place. -/
def borrowedPlace (scope : List (String × String)) (a : Tree) : Option SitePlace :=
  match a.kids with
  | [.node "borrow_expr" [_, p]] => resolvedPlace scope p
  | _ => none

/-- One entry of a declared effect row: whether it writes, the reference
parameter its path is rooted at, and whether the path selects below that
parameter [EFF-1]. -/
structure EffectEntry where
  writes : Bool
  param : String
  below : Bool

/-- The declaration of a function of the source. -/
def Source.fnDecl? (src : Source) (name : String) : Option Tree :=
  src.decls.find? fun d => d.prod == "fn_decl" && (readFn d).name == name

/-- The entries of the effect row a function declaration writes [EFF-1]; an
entry of another shape counts as a write below a parameter no argument
names, and a declaration with no row as one such entry. -/
def rowEntries (d : Tree) : List EffectEntry :=
  let unknown : EffectEntry := { writes := true, param := "", below := true }
  match d.kids.find? (·.prod == "effects") with
  | none => [unknown]
  | some es =>
    (es.kids.filter (·.prod == "effect")).map fun e =>
      match e.kids.find? (·.prod == "effect_path") with
      | some ep =>
        match ep.kids with
        | .node "epbase" [.leaf x] :: rest => { writes := hasLeaf e.kids "writes", param := x.text, below := !rest.isEmpty }
        | _ => unknown
      | none => unknown

/-- The callee's effect row with each entry's reference parameter replaced by
the place its actual borrows [EFF-5]; an entry whose actual borrows no
resolved place, or whose path selects below the parameter, has no place. -/
def calleeRow (src : Source) (scope : List (String × String)) (name : String)
    (args : List (String × Tree)) : List (FootAccess SitePlace) :=
  match src.fnDecl? name with
  | none => [unresolvedWrite]
  | some d =>
    (rowEntries d).map fun e =>
      let u : Use := if e.writes then .write else .read
      if e.below then { use := u, place := none }
      else { use := u, place := (args.lookup e.param).bind (borrowedPlace scope) }

/-- The named arguments of a call of function `g`, each by the parameter it
is passed to. -/
def namedArgs (g : SourceFn) (kids : List Tree) : List (String × Tree) :=
  ((callArgs kids).zip g.params).map fun ((n, a), p) => (n.getD p, a)

-- spec PAR-1 6fac68b2e90805a0
/-- The reads of the key sets on which the references passed to a call's
reference parameters depend [PRE-1]: none for a borrow of a binding with no
step, which selects no entry of a map, and for any other argument a read with
no place, since this file does not follow the reference to where it was
formed. -/
def dependencyReads (scope : List (String × String)) (g : SourceFn)
    (args : List (String × Tree)) : List (FootAccess SitePlace) :=
  (args.filter fun (p, a) => g.refParams.contains p && (borrowedPlace scope a).isNone).map
    fun _ => { use := .read, place := none }

/-- The accesses of the nodes of a statement's tree, through the construct
table's parallel-footprint column [GRAM-13, PAR-1]. An `atom` is a literal,
a `move` of a place, a borrow or a place: each takes its own row, a place's
row only as the atom's last alternative, and the place a `move` consumes or a
borrow names adds no row of its own. A call takes the row its callee's class
selects and, when it calls a function of the source, that function's
effect row at its actuals [EFF-5] and the reads of the key sets its reference
arguments depend on (`dependencyReads`). Any other node takes its own row's
accesses and its children's. The own accesses of a literal, a borrow, a call
and any other node keep their use and have no place (`unplaced`); a node
whose row gives no footprint gives a write with no place. `fuel` bounds the
depth. -/
def treeAccesses (prm : RowParams) (src : Source) (scope : List (String × String)) :
    Nat → Tree → List (FootAccess SitePlace)
  | 0, _ => [unresolvedWrite]
  | _ + 1, .leaf _ => []
  | fuel + 1, .node p kids =>
    let n := Tree.node p kids
    let inner := kids.flatMap (treeAccesses prm src scope fuel)
    if p == "atom" then
      match kids with
      | [.leaf _] => kindsAt (ownKinds .function n) unplaced
      | [.leaf _, pl] => kindsAt (ownKinds .function n) fun k => placeAccess scope (footUse k) pl
      | [.node "borrow_expr" [b, pl]] =>
        kindsAt (ownKinds .function (.node "borrow_expr" [b, pl])) unplaced ++
          borrowAccess scope pl
      | [pl] =>
        if pl.prod == "place" then kindsAt (ownKinds .function pl) fun k => placeAccess scope (footUse k) pl
        else [unresolvedWrite]
      | _ => [unresolvedWrite]
    else if p == "call" then
      let callee := resolveCall prm src n
      let own := match calleeClass? callee with
        | some cls => kindsAt (ownKinds cls n) unplaced
        | none => [unresolvedWrite]
      let row := match callee with
        | .function name =>
          match src.fn? name with
          | some g =>
            calleeRow src scope name (namedArgs g kids) ++ dependencyReads scope g (namedArgs g kids)
          | none => [unresolvedWrite]
        | _ => []
      own ++ row ++ inner
    else
      match formOf n with
      | none => inner
      | some _ => kindsAt (ownKinds .function n) unplaced ++ inner

/-- Whether a node of a statement takes a row whose control has an edge that
leaves the statement other than by its normal continuation [GRAM-13]. -/
def leavesStatement (s : Tree) : Bool :=
  s.subtrees.any fun n =>
    (rowsOf .function n).any fun r =>
      match r.control with
      | .propagate | .returnSink | .deliver | .breakTarget | .continueTarget | .tailTransfer => true
      | _ => false

/-- The types a function declaration writes for its parameters and results,
each as its tokens' bytes, a reference's `&` left out. -/
def declTypes (d : Tree) : List String :=
  let typeText : Tree → String := fun n =>
    String.join (((n.tokens.drop 2).map (·.text)).filter (· != "&"))
  let params : List Tree := match d.kids.find? (·.prod == "param_list") with
    | some pl => pl.kids.filter (·.prod == "param")
    | none => []
  (params ++ d.kids.filter (·.prod == "result_binding")).map typeText

/-- The scalar types, whose values hold no one-word cell. -/
def scalarTypes : List String :=
  ["u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "bool", "unit"]

/-- The boundary nodes of a call of function `name` that part L3's
shared-access cell would judge [TYPE-12], standing in: one type node unless
every parameter and result type of its declaration is a scalar. -/
def boundaryNodesOf (src : Source) (name : String) : List BNode :=
  match src.fnDecl? name with
  | some d => if (declTypes d).all scalarTypes.contains then [] else [.type 0]
  | none => [.type 0]

/-- Whether the stand-in for part L9 proves every obligation of a call of
function `name` with these arguments [DER-1]: its declaration has no
requirement, and no argument selects a step, whose evaluation may be partial.
A postcondition is the callee's to prove and no obligation of the call
[CALL-6]. -/
def obligationsFree (src : Source) (name : String) (args : List (String × Tree)) : Bool :=
  (match src.fnDecl? name with
   | some d => !(d.kids.any fun k => k.prod == "contract_block" && hasNode k.kids "requires_clause")
   | none => false) &&
    args.all fun (_, a) => !(a.subtrees.any (·.prod == "psuffix"))

/-- The view of the statement at a position of a function, when it is a call
of a function of the source as a whole statement: its accesses, whether it
contains a waiting step, a waiting call here [WAIT-1], its boundary nodes and
whether it leaves other than by its normal continuation, with whether the
stand-in proves its obligations: it proves none of a statement that moves a
part out of a binding, of which the site makes no member (`siteMember`). -/
def memberOf (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) : Option (Member SitePlace × Bool) :=
  match posInfo f pos with
  | none => none
  | some pi =>
    let s := pi.stmt
    if s.prod != "expr_stmt" then none
    else
      match s.kids with
      | c :: _ =>
        match callOf prm src (.node "expr" [c]) with
        | some (g, as) =>
          some ({ accesses := treeAccesses prm src pi.scope ((s.tokens.length + 1) * 128) s,
                  mayWait := g.waits, calls := boundaryNodesOf src g.name, leaves := leavesStatement s },
                obligationsFree src g.name as && (partMove? pi.scope s).isNone)
        | none => none
      | [] => none

/-! ## The judgment and the sites -/

/-- The cells of the types the judgment of this file compares: it compares
only paths without a step, for which `judge` reads no cell; every cell here
is the one that separates least. -/
def siteCells : TypeCells String where
  copy := fun _ => false
  dropStatus := fun _ => .unavailable
  fields := fun _ => []
  variants := fun _ => []
  elem := fun _ => none
  window := fun _ => false
  subscript := fun _ => { injective := false, reads := true, slot := fun _ _ i => i }
  rangeKind := fun _ => none
  pageSize := fun _ => 0
  segmentExtent := fun _ _ _ => none
  segmented := fun _ => false
  handle := fun _ => false
  primitive := fun _ => true
  scalar := fun _ v => v.isInt 64 false
  releaseAction := fun _ => false
  word := "u64"

/-- The overlap judgment of two resolved places [OWN-7], the derivation
answering every question no. -/
def siteSeparate (p q : SitePlace) : Derived :=
  if overlapsR siteCells (fun _ => false) p q then .unproved else .proved

/-- A certificate's steps judged to form and state nothing: no site this file
derives carries a certificate. -/
def noSteps : StepJudge where
  form := fun _ => .ok []
  derive := fun _ => .ok []

/-- What the judgment reads of the parts not built yet, for members whose
obligations the stand-in proves except those listed (`unproved`): the one
overlap judgment for `separate`; a stand-in for the derivation of
obligations; no accumulation identity and no callee body, which only cells
the members accumulate read; and a boundary graph in which every type node
counts as reaching a one-word cell. No place, resolved or not, counts as
holding a shared handle [PAR-1]: a call whose callee has a parameter of a type
other than a scalar, without which it writes and consumes no such place, has a
boundary node (`boundaryNodesOf`), and that already refuses it. -/
def siteJudges (unproved : List (Member SitePlace)) : Judges SitePlace where
  separate := siteSeparate
  obligations := fun m => if unproved.contains m then .unproved else .proved
  separateWith := fun _ => siteSeparate
  steps := fun _ => noSteps
  basis := fun p q => !overlapsR siteCells (fun _ => false) p q
  identity := fun _ _ => false
  body := fun _ => []
  callees := []
  next := fun _ => []
  oneWord := fun _ => true
  nodes := []
  holdsHandle := fun _ => false

/-- The judges of a list of members, those whose obligations the stand-in
does not prove listed as unproved. -/
def judgesOf (ms : List (Member SitePlace × Bool)) : Judges SitePlace :=
  siteJudges ((ms.filter fun x => !x.2).map (·.1))

/-- A run of adjacent call statements of one block made an overlap site: the
function, the position of its first statement and how many statements it
holds. -/
structure SourceSite where
  fn : String
  first : SPos
  count : Nat
  deriving DecidableEq, Repr

/-- The positions of a site's statements, in order. -/
def SourceSite.positions (s : SourceSite) : List SPos :=
  (List.range s.count).map fun k => s.first.dropLast ++ [s.first.getLast?.getD 0 + k]

/-- Whether the statement at `p` of a site is its last or goes on at the next
one directly: its normal edge passes no join, invariant or header. The machine
goes from each member to the next, so what stood between them it would never
run. -/
def SourceSite.leadsOn (s : SourceSite) (f : SourceFn) (p : SPos) : Bool :=
  s.positions.getLast? == some p ||
    decide (followingWith f.body p = some ((p.dropLast ++ [p.getLast?.getD 0 + 1], 0), []))

/-- Whether each statement of a site but the last goes on at the next one
directly (`SourceSite.leadsOn`). -/
def SourceSite.direct (src : Source) (s : SourceSite) : Bool :=
  match src.fn? s.fn with
  | some f => s.positions.all (s.leadsOn f)
  | none => false

/-- The views of a site's members, when each of its statements is a call
statement. -/
def SourceSite.members (prm : RowParams) (src : Source) (s : SourceSite) : Option (List (Member SitePlace × Bool)) :=
  match src.fn? s.fn with
  | some f => s.positions.mapM (memberOf prm src f)
  | none => none

/-- Whether [PAR-1] permits a run of statements to overlap: each is a call
statement, and the judgment permits the run of their views. -/
def runPermitted (prm : RowParams) (src : Source) (s : SourceSite) : Bool :=
  match s.members prm src with
  | some ms => (SiteView.run (ms.map (·.1))).permits (judgesOf ms)
  | none => false

/-- How many statements from index `i` of the block at `b` of `f` the
longest permitted run holds, or 1 when no run of two can start there. An
extension needs a direct normal successor to the next member
(`SourceSite.direct`), so a join [WAIT-3] stays in the starter between
sites. -/
def runLength (prm : RowParams) (src : Source) (f : SourceFn) (b : SPos) (i len : Nat) : Nat :=
  (List.range (len - i + 1)).foldl (fun best count =>
    let s : SourceSite := ⟨f.name, b ++ [i], count⟩
    if best + 1 == count && s.direct src && runPermitted prm src s then count
    else best) 1

/-- The sites of the block at `b` of `f`, which holds `len` statements: from
each index not yet in a site, the longest permitted run, when it holds two
statements or more. `fuel` bounds the scan. -/
def blockSites (prm : RowParams) (src : Source) (f : SourceFn) (b : SPos) (len : Nat) : Nat → Nat → List SourceSite
  | 0, _ => []
  | fuel + 1, i =>
    if len ≤ i then []
    else
      let k := runLength prm src f b i len
      if 2 ≤ k then ⟨f.name, b ++ [i], k⟩ :: blockSites prm src f b len fuel (i + k)
      else blockSites prm src f b len fuel (i + 1)

/-- The position of every block of a function: its body, and each block of
each of its statements. -/
def SourceFn.blockPositions (f : SourceFn) : List SPos :=
  [] :: (bodyPositions f.body).flatMap fun q =>
    match stmtAt f.body q with
    | some s => (List.range (blocksOf s).length).map fun k => q ++ [k]
    | none => []

/-- The overlap sites of a source: in each block of each function, the
maximal runs permitted by [PAR-1] whose adjacent call statements have direct
normal successors between them. The scan starts at the block's first
statement. -/
def sitesOf (prm : RowParams) (src : Source) : List SourceSite :=
  src.fns.flatMap fun f =>
    f.blockPositions.flatMap fun b =>
      match blockAt f.body b with
      | some ss => blockSites prm src f b ss.length ss.length 0
      | none => []

/-! ## The code with its sites -/

/-- The member's first point keeps the caller, in whose activation its
operands are selected. -/
def SourceSite.entry (s : SourceSite) (caller : ActId) (p : SPos) : SourcePt :=
  { fn := s.fn, pos := p, caller := some caller }

/-- The member can name the caller's bindings used in its operands,
including offsets. Give it a private reference to each distinct root.
No selector is evaluated and no binding's contents are read here. -/
def memberBindings (caller : ActId) (pi : PosInfo) : List (String × Held) :=
  let names := pi.stmt.subtrees.filterMap fun
    | .node "pbase" [.leaf x] => List.lookup x.text pi.scope
    | _ => none
  names.eraseDups.map fun n => ("%arg." ++ n, Held.ref (Place.binding caller n))

/-- Check the same whole-statement call shape as the permission view,
including for a site supplied independently of the judgment. A member that
moves a part of a binding is refused: the view resolves no such place, and
the binding it ends is released in a row of its own [WIN-3]. So is one that
does not lead to the next directly (`SourceSite.leadsOn`), as where a started
call is joined between them [WAIT-3]. -/
def siteMember (prm : RowParams) (src : Source) (s : SourceSite) (f : SourceFn)
    (caller : ActId) (p : SPos) : Except String (SourcePt × List (String × Held)) :=
  match posInfo f p with
  | none => .error "no statement at a member's position"
  | some pi =>
    match pi.stmt.kids with
    | [] => .error "a member with no call"
    | call :: _ =>
      match partMove? pi.scope pi.stmt with
      | some _ => .error "a member that moves a part of a binding"
      | none =>
        if pi.stmt.prod == "expr_stmt" && (callOf prm src (.node "expr" [call])).isSome then
          if s.leadsOn f p then .ok (s.entry caller p, memberBindings caller pi)
          else .error "a member that the next does not directly follow"
        else .error "a member that is no call of a function of the source"

/-- Launch the statements in source order. The starter takes the final
statement's normal edge once all members have completed. -/
def siteRow (prm : RowParams) (src : Source) (s : SourceSite) (act : ActId) : Row SourcePt :=
  match src.fn? s.fn with
  | none => .outside "a site in no function of the source"
  | some f =>
    match s.positions.mapM (siteMember prm src s f act) with
    | .error why => .outside why
    | .ok ms =>
      match s.positions.getLast?.bind (fun p => (followingWith f.body p).map (p, ·)) with
      | none => .outside whyNormalExit
      | some (last, target) =>
        let next := stmtContinuation posInfo f last target
        .finish (.overlap ms [] { fn := s.fn, pos := next.1.1, phase := next.1.2 })

/-- The point at which the member at `pt`, a call of `g`, returns. -/
def memberReturn (prm : RowParams) (g : SourceFn) (fn : String) (pos : SPos) (caller : ActId) : SourcePt :=
  { fn, pos, phase := if (prm.discarded { fn, pos } g).isSome then discardPhase else memberReturnPhase,
    caller := some caller }

theorem memberReturn_returns (prm : RowParams) (g : SourceFn) (fn : String) (pos : SPos) (caller : ActId) :
    (memberReturn prm g fn pos caller).returnsMember = true := by
  simp only [memberReturn, SourcePt.returnsMember]
  split <;> rfl

/-- Evaluate a member's call in the saved caller's activation. Its
continuation returns from the member and leaves the source edge to the
starter. As at the launch (`siteMember`), a statement that moves a part of a
binding is refused. -/
def memberCallRow (prm : RowParams) (src : Source) (pt : SourcePt) (caller : ActId) : Row SourcePt :=
  match (src.fn? pt.fn).bind (fun f => posInfo f pt.pos) with
  | none => .outside whyNormalExit
  | some pi =>
    if pi.stmt.prod == "expr_stmt" then
      match partMove? pi.scope pi.stmt with
      | some _ => .outside "a member that moves a part of a binding"
      | none =>
        match pi.stmt.kids.head?.bind (fun call => callOf prm src (.node "expr" [call])) with
        | some (g, args) =>
          let resume := pi.next.map fun _ => memberReturn prm g pt.fn pt.pos caller
          callRow (fun q _ => q) prm src caller pi.scope pi.fuel g args [] resume
        | none => .outside "a member with no call of a function of the source"
    else .outside "a member that is no expression statement"

/-- A source's code, `base`, with runs of its statements made overlap
sites. -/
structure SiteCode where
  base : SourceCodeK
  sites : List SourceSite

/-- An ordinary point can start a site. The member's phase-zero entry
and its return belong to the site containing its statement. Both, and no
other point, carry the caller. -/
def SiteCode.siteAt (c : SiteCode) (pt : SourcePt) : Option SourceSite :=
  c.sites.find? fun s => s.fn == pt.fn &&
    if pt.caller.isSome then (pt.phase == 0 || pt.returnsMember) && s.positions.contains pt.pos
    else s.first == pt.pos && pt.phase == 0

/-- The member runs its statement in the current store, selecting the
caller's bindings. The machine records its accesses under its own origin. -/
def SiteCode.rowAt (c : SiteCode) (pt : SourcePt) (act : ActId) : Row SourcePt :=
  match c.siteAt pt with
  | none => sourceRowOf c.base.params c.base.source posInfo pt act
  | some s =>
    match pt.caller with
    | some caller =>
      if pt.returnsMember then .finish (.ret [])
      else memberCallRow c.base.params c.base.source pt caller
    | none => siteRow c.base.params c.base.source s act

instance : Code SiteCode SourcePt where
  entry c := c.base.source.entryPt
  rowAt := SiteCode.rowAt

/-- A source's code with the sites the judgment derives for it. -/
def siteCodeOf (base : SourceCodeK) : SiteCode :=
  ⟨base, sitesOf base.params base.source⟩

/-- The judges of a code's sites: those of all their members. -/
def SiteCode.judges (c : SiteCode) : Judges SitePlace :=
  judgesOf (c.sites.flatMap fun s => (s.members c.base.params c.base.source).getD [])

/-- The view of each site of a code whose entry reaches the code's sites in
their order, each once, and calls no function with a site: the first overlap
case is one. The key, an origin and how many sites it reached before, names a
site of no other code, so statements about any source read the view at the
launch (`viewsAt`, `LaunchViews.lean`). -/
def SiteCode.views (c : SiteCode) : Views SitePlace := fun o n =>
  if o.isEmpty then
    match c.sites[n]? with
    | some s => .run (((s.members c.base.params c.base.source).getD []).map (·.1))
    | none => .run []
  else .run []

/-- The place a view's place stands for at a site the root context reaches in
the entry's activation `act` (`EntryStart.act`): the binding of that
activation it names. A binding is found through no word. -/
def siteDenotesIn (act : ActId) : Denotes SitePlace := fun o _ =>
  { place := fun _ q x => o = [] ∧ ∃ r, q = ⟨.binding r, []⟩ ∧ x = Place.binding act r
    words := fun _ _ _ => False }

/-- `siteDenotesIn` as a function: the place a view's place stands for, if
any (`sitePlaceIn_eq_some_iff`). -/
def sitePlaceIn? (act : ActId) (o : StrandId) (_ _ : Nat) (q : SitePlace) : Option Place :=
  match o, q with
  | [], ⟨.binding r, []⟩ => some (Place.binding act r)
  | _, _ => none

/-- The places a view stands for where the entry receives nothing, so that
its activation is the root context's first. -/
def siteDenotes : Denotes SitePlace := siteDenotesIn ([], 0)

def sitePlace? : StrandId → Nat → Nat → SitePlace → Option Place := sitePlaceIn? ([], 0)

/-! ## The code with sites and the code without -/

section Bridge

variable {C₁ C₂ P : Type} [Code C₁ P] [Code C₂ P]

/-- Two codes with the same row at every point take the same step from every
machine. -/
theorem rowStep_of_rows {c₁ : C₁} {c₂ : C₂} (h : ∀ pt act, Code.rowAt c₁ pt act = Code.rowAt c₂ pt act)
    (env : Env) (m : Machine P) (st : Strand P) : rowStep c₁ env m st = rowStep c₂ env m st := by
  have hr : (Code.rowAt c₁ : P → ActId → Row P) = Code.rowAt c₂ := funext fun pt => funext (h pt)
  unfold rowStep
  rw [hr]

theorem stepStrand_of_rows {c₁ : C₁} {c₂ : C₂} (h : ∀ pt act, Code.rowAt c₁ pt act = Code.rowAt c₂ pt act)
    (env : Env) (m : Machine P) (s : StrandId) : stepStrand c₁ env m s = stepStrand c₂ env m s := by
  have hr : rowStep c₁ env = rowStep c₂ env := funext fun m => funext (rowStep_of_rows h env m)
  unfold stepStrand
  rw [hr]

theorem stepBy_of_rows {c₁ : C₁} {c₂ : C₂} (h : ∀ pt act, Code.rowAt c₁ pt act = Code.rowAt c₂ pt act)
    (env : Env) (m : Machine P) (s : StrandId) : stepBy c₁ env m s = stepBy c₂ env m s := by
  unfold stepBy
  rw [stepStrand_of_rows h]

end Bridge

/-- At a point outside site launch, member entry and member return,
a code with sites has its source's row. -/
theorem SiteCode.rowAt_base {c : SiteCode} {pt : SourcePt} (h : c.siteAt pt = none) (act : ActId) :
    Code.rowAt c pt act = Code.rowAt c.base pt act := by
  show SiteCode.rowAt c pt act = sourceRowOf c.base.params c.base.source posInfo pt act
  simp only [SiteCode.rowAt, h]

/-- A code with no site takes the steps of its source's code. -/
theorem SiteCode.stepBy_nil {c : SiteCode} (h : c.sites = []) (env : Env) (m : Machine SourcePt) (s : StrandId) :
    stepBy c env m s = stepBy c.base env m s :=
  stepBy_of_rows (fun pt act => SiteCode.rowAt_base (by simp [SiteCode.siteAt, h]) act) env m s

/-- A code with sites starts where its source's code starts. -/
theorem SiteCode.start_base (c : SiteCode) : (Machine.start c : Machine SourcePt) = Machine.start c.base :=
  rfl

end Kernel
