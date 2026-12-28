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

A place is resolved (`readPlace`) to a binding or to a reference parameter's
target with field and element steps. A reference variable that no assignment
rebinds stands for the place it was formed from [REF-1]. An element's offset is
a symbol, whose meaning the place keeps beside it (`SiteOffset`): a literal, the
value a binding holds where the statement that evaluates it begins, or one that
the formation of a reference declared outside the member captured. A place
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

What the parts of the model this reads that are not built yet would give stands
in here, each on the side that refuses more: a call's boundary reaches a
one-word cell [TYPE-12] unless every parameter and result type of its callee is
a scalar or a fixed array of scalars; only an `Array` has elements; a field is known by its name alone,
where one struct of the source declares it; and a place holds a shared handle
unless its type is known to hold none (all part L3, #762).
-/

namespace Kernel

-- Two accesses, and two members, compared field by field: the judges look a
-- member up among those whose obligations are not proved.
deriving instance DecidableEq for FootAccess
deriving instance DecidableEq for Member

/-! ## Places -/

/-- Where a reference variable keeps an offset its formation captured: the
slot of its place that `after` more path components follow, or, of a run, the
first of its elements or the one after its last. -/
inductive HeldPart where
  | slot (after : Nat)
  | first
  | stop
  deriving DecidableEq, Repr

/-- What an element's offset, or an end of a range, is: a literal; the value the binding `root` holds
where the statement at `here` begins; or, of a reference variable `holder` that
the member finds formed, the value `root` had where the statement at `formed`
formed it, which the variable keeps in its part `part` [REF-1]. An offset among
the elements of a run is counted in the run that the variable `within` holds. -/
inductive SiteOffset where
  | lit (n : Nat)
  | value (root : String) (here : SPos)
  | captured (root : String) (formed : SPos) (holder : String) (part : HeldPart)
    (within : Option String)
  deriving DecidableEq, Repr

/-- Whether the member's own run reads an offset; a literal and a captured one
are what they are at its launch. -/
def SiteOffset.isRead : SiteOffset → Bool
  | .value .. => true
  | _ => false

/-- A place a site's view names: a root and its steps, a binding by the name
its binder has on the machine (`binderName`). The symbol `Sym.at i` in its
steps is its offset number `i`. It says too where the access is made, since two
members' places are compared in what each has established there [PAR-1]: the
function, the position `here` of the statement, and the members the statement
lies in, the outermost first, of which the first `depth` are those the site lies
in, the next is the site's own and the rest are of sites granted inside it.
`withheld` is what the site's own member does not know, where it is judged though
some obligation of it is not proved [PAR-3]. `mayHold` says that a value of the place may
hold a shared handle. -/
structure SitePlace where
  place : RPlace String
  offsets : List SiteOffset := []
  fn : String := ""
  path : List SoloMember := []
  depth : Nat := 0
  here : SPos := []
  mayHold : Bool := false
  withheld : Withheld := {}
  deriving DecidableEq, Repr

/-- What a place names, whoever accesses it: its root and steps, its offsets and
the function they are of. -/
def SitePlace.storage (p : SitePlace) : RPlace String × List SiteOffset × String := (p.place, p.offsets, p.fn)

/-- A binding as a place, of a type that holds no shared handle. -/
def SitePlace.binding (r : String) : SitePlace := { place := ⟨.binding r, []⟩ }

/-- A place as it is resolved, with its type where that is known. -/
structure ResolvedPlace where
  place : RPlace String
  offsets : List SiteOffset := []
  ty : Option MT := none

/-- The name the cells of this file give an `Array` (`siteCells`). -/
def arrayCell : String := "array"

/-- What the reading of a member's accesses takes: the member, those it lies in,
the outermost first, the type of each binding of the function and the bindings
that the member's own block, or a block inside it, declares. `cells` lists the bindings they may accumulate.
`within` are the
members of the sites granted inside it, each by the whole path that leads to it,
which its accesses there are read through [PAR-1], and `withheld` is what it does
not know of itself (`SitePlace.withheld`). -/
structure MemberCtx where
  prm : RowParams
  src : Source
  f : SourceFn
  outer : List SoloMember
  member : SoloMember
  tys : List (String × MT)
  inner : List String
  within : List (List SoloMember) := []
  withheld : Withheld := {}
  cells : List String := []

/-- What the statement at a position declares for the statements after it. -/
def declaredBy (f : SourceFn) (p : SPos) : List String :=
  match stmtAt f.body p with
  | some s => (bindsAfter s).map (binderName · p)
  | none => []

/-- The positions of a member's statements. -/
def SoloMember.positions (m : SoloMember) (f : SourceFn) : List SPos :=
  (fnPositions f).filter fun p => m.region.isPrefixOf p

/-- The bindings a member's block or a block inside it declares, an iteration's
binder among them: storage the member creates [PAR-2]. What a statement of a
run itself declares is not among them, since the statements after it name
it. -/
def declaredInside (m : SoloMember) (f : SourceFn) : List String :=
  (match m with
    | .iteration q => ((stmtAt f.body q).map fun s => (bindsIn s.stmt 0).map (binderName · (q ++ [0]))).getD []
    | .statement .. => []) ++
  (m.positions f).flatMap fun p =>
    (if p == m.region then [] else declaredBy f p) ++
      match stmtAt f.body p with
      | some s => (List.range (blocksOf s).length).flatMap fun k => (bindsIn s k).map (binderName · (p ++ [k]))
      | none => []

def MemberCtx.of (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (m : SoloMember)
    (cells : List String := []) (within : List (List SoloMember) := []) (withheld : Withheld := {}) : MemberCtx :=
  { prm, src, f, outer, member := m, tys := secondCaseBindings src f prm, inner := declaredInside m f, within, withheld, cells }

/-- The members the statement at a position lies in, the outermost first: the
longest of the paths granted inside the member that lead to it, and the member's
own where none does. -/
def MemberCtx.pathAt (c : MemberCtx) (p : SPos) : List SoloMember :=
  (c.within.filter fun path => path.getLast?.any fun m => m.region.isPrefixOf p).foldl
    (fun best path => if best.length < path.length then path else best) (c.outer ++ [c.member])

/-- Whether a type is known to hold no shared handle. A reference is none, and
the write of a reference variable writes nothing of its referent [REF-1]. -/
def handleFree : MT → Bool
  | .owned (.int ..) | .owned .unit => true
  | .owned t => t == Ty.bool || t == exitStatusTy || (elementOf? (.owned t)).isSome
  | .ref _ => true
  | _ => false

/-- The position of a field in its struct, where one struct of the source alone
declares a field of that name and the name is no measure's. -/
def fieldIndex (src : Source) (x : String) : Option Nat :=
  if ["len", "cap", "pages", "head"].contains x then none
  else
    match src.structs.filter fun s => s.2.contains x with
    | [(_, fields)] => fields.findIdx? (· == x)
    | _ => none

/-- Whether a step is a field or an element of an array. -/
def isPlain : StepR String → Bool
  | .field _ => true
  | .index t _ => t == arrayCell
  | _ => false

/-- Whether a step is a field, or an element or a range of an array, the steps
the places of `MemberCtx.readPlace` have. -/
def isKept : StepR String → Bool
  | .range t _ _ => t == arrayCell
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
disjoint [OWN-7, EFF-5]. -/
def rowSeparates (src : Source) (p q : SitePlace) : Bool :=
  p.place.steps.all isKept && q.place.steps.all isKept &&
    match p.place.root, q.place.root, src.fnDecl? p.fn with
    | .refParam x, .refParam y, some d =>
      let names := fun (written : Bool) (z : String) (r : SitePlace) =>
        (rowEntries d).any fun e => (e.writes || !written) && e.covers src z r.place.steps
      p.fn == q.fn && x != y && ((names true x p && names false y q) || (names false x p && names true y q))
    | _, _, _ => false

/-- The place a reference variable of the source refers to, as a place. -/
def referentPlaceOf (x : Tok) : Tree := .node "place" [.node "pbase" [.leaf x], .node "psuffix" [wordLeaf "^"]]

/-- Where a `let` gives the binding `r` the reference it holds, and the place
that refers to: the one it borrows, or the referent of the reference variable it
copies. -/
def formedFrom (f : SourceFn) (r : String) : Option (SPos × Tree) :=
  (fnPositions f).findSome? fun p =>
    if !(declaredBy f p).contains r then none
    else
      let rhs : Option Tree :=
        (stmtAt f.body p).bind fun s => s.stmt.kids.find? (·.prod == "ordinary_let_rhs")
      let value : Option Tree := rhs.bind fun t => t.kids.find? (·.prod == "expr")
      match value with
      | some (.node _ [.node "atom" [.node "borrow_expr" [_, q]]]) => some (p, q)
      | some (.node _ [.node "atom" [.node "place" [.node "pbase" [.leaf x]]]]) => some (p, referentPlaceOf x)
      | _ => none

/-- How many components of a path a field or an element step selects. -/
def stepWidth : StepR String → Nat
  | .field _ => 1
  | .index .. => 2
  | _ => 0

/-- Whether a step selects a run of elements. -/
def selectsRun : StepR String → Bool
  | .range .. => true
  | _ => false

/-- Where a reference variable keeps offset `n` of the place it was formed for,
which has these steps, and the variable that holds the run the offset is
counted in, if it is counted in one. The borrow wrote the last `own` steps, below the referent
of the variable `through` where it goes through one. The variable keeps no
offset counted in a run that the borrow itself forms. -/
def capturedPart (through : Option String) (own n : Nat) (steps : List (StepR String)) :
    Option (HeldPart × Option String) :=
  (steps.findIdx? (·.syms.contains (.at n))).bind fun k =>
    let after := steps.drop (k + 1)
    let within : Option (Option String) :=
      if (steps.take k).getLast?.any selectsRun then
        if k + own == steps.length then through.map some else none
      else some none
    match steps[k]? with
    | some (.index ..) => if after.all isPlain then within.map (HeldPart.slot (after.map stepWidth).sum, ·) else none
    | some (.range _ lo _) =>
      if after.isEmpty then within.map (if lo == .at n then HeldPart.first else HeldPart.stop, ·) else none
    | _ => none

/-- The reference variable that a place written at a position of a function goes
through, if it goes through one, and how many steps it writes below that
variable's referent or its base. -/
def writtenBelow (f : SourceFn) (p : SPos) (t : Tree) : Option String × Nat :=
  match t.kids with
  | .node "pbase" [.leaf x] :: s :: rest =>
    if isReferentStep s then ((scopeAt f p).lookup x.text, rest.length) else (none, rest.length + 1)
  | _ => (none, 0)

/-- The place `borrowed` that a borrow at `formed` names, as the variable
`holder` it formed keeps it: each offset the borrow evaluated is one the
variable captured. The offsets of a reference the borrow goes through stay that
variable's. -/
def ResolvedPlace.heldBy (q : ResolvedPlace) (f : SourceFn) (holder : String) (formed : SPos) (borrowed : Tree) :
    Option ResolvedPlace :=
  let (through, own) := writtenBelow f formed borrowed
  let kept : SiteOffset × Nat → Option SiteOffset := fun (o, n) =>
    match o with
    | .value root _ => (capturedPart through own n q.place.steps).map fun (part, within) =>
        SiteOffset.captured root formed holder part within
    | _ => some o
  (q.offsets.zipIdx.mapM kept).map fun offsets => { q with offsets }

/-- Whether a call in the statement at a position may change a binding before
the statement's offsets are evaluated: any call but one of an operation or a
construction. The offsets of such a statement are then not read, though nothing
a call is given may change most of them (#2167). -/
def callsOut (prm : RowParams) (src : Source) (f : SourceFn) (p : SPos) : Bool :=
  match stmtAt f.body p with
  | some s => s.stmt.own.any fun n => n.prod == "call" &&
      match resolveCall prm src n with
      | .operation _ | .construction _ _ => false
      | _ => true
  | none => true

namespace MemberCtx

variable (c : MemberCtx)

/-- The offset an atom gives, a `u64`: a literal or a binding by its name. -/
def offsetOf (p : SPos) (a : Tree) : Option SiteOffset :=
  match a.kids with
  | [.leaf t] =>
    match literalValue t with
    | .ok (.int 64 false n) => some (.lit n.toNat)
    | _ => none
  | [.node "place" [.node "pbase" [.leaf y]]] =>
    (List.lookup y.text (scopeAt c.f p)).bind fun r =>
      if (c.tys.lookup r).any (fun t => t.isInt 64 false) && !callsOut c.prm c.src c.f p then some (.value r p)
      else none
  | _ => none

/-- A place with the steps a tree writes after it, evaluated at a position. -/
def selectSteps (p : SPos) : ResolvedPlace → List Tree → Option ResolvedPlace
  | q, [] => some q
  | q, s :: rest =>
    match s.kids with
    | [.leaf _, .leaf x] =>
      (fieldIndex c.src x.text).bind fun i =>
        selectSteps p { place := ⟨q.place.root, q.place.steps ++ [.field i]⟩, offsets := q.offsets } rest
    | [.leaf _, a, .leaf _] =>
      match q.ty.bind elementOf?, c.offsetOf p a with
      | some e, some o =>
        selectSteps p { place := ⟨q.place.root, q.place.steps ++ [.index arrayCell (.at q.offsets.length)]⟩,
                        offsets := q.offsets ++ [o], ty := some (.owned e) } rest
      | _, _ => none
    | _ =>
      match q.ty.bind elementOf?, rangeEnds? s with
      | some e, some (lo, hi) =>
        match c.offsetOf p lo, c.offsetOf p hi with
        | some l, some h =>
          let n := q.offsets.length
          selectSteps p { place := ⟨q.place.root, q.place.steps ++ [.range arrayCell (.at n) (.at (n + 1))]⟩,
                          offsets := q.offsets ++ [l, h], ty := some (.owned (.run false e)) } rest
        | _, _ => none
      | _, _ => none

/-- The place a `place` node at a position names. Through a reference it is
below the target of a parameter, or below the place the variable was formed from
(`formedFrom`), where no assignment rebinds either. The offsets of a reference
declared outside the member, as in `let r = &a[k];` before a loop, are those its
formation captured [REF-1]. It names none through a parameter that is a run,
through a variable that a `match` or an atomic statement binds, or through one
that some statement rebinds (#2149). `fuel` bounds the chain of references. -/
def readPlace : Nat → SPos → Tree → Option ResolvedPlace
  | 0, _, _ => none
  | fuel + 1, p, t =>
    match t.kids with
    | .node "pbase" [.leaf x] :: steps =>
      match List.lookup x.text (scopeAt c.f p) with
      | none => none
      | some r =>
        match steps with
        | [] => some { place := ⟨.binding r, []⟩, ty := c.tys.lookup r }
        | s :: rest =>
          if isReferentStep s then
            if rebindsRoot c.f (fnPositions c.f) r || c.f.rangeParams.contains r then none
            else if c.f.refParams.contains r then
              c.selectSteps p { place := ⟨.refParam r, []⟩, ty := (c.tys.lookup r).bind fun
                | .ref (.one u) => some (.owned u)
                | _ => none } rest
            else
              (formedFrom c.f r).bind fun (q, borrowed) =>
                (readPlace fuel q borrowed).bind fun from_ =>
                  (if c.inner.contains r then some from_ else from_.heldBy c.f r q borrowed).bind fun from_ =>
                    c.selectSteps p from_ rest
          else
            match c.tys.lookup r with
            | some (.ref _) | some (.unread _) => none
            | ty => c.selectSteps p { place := ⟨.binding r, []⟩, ty } steps
    | _ => none

/-- `readPlace` with fuel for as many references as the function declares. -/
def placeAt (p : SPos) (t : Tree) : Option ResolvedPlace := c.readPlace ((fnPositions c.f).length + 1) p t

/-- A resolved place as a view names it, for an access of the statement at a
position. -/
def name (p : SPos) (q : ResolvedPlace) : SitePlace :=
  { place := q.place, offsets := q.offsets, fn := c.f.name, path := c.pathAt p, depth := c.outer.length,
    here := p, mayHold := !q.ty.any handleFree, withheld := c.withheld }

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
    place := some (if (c.cellOf q).isSome then c.name p { q with place := ⟨q.place.root, []⟩, offsets := [] } else c.name p q),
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

/-- A member writes back an outer reference even when the branch that
rebinds it is skipped. Judge that write at entry, without the branch facts. -/
def accessPoint (p : SPos) (u : Use) (q : ResolvedPlace) : SPos :=
  match q.place, q.ty with
  | ⟨.binding r, []⟩, some (.ref _) =>
    if u.writes && !c.inner.contains r then c.member.region else p
  | _, _ => p

/-- An access of use `u` of the place a `place` node names, `content` where it
is an assignment's own. A place this file does not resolve has no place, and the
evaluation of its steps, which may read, adds a read with no place. -/
def placeAccess (p : SPos) (u : Use) (t : Tree) (content : Bool := false) : List (FootAccess SitePlace) :=
  match c.placeAt p t with
  | some q => [{ c.access (c.accessPoint p u q) u q with content }]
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
def borrowAccess (p : SPos) (t : Tree) : List (FootAccess SitePlace) :=
  match c.placeAt p t with
  | some q => if (c.cellOf q).isSome then [c.access p .read q] else []
  | none => [{ use := .read, place := none }]

/-- The place an argument atom refers to: the one it borrows, or the one the
reference it names was formed from. -/
def referredPlace (p : SPos) (a : Tree) : Option ResolvedPlace :=
  match a.kids with
  | [.node "borrow_expr" [_, t]] => c.placeAt p t
  | [.node "place" [.node "pbase" [.leaf x]]] => c.placeAt p (referentPlaceOf x)
  | _ => none

/-- The callee's effect row with each entry's reference parameter replaced by
the place its actual refers to [EFF-5]; an entry whose actual refers to no
resolved place, or whose path selects below the parameter, has no place. -/
def calleeRow (p : SPos) (name : String) (args : List (String × Tree)) : List (FootAccess SitePlace) :=
  match c.src.fnDecl? name with
  | none => [unresolvedWrite]
  | some d =>
    (rowEntries d).map fun e =>
      let u : Use := if e.writes then .write else .read
      if e.below then { use := u, place := none }
      else
        match (args.lookup e.param).bind (c.referredPlace p) with
        | some q => { c.access p u q with content := e.writes }
        | none => { use := u, place := none }

-- spec PAR-1 6fac68b2e90805a0
/-- The reads of the key sets on which the references passed to a call's
reference parameters depend [PRE-1]: none for a reference to a resolved place,
which selects no entry of a map, and for any other argument a read with
no place. -/
def dependencyReads (p : SPos) (g : SourceFn) (args : List (String × Tree)) : List (FootAccess SitePlace) :=
  (args.filter fun (x, a) => g.refParams.contains x && (c.referredPlace p a).isNone).map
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
children's; a node whose row gives no footprint gives a write with no place. `fuel` bounds the depth. -/
def treeAccesses (p : SPos) : Nat → Tree → List (FootAccess SitePlace)
  | 0, _ => [unresolvedWrite]
  | _ + 1, .leaf _ => []
  | fuel + 1, .node prod kids =>
    let n := Tree.node prod kids
    let visit := fun (ks : List Tree) =>
      ks.flatMap fun k => if isNested prod k then [] else treeAccesses p fuel k
    let evaluated := fun (t : Tree) => c.throughRead p t ++ visit t.kids
    if isProofNode prod then []
    else if prod == "atom" then
      match kids with
      | [.leaf _] => kindsAt (ownKinds .function n) unplaced
      | [.leaf _, t] =>
        kindsAt (ownKinds .function n) (fun k =>
            if t.kids.length == 1 then c.placeAccess p (footUse k) t else unplaced k) ++
          evaluated t
      | [.node "borrow_expr" [b, t]] =>
        kindsAt (ownKinds .function (.node "borrow_expr" [b, t])) unplaced ++ c.borrowAccess p t ++ evaluated t
      | [t] =>
        if t.prod == "place" then
          kindsAt (ownKinds .function t) (fun k => c.placeAccess p (footUse k) t) ++ evaluated t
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
          | some g => c.calleeRow p name (namedArgs g kids) ++ c.dependencyReads p g (namedArgs g kids)
          | none => [unresolvedWrite]
        | _ => []
      own ++ row ++ visit kids
    else if prod == "set_stmt" then
      match kids with
      | s :: t :: rest =>
        kindsAt (ownKinds .function (.node prod (s :: t :: rest))) (fun k => c.placeAccess p (footUse k) t true) ++
          evaluated t ++ visit rest
      | _ => [unresolvedWrite]
    else if prod == "ordinary_let_rhs" then kindsAt (ownKinds .function n) (c.declares p) ++ visit kids
    else if prod == "value_if" then c.declares p .write ++ visit kids
    else if prod == "if_stmt" || prod == "for_stmt" then visit kids
    else
      match formOf n with
      | none => visit kids
      | some _ => kindsAt (ownKinds .function n) unplaced ++ visit kids

/-! ## The view of a member -/

/-- The statement at a position. -/
def stmt? (p : SPos) : Option Tree := (stmtAt c.f.body p).map (·.stmt)

/-- The nodes of each of the member's statements of its own, each with the
statement's position. -/
def nodes : List (SPos × Tree) :=
  (c.member.positions c.f).flatMap fun p =>
    match c.stmt? p with
    | some s => s.own.map (p, ·)
    | none => []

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
    let own := c.treeAccesses p ((s.tokens.length + 1) * 128) s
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

/-- Whether an edge of the member leaves it other than by its normal
continuation [GRAM-13]: a return, a propagation, whose failure returns
[ERR-3], a tail transfer, or a break, a continue or a delivery whose target is
no statement of the member. The end of an iteration by a `continue` of its own
loop is refused with them. -/
def leaves : Bool :=
  let within := fun (q : Option SPos) => q.any fun q => c.member.region.isPrefixOf q
  c.nodes.any fun (p, n) =>
    if n.prod == "return_stmt" || n.prod == "propagate_let_rhs" then true
    else if n.prod == "call" then hasLeaf n.kids "musttail"
    else if n.prod == "break_stmt" || n.prod == "continue_stmt" then
      !within (enclosingLoop c.f.body p (labelOf n.kids))
    else if n.prod == "give_stmt" then !within ((enclosingInit c.f.body p).map (·.1))
    else false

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
  | some d => if (declTypes d).all (boundaryFree src) then [] else [.type 0]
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
  c.owesNothing || c.member.owesNothing c.prm c.src c.f (soloCode c.prm c.src c.f (c.outer ++ [c.member]))

/-- Whether a binding of the function is a reference variable, by its type. -/
def isRef (r : String) : Bool :=
  match c.tys.lookup r with
  | some (.ref _) => true
  | _ => false

/-- The expressions whose values the declaration at a position binds, each with
the position it is evaluated at: its own, or those the conditional or match on
its right side delivers [GIVE-1]. One that is not read is none. -/
def deliveries (p : SPos) : List (SPos × Option Tree) :=
  let expr := fun (t : Tree) => t.kids.find? (·.prod == "expr")
  match (c.stmt? p).bind fun s => (s.kids.find? (·.prod == "ordinary_let_rhs")).bind expr with
  | some e => [(p, some e)]
  | none =>
    let gives := (fnPositions c.f).filterMap fun q =>
      (c.stmt? q).bind fun s =>
        if s.prod == "give_stmt" && (enclosingInit c.f.body q).map (·.1) == some p then some (q, expr s) else none
    if gives.isEmpty then [(p, none)] else gives

/-- The variable the statement at a position assigns as a whole, with the
expression it assigns. -/
def assigned (p : SPos) : Option (String × Option Tree) :=
  match c.stmt? p with
  | some (.node "set_stmt" (_ :: .node "place" [.node "pbase" [.leaf x]] :: rest)) =>
    ((scopeAt c.f p).lookup x.text).map (·, rest.find? (·.prod == "expr"))
  | _ => none

/-- The bindings the statement at a position makes of variables `which` picks:
the variable, whether the statement declares it, and the expression bound with
the position it is evaluated at. -/
def bindingsAt (which : String → Bool) (p : SPos) : List (String × Bool × SPos × Option Tree) :=
  (((declaredBy c.f p).filter which).flatMap fun r => (c.deliveries p).map (r, true, ·)) ++
    ((c.assigned p).toList.filter (which ·.1)).map fun (r, e) => (r, false, p, e)

/-- The place a bound expression leads the variable to: the one it borrows, or
the one the reference it names was formed from. A reference this file
does not follow (`readPlace`) gives none (#2149). -/
def target (p : SPos) (e : Option Tree) : Option ResolvedPlace :=
  match e.map Tree.kids with
  | some [a] => c.referredPlace p a
  | _ => none

/-- A reference variable a member hands back: its name, whether every execution
of the member binds it, and the place a binding leads it to. -/
structure HandedBack where
  name : String
  always : Bool
  target : Option SitePlace

/-- The reference variables that outlive the member and that it binds, once for
each binding: those it declares for the statements after it, and those declared
outside it that a statement in it assigns [REF-1]. -/
def handedBack : List HandedBack :=
  (c.member.positions c.f).flatMap fun p =>
    (c.bindingsAt (fun r => c.isRef r && !c.inner.contains r) p).map fun (name, declared, q, e) =>
      { name, always := declared || p == c.member.region, target := (c.target q e).map (c.name q) }

/-- Whether a binding the member makes has no view. The variable outlives the
member and its type is not read, so whether it is a reference is not known; or it
is a reference that may lead to a binding of the member's own, which ends with
the member while the variable goes on [REF-2]: the member's last step has nothing
to write back then, and the variable would keep its older reference. -/
def bindsUnread : Bool :=
  let unread := fun (r : String) => !c.inner.contains r &&
    match c.tys.lookup r with
    | some (.owned _) | some (.ref _) => false
    | _ => true
  ((c.member.positions c.f).any fun p => !(c.bindingsAt unread p).isEmpty) ||
    c.handedBack.any fun h =>
      match h.target with
      | some q =>
        match q.place.root with
        | .binding r => c.inner.contains r
        | _ => false
      | none => c.inner.any fun r => !c.isRef r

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
has none, nor has a member with a binding this file does not read
(`MemberCtx.bindsUnread`).
`within` are the members of the sites granted inside it (`MemberCtx.within`). -/
def memberOf (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (m : SoloMember)
    (cells : List String := []) (within : List (List SoloMember) := []) : Option (Member SitePlace × Bool) :=
  let c := MemberCtx.of prm src f outer m cells within
  match m with
  | .statement _ p =>
    match posInfo f p with
    | none => none
    | some pi => if (partMove? pi.scope pi.stmt).isSome || c.bindsUnread then none else some (c.view, c.proved)
  | .iteration _ => if c.bindsUnread then none else some (c.view, c.proved)

end Kernel
