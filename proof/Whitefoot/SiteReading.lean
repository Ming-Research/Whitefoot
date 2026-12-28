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
that accumulates it, with the read of its old value, which may come through the
member's temporaries (`CellValue`), a write that a called function's body
makes (`bodyUses`), and any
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
the outermost first, the type of each binding of the function, the bindings
that the member's own block, or a block inside it, declares, and the cells the
members may accumulate, each by its number: bindings, or where the member is a
callee's whole body (`through`), what its reference parameters of these names
lead to. `kept` are the member's temporaries whose values are followed, and
`held` what they hold of each cell at each of the member's statements
(`heldOf`), none for a cell whose temporaries this file does not follow.
`within` lists the paths of granted members inside it, through which their
accesses are read [PAR-1]. `withheld` is what the member does not know
of itself (`SitePlace.withheld`). -/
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
  through : Bool := false
  kept : List String := []
  held : List (Option HeldStates) := []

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

/-- The members the statement at a position lies in, the outermost first: the
longest of the paths granted inside the member that lead to it, and the member's
own where none does. -/
def MemberCtx.pathAt (c : MemberCtx) (p : SPos) : List SoloMember :=
  (c.within.filter fun path => path.getLast?.any fun m => m.region.isPrefixOf p).foldl
    (fun best path => if best.length < path.length then path else best) (c.outer ++ [c.member])

/-- Whether a type is known to hold no shared handle. -/
def handleFree : MT → Bool
  | .owned (.int ..) | .owned .unit => true
  | .owned t => t == Ty.bool || t == exitStatusTy || (elementOf? (.owned t)).isSome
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
  (c.placeAt p t).bind fun q => if q.place.steps.isEmpty then some q.place.root else none

/-- The cell a whole root is, if any. -/
def isCell (r : SRoot) : Option Nat := c.cellOf { place := ⟨r, []⟩ }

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

/-- An access of use `u` of the place a `place` node names. A place this
file does not resolve has no place, and the evaluation of its steps, which
may read, adds a read with no place. -/
def placeAccess (p : SPos) (u : Use) (t : Tree) : List (FootAccess SitePlace) :=
  match c.placeAt p t with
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
the place its actual refers to [EFF-5]; an entry whose actual refers to no
resolved place, or whose path selects below the parameter, has no place. A
write of a cell the call passes on is one the callee's body makes, which says
whether it accumulates (`bodyUses`). -/
def calleeRow (p : SPos) (name : String) (args : List (String × Tree)) : List (FootAccess SitePlace) :=
  match c.src.fnDecl? name with
  | none => [unresolvedWrite]
  | some d =>
    (rowEntries d).map fun e =>
      let u : Use := if e.writes then .write else .read
      if e.below then { use := u, place := none }
      else
        match (args.lookup e.param).bind (c.referredPlace p) with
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
      let evaluated := match callee with
        | .function _ => c.evaluatedKids p kids
        | _ => kids
      own ++ row ++ visit evaluated
    else if prod == "set_stmt" then
      match kids with
      | s :: t :: rest =>
        kindsAt (ownKinds .function (.node prod (s :: t :: rest))) (fun k => c.placeAccess p (footUse k) t) ++
          evaluated t ++ visit rest
      | _ => [unresolvedWrite]
    else if prod == "ordinary_let_rhs" then kindsAt (ownKinds .function n) (c.declares p) ++ visit kids
    else if prod == "value_if" then c.declares p .write ++ visit kids
    else if prod == "if_stmt" || prod == "for_stmt" then visit kids
    else
      match formOf n with
      | none => visit kids
      | some _ => kindsAt (ownKinds .function n) unplaced ++ visit kids

/-- The statement at a position. -/
def stmt? (p : SPos) : Option Tree := (stmtAt c.f.body p).map (·.stmt)

/-- The accesses of the statement at a position, those of the statements it
nests apart, each access of a cell told as one that does not accumulate it but a
write a callee's body makes. -/
def plainAccesses (p : SPos) (s : Tree) : List (FootAccess SitePlace) :=
  c.treeAccesses p ((s.tokens.length + 1) * 128) s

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
the substituted row separately accounts for the referents passed on. -/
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
      n.prod != "place" || (c.placeAt p n).any fun q => c.heldBy i σ q.place.root == .clean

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

/-- The reading with these cells, their temporaries followed. -/
def withCells (cells : List String) : MemberCtx :=
  let c := { c with cells, kept := if cells.isEmpty then [] else c.temporaries, held := [] }
  { c with held := (List.range cells.length).map c.heldOf }

/-- The reading of a member of a site, whose members may accumulate the
bindings `cells`. -/
def of (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (m : SoloMember)
    (cells : List String := []) (within : List (List SoloMember) := []) (withheld : Withheld := {}) : MemberCtx :=
  let tys := secondCaseBindings src f prm
  withCells { prm, src, f, outer, member := m, tys, inner := declaredInside m f, within, withheld } cells

/-- The reading of a function's whole body, whose cell is what its reference
parameter `x` leads to. -/
def body (prm : RowParams) (src : Source) (f : SourceFn) (x : String) : MemberCtx :=
  let c := MemberCtx.of prm src f [] (.statement [] [])
  withCells { c with through := true } [x]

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
        | .binding x, some .old => if c.kept.contains x then some { cell := i, how := none, clean } else none
        | .binding x, some (.result _) => if c.kept.contains x then some { cell := i, how := none, clean } else none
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

/-- A read of the cell of name `r` whose value may reach anything. -/
def otherRead (r : String) : FootAccess SitePlace := c.access c.member.region .read (c.cellPlace r)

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
nests apart, those of a cell told as the statement accumulates it or keeps its
value (`Accumulation.tell`), and a read of each cell whose value the statement
takes from a temporary for another use (`misuses`), which it alone tells. -/
def statementAccesses (p : SPos) : List (FootAccess SitePlace) :=
  match c.stmt? p with
  | some s =>
    (c.accumulates p s).foldl (fun l x => l.map x.tell) (c.plainAccesses p s) ++
      (c.cells.zipIdx.filter fun (_, i) => c.misuses p s i).map fun (r, _) => c.otherRead r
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

/-- Whether a statement of a run binds a reference variable that outlives it:
it declares one, or assigns one declared outside, or a variable whose type is
not known. The machine takes a reference a member forms to be of its own
activation (`RowEvent.validOrigin`), so such a statement is no member here;
#2116 admits it. The type of a declaration by a conditional or a `match` is not
read, so it is none either. A reference declared inside the member is its own. -/
def bindsReference : Bool :=
  let outlives := fun (r : String) => !c.inner.contains r &&
    match c.tys.lookup r with
    | some (.owned _) => false
    | _ => true
  (c.member.positions c.f).any fun p =>
    (declaredBy c.f p).any outlives ||
      match c.stmt? p with
      | some (.node "set_stmt" (_ :: .node "place" [.node "pbase" [.leaf x]] :: _)) =>
        ((scopeAt c.f p).lookup x.text).all outlives
      | _ => false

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
or that binds a reference variable (`MemberCtx.bindsReference`) has none.
`within` are the members of the sites granted inside it (`MemberCtx.within`). -/
def memberOf (prm : RowParams) (src : Source) (f : SourceFn) (outer : List SoloMember) (m : SoloMember)
    (cells : List String := []) (within : List (List SoloMember) := []) : Option (Member SitePlace × Bool) :=
  let c := MemberCtx.of prm src f outer m cells within
  match m with
  | .statement _ p =>
    match posInfo f p with
    | none => none
    | some pi => if (partMove? pi.scope pi.stmt).isSome || c.bindsReference then none else some (c.view, c.proved)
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
