module

public import Whitefoot.SiteStates
public import Whitefoot.Places
public import Whitefoot.References

/-!
# The places a reference variable may refer to (REF-1)

A `let`, an assignment and a delivery can bind a reference variable, so what it
refers to at a statement depends on the way control took there. [REF-1] gives
the variable the union of the targets of every way that reaches the statement,
and each check holds for each of them. This file computes that union for the
points of a function (`RefFlow`): the places each binding may give
(`FnReads.formed`), carried along the edges the rows take (`flowEdges`).

An element's offset is a symbol whose meaning the place keeps beside it
(`SiteOffset`). One the formation of a reference evaluated keeps the value it
had there, whatever the binding holds later, and the reference that copies it
keeps it too. Entry to a loop whose continuing paths may rebind an outer
variable gives the variable one description for all the iterations
(`crossed`): where its targets below one root have one shape, that shape with
offsets that belong to the loop's header, and otherwise the steps they share
and a current target of which nothing else is known. A target of that second form
that arrives at another loop's header is described there by its known steps and
that header's own current target. Where one of the targets is not found, none
is read.

The union is what the ways of the table give and no more where each edge's
source hands on nothing its target lacks (`RefFlow.closed`), which is checked
and not assumed. `referencesFollowed` (`ReferenceLedgerProof.lean`) proves from
the check that a variable of any running execution refers to one of the places
listed for its point.
-/

@[expose] public section


namespace Kernel

/-! ## Offsets and places -/

/-- What an element's offset, or an end of a range, is: a literal; the value
the binding `root` holds where the statement at `here` begins; the value
`root` had where the statement at `formed` formed a reference, as kept by
the last variable `holder` outside the member to receive it [REF-1]; or
offset `index` of the target the variable `holder` has below `root` at the
header of the loop at `loop`. -/
inductive SiteOffset where
  | lit (n : Nat)
  | value (root : String) (here : SPos)
  | captured (root : String) (formed : SPos) (holder : String)
  | header (loop : SPos) (holder : String) (root : SRoot) (index : Nat)
  deriving DecidableEq, Repr

/-- The current target a variable has at a loop's header, with the steps
selected below it. -/
structure CurrentTarget where
  loop : SPos
  holder : String
  steps : List (StepR String) := []
  deriving DecidableEq, Repr

/-- The name of a variable's current target at a loop's header. -/
def targetName (loop : SPos) (holder : String) : String := s!"{holder} at {loop}"

/-- A root with its steps, whose symbol `Sym.at i` is offset number `i`; or,
with `current`, a place below a current target of which `place` is the part
that is known. -/
structure TargetPlace where
  place : RPlace String
  offsets : List SiteOffset := []
  current : Option CurrentTarget := none
  deriving DecidableEq, Repr

/-- A place as it is resolved, with its type where that is known. -/
structure ResolvedPlace extends TargetPlace where
  ty : Option MT := none

/-- A place with one step more, which evaluates the offsets `os`. -/
def ResolvedPlace.step (q : ResolvedPlace) (s : StepR String) (os : List SiteOffset) (ty : Option MT) : ResolvedPlace :=
  { place := if q.current.isSome then q.place else ⟨q.place.root, q.place.steps ++ [s]⟩
    offsets := q.offsets ++ os
    current := q.current.map fun t => { t with steps := t.steps ++ [s] }
    ty }

/-- Arrays and contiguous ranges use the same slots. A run that may cross
pages keeps its own kind through each range step [REF-4]. -/
def arrayCell : String := "array"
def pagedRunCell : String := "Run"

def sequenceCell (ty : Option MT) : String :=
  if ty.any isPagedRun then pagedRunCell else arrayCell

def siteRangeKind (cell : String) : Option RangeKind :=
  if cell == arrayCell then some .contiguous
  else if cell == pagedRunCell then some .run
  else none

/-- The position of a field in its struct, where one struct of the source alone
declares a field of that name and the name is no measure's. -/
def fieldIndex (src : Source) (x : String) : Option Nat :=
  if ["len", "cap", "pages", "head"].contains x then none
  else
    match src.structs.filter fun s => s.2.contains x with
    | [(_, fields)] => fields.findIdx? (· == x)
    | _ => none

/-- The place a reference variable of the source refers to, as a place. -/
def referentPlaceOf (x : Tok) : Tree := .node "place" [.node "pbase" [.leaf x], .node "psuffix" [wordLeaf "^"]]

/-- A call that can change a binding before another operand is evaluated.
Operation and construction rows have no such effect. -/
def callsOut (prm : RowParams) (src : Source) (s : Tree) : Bool :=
  s.own.any fun n => n.prod == "call" &&
    match resolveCall prm src n with
    | .operation _ | .construction _ _ => false
    | _ => true

/-- The type of what a reference variable refers to, by its own. -/
def referentTy (tys : List (String × MT)) (r : String) : Option MT :=
  (tys.lookup r).bind secondCaseReferent

/-- What the reading of a function's places takes: the function and the type of
each of its bindings. When reading a member, `inner` lists the bindings it
declares. None of those can supply a captured value at launch. -/
structure FnReads where
  prm : RowParams
  src : Source
  f : SourceFn
  tys : List (String × MT)
  inner : List String := []

def FnReads.of (prm : RowParams) (src : Source) (f : SourceFn) : FnReads :=
  { prm, src, f, tys := siteBindings src f prm }

/-- The reference variable a place written at a position goes through. -/
def through? (f : SourceFn) (p : SPos) (t : Tree) : Option String :=
  match t.kids with
  | .node "pbase" [.leaf x] :: s :: _ => if isReferentStep s then List.lookup x.text (scopeAt f p) else none
  | _ => none

namespace FnReads

variable (c : FnReads)

/-- The offset an atom gives, a `u64`: a literal, or a binding's
statement-entry value if no intervening call could have changed it. -/
def offsetOf (p : SPos) (entry : Bool) (a : Tree) : Option SiteOffset :=
  match a.kids with
  | [.leaf t] =>
    match literalValue t with
    | .ok (.int 64 false n) => some (.lit n.toNat)
    | _ => none
  | [.node "place" [.node "pbase" [.leaf y]]] =>
    (List.lookup y.text (scopeAt c.f p)).bind fun r =>
      if entry && (c.tys.lookup r).any (fun t => t.isInt 64 false) then some (.value r p)
      else none
  | _ => none

/-- A place with the steps a tree writes after it, evaluated at a position. -/
def selectSteps (p : SPos) (entry : Bool) : ResolvedPlace → List Tree → Option ResolvedPlace
  | q, [] => some q
  | q, s :: rest =>
    match s.kids with
    | [.leaf _, .leaf x] =>
      let field : Option (Nat × Option MT) := match q.ty with
        | some t => ((siteRelSetting c.src).field t x.text).map fun e => (e.1, some e.2)
        | none => (fieldIndex c.src x.text).map (·, none)
      field.bind fun (i, ty) => selectSteps p entry (q.step (.field i) [] ty) rest
    | [.leaf _, a, .leaf _] =>
      match q.ty.bind elementOf?, c.offsetOf p entry a with
      | some e, some o =>
        selectSteps p entry (q.step (.index (sequenceCell q.ty) (.at q.offsets.length)) [o] (some (.owned e))) rest
      | _, _ => none
    | _ =>
      match q.ty.bind sliceOf?, rangeEnds? s with
      | some run, some (lo, hi) =>
        match c.offsetOf p entry lo, c.offsetOf p entry hi with
        | some l, some h =>
          let n := q.offsets.length
          selectSteps p entry (q.step (.range (sequenceCell q.ty) (.at n) (.at (n + 1))) [l, h] (some run)) rest
        | _, _ => none
      | _, _ => none

/-- Without an operand's evaluation order (as in the reference flow),
require the whole statement to be free of calls that could change a binding. -/
def entryOffsets (p : SPos) : Bool :=
  (stmtAt c.f.body p).any fun s => !callsOut c.prm c.src s.stmt

/-- The place a `place` node at a position names, `target` being what the
variable it goes through refers to there. -/
def readFrom (p : SPos) (t : Tree) (target : Option TargetPlace)
    (entry : Bool := c.entryOffsets p) : Option ResolvedPlace :=
  match t.kids with
  | .node "pbase" [.leaf x] :: steps =>
    (List.lookup x.text (scopeAt c.f p)).bind fun r =>
      match steps with
      | [] => some { place := ⟨.binding r, []⟩, ty := c.tys.lookup r }
      | s :: rest =>
        if isReferentStep s then
          target.bind fun q => c.selectSteps p entry { toTargetPlace := q, ty := referentTy c.tys r } rest
        else
          match c.tys.lookup r with
          | some (.ref _) | some (.unread _) => none
          | ty => c.selectSteps p entry { place := ⟨.binding r, []⟩, ty } steps
  | _ => none

end FnReads

/-! ## Where a statement binds a reference variable -/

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

/-- The place an expression gives a reference to: the one it borrows, or the
one the variable it names refers to. -/
def borrowedBy (e : Tree) : Option Tree :=
  match e with
  | .node _ [.node "atom" [.node "borrow_expr" [_, q]]] => some q
  | .node _ [.node "atom" [.node "place" [.node "pbase" [.leaf x]]]] => some (referentPlaceOf x)
  | _ => none

/-- The reference variable the statement at a position binds, by a `let`, an
assignment of the variable or a delivery to its initializer, with the place its
expression gives a reference to, or none where this reading does not find
one. A variable whose type is not known counts as a reference. -/
def FnReads.formsAt (c : FnReads) (p : SPos) : Option (String × Option Tree) :=
  (sourceBindingAt c.f p).bind fun b =>
    if c.tys.lookup b.name matches some (.owned _) then none
    else some (b.name, b.value.bind borrowedBy)

/-- The nodes of each of the member's statements of its own, each with the
statement's position. -/
def SoloMember.statementNodes (m : SoloMember) (f : SourceFn) : List (SPos × Tree) :=
  (m.positions f).flatMap fun p =>
    match (stmtAt f.body p).map (·.stmt) with
    | some s => s.own.map (p, ·)
    | none => []

/-- Resolve each base where it occurs. A nested binding may hide a name
that was visible at the beginning of the run. -/
def namedBases (f : SourceFn) (nodes : List (SPos × Tree)) : List String :=
  nodes.filterMap fun
    | (p, .node "pbase" [.leaf x]) => List.lookup x.text (scopeAt f p)
    | _ => none

/-- Whether an edge of the member leaves it other than by its normal
continuation [GRAM-13]: a return, a propagation, whose failure returns
[ERR-3], a tail transfer, or a break, a continue or a delivery whose target is
no statement of the member. The end of an iteration by a `continue` of its own
loop is refused with them. -/
def SoloMember.leaves (m : SoloMember) (f : SourceFn) : Bool :=
  let within := fun (q : Option SPos) => q.any fun q => m.region.isPrefixOf q
  (m.statementNodes f).any fun (p, n) =>
    if n.prod == "return_stmt" || n.prod == "propagate_let_rhs" then true
    else if n.prod == "call" then hasLeaf n.kids "musttail"
    else if n.prod == "break_stmt" || n.prod == "continue_stmt" then
      !within (enclosingLoop f.body p (labelOf n.kids))
    else if n.prod == "give_stmt" then !within ((enclosingInit f.body p).map (·.1))
    else false

/-- The launching frame can pass a statement only when the statement
continues normally and leaves no new reference binding for a later one. -/
def FnReads.keepsReferences (c : FnReads) (p : SPos) : Bool :=
  let m := SoloMember.statement p p
  let inner := declaredInside m c.f
  !m.leaves c.f && (m.positions c.f).all fun q =>
    (c.formsAt q).all fun (r, _) => q != p && inner.contains r

/-! ## The points of a function and the edges between them -/

/-- A point as the ways of a function's references tell it apart from the
others of its statement: 0 for where the statement begins, 1 for a join of the
call it started, 2 for its completion, the number of an edge of its test for
the phase that takes the edge (`leavePhase`), 4 for the last statement of a run
where the run has been launched and takes that statement's edge
(`runLeavePhase`), and 3 for any other. -/
abbrev FlowNode := SPos × Nat

def flowPhase (ph : Nat) : Nat :=
  if ph = 0 then 0 else if ph = 5 ∨ ph = 6 then 1 else if ph = 7 ∨ ph = 8 then 2 else if ph = 18 then 4 else 3

/-- The node of a point: a stage of a return's list of results is no edge of a
test. -/
def FnReads.node (c : FnReads) (p : SPos) (ph : Nat) : FlowNode :=
  (p, if leavePhase 0 ≤ ph then
        if (stmtAt c.f.body p).any fun s => (listStage? c.prm c.src c.f.name s.stmt ph).isSome then 3 else ph
      else flowPhase ph)

/-- The statements whose rows a position has: its own, and, where that moves a
part of a binding, the one that reads the values its first row holds [WIN-3]. -/
def rowStmts (f : SourceFn) (p : SPos) (s : Tree) : List Tree :=
  s :: ((partMove? (scopeAt f p) s).toList.map (·.stmt))

/-- A match has exactly its arms [ERR-2], including in a value selection.
An if without an else still has a false edge to the following statement.
A counted loop chooses between entering and leaving the loop. -/
def testEdges (s : Tree) : Nat :=
  if s.prod == "match_stmt" || (valueForm? s).any (·.prod == "value_match") then (armsOf s).length
  else max 2 (armsOf s).length

/-- Whether a statement goes on by the edge its test chooses. -/
def testsValue (s : Tree) : Bool :=
  ["value_if", "if_stmt", "match_stmt", "for_stmt"].contains s.prod ||
    (s.prod == "let_stmt" && !((formOf s).any fun x => x.2 == "tuple" || x.2 == "destructure") && (valueForm? s).isSome)

/-- Where control goes from a statement at its end or by its jump. -/
def onwardOf (f : SourceFn) (p : SPos) (s : Tree) : List (Option Arrival) :=
  let next := followingWith f.body p
  if s.prod == "return_stmt" then []
  else if s.prod == "give_stmt" then (enclosingInit f.body p).toList.map fun (q, _) => followingWith f.body q
  else if s.prod == "break_stmt" then
    (enclosingLoop f.body p (labelOf s.kids)).toList.map fun q => followingWith f.body q
  else if s.prod == "continue_stmt" then
    (enclosingLoop f.body p (labelOf s.kids)).toList.map fun q =>
      if (stmtAt f.body q).map (·.stmt.prod) == some "for_stmt" then some ((q, 3), []) else enterWith f.body q 0
  else if s.prod == "loop_stmt" || s.prod == "atomic_stmt" then [enterWith f.body p 0]
  else if testsValue s then enterWith f.body p 0 :: (List.range (testEdges s)).map (testEdge f.body p s next)
  else [next]

/-- Where control goes once the calls joined at the site of the one a statement
binds have been joined, and before each of them. -/
def joinsOf (f : SourceFn) (p : SPos) (s : Tree) : List (Option Arrival) :=
  match spawnBinding? s, blockAt f.body p.dropLast with
  | some (x, _), some ss =>
    let b := p.dropLast
    let key := siteKey ss (joinSiteOf f.body b ss (p.getLast?.getD 0) x)
    joinTarget f.body b ss key :: (joinsAt f.body b ss key).map fun j => some ((b ++ [j], 5), [])
  | _, _ => []

/-- Work backwards from the next iteration within the body [REF-1].
An ordinary loop returns to its first statement, a counted one to its
increment. A join resumes at its join target and an atomic completion
continues past the atomic statement. Each round adds at least one position
until the set is closed. -/
def FnReads.carried (c : FnReads) (loop : SPos) : List String :=
  let m := SoloMember.iteration loop
  let ps := m.positions c.f
  let inner := declaredInside m c.f
  let bindings := ps.filterMap fun p => (c.formsAt p).bind fun (r, _) =>
    if inner.contains r then none else some (p, r)
  if bindings.isEmpty then [] else
    let head := if (stmtAt c.f.body loop).any (·.stmt.prod == "for_stmt") then loop
      else ((enterWith c.f.body loop 0).map (·.1.1)).getD loop
    let edges := ps.map fun p =>
      let tos := (stmtAt c.f.body p).toList.flatMap fun t =>
        onwardOf c.f p t.stmt ++ joinsOf c.f p t.stmt ++
          (if t.stmt.prod == "atomic_stmt" then [followingWith c.f.body p] else [])
      (p, tos.filterMap fun a => a.map (·.1.1))
    let reaches := ps.foldl (init := [head]) fun acc _ =>
      edges.foldr (fun (p, tos) seen =>
        if !seen.contains p && tos.any seen.contains then p :: seen else seen) acc
    bindings.filterMap fun (p, r) => if reaches.contains p then some r else none

/-- The nodes control may go to from one of a function, each edge the rows take
among them, and more. A statement that binds no reference a later one can name
is passed over too, since the frame that launches a run goes past the members
without running them. -/
def FnReads.rowEdges (c : FnReads) (n : FlowNode) : List FlowNode :=
  let (p, k) := n
  let to := fun (as : List (Option Arrival)) => (as.filterMap id).map fun a => c.node a.1.1 a.1.2
  match stmtAt c.f.body p with
  | none => []
  | some t =>
    let ss := rowStmts c.f p t.stmt
    let next := followingWith c.f.body p
    (p, 3) :: (
      if leavePhase 0 ≤ k then to (ss.map fun s => testEdge c.f.body p s next (k - leavePhase 0))
      else if k = 1 then (p, 1) :: to (ss.flatMap (joinsOf c.f p))
      else if k = 2 then (p, 2) :: to [next]
      else
        (if k = 0 ∧ t.stmt.prod = "for_stmt" then []
          else to (ss.flatMap (onwardOf c.f p)) ++
            ss.flatMap fun s => if testsValue s then (List.range (testEdges s)).map fun i => (p, leavePhase i) else []) ++
        (if k = 4 then to [next] else []) ++
        if k = 0 ∧ c.keepsReferences p = true then [(p, 0), (p, 4)] else [])

/-- Where a launched run stands that ends with this statement and hands back
what the edge past it carries. A statement with a block is left out: from there
the rows lead into the block again, and the block would read those references. -/
def FnReads.completion (c : FnReads) (p : SPos) (tos : List FlowNode) : List FlowNode :=
  if (blockAt c.f.body (p ++ [0])).isNone ∧
      ((followingWith c.f.body p).any fun a => tos.contains (c.node a.1.1 a.1.2)) = true then [(p, 4)] else []

/-- The loop whose header control has passed when it goes on from a node: an
ordinary one from its body's first statement, a counted one from its own later
points. Past a run that has been launched, the header of a loop that is its last
statement stays with the member. -/
def FnReads.headerAt (c : FnReads) (n : FlowNode) : Option SPos :=
  if n.2 = 0 then
    let b := n.1.dropLast
    if isLoopBody c.f.body b && (blockAt c.f.body b).any fun ss => firstRunnable ss 0 == n.1.getLast? then
      some b.dropLast
    else none
  else if n.2 = 4 then none
  else if (stmtAt c.f.body n.1).any (·.stmt.prod == "for_stmt") then some n.1
  else none

/-- The edges of a node. Beside those of the rows, they lead to where a launched
run takes the edge of its last statement, and from a loop's header to the
header itself: a run launched there has passed the header, and its first member
begins at the same statement. -/
def FnReads.flowEdges (c : FnReads) (n : FlowNode) : List FlowNode :=
  c.rowEdges n ++ (c.completion n.1 (c.rowEdges n) ++
    if n.2 = 0 ∧ (c.headerAt n).isSome then [n] else [])

/-! ## What a variable refers to -/

/-- One of the targets of a reference variable: its place, or none where this
reading does not find it; the statement that bound the variable last, or none
for what it has on entry; and the loop whose header described it last. -/
structure BoundTarget where
  place : Option TargetPlace
  formed : Option SPos := none
  loop : Option SPos := none
  deriving DecidableEq, Repr

/-- What a variable refers to where control enters the function: the target of a
reference parameter, and nothing this reading knows for another. -/
def FnReads.atEntry (c : FnReads) (r : String) : BoundTarget :=
  { place := if c.f.refParams.contains r then some { place := ⟨.refParam r, []⟩ } else none }

/-- The new holder keeps each offset at its original formation. All the
captured offsets of a target have this one holder, so paths that differ only
in the copies along the way give the same place at a join. -/
def TargetPlace.heldBy (q : TargetPlace) (holder : String) : TargetPlace :=
  { q with offsets := q.offsets.map fun
      | .value root formed | .captured root formed _ => .captured root formed holder
      | o => o }

/-- All the bindings an entry establishes read the same incoming targets.
A payload projects the selected field of its own variant. An opened state
has a stable key separate from the variable that initially refers to it. -/
inductive Formation where
  | ordinary (place : Option Tree)
  | payload (base : Tree) (variant field : Nat)
  | state

def Formation.base? : Formation → Option Tree
  | .ordinary t => t
  | .payload t .. => some t
  | .state => none

def FnReads.blockForms (c : FnReads) (p : SPos) : List (String × Formation) :=
  match stmtAt c.f.body p with
  | none => []
  | some t =>
    let s := t.stmt
    if s.prod == "for_stmt" then [] else
    if s.prod == "atomic_stmt" then
      (atomicTargets s).map fun (x, _) => (binderName x (p ++ [0]), .state)
    else
      let m := (valueForm? s).getD s
      if m.prod != "match_stmt" && m.prod != "value_match" then [] else
      match (m.kids.find? (·.prod == "expr")).bind scrutineeThrough? with
      | none => []
      | some base =>
        (armsOf s).zipIdx.flatMap fun (arm, k) =>
          let shape := c.prm.arm c.src arm
          (armBinders arm).map fun (field, x) =>
            let part := shape.bind fun (v, fs) => (fs.findIdx? (· == field)).map fun j => Formation.payload base v j
            (binderName x (p ++ [k]), part.getD (.ordinary none))

def FnReads.selection (c : FnReads) (p : SPos) (r : String) (t : Formation)
    (target : Option TargetPlace) : Option ResolvedPlace :=
  match t with
  | .ordinary q => q.bind fun q => c.readFrom p q target
  | .payload base v j =>
    (c.readFrom p base target true).map fun q => q.step (.payload v j) [] (referentTy c.tys r)
  | .state => some { place := ⟨.state (referentName r), []⟩, ty := referentTy c.tys r }

/-- Copies inside the member leave the last outside holder in place and the
member's own offsets as values of its statements. -/
def FnReads.formed (c : FnReads) (p : SPos) (r : String) (t : Formation) (target : Option TargetPlace) : BoundTarget :=
  { place := (c.selection p r t target).map fun q =>
      if c.inner.contains r then q.toTargetPlace else q.toTargetPlace.heldBy r
    formed := some p }

/-- The description at the header of `loop` of a place that the variable `r`
may refer to there, `all` being its places from every way to the header
[REF-1]. Of a place below another header's current target the steps are the ones
known, and the description is a current target too. -/
def described (loop : SPos) (r : String) (all : List TargetPlace) (q : TargetPlace) : Option TargetPlace :=
  let same := all.filter (·.place.root == q.place.root)
  let opaque_ := fun (n : Nat) => (List.range n).map (SiteOffset.header loop r q.place.root ·)
  if same.all fun x => x.current.isNone && x.place.steps == q.place.steps then
    some { q with offsets := opaque_ q.offsets.length }
  else
    let known := same.foldl (fun ss x => commonPrefix ss x.place.steps) q.place.steps
    some { place := ⟨q.place.root, known⟩, offsets := opaque_ (known.flatMap StepR.syms).length,
           current := some { loop, holder := r } }

/-- A target of the variable `r` once control has passed the header of `loop`,
whose body rebinds it, `all` being its targets from every way to the header. -/
def BoundTarget.crossed (x : BoundTarget) (loop : SPos) (r : String) (all : List BoundTarget) : BoundTarget :=
  if x.loop = some loop then x
  else
    let arriving := (all.filter fun y => !decide (y.loop = some loop)).map (·.place)
    { x with
      place := if arriving.any (·.isNone) then none else x.place.bind (described loop r (arriving.filterMap id))
      loop := some loop }

/-- What a node's own step does to the variables' targets. -/
structure FlowStep where
  forms : List (String × Formation) := []
  header : Option (SPos × List String) := none

def FnReads.stepAt (c : FnReads) (names : List String) (n : FlowNode) : FlowStep :=
  let forms := if n.2 = 0 then
      (c.formsAt n.1).toList.map fun (x, t) => (x, Formation.ordinary t)
    else []
  let forms := if n.2 = 0 || n.2 = 3 || n.2 = 4 || leavePhase 0 ≤ n.2 then forms ++ c.blockForms n.1 else forms
  { forms := forms.filter fun e => names.contains e.1
    header := (c.headerAt n).map fun q =>
      let carried := c.carried q
      (q, names.filter carried.contains) }

/-- A target of `r` where control goes on from a node, before the statement
there binds a variable, `all` being its targets there. -/
def FlowStep.passed (i : FlowStep) (r : String) (all : List BoundTarget) (x : BoundTarget) : BoundTarget :=
  match i.header with
  | some (q, rs) => if rs.contains r then x.crossed q r all else x
  | none => x

/-- What `r` refers to after a node's step where `now` gives what each variable
refers to before it, `all` being the targets each may have there. -/
def FnReads.after (c : FnReads) (p : SPos) (i : FlowStep) (all : String → List BoundTarget) (now : String → BoundTarget)
    (r : String) : BoundTarget :=
  match i.forms.lookup r with
  | some t => c.formed p r t ((t.base?.bind (through? c.f p)).bind fun y => (i.passed y (all y) (now y)).place)
  | none => i.passed r (all r) (now r)

/-- Launching a run can leave the starter at the same statement without
entering any arm. Only such edges also pass the inputs of block bindings. -/
def FnReads.allAfter (c : FnReads) (p : SPos) (i : FlowStep) (same : Bool)
    (all some_ : String → List BoundTarget) (r : String) : List BoundTarget :=
  let kept := (some_ r).map (i.passed r (all r))
  match i.forms.lookup r with
  | none => kept
  | some t =>
    let bound := if (some_ r).isEmpty then [] else
      match t.base?.bind (through? c.f p) with
      | some y => (some_ y).map fun b => c.formed p r t (i.passed y (all y) b).place
      | none => [c.formed p r t none]
    if same && (c.formsAt p).isNone then bound ++ kept else bound

/-- Inputs needed for one output. A formation needs a reachable destination,
but only uses the old target if it forms through that same variable. -/
structure FlowStep.Inputs (i : FlowStep) (via : Tree → Option String) (all : String → List BoundTarget) (now : String → BoundTarget)
    (r : String) : Prop where
  present : (all r).isEmpty = false
  kept : (∀ t, i.forms.lookup r ≠ some t) → now r ∈ all r
  through : ∀ t, i.forms.lookup r = some t → ∀ y, t.base?.bind via = some y → now y ∈ all y

theorem FlowStep.inputs_of_all (i : FlowStep) (via : Tree → Option String) {all : String → List BoundTarget} {now : String → BoundTarget}
    (h : ∀ r, now r ∈ all r) (r : String) : i.Inputs via all now r := by
  refine ⟨?_, fun _ => h r, fun _ _ y _ => h y⟩
  have := h r
  cases e : all r with
  | nil => rw [e] at this; cases this
  | cons _ _ => rfl

theorem FnReads.after_mem_of_inputs (c : FnReads) (p : SPos) (i : FlowStep) (same : Bool) {all : String → List BoundTarget}
    {now : String → BoundTarget} {r : String} (h : i.Inputs (through? c.f p) all now r) :
    c.after p i all now r ∈ c.allAfter p i same all all r := by
  unfold FnReads.after FnReads.allAfter
  cases forms : i.forms.lookup r with
  | none => exact List.mem_map_of_mem (h.kept (by simp [forms]))
  | some t =>
    simp only [h.present, Bool.false_eq_true, ↓reduceIte]
    by_cases skip : (same && (c.formsAt p).isNone) = true
    · rw [ite_eq_left skip]; apply List.mem_append_left
      cases src : t.base?.bind (through? c.f p) with
      | none => exact List.mem_singleton_self _
      | some y => exact List.mem_map_of_mem (f := fun b => c.formed p r t (i.passed y (all y) b).place) (h.through t forms y src)
    · rw [ite_eq_right skip]
      cases src : t.base?.bind (through? c.f p) with
      | none => exact List.mem_singleton_self _
      | some y => exact List.mem_map_of_mem (f := fun b => c.formed p r t (i.passed y (all y) b).place) (h.through t forms y src)

theorem FnReads.after_mem (c : FnReads) (p : SPos) (i : FlowStep) (same : Bool) {all : String → List BoundTarget}
    {now : String → BoundTarget} (h : ∀ r, now r ∈ all r) (r : String) :
    c.after p i all now r ∈ c.allAfter p i same all all r :=
  c.after_mem_of_inputs p i same (i.inputs_of_all _ h r)

/-! ## The table -/

/-- The targets of each variable that some statement of the function binds, at
each node control reaches. -/
abbrev FlowTable := List (FlowNode × List (String × List BoundTarget))

structure RefFlow where
  reads : FnReads
  names : List String
  table : FlowTable

namespace RefFlow

/-- The targets the table has for a variable at a node. One that no statement
binds keeps what it has on entry. -/
def at_ (w : RefFlow) (n : FlowNode) (r : String) : List BoundTarget :=
  if w.names.contains r then (((w.table.lookup n).getD []).lookup r).getD [] else [w.reads.atEntry r]

/-- The node at which control enters the function. -/
def entry (c : FnReads) : FlowNode :=
  let e := (entryWith c.f).1
  c.node e.pos e.phase

/-- The launch steps that can skip the block of a member. The other
successors enter the block with its bindings freshly established. -/
def bypass (c : FnReads) (n n' : FlowNode) : Bool :=
  n.1 == n'.1 || (n.2 == 4 && (followingWith c.f.body n.1).any fun a => c.node a.1.1 a.1.2 == n')

/-- What goes along an edge. Along the edge from a header to itself the
statement there has not run. -/
def along (c : FnReads) (n n' : FlowNode) (i : FlowStep) (all some_ : String → List BoundTarget) (r : String) :
    List BoundTarget :=
  c.allAfter n.1 i (bypass c n n') all some_ r ++
    if n' = n ∧ n.2 = 0 then (some_ r).map (i.passed r (all r)) else []

/-- Whether the table gives each variable what it has on entry where the
function begins, and what the step of each of its nodes gives at every node the
step may go to. -/
def closed (w : RefFlow) : Bool :=
  (w.names.all fun r => decide (w.reads.atEntry r ∈ w.at_ (entry w.reads) r)) &&
    w.table.all fun (n, _) =>
      let i := w.reads.stepAt w.names n
      (w.reads.flowEdges n).all fun n' => w.names.all fun r =>
        (along w.reads n n' i (w.at_ n) (w.at_ n) r).all fun x => decide (x ∈ w.at_ n' r)

/-- One pass over the nodes, each given what the steps that go to it give now,
where a header describes the targets `whole` has there. `froms` has, for each
node, its own step and the nodes that lead to it. -/
def pass (c : FnReads) (names : List String) (froms : List (FlowNode × List (FlowNode × FlowStep)))
    (whole table : FlowTable) : FlowTable :=
  froms.foldl (init := table) fun table (n, before) =>
    let w : RefFlow := ⟨c, names, table⟩
    let here := names.map fun r =>
      (r, ((if n = entry c then [c.atEntry r] else []) ++
        before.flatMap fun (m, i) => along c m n i (RefFlow.at_ ⟨c, names, whole⟩ m) (w.at_ m) r).eraseDups)
    if here.all (·.2.isEmpty) then table.filter (·.1 != n)
    else if table.any (·.1 == n) then table.map fun e => if e.1 == n then (n, here) else e
    else table ++ [(n, here)]

/-- The passes, until one changes nothing. -/
def settle (step : FlowTable → FlowTable) : Nat → FlowTable → FlowTable
  | 0, table => table
  | fuel + 1, table =>
    let next := step table
    if next = table then table else settle step fuel next

/-- What the variables of a function may refer to. A description made of some of
a header's targets is not true of all of them and would reach the header again
round the loop, so each table is built from nothing with the descriptions of
the finished one before it, until two are alike. -/
def of (c : FnReads) : RefFlow :=
  let names := ((fnPositions c.f).flatMap fun p =>
    (c.formsAt p).toList.map Prod.fst ++ (c.blockForms p).map Prod.fst).eraseDups
  if names.isEmpty then ⟨c, [], []⟩
  else
    let nodes : List FlowNode := (fnPositions c.f).flatMap fun p =>
      [(p, 0), (p, 1), (p, 2), (p, 3), (p, 4)] ++
        (((stmtAt c.f.body p).toList.flatMap fun t => List.range (testEdges t.stmt)).map fun k => (p, leavePhase k))
    let steps := nodes.map fun n => (n, c.stepAt names n, c.flowEdges n)
    let froms := nodes.map fun n => (n, steps.filterMap fun (m, i, tos) => if tos.contains n then some (m, i) else none)
    ⟨c, names, settle (fun whole => settle (pass c names froms whole) (nodes.length + 1) []) (nodes.length + 1) []⟩

/-- The targets at a node after crossing its header. A table that does not
close or has no entry for the node gives an unresolved target. -/
def targetsAt (w : RefFlow) (n : FlowNode) (r : String) : List (Option TargetPlace) :=
  let all := w.at_ n r
  if w.closed && !all.isEmpty then (all.map fun x => ((w.reads.stepAt w.names n).passed r all x).place).eraseDups
  else [none]

/-- The targets when a statement begins. -/
def targets (w : RefFlow) (p : SPos) (r : String) : List (Option TargetPlace) :=
  w.targetsAt (p, 0) r

end RefFlow

end Kernel
