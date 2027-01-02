module

public import Whitefoot.DescriptorBorrow
public import Whitefoot.Permission
public import Whitefoot.Constructs
public import Whitefoot.Forward
public import Whitefoot.Interpreter
public import Whitefoot.Places
public import Whitefoot.Prelude.MapRows
public import Whitefoot.PointReading
public import Whitefoot.Interface.Deref
public import Whitefoot.Float
public import Whitefoot.StateSetting
public import Whitefoot.Types
public import Std.Data.HashMap

/-!
# The construct table's rows on the machine (GRAM-13)

A source read from its derivation tree, and a `Code` instance whose row at
each point is the construct table's row of the construct there, executed on
the machine of part L1. A point is a function, a statement's position in its
body and a phase: 0 for the statement itself, 1 for where it goes on once a
call it makes has returned, 2 and 3 for the header and the update of a
counted loop, 4 for a return whose releases have been made, 5 and 6 for the
join point of a starting call a binding statement binds and the edge after
its join site's joins [WAIT-3], 7 and 8 for an atomic statement's end and
the edge after it, 9 for a return after the joins of the contexts its
activation started, `afterPartMove` for a statement that moves a part
once the binding it ends is released [WIN-3], 12 and 13 for the completion of
an atomic statement on an edge that leaves its block before its end and the
edge after it, 14 for a return’s standalone join, 15 for the release of
an expression statement's result from its hidden slot, 16 for a self-tail
transfer after the joins of the contexts its activation started [FN-10],
and, for a return whose result list holds a call or makes a handle, 20 and up
for its expressions, each one or two rows, and 17 for the return of their
values [GRAM-13]. A statement that tests a value takes its edge `k`, where the
edge leaves a scope or enters a block that runs no statement, at
`leavePhase k`, also from 20 up.

What the later parts own enters as parameters (`RowParams`): the value of an
operation table row (part L5), what a callee resolves to and the instance of
a function with no source body at each call (part L13), the
places an edge releases, the walks for those places and unbound results,
the path step of a field selection, and the subscript cell of a base, by which
a borrow of a run of elements finds them too (part L4), the outcome a
`propagate` operand gives (part L6, [ERR-3]) and whether an atomic statement's
handle is read-only (part L3). A row reads through a reference by
`derefStep`, which part L4 gives
(`Interface/Deref.lean`), and an edge that leaves scopes names the bindings
that leave them, which the machine records [REF-2]. Every row that
cannot go on without one of them, and every construct whose execution waits
for a later part, ends in `outside` with the reason.

`SourceRowsRealize.lean` proves that the rows of a call of a function with no
source body, of a self-tail transfer and of each call in a result list meet
chapter 9's realization (`Realize.lean`).
-/

@[expose] public section


namespace Kernel

/-- The names under which a call gives the results of a function that writes
them as `names`: one result its own, and each of several its ordinal. A list is
bound by position [FN-1], and the results of a function and of a formal it is
bound to correspond by position [FN-4], so the written names of a list stay in
its function's contract. No written name is a numeral. -/
def slotNames : List String → List String
  | [r] => [r]
  | rs => (List.range rs.length).map toString

theorem slotNames_length (rs : List String) : (slotNames rs).length = rs.length := by
  unfold slotNames
  split
  · rfl
  · rw [List.length_map, List.length_range]

/-- A function of a source: its name, its parameters' names in order, its
results' names as a call gives them (`slotNames`) and the statements of its body; whether it declares `waits`
[WAIT-1]; its reference parameters, those written with `&`; and those among
them of either range-reference kind [TYPE-8]. -/
structure SourceFn where
  name : String
  params : List String
  results : List String
  body : List Tree
  waits : Bool := false
  refParams : List String := []
  rangeParams : List String := []
  /-- The spelling of each declared result's type, in ordinal order [FN-1]. -/
  resultTypes : List String := []
  /-- Whether it declares that it is repeatable [REP-1]. -/
  repeatable : Bool := false
  deriving Inhabited

/-- A function's parameters in order, each with how it receives its
argument [FN-1]. -/
def SourceFn.modes (f : SourceFn) : List (String × PassMode) :=
  f.params.map fun x =>
    (x, if f.rangeParams.contains x then .rangeRef else if f.refParams.contains x then .ref else .owned)

/-- The selected declaration, keyed by the same instance name as the
machine target. The operation table uses the original name. A region
keeps its category even when a parameter is both read and written. A `formal`
is the declaration of a function formal that a call goes through: it says what
the call is judged by, and another entry what it runs [FN-5]. -/
structure LinkedDecl where
  params : List (String × PassMode × Ty)
  results : List Ty
  waits : Bool
  effects : List (Bool × String × RowRegion)
  contract : Contract
  operation : Option String
  hostName : Option String := none
  consts : List String := []
  /-- The type and const arguments of a supplied application. -/
  actuals : Option (List Ty × List CArg) := none
  formal : Bool := false

/-- A source read from its derivation tree: its aliases, each a name and the
path it stands for; its functions; each enum with its variants and their
fields in declared order; each struct with its fields in declared order;
and its declarations, each the node of an item, whose parts outside function
bodies (signatures, contracts, type invariants) chapter 12's views read. -/
structure Source where
  aliases : List (String × List String)
  fns : List SourceFn
  enums : List (String × List (String × List String)) := []
  structs : List (String × List String) := []
  decls : List Tree := []
  linked : List (String × LinkedDecl) := []
  deriving Inhabited

/-- The bytes of the leaves among a node's children. -/
def leafTexts (kids : List Tree) : List String :=
  kids.filterMap fun k =>
    match k with
    | .leaf t => some t.text
    | .node _ _ => none

/-- Whether a `param` node writes a range-reference kind [TYPE-8]: a run of
elements in brackets, or the prelude's `Run`, which may cross pages, or the keyed
selection whose elements need not be contiguous. -/
def writesRange (p : Tree) : Bool :=
  hasLeaf p.kids "&" &&
    (hasLeaf p.kids "[" || ((p.kids.find? (·.prod == "type")).bind fun t => t.tokens.head?).any (fun t => t.text == "Run" || t.text == "Entries"))

/-- The names a `fn_decl` node gives its results, in order. -/
def writtenResultNames (n : Tree) : List String :=
  (n.kids.filter (·.prod == "result_binding")).filterMap fun r => (firstLeaf? r.kids).map (·.text)

/-- The function a `fn_decl` node declares. -/
def readFn (n : Tree) : SourceFn :=
  let kids := n.kids
  let name : String := match kids with
    | _ :: .leaf t :: _ => t.text
    | _ => ""
  let paramNodes : List Tree := match kids.find? (·.prod == "param_list") with
    | some pl => pl.kids.filter (·.prod == "param")
    | none => []
  let params : List String := paramNodes.filterMap fun p => (firstLeaf? p.kids).map (·.text)
  let refParams : List String := paramNodes.filterMap fun p =>
    if hasLeaf p.kids "&" then (firstLeaf? p.kids).map (·.text) else none
  let rangeParams : List String := paramNodes.filterMap fun p =>
    if writesRange p then (firstLeaf? p.kids).map (·.text) else none
  let resultTypes := (kids.filter (·.prod == "result_binding")).map fun r =>
    String.join (((r.kids.dropWhile fun k => !k.isLeafOf ":").drop 1).flatMap fun k => k.tokens.map (·.text))
  { name, params, results := slotNames (writtenResultNames n), body := ((bracedBlocks kids).headD []).filter (·.prod == "stmt"),
    waits := hasLeaf kids "waits", refParams, rangeParams, resultTypes,
    repeatable := hasLeaf kids "repeatable" }

/-- The name a field or payload field node declares: the IDENT before its
`:`. -/
def fieldName (n : Tree) : Option String :=
  let ts := leafTexts n.kids
  match ts.findIdx? (· == ":") with
  | some (i + 1) => ts[i]?
  | _ => none

/-- The first TYPEID among a node's children. -/
def typeName (kids : List Tree) : String :=
  (kids.findSome? fun k =>
    match k with
    | .leaf t => if t.shape == .upper then some t.text else none
    | .node _ _ => none).getD ""

/-- The source a `program` derivation tree holds. -/
def readSource (tree : Tree) : Source :=
  let decls := tree.kids.filterMap fun item => (item.kids.filter (·.prod != "")).head?
  { aliases := decls.filterMap fun d =>
      if d.prod == "alias_decl" then
        match d.kids with
        | _ :: .leaf name :: _ :: rest => some (name.text, (leafTexts rest).filter fun s => s != "::" && s != ";")
        | _ => none
      else none,
    fns := (decls.filter (·.prod == "fn_decl")).map readFn,
    enums := (decls.filter (·.prod == "enum_decl")).map fun e =>
      (typeName e.kids, (e.kids.filter (·.prod == "variant")).map fun v =>
        (typeName v.kids, match v.kids.find? (·.prod == "vfield_list") with
          | some fl => (fl.kids.filter (·.prod == "vfield")).filterMap fieldName
          | none => [])),
    structs := (decls.filter (·.prod == "struct_decl")).map fun st =>
      (typeName st.kids, (st.kids.filter (·.prod == "field")).filterMap fieldName),
    decls }

/-- The function of a name. -/
def Source.fn? (src : Source) (name : String) : Option SourceFn := src.fns.find? (·.name == name)

/-- A written path with a leading alias replaced by the path it stands for. -/
def Source.expand (src : Source) : List String → List String
  | [] => []
  | first :: rest =>
    match src.aliases.find? (·.1 == first) with
    | some (_, target) => target ++ rest
    | none => first :: rest

/-- What a prelude function that makes an object or a handle does on the
machine [EXEC-2]: create an object of a kind holding its one argument's
value, with the walk of that value's type, the order in which the release of
the value ends the handles it holds [STOR-3]; or make a further handle to the
object its one argument's referent names. -/
inductive ObjectOp where
  | create (kind : ObjKind) (walk : Owned → List ObjId)
  | share

/-- The same object operation can write a binding directly or the result
slot of a supplied definition. The argument has already been evaluated. -/
def ObjectOp.apply {P : Type} (op : ObjectOp) (h : Held) (dest : Place) (next : P) : Row P :=
  match op, h with
  | .create kind walk, .owned v => .finish (.create kind walk v dest next)
  | .create .., _ => .outside "an object's value that is a reference"
  | .share, .ref q _ =>
    .read q fun x =>
      match x with
      | .owned (.handle o) => .finish (.share o dest next)
      | _ => .outside "a share of a place that holds no handle"
  | .share, _ => .outside "a share of a value that is no reference to a handle"

/-- What a callee resolves to: a function of the source, a row of the
operation table, a struct or variant with its tag (0 for a struct) and its
declared fields in order, the exchange, a prelude function that makes an
object or a handle, or another function with no source body, a supplied one
or a host module's, whose instance each call has (`RowParams.target`); or why it
resolves to none. -/
inductive Callee where
  | function (name : String)
  | operation (row : String)
  | construction (tag : Nat) (fields : List String)
  | exchange
  | object (op : ObjectOp)
  | external (name : String)
  | unresolved (why : String)

/-- A statement's position in its function's body: the path of indices that
reaches it. The statement at index `i` of a block at `b` is at `b ++ [i]`;
the body is the block at `[]`, and block `k` of the statement at `q` is at
`q ++ [k]`. -/
abbrev SPos := List Nat

/-- Where a member of an overlap site stands that runs its own rows: the
function, the statement it is or the loop body it is one iteration of, the
activation whose statement that is, which reached the outermost site the
member stands in, the activation each binding declared outside it belongs to,
the reference variables it reads from its launch arguments, and the activation each binding
the function declares outside the member is read in where it is launched. The
last are the bindings out of scope there too: a reference may still name one
after its scope has ended [REF-2]. The member keeps the reference variables
it may bind (`bound`) locally too and hands them back at its last step unless
they name a place of its own activation (`MemberAt.handBack`). -/
structure MemberAt where
  fn : String
  region : SPos
  base : ActId
  outer : List (String × ActId)
  given : List String
  seen : List (String × ActId)
  bound : List String
  deriving DecidableEq, Repr, Inhabited

/-- For messages: the places a held reference names, or that it is a value. -/
instance : Repr Held where
  reprPrec h _ := match h.targets with
    | some places => repr places
    | none => "a value"

/-- What ties a point to the activation that reached an overlap site. A call
that is a member evaluates its operands in that activation (`call`). Any other
member runs the rows of its region in an activation of its own (`member`). The
point that launches members (`launch`) holds what the launch gives them: for a
counted loop the range its header read, none for a run, and the values read of
the reference variables declared outside the site that its members name.
`inside` is the member the site itself stands in, if any. -/
inductive SiteCaller where
  | call (act : ActId)
  | member (w : MemberAt)
  | launch (range : Option (Int × Int)) (refs : List (String × Held)) (inside : Option MemberAt)
  deriving DecidableEq, Repr, Inhabited

/-- A point of a source's code: a function, a statement's position and a
phase. -/
structure SourcePt where
  fn : String
  pos : SPos
  phase : Nat := 0
  /-- At the entry and return of a member that is a call, the activation that
  reached the site, whose statement the member is: its operands resolve there.
  At any other member's points, the member. Ordinary source points have no
  saved caller. -/
  caller : Option SiteCaller := none
  deriving DecidableEq, Repr, Inhabited

/-- Phase after the call of an overlap member, which is no phase of the
source's own rows: those are 0 to 9, `afterPartMove` to 17, and 20 and up. The
member returns to the machine, which resumes the site only after all the members have
returned. -/
def memberReturnPhase : Nat := 10

/-- The activation that reached the site a point's member is of, where the
member is a call, evaluated in that activation. -/
def SourcePt.callAct? (pt : SourcePt) : Option ActId :=
  match pt.caller with
  | some (.call a) => some a
  | _ => none

/-- The phase at which a call statement that received its results ends their
bindings (`RowParams.discarded`). An overlap member that is a call receives
none, and returns at the statement's point of that phase. -/
def discardPhase : Nat := 3

/-- Whether a point is where an overlap member that is a call returns, its call
made: past its statement's call, or, where the statement releases its results,
at the release. -/
def SourcePt.returnsMember (pt : SourcePt) : Bool :=
  pt.callAct?.isSome && (pt.phase == memberReturnPhase || pt.phase == discardPhase)

/-- The member a point stands in that is no call, a launching point's own
included. -/
def SourcePt.inside (pt : SourcePt) : Option MemberAt :=
  match pt.caller with
  | some (.member w) => some w
  | some (.launch _ _ w) => w
  | _ => none

/-- The phase of the source's rows a point stands at. The point that launches a
counted loop's iterations holds the range the loop's header read, and is that
header, whose test chose the first iteration. -/
def SourcePt.sourcePhase (pt : SourcePt) : Nat :=
  match pt.caller with
  | some (.launch (some _) _ _) => 2
  | _ => pt.phase

/-- The points of a member are statements of the activation that reached its
site, read there: a call's own statement, and each statement of any other
member, which runs in an activation of its own. -/
instance : PointReading SourcePt where
  act pt own := pt.callAct?.getD ((pt.inside.map (·.base)).getD own)
  statement pt := if pt.callAct?.isSome then
      { pt with phase := if pt.phase == discardPhase then discardPhase else 0, caller := none }
    else { pt with phase := pt.sourcePhase, caller := none }
  saved pt := match pt.caller with
    | some (.launch none refs _) => some refs
    | _ => none
  plain pt := pt.callAct?.isNone && pt.inside.isNone
  plain_act pt a plain := by
    obtain ⟨call, inside⟩ := Bool.and_eq_true_iff.mp plain
    rw [Option.isNone_iff_eq_none.mp call, Option.isNone_iff_eq_none.mp inside]
    rfl

/-- A point of the source saves no references. -/
theorem SourcePt.saved_plain {pt : SourcePt} (h : pt.caller = none) : PointReading.saved pt = none := by
  simp only [PointReading.saved, h]

/-- A point that is no member's is read in its frame's own activation, as
itself. -/
theorem SourcePt.reading_plain {pt : SourcePt} (h : pt.caller = none) :
    (∀ own, PointReading.act pt own = own) ∧ PointReading.statement pt = pt ∧ pt.returnsMember = false := by
  obtain ⟨fn, pos, phase, caller⟩ := pt
  cases h
  simp [PointReading.act, PointReading.statement, SourcePt.returnsMember, SourcePt.callAct?, SourcePt.inside,
    SourcePt.sourcePhase]

/-- What a call of a function with no source body does on the machine: it
enters the supplied definition at a point, which the code that links the
definitions gives and `mk` maps to its entry [PRE-1]; or it is a host call of
the function `fn`, which writes through the reference parameters `writes`,
in the order of its row's write entries, and whose permitted histories end
the execution with the status it is passed where `ends` holds [HOST-2,
HOST-3]. -/
inductive TargetKind where
  | supplied (entry : SourcePt)
  | host (fn : HostFn) (writes : List String) (ends : Bool)

/-- The parameters that receive a reference, of either kind, in order. -/
def referencesOf (ps : List (String × PassMode)) : List String := (ps.filter (·.2 != .owned)).map (·.1)

/-- The instance of a function with no source body that a call names: its name;
its parameters in order with how each receives its argument [FN-1]; whether it
declares `waits` [WAIT-1]; whether its result has copy, so that a row takes it
back out of a hidden binding by a read [OWN-16]; the walk of its result's
type, the order in which the release of the result ends the handles it holds
[STOR-3]; what the call does; and the object it makes or shares, for a
function that does [EXEC-2].

`name` is the instance's own, which no other instance has: the name linking
gives a supplied definition, and a host function's. The declaration a caller
reads and the one the trusted base speaks of are both found by it. `closes`
marks the function that ends a handle and gives back the object's state where
that handle was the last. -/
structure CallTarget where
  name : String
  params : List (String × PassMode)
  waits : Bool := false
  copy : Bool
  release : Owned → List ObjId := fun _ => []
  kind : TargetKind
  object : Option ObjectOp := none
  closes : Bool := false
  /-- Whether its declared boundary is repeatable [REP-1]. -/
  repeatable : Bool := false

/-- The reference parameters of an instance, those of either range-reference
kind among them. -/
def CallTarget.referenceParams (t : CallTarget) : List String := referencesOf t.params

/-- What the target of an assignment holds once its right side has been
evaluated [WIN-4, SET-1]: a value the assignment displaces, with the walk of
its type's release, or none, as a dead binding does, and a place whose value
the right side took. -/
inductive TargetValue where
  | held (walk : Owned → List ObjId)
  | vacant

/-- How a measure of a place is read [OP-15]: it is the number of elements of
the run the place's last step reaches; it is the number of selected entries of
a map the place's last step reaches, which the map keeps (`Layout.lengths`); or
it is the word at a path below the place, also where the place's type fixes the
word's value. -/
inductive MeasureRead where
  | elements
  | entries
  | word (path : List Nat)

/-- How a bracket subscript selects of a map [OP-4]: the one entry under a key's
bytes, or the entries under the keys a `KeySet` place holds. -/
inductive KeyOffset where
  | bytes
  | set
  deriving DecidableEq, Repr

structure ReadProgram.BoundaryGraph where
  names : List String
  edges : List (BNode × List BNode)
  words : List Bool

/-- What the caller of a function formal sees of it [FN-5]: its name; whether it
declares `waits`; its reference parameters; and its row, each entry with
whether it writes, the ordinal of its parameter and what it selects there. -/
structure FormalDecl where
  name : String
  params : List String := []
  waits : Bool := false
  repeatable : Bool := false
  references : List String := []
  row : List (Bool × Nat × RowRegion) := []
  /-- The type arguments of the library function the call runs, as a call of it
  writes them: a call through a formal writes none. -/
  typeArgs : List String := []

/-- What the later parts give the rows. -/
structure RowParams where
  boundaries : Option ReadProgram.BoundaryGraph := none
  /-- The function formal a call written in a function of a name goes through, by
  the offset of its callee. The judgments of a call read it, and no row does:
  `callee` and `target` say what runs. -/
  formal : String → Nat → Option FormalDecl := fun _ _ => none
  concrete : String → Bool := fun _ => false
  /-- Part L5, the operation table [OP-17]: the result of a row, named by its
  spelling or by the row a callee resolves to, at the type arguments a call
  writes and the operand values, or why its domain does not hold. -/
  operation : String → List String → List Owned → Except String Owned
  /-- Part L13, name resolution: what a written callee path resolves to. -/
  callee : Source → List String → Callee
  /-- Part L13, instances: what the call written in a function of a name at an
  offset names, where its callee is a function with no source body. Without
  the instance the call's row is not defined. -/
  target : String → Nat → Option CallTarget := fun _ _ => none
  /-- Part L4, release [STOR-3]: on an edge of activation `act` from point
  `pt` that leaves the scopes of the bindings `gone`, the places of those
  bindings whose values it releases, each with the walk of its declared
  type, the order in which the release ends the handles the value holds;
  `edgeReleasesFor` gives them from part L4's analysis at the edge
  (`Interface/Constructs.lean`). -/
  release : SourcePt → ActId → List String → List (Place × (Owned → List ObjId))
  /-- Part L4, moves of a part [WIN-3]: at a statement of activation `act`
  that moves parts out of the bindings `ended`, what is left of each, by the
  place that holds it, with the walk of its release; none, which the row
  reports, until that part gives it. -/
  remaining : SourcePt → ActId → List String → Option (List (Place × (Owned → List ObjId))) := fun _ _ _ => none
  /-- The derived release walk of a whole-statement start's result, from
  the callee's result type at the call [WAIT-3, STOR-3]. -/
  resultRelease : SourcePt → SourceFn → Option (Owned → List ObjId) := fun _ _ => none
  /-- Part L4, liveness: what the target of the assignment at a point holds,
  the update of a counted binder among them [WIN-4, STOR-3]; none, which the
  row reports, until that part gives it. -/
  displaced : Source → SourcePt → ActId → Option TargetValue := fun _ _ _ => none
  /-- Part L3, properties: whether the type of a function's declared result
  has copy, by the result's ordinal. A row takes such a value back by a read
  and any other by consuming it [OWN-16]; none, which the row reports, until
  that part gives it. -/
  copyResult : SourceFn → Nat → Option Bool := fun _ _ => none
  /-- Part L4, the release of a call statement's results [STOR-3, GRAM-13]:
  the walk of each declared result's type, in ordinal order. Where it gives
  none the call has no destination, and the callee's return is not defined
  for a result whose release does work (`whyResultReleaseWork`). -/
  discarded : SourcePt → SourceFn → Option (List (Owned → List ObjId)) := fun _ _ => none
  /-- The release walk of a handle an expression statement makes [STOR-3]. -/
  handleWalk : Owned → List ObjId := Owned.handles
  /-- Part L4, places: the path step of the field or payload field this source
  step selects, by the type of the place it is taken of. One name may stand at
  different places of two types. -/
  step : Source → Tree → Option Nat
  /-- Part L3, matches [TYPE-6, GRAM-12]: the tag and the payload fields, in
  declared order, of the variant this arm of a source's `match` names, in the
  enum its scrutinee has. Two enums may declare a variant of one name. -/
  arm : Source → Tree → Option (Nat × List String) := fun _ _ => none
  /-- Part L4's subscript cell for the base type at this source step.
  Without the cell the row cannot determine which places to read. -/
  subscript : Source → Tree → Option Subscript := fun _ _ => none
  /-- Storage cells at the base place of a segment or page selector [REF-4]. -/
  storage : Source → Tree → Option SelectorCells := fun _ _ => none
  /-- Part L3, typing [OP-4]: how the subscript at this source step selects of a
  map, or none where its base is no map. -/
  key : Source → Tree → Option KeyOffset := fun _ _ => none
  /-- Part L4's Measures cell [TYPE-12] for the base type at this source
  step: how the measure the step names is read, or none where the step
  names no measure of that type or one that a field declares, which is that
  field [MSR-1] and has its path step (`step`). -/
  measure : Source → Tree → Option MeasureRead := fun _ _ => none
  /-- Part L6, `propagate` [ERR-3]: whether an operand's value is a success,
  and its payload on success or the failure to return; part L6's
  `forwardOutcome` with the enum's two tags, on which the forwarding row
  dispatches by part L6's `propagateCont`. -/
  outcome : Source → Owned → Except String (Bool × Owned)
  /-- Part L3, typing: whether target `k` of the atomic statement at a point
  names a read-only handle, a `SharedRead` [SHARE-1, SHARE-2]; none, which
  the row reports, until that part gives it. -/
  readOnlyTarget : Source → SourcePt → Nat → Option Bool := fun _ _ _ => none
  /-- Part L3, properties: whether the state of the object that target `k` of
  the atomic statement at a point names settles once [TYPE-12, SHARE-2]; none,
  which the row reports, until that part gives it. A statement that names one
  handle does not ask. `NamedHandle.settles` is the judgment's own field. -/
  settles : Source → SourcePt → Nat → Option Bool := fun _ _ _ => none
  /-- Part L3, consts: the value of the const item a source names so
  [CONST-2], which a match's arm labelled by that name selects [GRAM-12];
  none, which the row reports, until that part gives it. -/
  constant : Source → String → Option Owned := fun _ _ => none

/-- What a transfer passes on its way to the point it reaches, neither of
which makes a step of its own: the header of an ordinary loop whose body it
starts, or an invariant statement, which is erased [GRAM-13]. Chapter 10 owes
the loop's header invariants and the statement's relation in the state where
the transfer arrives [REL-3]. -/
inductive Passed where
  | header (loop : SPos)
  | invariant (pos : SPos)
  deriving DecidableEq, Repr

/-- Where a transfer goes: a position and a phase, with what the walk to it
passes, in order. -/
abbrev Arrival := (SPos × Nat) × List Passed

/-- The blocks of a statement: those of its form, or of the value form its
binding holds. -/
def blocksOf (s : Tree) : List (List Tree) :=
  let s := s.stmt
  match valueForm? s with
  | some v => formBlocks v
  | none => formBlocks s

/-- The statement at a position of a block. -/
def stmtAt : List Tree → SPos → Option Tree
  | ss, [i] => ss[i]?
  | ss, i :: k :: rest =>
    match ss[i]? with
    | some s =>
      match (blocksOf s)[k]? with
      | some b => stmtAt b rest
      | none => none
    | none => none
  | _, [] => none

/-- The block at a block position: the body at `[]`. -/
def blockAt (body : List Tree) (b : SPos) : Option (List Tree) :=
  match b.getLast? with
  | none => some body
  | some k => (stmtAt body b.dropLast).bind fun s => (blocksOf s)[k]?

/-- The index of the first statement of a list that is not erased, counting
from `j`: an `invariant_stmt` is erased before lowering [GRAM-13]. -/
def firstRunnable : List Tree → Nat → Option Nat
  | [], _ => none
  | s :: rest, j => if s.stmt.prod == "invariant_stmt" then firstRunnable rest (j + 1) else some j

/-- The indices of the invariant statements `firstRunnable` passes over,
counting from `j`. -/
def leadingInvariants : List Tree → Nat → List Nat
  | [], _ => []
  | s :: rest, j => if s.stmt.prod == "invariant_stmt" then j :: leadingInvariants rest (j + 1) else []

/-- Whether the block at `b` is an ordinary loop's body. -/
def isLoopBody (body : List Tree) (b : SPos) : Bool :=
  match b.getLast?, stmtAt body b.dropLast with
  | some 0, some s => s.stmt.prod == "loop_stmt"
  | _, _ => false

/-- The statement positions that enclose a position, innermost first. -/
def enclosing (pos : SPos) : List SPos :=
  (((List.range pos.length).filter fun n => n % 2 == 1).reverse).map fun n => pos.take n

-- spec GRAM-13 4157197529794437
/-- The loop a break or continue at a position resolves to: the innermost
enclosing loop, ordinary or counted, or with a label the innermost one of
that label [TYPE-6, GRAM-13]. -/
def enclosingLoop (body : List Tree) (pos : SPos) (label : Option String) : Option SPos :=
  (enclosing pos).find? fun q =>
    match stmtAt body q with
    | some s =>
      let s := s.stmt
      (s.prod == "loop_stmt" || s.prod == "for_stmt") && (label.isNone || labelOf s.kids == label)
    | none => false

-- spec GIVE-1 0c5b7a49b8b951e6
/-- The nearest enclosing value initializer of a position, with the name its
binding binds: an else-position conditional of a chain is part of its chain
and binds nothing of its own [GIVE-1]. -/
def enclosingInit (body : List Tree) (pos : SPos) : Option (SPos × String) :=
  (enclosing pos).findSome? fun q =>
    match stmtAt body q with
    | some s =>
      let s := s.stmt
      match valueForm? s, s.kids with
      | some _, _ :: .leaf x :: _ => some (q, x.text)
      | _, _ => none
    | none => none

/-- The binding a name declared at a position stands for, so that one name
declared in two blocks names two bindings. -/
def binderName (x : String) (pos : SPos) : String := x ++ "@" ++ toString pos

/-- A binding the construct table makes for itself at a statement, which no
source name spells, as `#` begins no IDENT [FORM-3], and which is none of the
machine's own names, which begin with `%` or `$`. -/
def hiddenName (x : String) (pos : SPos) : String := binderName ("#" ++ x) pos

/-- The temporary that holds the value an assignment displaces until the
assignment's edge releases it [WIN-4]: chapter 7's name for the one a node's
first event makes (`tempName "old" 0`, `Realizes.lean`). -/
def displacedName := "$old0"

/-- The names a statement binds for the statements after it in its block: a
`let`'s one name, each name of a result list, or each binder of a struct
destructuring. -/
def bindsAfter (s : Tree) : List String :=
  let s := s.stmt
  if s.prod != "let_stmt" then [] else
  match formOf s with
  | some (_, "tuple") =>
    ((s.kids.drop 2).takeWhile fun k => !k.isLeafOf ")").filterMap fun k =>
      match k with
      | .leaf t => if t.shape == .lower then some t.text else none
      | .node _ _ => none
  | some (_, "destructure") =>
    match s.kids.find? (·.prod == "fieldbind_list") with
    | some fl => (fl.kids.filter (·.prod == "fieldbind")).filterMap fun fb =>
        match fb.kids with
        | [_, _, .leaf b] => some b.text
        | _ => none
    | none => []
  | _ =>
    match s.kids with
    | _ :: .leaf x :: _ => [x.text]
    | _ => []

/-- The field and binder pairs an arm writes. -/
def armBinders (arm : Tree) : List (String × String) :=
  match arm.kids.find? (·.prod == "fieldbind_list") with
  | some fl => (fl.kids.filter (·.prod == "fieldbind")).filterMap fun fb =>
      match fb.kids with
      | [.leaf f, _, .leaf b] => some (f.text, b.text)
      | _ => none
  | none => []

/-- The arms of a match or of the value match a binding holds. -/
def armsOf (s : Tree) : List Tree :=
  let s := s.stmt
  let m := (valueForm? s).getD s
  m.kids.filter (·.prod == "arm")

/-- The targets an atomic statement names, each its binding's name and the
place its handle is read from: `name = &place` [GRAM-4, SHARE-2]. -/
def atomicTargets (s : Tree) : List (String × Tree) :=
  let ks := s.stmt.kids
  (List.range ks.length).filterMap fun i =>
    match ks.drop i with
    | .leaf x :: .leaf eq :: .leaf amp :: p :: _ =>
      if eq.text == "=" && amp.text == "&" && p.prod == "place" then some (x.text, p) else none
    | _ => none

/-- An atomic statement's guard, the expression after `when`. -/
def atomicGuard? (s : Tree) : Option Tree :=
  match s.stmt.kids.dropWhile fun k => !k.isLeafOf "when" with
  | _ :: g :: _ => some g
  | _ => none

/-- The call node's children of an expression that is a starting call, a
call marked `spawn` [GRAM-5, WAIT-3]. -/
def spawnCall? (e : Tree) : Option (List Tree) :=
  match e.kids with
  | [.node "call" ck] => if hasLeaf ck "spawn" then some ck else none
  | _ => none

/-- The name a binding statement binds to a starting call's result, `let x =
spawn f(…);`, and the call node's children. It reads the one shape the grammar
gives such a statement [GRAM-4], so in a tree of another shape a marked call
stands nowhere it may [WAIT-3]. -/
def spawnBinding? (s : Tree) : Option (String × List Tree) :=
  let s := s.stmt
  if s.prod != "let_stmt" then none
  else
    match s.kids with
    | [.leaf _, .leaf x, .leaf _, .node "ordinary_let_rhs" [e, .leaf _]] =>
      if e.prod == "expr" && (formOf s).isNone then (spawnCall? e).map fun ck => (x.text, ck) else none
    | _ => none

/-- The call node's children of a starting call that stands as a whole
statement, `spawn f(…);`. -/
def spawnStatement? (s : Tree) : Option (List Tree) :=
  let s := s.stmt
  if s.prod != "expr_stmt" then none
  else
    match s.kids with
    | .node "call" ck :: _ => if hasLeaf ck "spawn" then some ck else none
    | _ => none

/-- The names a statement binds inside its block `k`: a counted loop's
binder, an atomic statement's bindings, or the binders of arm `k`. -/
def bindsIn (s : Tree) (k : Nat) : List String :=
  let s := s.stmt
  if s.prod == "for_stmt" then
    match s.kids.find? (·.prod == "for_binding") with
    | some b => ((firstLeaf? b.kids).map (·.text)).toList
    | none => []
  else if s.prod == "atomic_stmt" then (atomicTargets s).map (·.1)
  else ((armsOf s)[k]?.map fun a => (armBinders a).map (·.2)).getD []

/-- What a statement binds inside its block `k`, which stands at `blk`, by
source name, newest first: the order in which the block's end releases them
[STOR-3]. -/
def boundIn (s : Tree) (k : Nat) (blk : SPos) : List (String × String) :=
  (bindsIn s k).reverse.map fun x => (x, binderName x blk)

/-- The bindings the statements before index `i` of a block bind, newest
first, onto `env`. -/
def letsBefore : List Tree → SPos → Nat → Nat → List (String × String) → List (String × String)
  | [], _, _, _, env => env
  | s :: rest, b, j, i, env =>
    if j < i then
      letsBefore rest b (j + 1) i ((bindsAfter s).reverse.map (fun x => (x, binderName x (b ++ [j]))) ++ env)
    else env

/-- The bindings in scope at a position, by source name, newest first.
`keeps` gives what a statement at a position keeps in scope around its blocks
besides what the source names, older than what the block binds. -/
def scopeIn (keeps : Tree → SPos → List (String × String)) :
    List Tree → SPos → SPos → List (String × String) → List (String × String)
  | ss, b, [i], env => letsBefore ss b 0 i env
  | ss, b, i :: k :: rest, env =>
    let env := letsBefore ss b 0 i env
    match ss[i]? with
    | some s =>
      let blk := b ++ [i, k]
      let env := boundIn s k blk ++ (keeps s (b ++ [i]) ++ env)
      match (blocksOf s)[k]? with
      | some ss' => scopeIn keeps ss' blk rest env
      | none => env
    | none => env
  | _, _, [], env => env

/-- The bindings in scope at a position of a function: its parameters, then
what the enclosing blocks bind before it. -/
def scopeAt (f : SourceFn) (pos : SPos) : List (String × String) :=
  scopeIn (fun _ _ => []) f.body [] pos (f.params.reverse.map fun p => (p, p))

/-- A whole binding made at an evaluation point. An initializer records its
declaration position, including when a nested delivery supplies its value.
An assignment has no declaration here. An unread expression still has a
destination [GIVE-1, REF-1]. -/
structure SourceBinding where
  name : String
  declaration : Option SPos
  value : Option Tree

def sourceBindingAt (f : SourceFn) (p : SPos) : Option SourceBinding :=
  (stmtAt f.body p).bind fun s0 =>
    let s := s0.stmt
    let expr := s.kids.find? (·.prod == "expr")
    if s.prod == "let_stmt" then
      match bindsAfter s0, (s.kids.find? (·.prod == "ordinary_let_rhs")).bind fun r => r.kids.find? (·.prod == "expr") with
      | [x], some e => some ⟨binderName x p, some p, some e⟩
      | _, _ => none
    else if s.prod == "set_stmt" then
      match s.kids.find? (·.prod == "place") with
      | some (.node _ [.node "pbase" [.leaf x]]) =>
        ((scopeAt f p).lookup x.text).map fun n => ⟨n, none, expr⟩
      | _ => none
    else if s.prod == "give_stmt" then
      (enclosingInit f.body p).map fun (q, x) => ⟨binderName x q, some q, expr⟩
    else none

/-- The hidden bindings written once by a counted loop's preheader, newest
first [GRAM-13]. -/
def countedCaptures (pos : SPos) : List String :=
  [hiddenName "upper" pos, hiddenName "lower" pos]

/-- The roots in scope before a statement, newest first. Each enclosing
counted loop keeps both captures through its body and back to its header
[STATE-5]: they are older than its binder and newer than every binding
outside the loop [GRAM-13, STOR-3]. Only the source bindings in `scopeAt`
participate in name lookup. -/
def rootsBefore (f : SourceFn) (pos : SPos) : List String :=
  let captures : Tree → SPos → List (String × String) := fun s q =>
    if s.stmt.prod == "for_stmt" then (countedCaptures q).map fun x => (x, x) else []
  (scopeIn captures f.body [] pos (f.params.reverse.map fun p => (p, p))).map (·.2)

/-- The bindings in scope at a point, with newly established bindings first
for scope-exit order [STOR-3]. At a counted loop's header or update the
binder and captures are in scope, as are an atomic statement's bindings at
its end and after it (phases 7 and 8). -/
def scopeOfPoint (f : SourceFn) (pos : SPos) (phase : Nat) : List String :=
  let own : List String := match stmtAt f.body pos with
    | some s =>
      if s.stmt.prod == "for_stmt" && phase ≥ 2 then
        (boundIn s 0 (pos ++ [0])).map (·.2) ++ countedCaptures pos
      else if s.stmt.prod == "atomic_stmt" && phase ≥ 2 then (boundIn s 0 (pos ++ [0])).map (·.2)
      else (bindsAfter s).reverse.map (binderName · pos)
    | none => []
  own ++ rootsBefore f pos

/-- Every statement position of a block at `b`, each before the positions in
its own blocks. `fuel` bounds the nesting. -/
def positionsIn : Nat → List Tree → SPos → List SPos
  | 0, _, _ => []
  | fuel + 1, ss, b =>
    ((List.range ss.length).zip ss).flatMap fun (i, s) =>
      let p := b ++ [i]
      let blocks := blocksOf s
      p :: ((List.range blocks.length).zip blocks).flatMap fun (k, blk) => positionsIn fuel blk (p ++ [k])

/-- Every statement position of a function's body `body`: the fuel is the
count of the body's nodes, and no block nests deeper than that
(`mem_bodyPositions`, `BodyPositions.lean`). -/
def bodyPositions (body : List Tree) : List SPos := positionsIn (Tree.sizeList body) body []

/-- The nodes of a statement that no statement it nests holds: its own
expressions, places and calls, without the statements of its blocks or the
else-position conditional of a chain, which is a block of its own.
`fuel` bounds the nesting. -/
def ownNodes (executable : Bool) : Nat → Tree → List Tree
  | 0, _ => []
  | _ + 1, .leaf t => [.leaf t]
  | fuel + 1, .node p kids =>
    let nested := fun (k : Tree) => k.prod == "stmt" ||
      ((p == "if_stmt" || p == "value_if") && (k.prod == "if_stmt" || k.prod == "value_if"))
    if executable && ["invariant_stmt", "header_invariant", "apart_clause", "proof_use"].contains p then []
    else .node p kids :: kids.flatMap fun k => if nested k then [] else ownNodes executable fuel k

/-- The nodes of a statement of its own, `ownNodes` with fuel enough for its
tokens. -/
def Tree.own (s : Tree) : List Tree := ownNodes false ((s.tokens.length + 1) * 128) s

-- spec WAIT-3 2b01e5624d6db493
/-- The IDENT of each of a statement's own place bases [GRAM-5].
Only join placement [WAIT-3] ignores proof mentions. The name check for
an atomic binding [SHARE-2] includes them. -/
def ownBases (s : Tree) (executableOnly : Bool) : List String :=
  (ownNodes executableOnly ((s.tokens.length + 1) * 128) s).filterMap fun n =>
    if n.prod != "pbase" then none
    else
      match n.kids with
      | [.leaf x] => some x.text
      | _ :: _ :: .leaf x :: _ => some x.text
      | _ => none

/-- The statement position `q` and every statement position inside it. -/
def positionsUnder (body : List Tree) (q : SPos) : List SPos :=
  match stmtAt body q with
  | none => []
  | some s =>
    let blocks := blocksOf s
    let fuel := s.size
    q :: ((List.range blocks.length).zip blocks).flatMap fun (k, blk) => positionsIn fuel blk (q ++ [k])

/-- Whether position `t` lies inside the block at `b`. -/
def inBlock (b t : SPos) : Bool := b.length < t.length && t.take b.length == b

/-- Whether the statement at `q`, or a statement inside it, names the binding
`binder` that the source name `x` stands for there: one of its own places
has `x` as its base, and `x` resolves to `binder` at that statement. -/
def namesBinding (body : List Tree) (q : SPos) (x binder : String) (executableOnly : Bool := false) : Bool :=
  (positionsUnder body q).any fun p =>
    match stmtAt body p with
    | some s => (ownBases s.stmt executableOnly).contains x &&
        List.lookup x (scopeIn (fun _ _ => []) body [] p []) == some binder
    | none => false

-- spec WAIT-3 9dd439ed7b3159fa
/-- Whether the statement at `q`, or a statement inside it, has an edge that
leaves the block at `b`: a return; a propagation, whose failure returns
[ERR-3]; a break or continue of a loop the block lies in, as the rows
resolve it (`enclosingLoop`); or a delivery to a value initializer the block
lies in (`enclosingInit`) [WAIT-3, GRAM-13, GIVE-1]. -/
def leavesBlock (body : List Tree) (b q : SPos) : Bool :=
  (positionsUnder body q).any fun p =>
    match stmtAt body p with
    | none => false
    | some s0 =>
      let s := s0.stmt
      if s.prod == "return_stmt" then true
      else if s.prod == "let_stmt" then hasNode s.kids "propagate_let_rhs"
      else if s.prod == "break_stmt" || s.prod == "continue_stmt" then
        match enclosingLoop body p (labelOf s.kids) with
        | some l => !inBlock b l
        | none => true
      else if s.prod == "give_stmt" then
        match enclosingInit body p with
        | some (q', _) => !inBlock b q'
        | none => true
      else false

/-- A bound call joins before an executable statement or at block end.
`before j` uses the index in the full source block, including local proofs. -/
inductive JoinSite where
  | before (j : Nat)
  | blockEnd
  deriving DecidableEq, Repr

-- spec WAIT-3 9dd439ed7b3159fa
/-- The call bound to `x` at index `s` of block `ss` joins before the first
later executable statement whose executable subtree names the binding or
has an edge leaving the block at `b`, or at block end [WAIT-3]. The search
ignores proof annotations at every depth and keeps the indices in `ss`. -/
def joinSiteOf (body : List Tree) (b : SPos) (ss : List Tree) (s : Nat) (x : String) : JoinSite :=
  let binder := binderName x (b ++ [s])
  match ((List.range ss.length).filter (· > s)).find? fun j =>
      namesBinding body (b ++ [j]) x binder (executableOnly := true) || leavesBlock body b (b ++ [j]) with
  | some j => .before j
  | none => .blockEnd

/-- The index at which control arrives at a join site: the first statement
from `j` on that is not erased, none at the block's end. -/
def siteKey (ss : List Tree) : JoinSite → Option Nat
  | .before j => firstRunnable (ss.drop j) j
  | .blockEnd => none

-- spec REL-3 63622a4cc748905d
/-- Bindings visible at a proof position whose result is still pending,
paired with their join sites. An enclosing executable statement brings
in its joins for the whole subtree. At the proof's own level skip the
whole run of annotations to find its point. -/
def pendingAt (f : SourceFn) (pos : SPos) : List (String × String) :=
  let scope := scopeAt f pos
  (enclosing pos ++ [pos]).flatMap fun p =>
    let b := p.dropLast
    let i := p.getLast?.getD 0
    match blockAt f.body b with
    | none => []
    | some ss =>
      let point := (firstRunnable (ss.drop i) i).getD ss.length
      (ss.take i).zipIdx.filterMap fun (s, j) =>
        match spawnBinding? s with
        | none => none
        | some (x, _) =>
          let key := siteKey ss (joinSiteOf f.body b ss j x)
          if scope.lookup x == some (binderName x (b ++ [j])) && decide (point < key.getD ss.length) then
            some (x, match key with
              | some n => s!"entry to {b ++ [n]}"
              | none => s!"end of block {b}")
          else none

/-- The starting calls of the block `ss` at `b`, in order, bound by a
binding statement, whose joins control reaches on arriving at index `key`
of the block, none at its end. -/
def joinsAt (body : List Tree) (b : SPos) (ss : List Tree) (key : Option Nat) : List Nat :=
  (List.range ss.length).filter fun s =>
    match (ss.drop s).head? with
    | some t =>
      match spawnBinding? t with
      | some (x, _) => siteKey ss (joinSiteOf body b ss s x) == key
      | none => false
    | none => false

/-- Whether a function body holds a starting call that stands as a whole
statement, whose join comes when the activation leaves by any edge
[WAIT-3]. -/
def startsWhole (body : List Tree) : Bool :=
  (bodyPositions body).any fun p =>
    match stmtAt body p with
    | some s => (spawnStatement? s).isSome
    | none => false

/-- The phase of the point an ordinary loop's body that runs no statement
has, at the loop's position: entering the loop passes its header to that
point, and each iteration comes back to it. The loop's own point is where
control is before the loop, so the two are apart. -/
def emptyBodyPhase : Nat := 1

-- spec GRAM-13 4157197529794437
-- spec WAIT-3 9dd439ed7b3159fa
/-- Where control goes from index `i` of the block at `b`: the first statement
to run there; at the end of an ordinary loop's body, its body entry, or the
body's own point (`emptyBodyPhase`) when the body is empty; at the end of a counted loop's body, its
update; at the end of an atomic statement's block, the statement's end
(phase 7); at the end of a block of a conditional or match statement, what
follows that statement; at the end of the body or of a value initializer's
arm or branch, none [GRAM-13]. With it, in order, what the walk passes: the
header of each ordinary loop whose body it starts, and each invariant
statement it skips, the trailing ones of a block it leaves included. Where
control arrives at the join site of starting calls of the block, at a
statement or at the block's end, it goes first to the join point of the
first of them (phase 5 at its position), before the edge and the releases
of a scope exit [WAIT-3]; `here` is false when those
joins have been made, and a block it climbs to is joined at all the same.
`fuel` bounds the levels climbed. -/
def resumeCore (body : List Tree) : Nat → Bool → SPos → Nat → Option Arrival
  | 0, _, _, _ => none
  | fuel + 1, here, b, i =>
    match blockAt body b with
    | none => none
    | some ss =>
      let header : List Passed := if i == 0 && isLoopBody body b then [.header b.dropLast] else []
      let passed := header ++ (leadingInvariants (ss.drop i) i).map fun j => Passed.invariant (b ++ [j])
      let after := fun (r : Option Arrival) => r.map fun (t, more) => (t, passed ++ more)
      let key := firstRunnable (ss.drop i) i
      let joined := fun (r : Option Arrival) =>
        if here then
          (match joinsAt body b ss key with
           | s :: _ => some ((b ++ [s], 5), header)
           | [] => r)
        else r
      match key with
      | some j => joined (some ((b ++ [j], 0), passed))
      | none =>
        joined (match b.getLast? with
          | none => none
          | some _ =>
            let q := b.dropLast
            match (stmtAt body q).map (·.stmt.prod) with
            | some "loop_stmt" =>
              if (firstRunnable ss 0).isSome then after (resumeCore body fuel true b 0)
              else some ((q, emptyBodyPhase), passed)
            | some "for_stmt" => some ((q, 3), passed)
            | some "atomic_stmt" => some ((q, 7), passed)
            | some "if_stmt" | some "match_stmt" =>
              after (resumeCore body fuel true q.dropLast (q.getLast?.getD 0 + 1))
            | _ => none)

/-- Where control goes from index `i` of the block at `b`, with what the
walk passes (`resumeCore`). -/
def resumeAtWith (body : List Tree) (fuel : Nat) (b : SPos) (i : Nat) : Option Arrival :=
  resumeCore body fuel true b i

/-- Where control goes from index `i` of the block at `b`, without what the
walk passes. -/
def resumeAt (body : List Tree) (fuel : Nat) (b : SPos) (i : Nat) : Option (SPos × Nat) :=
  (resumeAtWith body fuel b i).map (·.1)

/-- The normal successor of the statement at a position, with what the walk
to it passes. -/
def followingWith (body : List Tree) (pos : SPos) : Option Arrival :=
  resumeAtWith body (pos.length * 2 + 8) pos.dropLast (pos.getLast?.getD 0 + 1)

/-- Where control goes on entering block `k` of the statement at `q`, with
what the walk to it passes. -/
def enterWith (body : List Tree) (q : SPos) (k : Nat) : Option Arrival :=
  resumeAtWith body (q.length * 2 + 8) (q ++ [k]) 0

/-- The normal successor of the statement at a position. -/
def following (body : List Tree) (pos : SPos) : Option (SPos × Nat) :=
  (followingWith body pos).map (·.1)

/-- Where control goes on entering block `k` of the statement at `q`. -/
def enter (body : List Tree) (q : SPos) (k : Nat) : Option (SPos × Nat) :=
  (enterWith body q k).map (·.1)

-- spec REL-3 bfddef62857a8c18
/-- Phase 6 follows the last completed join. Resume at the start of the
attached proof sequence, skipping this site's joins but retaining the
joins of any enclosing block reached at its end. -/
def joinTarget (body : List Tree) (b : SPos) (ss : List Tree) (key : Option Nat) : Option Arrival :=
  let endAt := key.getD ss.length
  let proofs := (ss.take endAt).reverse.takeWhile (·.stmt.prod == "invariant_stmt")
  resumeCore body (b.length * 2 + 8) false b (endAt - proofs.length)

/-- The bindings in scope at the join site of the starting call bound to `x`
at `pos`: those before the statement of the site, or at the block's end,
those of its last statement and what it binds. -/
def siteScope (f : SourceFn) (pos : SPos) (x : String) : List String :=
  let b := pos.dropLast
  match blockAt f.body b with
  | none => []
  | some ss =>
    match siteKey ss (joinSiteOf f.body b ss (pos.getLast?.getD 0) x) with
    | some j => rootsBefore f (b ++ [j])
    | none => scopeOfPoint f (b ++ [ss.length - 1]) 0

/-- What the rows at a statement position use that no activation changes:
its statement, the bindings in scope there by source name, the bindings in
scope at its points (at a counted loop's header and update, at an atomic
statement's end, at the join point of a starting call it binds, and at its
other phases), a bound on the nesting of its nodes, and its normal
successor. -/
structure PosInfo where
  stmt : Tree
  scope : List (String × String)
  here : List String
  header : List String
  site : List String := []
  fuel : Nat
  next : Option Arrival

/-- The position data of a statement position, if a statement is there. -/
def posInfo (f : SourceFn) (pos : SPos) : Option PosInfo :=
  (stmtAt f.body pos).map fun s0 =>
    let s := s0.stmt
    ({ stmt := s, scope := scopeAt f pos, here := scopeOfPoint f pos 0, header := scopeOfPoint f pos 2,
       site := match spawnBinding? s with
         | some (x, _) => siteScope f pos x
         | none => [],
       fuel := s.tokens.length * 4 + 8, next := followingWith f.body pos } : PosInfo)

/-- The position data of every statement position of a source's functions,
computed once for its code, so that a step looks it up instead of reading it
off the derivation tree again. -/
abbrev Memo := Std.HashMap (String × SPos) PosInfo

/-- The memo of a source. -/
def Memo.of (src : Source) : Memo :=
  src.fns.foldl (init := {}) fun m f =>
    (bodyPositions f.body).foldl (init := m) fun m p =>
      match posInfo f p with
      | some i => m.insert (f.name, p) i
      | none => m

/-- The position data of a statement position: the memo's, or computed. -/
def Memo.info (memo : Memo) (f : SourceFn) (pos : SPos) : Option PosInfo :=
  match memo.get? (f.name, pos) with
  | some i => some i
  | none => posInfo f pos

/-- How the rows look a statement position's data up: the memo's lookup
(`Memo.info`) for the runner, or `posInfo` itself, which reads it off the
derivation tree, for the code a statement names, so that the kernel never
reduces a hash map's lookup. -/
abbrev PosLookup := SourceFn → SPos → Option PosInfo

/-- The position of the innermost atomic statement whose block holds the
statement at `pos`. -/
def atomicAround (body : List Tree) (pos : SPos) : Option SPos :=
  (enclosing pos).find? fun q => (stmtAt body q).any (·.stmt.prod == "atomic_stmt")

/-- Whether an edge from the statement at `fromPos` to the point `(q, ph)`
leaves the block of an atomic statement that holds `fromPos` other than at
the block's end, which goes to the statement's completion (phase 7). -/
def leavesAtomic (body : List Tree) (fromPos q : SPos) (ph : Nat) : Bool :=
  match atomicAround body fromPos with
  | some a => !inBlock (a ++ [0]) q && !(q == a && ph == 7)
  | none => false

/-- Where an edge from a point of the statement at `fromPos` goes next. One
that leaves an atomic block other than at its end first completes the atomic
statement [SHARE-2, SHARE-3]: it goes to the leaving statement's phase 12,
and takes its own way from phase 13, once the statement has completed. -/
def throughCompletion (body : List Tree) (fromPos : SPos) (fromPhase : Nat) (target : Arrival) : Arrival :=
  if fromPhase != 13 && leavesAtomic body fromPos target.1.1 target.1.2 then ((fromPos, 12), []) else target

/-- The phase that takes edge `k` of a statement that tests a value, where
that edge leaves a scope or enters a block that runs no statement: the row
that makes the test only chooses its successor, and the scope exit is a step
of its own [GRAM-13, STOR-3], as is the normal exit of such a block, which the
test's other edges do not take [FN-11]. Every other phase of such a statement
is below `leavePhase 0`; a return, which tests nothing, uses those from 20 for its result list (`listStage?`). -/
def leavePhase (k : Nat) : Nat := 20 + k

/-- The bindings in scope at a point, by a lookup: on edge `k` of a test
(`leavePhase k`), those of the test, with the payload binders of the arm the
edge enters and without what a value initializer has yet to bind; at the join point of a
starting call and after its join (phases 5 and 6), those of its join site; at
the completion of an atomic statement on an edge that leaves its block, and
after it (phases 12 and 13), those of the statement's own end; at a return
out of such a block once the statement's binding has ended (phases 14, 9 and
4), those around the statement; otherwise as `scopeOfPoint` gives them. -/
def pointScopeBy (info : PosLookup) (f : SourceFn) (pos : SPos) (phase : Nat) : List String :=
  if leavePhase 0 ≤ phase then
    match info f pos with
    | some i =>
      if i.stmt.prod == "for_stmt" then i.header
      else (boundIn i.stmt (phase - leavePhase 0) (pos ++ [phase - leavePhase 0])).map (·.2) ++
        i.here.drop (if (valueForm? i.stmt).isSome then (bindsAfter i.stmt).length else 0)
    | none => scopeOfPoint f pos phase
  else match if [4, 9, 12, 13, 14].contains phase then atomicAround f.body pos else none with
  | some a =>
    let completes := phase == 12 || phase == 13
    match info f a with
    | some i => if completes then i.header else i.here
    | none => scopeOfPoint f a (if completes then 7 else 0)
  | none =>
    match info f pos with
    | some i => if phase == 5 || phase == 6 then i.site else if phase ≥ 2 then i.header else i.here
    | none => scopeOfPoint f pos phase

/-- Bindings that leave on an edge [REF-2]. The source includes bindings
established by the row. Those the edge itself establishes, `established`, the
payload binders of the arm it enters, are newer than every binding at its
source; they leave on it where the arm holds no statement, since it then goes
past the arm's end. A value initializer's entry to its branch has yet
to establish the receiver. The delivery establishes it in the initializer's
block, after the inner bindings in release order [GIVE-1, STOR-3]. At a
phase-zero destination the statement has yet to establish its own bindings,
even when a loop reenters their declaration. An edge to the statement's own
phase 1 leaves no scope: what the statement's end leaves, and a delivery's
receiver where it goes with the scope around it, leave on the edge from
there (`stmtContinuation`). An edge to phase 12 leaves only the bindings of
the atomic block: a delivery's receiver, and what a propagation has yet to
bind, are none of them. The edge from there to phase 13 leaves none, as both
points have one scope: the receiver, established by then, leaves only with a
scope the edge from phase 13 leaves. -/
def leavingRootsBy (info : PosLookup) (f : SourceFn) (fromPos : SPos) (fromPhase : Nat)
    (toPos : SPos) (toPhase : Nat) (established : List String := []) : List String :=
  let here := pointScopeBy info f fromPos fromPhase
  let outgoing := match info f fromPos with
    | some i =>
      if leavePhase 0 ≤ fromPhase then here
      else if (toPos == fromPos && toPhase == 12) || (valueForm? i.stmt).isSome then here.drop (bindsAfter i.stmt).length
      else if i.stmt.prod == "give_stmt" then
        match enclosingInit f.body fromPos with
        | some (init, name) =>
          let outer := rootsBefore f init
          let inner := here.takeWhile fun root => !outer.contains root
          inner ++ (binderName name init :: here.drop inner.length)
        | none => here
      else here
    | none => here
  let there :=
    if toPhase == 0 then
      match info f toPos with
      | some i =>
        let entering := (bindsAfter i.stmt).map (binderName · toPos)
        i.here.filter fun b => !entering.contains b
      | none => rootsBefore f toPos
    else pointScopeBy info f toPos toPhase
  let leaving :=
    if toPos == fromPos && (fromPhase == 0 && toPhase == 1 || fromPhase == 12) then established
    else established ++ outgoing
  leaving.filter fun b => !there.contains b

/-- The bindings in scope at a point, as `scopeOfPoint` gives them, from the
memo. -/
def Memo.pointScope (memo : Memo) (f : SourceFn) (pos : SPos) (phase : Nat) : List String :=
  pointScopeBy memo.info f pos phase

-- spec TABLE.construct c51b75732f0b7220
-- spec FORM-6 3db11b3e5a2c6bf7
/-- The value of a literal [FORM-5]: an integer of its suffix's type, a
character's scalar value as its `u8` or `u32`, or the unit value, which the
spelling `unit` names in an expression position [FORM-6]. A float's
value is the float it denotes, FORM-5's `floatDenotes`, encoded in its
format (`floatLiteralValue?`, part L5), and `0_T` and `1_T` take their type
from part L3. -/
def literalValue (t : Tok) : Except String Owned :=
  match literalShape? t with
  | some (.int neg digits suffix) =>
    match intSuffixes.find? (·.1 == suffix) with
    | some (_, bits, signed) =>
      let n : Nat := digits.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0
      .ok (.int bits signed (if neg then -(n : Int) else (n : Int)))
    | none => .error "an integer literal with no integer suffix"
  | some (.char item suffix) => .ok (.int (if suffix == "u8" then 8 else 32) false item.value)
  | some .unit => .ok .unit
  | some (.float neg whole frac exp suffix) =>
    match floatLiteralValue? (.float neg whole frac exp suffix) with
    | some v => .ok v
    | none => .error "a float literal that denotes no float of its format"
  | some (.generic ..) => .error "a generic identity waits for part L3"
  | none => .error "a token that is no literal"

/-- Go on from an operation's result, or end the step outside its domain. -/
def fromResult {Q : Type} (r : Except String Owned) (k : Held → Row Q) : Row Q :=
  match r with
  | .ok v => k (.owned v)
  | .error why => .outside why

/-- The written path of a callee: its names, without the `::` delimiters and
the type arguments of a `pack_use`. -/
def calleePath : Nat → Tree → List String
  | 0, _ => []
  | _ + 1, .leaf t => if t.text == "::" then [] else [t.text]
  | fuel + 1, .node p kids => if p == "targs" then [] else kids.flatMap (calleePath fuel)

/-- The type arguments a call writes after `::`, each as its tokens' bytes. -/
def callTargs (kids : List Tree) : List String :=
  match kids.find? (·.prod == "targs") with
  | some ta => (ta.kids.filter (·.prod == "targ")).map fun a => String.join (a.tokens.map (·.text))
  | none => []

/-- The arguments a call writes, each with its name when it writes one. -/
def callArgs (kids : List Tree) : List (Option String × Tree) :=
  match kids.find? (fun k => k.prod == "atom_list" || k.prod == "fieldinit_list") with
  | some (.node "atom_list" as) => (as.filter (·.prod == "atom")).map fun a => (none, a)
  | some (.node _ fs) => (fs.filter (·.prod == "fieldinit")).filterMap fun f =>
      match f.kids with
      | [.leaf n, _, a] => some (some n.text, a)
      | _ => none
  | _ => []

/-! ## Moves of a part [WIN-3]

A move of a field or a payload field out of a binding ends the whole binding,
and its other parts are released [WIN-3]. The machine makes the releases a
row owes after the row, so a statement with such a move takes two rows: the
first evaluates the operands and releases what is left of each owner, and the
second is the statement's own row over the values the first one holds. -/

/-- Whether a place step selects a reference's referent: a step of one
token [GRAM-13], as `withSteps` reads it. -/
def isReferentStep (s : Tree) : Bool :=
  match s.kids with
  | [.leaf _] => true
  | _ => false

/-- The source name of the binding an atom moves a proper part out of, one
no reference is stepped through to reach. -/
def movedPart? (a : Tree) : Option String :=
  match a.kids with
  | [.leaf _, .node _ (.node "pbase" [.leaf x] :: steps)] =>
    if steps.isEmpty || steps.any isReferentStep then none else some x.text
  | _ => none

/-- The operand atoms of an expression, in the order `withExpr` and
`callOf` evaluate them. -/
def operandsOf (e : Tree) : List Tree :=
  match e.kids with
  | [a, .node "infix_tail" [_, b]] => [a, b]
  | [.node "atom" ak] => [.node "atom" ak]
  | [.node "truth_apply" (_ :: rest)] => rest.filter (·.prod == "atom")
  | [.node "call" ck] => (callArgs ck).map (·.2)
  | _ => []

/-- A list with the members `is` accepts replaced, in order, by those of
another list while it lasts. -/
def refill (is : Tree → Bool) : List Tree → List Tree → List Tree
  | k :: ks, n :: ns => if is k then n :: refill is ks ns else k :: refill is ks (n :: ns)
  | ks, _ => ks

/-- An expression with other operand atoms, in the order `operandsOf` gives
them. -/
def withOperands (e : Tree) (ops : List Tree) : Tree :=
  .node e.prod <| match e.kids, ops with
    | [_, .node "infix_tail" [op, _]], [a, b] => [a, .node "infix_tail" [op, b]]
    | [.node "atom" _], [a] => [a]
    | [.node "truth_apply" (row :: rest)], _ => [.node "truth_apply" (row :: refill (·.prod == "atom") rest ops)]
    | [.node "call" ck], _ =>
      [.node "call" (ck.map fun k =>
        if k.prod == "atom_list" then .node k.prod (refill (·.prod == "atom") k.kids ops)
        else if k.prod == "fieldinit_list" then
          let inits := ((k.kids.filter (·.prod == "fieldinit")).zip ops).map fun (i, a) =>
            Tree.node i.prod (i.kids.dropLast ++ [a])
          .node k.prod (refill (·.prod == "fieldinit") k.kids inits)
        else k)]
    | ks, _ => ks

/-- The right sides of a `let` that hold its expression. -/
def letRights : List String := ["ordinary_let_rhs", "propagate_let_rhs", "value_match", "value_if"]

/-- The word `w` as a leaf of a tree that no source text holds. -/
def wordLeaf (w : String) : Tree := .leaf { shape := .lower, text := w, start := 0, stop := 0 }

/-- The expressions the row of a statement evaluates at phase 0, a call that
stands alone as an expression of its own, and so the `move` of the place a
destructuring takes apart, which it writes with no expression [GRAM-4]. A
statement whose row evaluates no operand that can move a value has none. -/
def rowExprs (s : Tree) : List Tree :=
  match s.prod with
  | "return_stmt" => s.kids.filter (·.prod == "expr")
  | "set_stmt" | "give_stmt" | "if_stmt" | "match_stmt" | "value_if" => (s.kids.find? (·.prod == "expr")).toList
  | "expr_stmt" => (s.kids.head?.map fun c => Tree.node "expr" [c]).toList
  | "let_stmt" =>
    (s.kids.findSome? fun k =>
      if k.prod == "call" then some (.node "expr" [k])
      else if letRights.contains k.prod then k.kids.find? (·.prod == "expr")
      else if k.prod == "place" && hasLeaf s.kids "move" then some (.node "expr" [.node "atom" [wordLeaf "move", k]])
      else none).toList
  | _ => []

/-- A statement with other expressions, in the order `rowExprs` gives them. A
binding statement's children keep their productions. -/
def withRowExprs (s : Tree) (es : List Tree) : Tree :=
  .node s.prod <| match s.prod with
    | "expr_stmt" => refill (fun _ => true) s.kids (es.flatMap Tree.kids)
    | "let_stmt" => s.kids.map fun k =>
        if k.prod == "call" then ((es.flatMap Tree.kids).find? (·.prod == "call")).getD k
        else if letRights.contains k.prod then .node k.prod (refill (·.prod == "expr") k.kids es)
        else if k.prod == "place" then (((es.flatMap Tree.kids).flatMap Tree.kids).find? (·.prod == "place")).getD k
        else k
    | _ => refill (·.prod == "expr") s.kids es

/-- How many of a statement's first operands move a part without ending its
owner: the first of an in-place update, whose result fills the part it took
[OP-12]. -/
def updateOperands (s : Tree) : Nat := if isInPlaceUpdate s.kids then 1 else 0

/-- The bindings a statement moves a part out of, each once. -/
def endedOwners (scope : List (String × String)) (s : Tree) : List String :=
  ((((rowExprs s).flatMap operandsOf |>.drop (updateOperands s)).filterMap movedPart?).filterMap
    (List.lookup · scope)).eraseDups

/-- A `move` of the binding `x` as an atom. -/
def moveOf (x : String) : Tree :=
  .node "atom" [wordLeaf "move", .node "place" [.node "pbase" [wordLeaf x]]]

/-- Whether an operand's value is the same after the owners `ended` are
released: a literal, or a whole binding that is none of them. -/
def outlives (scope : List (String × String)) (ended : List String) (a : Tree) : Bool :=
  let apart := fun (x : Tok) => !((List.lookup x.text scope).any ended.contains)
  match a.kids with
  | [.leaf _] => true
  | [.node "place" [.node "pbase" [.leaf x]]] | [.leaf _, .node "place" [.node "pbase" [.leaf x]]] => apart x
  | _ => false

/-- An atom as the second row reads it, onto the held atoms: itself where it
`outlives` the release, else a move of the binding that holds its value. -/
def holdAtom (scope : List (String × String)) (ended : List String) (held : List (String × Tree)) (a : Tree) :
    Tree × List (String × Tree) :=
  if outlives scope ended a then (a, held)
  else
    let x := s!"#held{held.length}"
    (moveOf x, held ++ [(x, a)])

/-- An operand as the second row reads it, onto the held atoms: a borrow names
its place still, with each offset and each endpoint of a run an atom of the
second row. -/
def holdOperand (scope : List (String × String)) (ended : List String) (held : List (String × Tree)) (a : Tree) :
    Tree × List (String × Tree) :=
  match a.kids with
  | [.node "borrow_expr" [amp, .node "place" (base :: steps)]] =>
    let (steps, held) := steps.foldl (init := (([] : List Tree), held)) fun (done, held) step =>
      match step.kids with
      | bracket :: .node "atom" ks :: rest =>
        let (offset, held) := holdAtom scope ended held (.node "atom" ks)
        match rest with
        | .node "range_tail" [dots, hi] :: close =>
          let (upper, held) := holdAtom scope ended held hi
          (done ++ [.node step.prod (bracket :: offset :: .node "range_tail" [dots, upper] :: close)], held)
        | _ => (done ++ [.node step.prod (bracket :: offset :: rest)], held)
      | _ => (done ++ [step], held)
    (.node "atom" [.node "borrow_expr" [amp, .node "place" (base :: steps)]], held)
  | _ => holdAtom scope ended held a

/-- A statement that moves a part out of a binding: the bindings it ends,
the atoms its first row evaluates, each with the name of the binding that
holds its value, and the statement its second row carries out. -/
structure PartMove where
  ended : List String
  held : List (String × Tree)
  stmt : Tree

/-- How a statement moves a part out of a binding, if it does. -/
def partMove? (scope : List (String × String)) (s : Tree) : Option PartMove :=
  match endedOwners scope s with
  | [] => none
  | ended =>
    let second := (rowExprs s).foldl (init := (([] : List Tree), ([] : List (String × Tree))))
      fun (done, held) e =>
        let ops := operandsOf e
        let (ops', held) := (ops.drop (updateOperands s)).foldl (init := (ops.take (updateOperands s), held))
          fun (done, held) a =>
            let (a', held) := holdOperand scope ended held a
            (done ++ [a'], held)
        (done ++ [withOperands e ops'], held)
    some { ended, held := second.2, stmt := .node s.prod (withRowExprs s second.1).kids }

/-- The bindings that hold a part move's values at a position, by name. -/
def PartMove.names (m : PartMove) (pos : SPos) : List (String × String) :=
  m.held.map fun (x, _) => (x, binderName x pos)

/-- A rewritten statement extends the position's scope at the front.
End those bindings newest first, without repeating the operand rewrite. -/
def savedOperandEnds (info : PosLookup) (f : SourceFn) (pos : SPos) (scope : List (String × String)) : List String :=
  match info f pos with
  | none => []
  | some pi => ((scope.take (scope.length - pi.scope.length)).map Prod.snd).reverse

/-- The phase of the second row of a statement that moves a part. -/
def afterPartMove : Nat := 11

/-- What a call node's callee resolves to. -/
def resolveCall (prm : RowParams) (src : Source) (call : Tree) : Callee :=
  match call.kids.find? (·.prod == "callee") with
  | some c => prm.callee src (calleePath (c.tokens.length * 4 + 8) c)
  | none => .unresolved "a call with no callee"

/-- The instance a call node in the function `caller` names, by the offset of
its callee's first token. -/
def instanceAt (prm : RowParams) (caller : String) (call : Tree) : Option CallTarget :=
  ((call.kids.find? (·.prod == "callee")).bind fun c => c.tokens.head?).bind fun t => prm.target caller t.start

/-- The function formal a call node in the function `caller` goes through. -/
def formalCallee (prm : RowParams) (caller : String) (call : Tree) : Option FormalDecl :=
  ((call.kids.find? (·.prod == "callee")).bind fun c => c.tokens.head?).bind fun t => prm.formal caller t.start

/-- Whether the function a call is judged by waits, `own` telling it of the
function that runs. A formal waits wherever the function bound to it does
[FN-4]. -/
def judgedWaits (prm : RowParams) (caller : String) (call : Tree) (own : Bool) : Bool :=
  own || (formalCallee prm caller call).any (·.waits)

/-- The reference parameters of the function a call is judged by, `own` being
those of the function that runs. -/
def judgedReferences (prm : RowParams) (caller : String) (call : Tree) (own : List String) : List String :=
  ((formalCallee prm caller call).map (·.references)).getD own

/-- The name of the function a call is judged by, `own` being that of the
function that runs. -/
def judgedCallee (prm : RowParams) (caller : String) (call : Tree) (own : String) : String :=
  ((formalCallee prm caller call).map (·.name)).getD own

/-- Write values to places in order, then go on. -/
def writeAll {Q : Type} : List (Place × Held) → Row Q → Row Q
  | [], next => next
  | (p, v) :: rest, next => .write p v (writeAll rest next)

/-- The integer an integer value holds. -/
def intOf : Owned → Option Int
  | .int _ _ v => some v
  | _ => none

/-- The parts of an aggregate value in order. -/
def partsOf : Owned → List (Option Owned)
  | .agg _ _ ps => partsList ps
  | _ => []
where
  partsList : Parts → List (Option Owned)
    | .nil => []
    | .vacant r => none :: partsList r
    | .full v r => some v :: partsList r

/-- The tag of an aggregate value. -/
def tagOf : Owned → Option Nat
  | .agg _ t _ => some t
  | _ => none

/-- TYPE-12 selects one physical slot. A ring reads its head and capacity
in the same order as the ownership table. -/
def withSlot {Q : Type} (sub : Subscript) (p : Place) (i : Nat) (k : Place → Row Q) : Row Q :=
  let select := fun h c => k { p with path := p.path ++ Layout.slotPath (sub.slot h c i) }
  if sub.reads then
    .read { p with path := p.path ++ [Layout.head] } fun
      | .owned (.int 64 false h) =>
        .read { p with path := p.path ++ [Layout.cap] } fun
          | .owned (.int 64 false c) => select h.toNat c.toNat
          | _ => .outside "a capacity that is no u64"
      | _ => .outside "a head that is no u64"
  else select 0 0

/-- A borrow of a run of elements [REF-4]: the place its range step applies
to; where that place ends in a referent step, the place that holds the
reference; the range step; and its endpoints. -/
structure RunBorrow where
  base : Tree
  holder : Option Tree
  step : Tree
  lo : Tree
  hi : Tree

/-- The run a borrowed place ends in, if its last step is a range. -/
def runBorrow? (p : Tree) : Option RunBorrow := do
  let last ← p.kids.getLast?
  let .leaf _ :: lo :: rest := last.kids | none
  let .node "range_tail" [_, hi] ← rest.find? (·.prod == "range_tail") | none
  let above := p.kids.dropLast
  -- The base before the steps is one leaf too, as a referent step is.
  let holder := if (above.drop 1).getLast?.any isReferentStep then some (Tree.node p.prod above.dropLast) else none
  return { base := .node p.prod above, holder, step := last, lo, hi }

/-- The endpoints a range step writes, the lower one first. -/
def rangeEnds? (s : Tree) : Option (Tree × Tree) :=
  match s.kids with
  | .leaf _ :: lo :: rest =>
    match rest.find? (·.prod == "range_tail") with
    | some (.node _ [_, hi]) => some (lo, hi)
    | _ => none
  | _ => none

/-- A place's last step where that step is a name, with the place it is
taken of. -/
def namedLast? (p : Tree) : Option (Tree × Tree) :=
  match p.kids.getLast? with
  | some s =>
    match s.kids with
    | [.leaf _, .leaf _] => some (.node p.prod p.kids.dropLast, s)
    | _ => none
  | none => none

/-- The base of the measure a place's last step names, with how the measure
is read, where it names one [MSR-1]. -/
def measured? (prm : RowParams) (src : Source) (p : Tree) : Option (Tree × MeasureRead) :=
  (namedLast? p).bind fun (b, s) => (prm.measure src s).map (b, ·)

/-- The place that holds the reference a place's last step reads through. -/
def referentHolder? (p : Tree) : Option Tree :=
  if (p.kids.drop 1).getLast?.any isReferentStep then some (.node p.prod p.kids.dropLast) else none

/-- A place's last step where that step is a subscript by a place, with the place
it is taken of and the place it is subscripted by. -/
def placedLast? (p : Tree) : Option (Tree × Tree × Tree) :=
  match p.kids.getLast? with
  | some s =>
    match s.kids with
    | [.leaf _, .node "atom" [.node "place" ks], .leaf _] =>
      some (.node p.prod p.kids.dropLast, s, .node "place" ks)
    | _ => none
  | none => none

/-- The places of the map and of the key set a borrow selects entries by, where
its place ends in a subscript by a `KeySet` [OP-4]. -/
def entriesBorrow? (key : Tree → Option KeyOffset) (p : Tree) : Option (Tree × Tree) :=
  (placedLast? p).bind fun (m, s, q) => if key s = some .set then some (m, q) else none

/-- Go on from the number of elements of the run a reference names [REF-4]. -/
def withCount {Q : Type} (k : Held → Row Q) (h : Held) : Row Q :=
  match derefStep h .len with
  | some (.inr n) => k (.owned (.int 64 false n))
  | _ => .outside "a length of a value that is no range reference"

/-- Go on from the place that holds the number of the map entries a reference
names, with the key sets that selected them (`Layout.lengths`). -/
def withEntriesLength {Q : Type} (k : Place → List Place → Row Q) (h : Held) : Row Q :=
  match h with
  | .range ⟨m, none⟩ es keys => k (m.below [Layout.lengths, es.length]) keys
  | _ => .outside "a length of a value that is no reference to selected entries"

/-- A place an expression names and the key sets the choice of it depends on:
those of the reference it is reached through, and none where no reference leads
to it. A reference formed of the place carries them [REF-2]. -/
structure KeyedPlace where
  place : Place
  keys : List Place := []

/-- The place at a path below, reached the same way. -/
def KeyedPlace.below (q : KeyedPlace) (path : Path) : KeyedPlace :=
  { q with place := { q.place with path := q.place.path ++ path } }

/-- The reference formed of the place. -/
def KeyedPlace.borrowed (q : KeyedPlace) : Held := .ref q.place q.keys

/-- Go on from what a run is taken of: the reference a place holds, or the
place itself. -/
def withRunBase {Q : Type} (held : Bool) (p : KeyedPlace) (k : Held → Row Q) : Row Q :=
  if held then .read p.place k else k p.borrowed

/-- Go on from the elements `lo` up to `hi`, `hi` excluded: of the storage a
place holds, whose slots its subscript cell gives; or of another run, whose
base and keys the new run keeps [REF-4]. -/
def withRun {Q : Type} (sub? : Option Subscript) (base lo hi : Held) (k : Held → Row Q) : Row Q :=
  match lo, hi with
  | .owned (.int 64 false lo), .owned (.int 64 false hi) =>
    if hi.toNat < lo.toNat then .outside "a run whose lower endpoint is past its upper one"
    else
      match base with
      | .range b es keys =>
        if es.length < hi.toNat then .outside "a run past the elements of the run it is taken of"
        else k (.range (b.advance lo.toNat) ((es.drop lo.toNat).take (hi.toNat - lo.toNat)) keys)
      | .ref q keys =>
        match sub? with
        | some sub =>
          let select := fun h c => k (.range (q.run.advance lo.toNat) (slotPlaces sub q h c (offsets lo.toNat hi.toNat)) keys)
          if sub.reads then
            .read { q with path := q.path ++ [Layout.head] } fun
              | .owned (.int 64 false h) =>
                .read { q with path := q.path ++ [Layout.cap] } fun
                  | .owned (.int 64 false c) => select h.toNat c.toNat
                  | _ => .outside "a capacity that is no u64"
              | _ => .outside "a head that is no u64"
          else select 0 0
        | none => .outside "a run of a base with no subscript"
      | .owned _ => .outside "a referent step of a value that is no reference"
  | _, _ => .outside "a run endpoint that is no u64"

/-- The index is evaluated before the descriptor. Use the ordinary slot
walk on the resulting interval, preserving the base and its key sets. -/
def withDescriptor {Q : Type} (d : DescriptorBorrow) (q : KeyedPlace) (idx : Held)
    (k : Held → Row Q) : Row Q :=
  match selectorWord idx with
  | none => .outside "a subscript offset that is no u64"
  | some i =>
    .read (q.place.below [d.selector.word]) fun v =>
      match d.selector.extent i v with
      | none => .outside "a run past the elements of the run it is taken of"
      | some (lo, hi) =>
        withRun (some d.sub) q.borrowed (.owned (.int 64 false lo)) (.owned (.int 64 false hi)) k

mutual
-- spec TABLE.construct c51b75732f0b7220
-- spec TABLE.construct 18c4208b99c1e6df
-- spec TABLE.construct ebcf12c817770310
-- spec TABLE.construct 70fd2a77dcdd3123
/-- Go on from the value of an atom: a literal's value; a `move`, which
consumes its place; a place, which reads it; a borrow, a reference naming
its place, for which this step reads only the words that select it, or, of a
run of elements, naming those its endpoints select (`withRunOf`), the reads
its formation makes being REF-1's and REF-4's [GRAM-13]. A place that
ends in a measure reads only the storage that holds the measure: none for a
constant, its word for a stored one, for a run's length the reference to
the run, and for the length of selected entries the reference to them and the
map's number of them [OP-15]. A borrow of that length names the place of the
number and keeps the key sets that selected the entries [REF-2]. -/
def withAtom {Q : Type} (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) : Nat → Tree → (Held → Row Q) → Row Q
  | 0, _, _ => .outside "an atom nested deeper than its tokens"
  | fuel + 1, n, k =>
    match n.kids with
    | [.leaf t] =>
      match literalValue t with
      | .ok v => k (.owned v)
      | .error why => .outside why
    | [.leaf _, p] => withPlace prm src act scope fuel p fun q => .consume q.place k
    | [.node "borrow_expr" [_, p]] =>
      match runBorrow? p with
      | some run => withRunOf prm src act scope fuel run k
      | none =>
        match entriesBorrow? (prm.key src) p with
        | some (m, set) =>
          withPlace prm src act scope fuel m fun q => withPlace prm src act scope fuel set fun s =>
            Row.mapEntries q.borrowed s.borrowed k
        | none =>
          match measured? prm src p with
          | some (b, .entries) =>
            match referentHolder? b with
            | some holder =>
              withPlace prm src act scope fuel holder fun q =>
                .read q.place (withEntriesLength fun p keys => k (.ref p keys))
            | none => .outside "a length of a place that selects no entries"
          | _ =>
            match descriptorBorrow? (prm.storage src) p with
            | some d =>
              withPlace prm src act scope fuel d.base fun q =>
                match d.index with
                | some a => withAtom prm src act scope fuel a fun h => withDescriptor d q h k
                | none => withDescriptor d q (.owned (.int 64 false 0)) k
            | none => withPlace prm src act scope fuel p fun q => k q.borrowed
    | [p] =>
      match measured? prm src p with
      | some (b, .word path) => withPlace prm src act scope fuel b fun q => .read (q.below path).place k
      | some (b, .elements) =>
        match runBorrow? b with
        | some run => withRunOf prm src act scope fuel run (withCount k)
        | none =>
          match referentHolder? b with
          | some holder => withPlace prm src act scope fuel holder fun q => .read q.place (withCount k)
          | none => .outside "a length of a place that is no run"
      | some (b, .entries) =>
        match referentHolder? b with
        | some holder =>
          withPlace prm src act scope fuel holder fun q => .read q.place (withEntriesLength fun p _ => .read p k)
        | none => .outside "a length of a place that selects no entries"
      | none => withPlace prm src act scope fuel p fun q => .read q.place k
    | _ => .outside "an atom of no form"

/-- Go on from the run of elements a borrow or a length's base names, a range
reference: its endpoints are evaluated once each after the base, the lower
one first [REF-4]. -/
def withRunOf {Q : Type} (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) : Nat → RunBorrow → (Held → Row Q) → Row Q
  | 0, _, _ => .outside "a place nested deeper than its tokens"
  | fuel + 1, run, k =>
    withPlace prm src act scope fuel (run.holder.getD run.base) fun q => withRunBase run.holder.isSome q fun base =>
      withAtom prm src act scope fuel run.lo fun lo => withAtom prm src act scope fuel run.hi fun hi =>
        withRun (prm.subscript src run.step) base lo hi k

-- spec TABLE.construct ebcf12c817770310
/-- Go on from the place a `place` node names: its base binding, then each
step, base before offset [GRAM-13]. -/
def withPlace {Q : Type} (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) : Nat → Tree → (KeyedPlace → Row Q) → Row Q
  | 0, _, _ => .outside "a place nested deeper than its tokens"
  | fuel + 1, n, k =>
    match n.kids with
    | .node "pbase" [.leaf x] :: steps =>
      match List.lookup x.text scope with
      | some r => withSteps prm src act scope fuel { place := Place.binding act r } steps k
      | none => .outside s!"the name {x.text} is not in scope"
    | _ => .outside "an entry place waits for part L4"

-- spec TABLE.construct 02cd03a848056953
-- spec TABLE.construct 1fe2e26554ff9602
-- spec TABLE.construct 50258262ea5a3232
-- spec TABLE.construct 029994924b97a972
-- spec TABLE.construct bc3f1f1aadaf7772
-- spec GRAM-5 a5dc33705054823f
/-- Go on from a place extended by its steps: a field or payload field,
whose path step part L4 gives; a subscript, whose offset atom is evaluated
after its base, and which of a map reads the key's bytes and selects the entry
under them; and a referent step,
which reads the reference its place holds, whose key sets what it leads to has,
through a range reference only as the base of a subscript [GRAM-13, REF-4]. A range step selects no one
place: a subscript goes on from the run it forms (`withRangeStep`), and only
a borrow or a length may end in one (`withRunOf`). -/
def withSteps {Q : Type} (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) : Nat → KeyedPlace → List Tree → (KeyedPlace → Row Q) → Row Q
  | 0, _, _, _ => .outside "a place nested deeper than its tokens"
  | _ + 1, p, [], k => k p
  | fuel + 1, p, s :: rest, k =>
    match s.kids with
    | [.leaf _, .leaf _] =>
      match prm.step src s with
      | some i => withSteps prm src act scope fuel (p.below [i]) rest k
      | none => .outside "a field place waits for part L4"
    | [.leaf _, .leaf _, .leaf _, .leaf _] =>
      match prm.step src s with
      | some i => withSteps prm src act scope fuel (p.below [i]) rest k
      | none => .outside "a payload field place waits for part L4"
    | [.leaf _] =>
      .read p.place fun h =>
        match h, rest with
        | .ref _ _, _ =>
          match derefStep h .whole with
          | some (.inl q) => withSteps prm src act scope fuel { place := q, keys := h.selectors } rest k
          | _ => .outside "a referent step of a value that is no reference"
        | .range _ _ _, s' :: more =>
          if hasNode s'.kids "range_tail" then withRangeStep prm src act scope fuel h s' more k
          else withElement prm src act scope fuel h (s' :: more) k
        | .range _ _ _, [] => .outside "a range reference's referent read whole"
        | .owned _, _ => .outside "a referent step of a value that is no reference"
    | .leaf _ :: a :: more =>
      if hasNode more "range_tail" then withRangeStep prm src act scope fuel p.borrowed s rest k
      else
        match prm.key src s with
        | none =>
          withAtom prm src act scope fuel a fun h =>
            match h with
            | .owned (.int 64 false i) =>
              match prm.subscript src s with
              | some sub =>
                withSlot sub p.place i.toNat fun q =>
                  withSteps prm src act scope fuel { place := q, keys := p.keys } rest k
              | none => .outside "a subscript waits for part L4"
            | _ => .outside "a subscript offset that is no u64"
        | some .bytes =>
          withAtom prm src act scope fuel a fun h =>
            match h with
            | .range _ ps _ =>
              Row.readKeyBytes ps fun key =>
                withSteps prm src act scope fuel { p with place := p.place.entry key } rest k
            | _ => .outside "a map subscript needs a map and a byte range"
        | some .set => .outside "entries selected outside a borrow"
    | _ => .outside "a place step of no form"

/-- Go on from the steps after a range step over a base: a place, or a range
reference. The step forms its run as a borrow does [REF-4], and the next step
is a subscript of that run [OP-4]. -/
def withRangeStep {Q : Type} (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) : Nat → Held → Tree → List Tree → (KeyedPlace → Row Q) → Row Q
  | 0, _, _, _, _ => .outside "a place nested deeper than its tokens"
  | fuel + 1, base, s, rest, k =>
    match rangeEnds? s with
    | some (a, b) =>
      withAtom prm src act scope fuel a fun lo => withAtom prm src act scope fuel b fun hi =>
        withRun (prm.subscript src s) base lo hi fun run => withElement prm src act scope fuel run rest k
    | none => .outside "a place step of no form"

/-- Go on from a place's steps after a run of elements: the first is a
subscript, which selects the element at its offset [REF-4]. -/
def withElement {Q : Type} (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) : Nat → Held → List Tree → (KeyedPlace → Row Q) → Row Q
  | 0, _, _, _ => .outside "a place nested deeper than its tokens"
  | _ + 1, _, [], _ => .outside "a run of elements outside a borrow"
  | fuel + 1, run, s :: rest, k =>
    match s.kids with
    | .leaf _ :: a :: tail =>
      if a.prod != "atom" then .outside "a range reference's referent read by a step other than a subscript"
      else if hasNode tail "range_tail" then .outside "a run of elements outside a borrow"
      else
        withAtom prm src act scope fuel a fun i =>
          match i with
          | .owned (.int 64 false n) =>
            match derefStep run (.index n.toNat) with
            | some (.inl q) => withSteps prm src act scope fuel { place := q, keys := run.selectors } rest k
            | _ => .outside "a subscript past the elements of a range reference"
          | _ => .outside "a subscript offset that is no u64"
    | _ => .outside "a range reference's referent read by a step other than a subscript"
end

/-- Go on from the values of atoms, in order. -/
def withAtoms {Q : Type} (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat) : List Tree → (List Held → Row Q) → Row Q
  | [], k => k []
  | a :: as, k => withAtom prm src act scope fuel a fun v => withAtoms prm src act scope fuel as fun vs => k (v :: vs)

/-- The owned values of operands, or none when one is a reference. -/
def ownedAll : List Held → Option (List Owned)
  | [] => some []
  | .owned v :: rest => (ownedAll rest).map (v :: ·)
  | _ :: _ => none

-- spec TABLE.construct 2a2bab74ba0fd4d7
-- spec TABLE.construct e1fc35655afbca74
-- spec TABLE.construct 1bfaf06e78c3b809
-- spec TABLE.construct 25c2265f12532b39
-- spec TABLE.construct 86383aa3f56d7177
-- spec GRAM-5 24250e2095f85664
-- spec GRAM-6 342549758e94ef89
/-- Go on from the value of an expression that enters no function of the
source: an atom; an infix expression, one operation over its two atoms; a
call of an operation table row, positionally over its operands; a truth
application, its truth row over its atoms by position [GRAM-5]; a
construction, its fields in declared order; or the exchange, which writes
each of its two places [GRAM-13]. An infix or comparison operator names its
operation table row by its spelling [GRAM-6]. -/
def withExpr {Q : Type} (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat) (e : Tree) (k : Held → Row Q) : Row Q :=
  let operate : String → List String → List Held → Row Q := fun row targs hs =>
    match ownedAll hs with
    | some vs => fromResult (prm.operation row targs vs) k
    | none => .outside "an operation on a reference"
  match e.kids with
  | [a, .node "infix_tail" [op, b]] =>
    withAtoms prm src act scope fuel [a, b] fun hs => operate (String.join (op.tokens.map (·.text))) [] hs
  | [.node "atom" ak] => withAtom prm src act scope fuel (.node "atom" ak) k
  | [.node "truth_apply" (row :: rest)] =>
    withAtoms prm src act scope fuel (rest.filter (·.prod == "atom")) fun hs =>
      operate (String.join (row.tokens.map (·.text))) [] hs
  | [.node "call" ck] =>
    let args := callArgs ck
    match resolveCall prm src (.node "call" ck) with
    | .operation row => withAtoms prm src act scope fuel (args.map (·.2)) fun hs => operate row (callTargs ck) hs
    | .construction tag fields =>
      withAtoms prm src act scope fuel (args.map (·.2)) fun hs =>
        let named := (args.map (·.1)).zip hs
        let parts := fields.map fun f => (named.find? (·.1 == some f)).map (·.2)
        if parts.any (·.isNone) then .outside "a construction that does not write each declared field"
        else
          match ownedAll (parts.filterMap id) with
          | some vs => k (.owned (.agg false tag (Parts.ofList (vs.map some))))
          | none => .outside "a construction holding a reference waits for part L4"
    | .exchange =>
      withAtoms prm src act scope fuel (args.map (·.2)) fun hs =>
        match hs with
        | [.ref a _, .ref b _] => .exchange a b (k (.owned .unit))
        | _ => .outside "the exchange takes two references"
    | .function _ => .outside "a function call outside a call position"
    | .object _ => .outside "an object's creation or share in a guard"
    | .external name => .outside s!"no instance of {name} at a call position here"
    | .unresolved why => .outside why
  | _ => .outside "an expression of no form"

/-- Go on from the values of expressions that enter no function, in order. -/
def withExprs {Q : Type} (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat) :
    List Tree → (List Held → Row Q) → Row Q
  | [], k => k []
  | e :: rest, k => withExpr prm src act scope fuel e fun h => withExprs prm src act scope fuel rest fun hs => k (h :: hs)

/-- The function an expression calls, with its named arguments, when it is a
call without a marker whose callee resolves to a function of the source. The
arguments stand in the declared order [GRAM-8], so each has the name of the
parameter of its ordinal: a call through a function formal writes the formal's
names, and the function bound to it may have others [FN-4]. -/
def callOf (prm : RowParams) (src : Source) (e : Tree) : Option (SourceFn × List (String × Tree)) :=
  match e.kids with
  | [.node "call" ck] =>
    if hasLeaf ck "musttail" || hasLeaf ck "spawn" then none
    else
      match resolveCall prm src (.node "call" ck) with
      | .function name =>
        (src.fn? name).map fun g =>
          let args := callArgs ck
          (g, (args.zip g.params).map fun ((_, a), p) => (p, a))
      | _ => none
  | _ => none

/-- The instance of a function with no source body an expression calls, with
its argument atoms, when it is a call in the function `caller` whose callee
resolves to one and `marked` tells its marker: none, or `spawn`. -/
def instanceOf? (prm : RowParams) (src : Source) (caller : String) (marked : Option String) (e : Tree) :
    Option (CallTarget × List Tree) :=
  match e.kids with
  | [.node "call" ck] =>
    if ["musttail", "spawn"].any fun m => hasLeaf ck m != (marked == some m) then none
    else
      match resolveCall prm src (.node "call" ck) with
      | .external _ => (instanceAt prm caller (.node "call" ck)).map fun t => (t, (callArgs ck).map (·.2))
      | _ => none
  | _ => none

/-- Whether an expression in the function `caller` is a call without a marker
that ends its row: one of a function of the source, or of a function with no
source body. -/
def callsFunction (prm : RowParams) (src : Source) (caller : String) (e : Tree) : Bool :=
  (callOf prm src e).isSome || (instanceOf? prm src caller none e).isSome

/-- Whether a statement tests a value with a conditional, `if_stmt`, or a
`match`, `match_stmt`, the value forms of either among them. -/
def testKind? (s : Tree) : Option String :=
  match ((valueForm? s).getD s).prod with
  | "if_stmt" | "value_if" => some "if_stmt"
  | "match_stmt" | "value_match" => some "match_stmt"
  | _ => none

/-- The expression whose outcome a `let` propagates, if it propagates one
[ERR-3]. -/
def propagated? (s : Tree) : Option Tree :=
  (s.kids.find? (·.prod == "propagate_let_rhs")).bind fun rhs => rhs.kids.find? (·.prod == "expr")

/-- The phase at which the statement `s` has the value of its expression `e`:
at 1, once a function the expression calls has returned; else at the second
row, where the statement moves a part; else at 0. -/
def valuePhase (prm : RowParams) (src : Source) (caller : String) (scope : List (String × String)) (s : Tree)
    (e : Option Tree) : Nat :=
  if e.any (callsFunction prm src caller) then 1
  else if (partMove? scope s).isSome then afterPartMove
  else 0

/-- The phase at which the conditional or `match` statement `s` tests its
value. -/
def testPhase (prm : RowParams) (src : Source) (caller : String) (scope : List (String × String)) (s : Tree) : Nat :=
  valuePhase prm src caller scope s (((valueForm? s).getD s).kids.find? (·.prod == "expr"))

/-- The function a starting call calls, with its named arguments: an
expression that is a call marked `spawn` whose callee resolves to a function
of the source [WAIT-3]. -/
def spawnOf (prm : RowParams) (src : Source) (e : Tree) : Option (SourceFn × List (String × Tree)) :=
  match spawnCall? e with
  | some ck =>
    match resolveCall prm src (.node "call" ck) with
    | .function name =>
      (src.fn? name).map fun g =>
        let args := callArgs ck
        (g, (args.zip g.params).map fun ((_, a), p) => (p, a))
    | _ => none
  | none => none

/-- What an expression that is an unmarked call of a prelude function making
an object or a handle does, with its argument atoms [EXEC-2]. -/
def objectOf (prm : RowParams) (src : Source) (e : Tree) : Option (ObjectOp × List Tree) :=
  match e.kids with
  | [.node "call" ck] =>
    if hasLeaf ck "musttail" || hasLeaf ck "spawn" then none
    else
      match resolveCall prm src (.node "call" ck) with
      | .object op => some (op, (callArgs ck).map (·.2))
      | _ => none
  | _ => none

/-- Go on from named argument values. -/
def withArgs {Q : Type} (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat) (as : List (String × Tree)) (k : List (String × Held) → Row Q) : Row Q :=
  withAtoms prm src act scope fuel (as.map (·.2)) fun hs => k ((as.map (·.1)).zip hs)

/-- What a call binds in its callee's activation: `args`, each argument at its
parameter, and then, for each parameter `refs` names, the reference it is
passed, once more under `entryName`. A path of the callee's row rooted at the
parameter takes the path the caller passed [EFF-5], and an access of the body
is attributed to the path its reference names and not to the reference
variable [EFF-2]. A rebinding of the parameter writes no storage [REF-1] and
changes neither, so the target at entry keeps a name of its own. Every call
binds through this, whatever its callee is, but the start of a source
function, which takes no reference [WAIT-3]. -/
def boundArgs (refs : List String) (args : List (String × Held)) : List (String × Held) :=
  args ++ (args.filter fun a => refs.contains a.1).map fun a => (entryName a.1, a.2)

/-- Each argument's value at its parameter, in order [FN-1]; or why the values
are not one for each parameter in its mode [REF-1]. -/
def passArgs : List (String × PassMode) → List Held → Except String (List (String × Held))
  | [], [] => .ok []
  | (x, mode) :: ps, h :: hs =>
    match passArgs ps hs with
    | .error why => .error why
    | .ok args =>
      match mode, h with
      | .owned, .owned _ | .ref, .ref _ _ | .rangeRef, .range _ _ _ => .ok ((x, h) :: args)
      | _, _ => .error "an argument whose value is not of its parameter's mode"
  | _, _ => .error "a call whose arguments are not one for each parameter"

/-- Go on with the bindings of a call of a function whose parameters are `ps`
(`boundArgs`), which keeps the k-th argument the k-th binding. -/
def withPassed {Q : Type} (ps : List (String × PassMode)) (hs : List Held) (k : List (String × Held) → Row Q) : Row Q :=
  match passArgs ps hs with
  | .ok args => k (boundArgs (referencesOf ps) args)
  | .error why => .outside why

/-- The first point of a function, with what the walk to it passes. -/
def entryWith (g : SourceFn) : SourcePt × List Passed :=
  match resumeAtWith g.body 8 [] 0 with
  | some ((pos, _), passed) => ({ fn := g.name, pos }, passed)
  | none => ({ fn := g.name, pos := [0] }, [])

/-- The first point of a function. -/
def entryOf (g : SourceFn) : SourcePt := (entryWith g).1

/-- Evaluate the arguments and enter the callee with the supplied continuation. -/
def callRow {Q : Type} (mk : SourcePt → List Passed → Q) (prm : RowParams) (src : Source)
    (act : ActId) (scope : List (String × String)) (fuel : Nat) (g : SourceFn)
    (as : List (String × Tree)) (dests : List Place) (resume : Option Q) : Row Q :=
  withArgs prm src act scope fuel as fun args =>
    match resume with
    | some r =>
      let (e, passed) := entryWith g
      .finish (.call (mk e passed) (boundArgs g.refParams args) dests r)
    | none => .outside whyNormalExit

/-- A call of a function with no source body on its arguments' values, passed
as `passArgs` binds them: the entry of the supplied definition, or the host
call, whose result goes to `dest`. A host call is given its value
arguments and writes the places its written parameters' references select; its
outcome is one value, a result list packed. A call whose permitted histories
end with its context's end event ends the execution with the status it is
passed [EXEC-8, HOST-2]; it names `dest` too, and writes nothing there. -/
def enterTarget {Q : Type} (mk : SourcePt → List Passed → Q) (t : CallTarget) (hs : List Held) (dest : Place)
    (resume : Option Q) : Row Q :=
  withPassed t.params hs fun args =>
    match resume with
    | none => .outside whyNormalExit
    | some r =>
      match t.kind with
      | .supplied entry => .finish (.call (mk entry []) args [dest] r)
      | .host fn writes ends =>
        let values := hs.filterMap fun
          | .owned v => some v
          | _ => none
        if ends then
          match values with
          | [status] => .finish (.endExecution fn values (.owned status) (some dest))
          | _ => .outside "the end of the execution by a call without one status"
        else .finish (.host fn values t.waits dest (writes.flatMap fun x => ((args.lookup x).bind (·.targets)).getD []) r)

/-- A call of a function with no source body: its arguments' values, then the
call (`enterTarget`). -/
def targetRow {Q : Type} (mk : SourcePt → List Passed → Q) (prm : RowParams) (src : Source)
    (act : ActId) (scope : List (String × String)) (fuel : Nat) (t : CallTarget) (as : List Tree)
    (dest : Place) (resume : Option Q) : Row Q :=
  withAtoms prm src act scope fuel as fun hs => enterTarget mk t hs dest resume

/-- A starting call of a supplied function [WAIT-3]: its arguments, each a
value, and a context at its entry; a whole statement's start carries the walk
of its result's release. No accepted program starts a host function: a start
needs a callee that waits and takes values alone, and every host function that
waits takes a reference [PRE-2]. -/
def startTargetRow {Q : Type} (mk : SourcePt → List Passed → Q) (prm : RowParams) (src : Source)
    (act : ActId) (scope : List (String × String)) (fuel : Nat) (t : CallTarget) (as : List Tree)
    (dest : Option Place) (resume : Option Q) : Row Q :=
  withAtoms prm src act scope fuel as fun hs =>
    withPassed t.params hs fun args =>
      match ownedAll (args.map (·.2)) with
      | none => .outside "a starting call's argument that is a reference"
      | some _ =>
        match t.kind, resume with
        | .supplied entry, some r =>
          .finish (.start (mk entry []) args dest r (if dest.isNone then some t.release else none))
        | .host .., _ => .outside "a start of a host function"
        | _, none => .outside whyNormalExit

/-- The place a scrutinee selects through a reference, one the scrutinee
forms or one its place steps through: a match on it binds references to the
payloads and leaves the value where it is [OWN-13]. -/
def scrutineeThrough? (e : Tree) : Option Tree :=
  match e.kids with
  | [.node "atom" [.node "borrow_expr" [_, p]]] => some p
  | [.node "atom" [p]] => if p.prod == "place" && p.kids.tail.any isReferentStep then some p else none
  | _ => none

/-- The expression whose value a match dispatches on: for a scrutinee that is
a reference, the place it names, whose storage holds the tag [OWN-13]. -/
def dispatchedExpr (e : Tree) : Tree :=
  match scrutineeThrough? e with
  | some p => .node "expr" [.node "atom" [p]]
  | none => e

/-- An in-place update by a function of the source [OP-12]: the function, its
first parameter, the updated place, whether the first argument moves the
place's value or reads it, and the other arguments. -/
structure UpdateCall where
  fn : SourceFn
  param : String
  place : Tree
  moves : Bool
  rest : List (String × Tree)

/-- The place an in-place update's first argument names, and whether it moves
the place's value or reads it. -/
def updatedPlace? (a : Tree) : Option (Tree × Bool) :=
  match a.kids with
  | [.leaf _, p] => some (p, true)
  | [p] => some (p, false)
  | _ => none

/-- The in-place update a `set` statement makes, when its right side calls a
function of the source with the target as its first argument. -/
def updateOf (prm : RowParams) (src : Source) (s : Tree) : Option UpdateCall :=
  match (s.kids.find? (·.prod == "expr")).bind (callOf prm src) with
  | some (g, (x, a) :: rest) =>
    if isInPlaceUpdate s.kids then
      (updatedPlace? a).map fun (place, moves) => { fn := g, param := x, place, moves, rest }
    else none
  | _ => none

/-- An in-place update by a function with no source body [OP-12]: the
instance, the updated place, whether the first argument moves the place's
value or reads it, and the other arguments. -/
structure TargetUpdate where
  target : CallTarget
  place : Tree
  moves : Bool
  rest : List Tree

/-- The in-place update a `set` statement in the function `caller` makes, when
its right side calls a function with no source body with the target as its
first argument. -/
def targetUpdateOf? (prm : RowParams) (src : Source) (caller : String) (s : Tree) : Option TargetUpdate :=
  match (s.kids.find? (·.prod == "expr")).bind (instanceOf? prm src caller none) with
  | some (t, a :: rest) =>
    if isInPlaceUpdate s.kids then
      (updatedPlace? a).map fun (place, moves) => { target := t, place, moves, rest }
    else none
  | _ => none

/-- Locate an in-place update's place once and take its value, which the
result replaces there with no point between [OP-12]. -/
def takeUpdated {Q : Type} (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String))
    (fuel : Nat) (place : Tree) (moves : Bool) (enter : Place → Held → Row Q) : Row Q :=
  withPlace prm src act scope fuel place fun q =>
    if moves then .consume q.place (enter q.place) true else .read q.place (enter q.place)

/-- Take the updated place's value (`takeUpdated`) and evaluate the other
arguments, then enter the callee, whose return writes its result at that
place [OP-12]. -/
def updateRow {Q : Type} (mk : SourcePt → List Passed → Q) (prm : RowParams) (src : Source)
    (act : ActId) (scope : List (String × String)) (fuel : Nat) (u : UpdateCall) (resume : Option Q) : Row Q :=
  takeUpdated prm src act scope fuel u.place u.moves fun q v =>
    withArgs prm src act scope fuel u.rest fun args =>
      match resume with
      | some r =>
        let (e, passed) := entryWith u.fn
        .finish (.call (mk e passed) (boundArgs u.fn.refParams ((u.param, v) :: args)) [q] r)
      | none => .outside whyNormalExit

/-- Take the updated place's value (`takeUpdated`) and evaluate the other
arguments, then the call of the function with no source body, which writes its
result at that place [OP-12]. -/
def targetUpdateRow {Q : Type} (mk : SourcePt → List Passed → Q) (prm : RowParams) (src : Source)
    (act : ActId) (scope : List (String × String)) (fuel : Nat) (u : TargetUpdate) (resume : Option Q) : Row Q :=
  takeUpdated prm src act scope fuel u.place u.moves fun q v =>
    withAtoms prm src act scope fuel u.rest fun hs => enterTarget mk u.target (v :: hs) q resume

/-- The arguments of the guaranteed self-tail transfer an expression is: a
call marked `musttail` whose callee resolves to the function `f` that holds
it [FN-10]. -/
def tailArgs (prm : RowParams) (src : Source) (f : SourceFn) (e : Tree) : Option (List Tree) :=
  match e.kids with
  | [.node "call" ck] =>
    if hasLeaf ck "musttail" then
      match resolveCall prm src (.node "call" ck) with
      | .function name => if name == f.name then some ((callArgs ck).map (·.2)) else none
      | _ => none
    else none
  | _ => none

-- spec FN-10 e67aa406138473d0
/-- A self-tail transfer [FN-10]: the arguments' values in their declared
order, passed as `passArgs` binds them; then the transfer to the function's
own entry, which owes the releases of what is in scope at the return. -/
def tailRow {Q : Type} (mk : SourcePt → List Passed → Q) (prm : RowParams) (src : Source) (info : PosLookup)
    (pt : SourcePt) (act : ActId) (scope : List (String × String)) (fuel : Nat) (f : SourceFn) (as : List Tree) :
    Row Q :=
  withAtoms prm src act scope fuel as fun hs =>
    withPassed f.modes hs fun args =>
      .finish (.tail (mk (entryWith f).1 (entryWith f).2) args
        (prm.release pt act (pointScopeBy info f pt.pos pt.phase)))

/-- The hidden slot of the result of expression `i` of a result list. -/
def listSlot (act : ActId) (i : Nat) : Place := Place.binding act s!"#list{i}"

/-- Where to resume after a call, a run of calls, a whole-statement start or
an object operation. When the edge ends bindings, phase 1 takes it after
the operation has finished writing any result. -/
def stmtContinuation (info : PosLookup) (f : SourceFn) (pos : SPos) (target : Arrival) : Arrival :=
  if (leavingRootsBy info f pos 0 target.1.1 target.1.2).isEmpty then target
  else ((pos, 1), [])

-- spec TABLE.construct 59bdb2da7d2d12d8
-- spec TABLE.construct a858c8e65f60ee99
/-- An edge of an activation from a position to a point: the bindings whose
scope it leaves, which leave scope there [REF-2], and the releases of their
values, which part L4 gives, then the point, which `mk` makes from the point
and what the walk to it passes [STOR-3, GRAM-13]. `established` are the
bindings the edge itself establishes, newest first (`leavingRootsBy`). An edge that leaves an
atomic block other than at its end completes the atomic statement on the way
(`throughCompletion`). `first` are the releases the statement itself owes, made
before the edge's: the value an assignment displaces [WIN-4], or a call
statement's results, whose bindings `own` leave scope on the edge too [STOR-3].
One scope exit carries them all. The edge of a call statement's release ends
no scope of the block (`stmtContinuation`), so its scope exit carries the
results alone. -/
def edge {Q : Type} (mk : SourcePt → List Passed → Q) (prm : RowParams) (info : PosLookup) (f : SourceFn) (act : ActId)
    (fromPos : SPos) (fromPhase : Nat) (established : List String) (target : Option Arrival)
    (first : List (Place × (Owned → List ObjId)) := []) (own : List String := []) : Row Q :=
  match target.map (throughCompletion f.body fromPos fromPhase) with
  | none => .outside whyNormalExit
  | some ((q, ph), passed) =>
    let gone := leavingRootsBy info f fromPos fromPhase q ph established
    let next := mk { fn := f.name, pos := q, phase := ph } passed
    let ends := own ++ gone
    match ends, first ++ prm.release { fn := f.name, pos := fromPos, phase := fromPhase } act gone with
    | [], [] => .finish (.goto next)
    | _, rel => .finish (.scopeExit ends rel next)

/-- Where edge `k` of a statement that tests a value goes: into its block or
arm `k`, or past the statement, to `next`, where it has none, as a false
condition without an `else` and a counted loop's exit do. -/
def testEdge (body : List Tree) (pos : SPos) (s : Tree) (next : Option Arrival) (k : Nat) : Option Arrival :=
  if k < (blocksOf s).length then enterWith body pos k else next

/-- Whether edge `k` of a test, which goes to `q`, arrives where no other edge
of the test does: in its own block, or, on the one edge the statement has no
block for, past the statement. An edge into a block that runs no statement
goes past the statement too, so it has a point of its own (`leavePhase`). -/
def arrivesApart (pos : SPos) (s : Tree) (k : Nat) (q : SPos) : Bool :=
  inBlock (pos ++ [k]) q || k == (blocksOf s).length

/-- Where the row that makes a test goes on its edge `k` to `target`: there at
once where nothing leaves scope on the way and no other edge goes there
(`arrivesApart`), else to the phase that takes the edge (`leavePhase`). So no
two edges of a test go to one point. -/
def testTarget (info : PosLookup) (f : SourceFn) (pos : SPos) (phase : Nat) (established : List String)
    (s : Tree) (k : Nat) (target : Option Arrival) : Option Arrival :=
  target.map fun t =>
    let t := throughCompletion f.body pos phase t
    if (leavingRootsBy info f pos phase t.1.1 t.1.2 established).isEmpty && arrivesApart pos s k t.1.1 then t
    else ((pos, leavePhase k), [])

/-- The binding a statement's value comes through where a call returns it or
an object operation makes it: in scope at the statement's phase 1. -/
def takenNames (prm : RowParams) (src : Source) (caller : String) (s : Tree) (pos : SPos) : List String :=
  match rowExprs s with
  | [e] => if callsFunction prm src caller e || (objectOf prm src e).isSome then [hiddenName "result" pos] else []
  | _ => []

/-- What of `takenNames` leaves scope on a return from a phase of the
statement `s` of the function `caller`, whose body is `body`: the binding itself at phase 1, and
at phase 9 after a join of whole-statement starts, which ends no scope. A
return out of an atomic block has ended it on the way to phase 12. -/
def takenAt (prm : RowParams) (src : Source) (caller : String) (body : List Tree) (s : Tree) (pos : SPos)
    (phase : Nat) : List String :=
  if phase == 1 || (phase == 9 && (atomicAround body pos).isNone) then takenNames prm src caller s pos else []

/-- Take a value back out of the binding that holds it: by a read where the
value's type has copy and by consuming it where it has not [OWN-16]. -/
def takeOne {Q : Type} (p : Place) (copy : Option Bool) (k : Held → Row Q) : Row Q :=
  match copy with
  | some true => .read p k
  | some false => .consume p k
  | none => .outside "whether a held result's type has copy waits for part L3"

/-- Take the values back out of bindings that hold them, in order. -/
def takeHeld {Q : Type} : List (Place × Option Bool) → (List Held → Row Q) → Row Q
  | [], k => k []
  | (p, copy) :: rest, k => takeOne p copy fun h => takeHeld rest fun hs => k (h :: hs)

/-- The bindings that leave scope on a return from a point of the statement
`s`, those its value came through, `taken`, first. What the statement has yet
to bind is none of them: a propagation that fails binds nothing [ERR-3]. -/
def returnScope (info : PosLookup) (f : SourceFn) (s : Tree) (pos : SPos) (phase : Nat) (taken : List String) :
    List String :=
  let unbound := (bindsAfter s).map (binderName · pos)
  taken ++ (pointScopeBy info f pos phase).filter fun b => !unbound.contains b

/-- The test an atomic statement's guard gives the machine, from the row
that evaluates it: its reads, then the truth it ends with [SHARE-3]. A
guard that writes, consumes or claims has no test: SHARE-2 refuses it. -/
def rowTest : Row Bool → Test
  | .read p k => .read p fun h => rowTest (k h)
  | .finish (.goto b) => .result b
  | .outside why => .outside why
  | _ => .outside "a guard that writes, consumes or claims"

-- spec SHARE-2 4244dd3f29279e37
/-- Which of the `n` handles the atomic statement at a point names is its
target, the one whose object it may write, and whether that handle is
read-only. At most one handle names an object whose state may change more than
once [SHARE-2]; it is the target. Where every state settles once, the target is
the first handle that may write, or else the first.

The machine writes no object beside the target (`StrandReach.writeHolding`),
so each handle beside it has to be read-only. The specification admits another one,
in the module that declares the state's type; the row has no step for it. -/
def atomicChoice (prm : RowParams) (src : Source) (pt : SourcePt) : Nat → Except String (Nat × Bool)
  | 0 => .error "an atomic statement that names no handle"
  | 1 =>
    match prm.readOnlyTarget src pt 0 with
    | some readOnly => .ok (0, readOnly)
    | none => .error "whether an atomic statement's handle is read-only waits for part L3"
  | n + 2 =>
    let named := List.range (n + 2)
    match named.mapM (prm.settles src pt), named.mapM (prm.readOnlyTarget src pt) with
    | none, _ => .error "whether the state an atomic statement's handle names settles once waits for part L3"
    | _, none => .error "whether an atomic statement's handle is read-only waits for part L3"
    | some settles, some readOnly =>
      match named.filter fun k => settles[k]? == some false with
      | _ :: _ :: _ => .error "an atomic statement naming two objects that may change more than once"
      | changing =>
        let target := (changing ++ named.filter fun k => readOnly[k]? == some false).headD 0
        if named.all fun k => k == target || readOnly[k]? == some true then
          .ok (target, readOnly[target]? == some true)
        else .error "an atomic statement that may write a settled state beside its target"

/-- The header depends on the statement and activation. Reading the handles
determines the target and the objects beside it independently of this test.
The guard is read in the scope of the statement's block, so it may name each
of the statement's bindings [SHARE-2]. -/
def atomicHeader (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (pi : PosInfo) (readOnly : Bool) : Atomic :=
  let bound := boundIn pi.stmt 0 (pt.pos ++ [0])
  let test : Test := match atomicGuard? pi.stmt with
    | some g =>
      rowTest (withExpr prm src act (bound ++ pi.scope) pi.fuel g fun h =>
        match h with
        | .owned (.agg false 1 .nil) => .finish (.goto true)
        | .owned (.agg false 0 .nil) => .finish (.goto false)
        | _ => .outside "a guard that is no Bool")
    | none => .result true
  { readOnly, test := fun _ => test }

/-- Recover the header at a point, but for the objects beside its target,
which the row reads from the handles. A point without a header cannot begin
an atomic statement, so its value here is immaterial to a run. -/
def atomicHeaderBy (info : PosLookup) (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId) : Atomic :=
  match src.fn? pt.fn with
  | some f =>
    match info f pt.pos with
    | some pi =>
      match atomicChoice prm src pt (atomicTargets pi.stmt).length with
      | .ok (_, readOnly) => atomicHeader prm src pt act pi readOnly
      | .error _ => {}
    | none => {}
  | none => {}

-- spec SHARE-2 68d11f1e3039559a
/-- Read the handles at places, in the order written, and go on with their
objects [SHARE-2]. -/
def withHandles {Q : Type} (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String))
    (fuel : Nat) : List Tree → (List ObjId → Row Q) → Row Q
  | [], k => k []
  | p :: ps, k =>
    withPlace prm src act scope fuel p fun q =>
      .read q.place fun h =>
        match h with
        | .owned (.handle o) => withHandles prm src act scope fuel ps fun os => k (o :: os)
        | _ => .outside "an atomic statement's handle place that holds no handle"

-- spec SHARE-2 9dc6901b7d5f81ad
/-- [SHARE-2]: the header of a source's atomic statement names no one-word
cell, so its guard is tested on the states of its objects alone and no claim of
a word wakes it. -/
theorem atomicHeaderBy_words (info : PosLookup) (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId) :
    (atomicHeaderBy info prm src pt act).words = [] := by
  unfold atomicHeaderBy
  repeat' split
  all_goals rfl

/-- The lookup used by the code the kernel runs directly from a source. -/
abbrev atomicHeaderAt := atomicHeaderBy posInfo

/-- The arm a scrutinee's value selects: the variant arm of its tag
(`RowParams.arm`), the arm of its integer, written as a literal or as the name
of a const with that value (`RowParams.constant`), or the final else arm when
no value arm has it [GRAM-12]. -/
def selectArm (prm : RowParams) (src : Source) (arms : List Tree) (v : Owned) : Except String Nat :=
  let headed := (List.range arms.length).zip arms
  let hit : Option (Except String Nat) := headed.findSome? fun (i, a) =>
    match a.kids with
    | .leaf t :: _ =>
      if t.shape == .upper then
        match prm.arm src a, tagOf v with
        | some (tag, _), some vt => if tag == vt then some (Except.ok i) else none
        | some _, none => none
        | none, _ => some (.error "a variant arm waits for part L3")
      else if t.text == "else" then none
      else if t.shape == .lower then
        match prm.constant src t.text, intOf v with
        | some w, some x => if intOf w == some x then some (.ok i) else none
        | some _, none => none
        | none, _ => some (.error "an arm naming a const waits for part L3")
      else
        match literalValue t, intOf v with
        | .ok w, some x => if intOf w == some x then some (.ok i) else none
        | _, _ => none
    | _ => none
  match hit with
  | some r => r
  | none =>
    match headed.find? (fun (_, a) => (firstLeaf? a.kids).map (·.text) == some "else") with
    | some (i, _) => .ok i
    | none => .error whyNoArm

/-- Why a self-tail call inside an atomic block has no row: its function holds
the atomic statement, so it waits, and no block holds a waiting call
[SHARE-2, WAIT-1]. -/
def whyTailInAtomic : String := "a self-tail call inside an atomic block"

/-- The first edge once a return or propagated failure has its values.
Completion leaves the atomic scopes. A join keeps all scopes intact [WAIT-3].
The execution and symbolic rows supply their own actions on each edge. -/
def routeReturn {α : Type} (body : List Tree) (pos : SPos)
    (complete wait : Nat → α) (direct : α) : α :=
  if (atomicAround body pos).isSome then complete 12
  else if startsWhole body then wait 14
  else direct

-- spec TABLE.construct efd0262c18734a43
-- spec TABLE.construct a352fcfec15a8da6
-- spec TABLE.construct f34f5d4a87680153
-- spec TABLE.construct bcc3c9e8844f7342
-- spec TABLE.construct 1c1b59f0c00a598f
-- spec TABLE.construct 71f400993960da9f
-- spec TABLE.construct 7ace84b0b4cce70e
-- spec TABLE.construct 7ed0bb5884869330
-- spec TABLE.construct 626fa9ca148f3a7c
-- spec TABLE.construct 59bdb2da7d2d12d8
-- spec TABLE.construct 70760fd736f78edc
-- spec TABLE.construct 914116d15a64a162
-- spec TABLE.construct 23c49420d2d72b87
-- spec TABLE.construct ead27dd49f91c53a
-- spec TABLE.construct 92b7e900bfef04a5
-- spec TABLE.construct a858c8e65f60ee99
-- spec TABLE.construct b439079b22d98a5e
-- spec TABLE.construct 4e8d98d71b6ac307
-- spec TABLE.construct a1be938cb615c5b0
-- spec TABLE.construct 356180dc6f2d1859
-- spec TABLE.construct 2a433c58686fd39b
-- spec TABLE.construct bed7feaa29436862
-- spec TABLE.construct 0c7b996e49c83ae3
-- spec GRAM-13 4157197529794437
-- spec GRAM-7 8c6e892f20120e1a
-- spec GIVE-1 a7f3b0c9b59ab4c6
-- spec GRAM-12 2ca4eea02d24bb49
-- spec WAIT-3 108e59243bc084eb
/-- The construct table's row of the statement `pi` gives at a point of `f`
[GRAM-13]. A call to a source function enters the
callee with its named arguments and
goes on at phase 1 to use a result or to take the statement's scope exit. So
does a call of a function with no source body, which enters its supplied
definition or calls the host (`targetRow`); as an expression statement it
leaves its result in a hidden slot, which the statement releases at phase 15.
A call statement whose results the parameters release receives them and ends
their bindings at phase 3 (`discardPhase`).
An assignment reads the value it displaces, writes the new one and releases
the old one on its edge [WIN-4].
A return whose scopes owe releases keeps its values in bindings of its own,
ends the scopes and returns the values at phase 4 [STOR-3].
An in-place update's call writes its result at the target as it returns, so
its phase 1 only takes the scope exit [OP-12].
A counted loop evaluates both endpoints into hidden captures and
sets its binder in its preheader, compares at its header (phase 2) and adds
one at its update (phase 3). A row that tests a value only chooses its
successor: an edge that leaves a scope or enters a block that runs no
statement is taken by a row of its own, at `leavePhase` of the edge. A
delivery evaluates its operand, consuming a moved
place and copying a read one, writes the binding of its nearest enclosing
value initializer and takes that binding's successor [GIVE-1]. A statement
conditional or match produces no value. A match evaluates its scrutinee
once and enters the arm `selectArm` gives [GRAM-12]; through a reference it
reads the value where it is and binds references to its payloads [OWN-13]; a
measure read through one is an integer, of which it copies the value [GRAM-12].
A starting call
evaluates its arguments and moves or copies each into the call [WAIT-3].
A reference argument leaves that row undefined. The call starts a context
at its callee's entry and takes its statement's edge to the successor.
A binding statement's call is joined at its join point (phase 5), which writes the
binding, and the site's edge follows
(phase 6), so at a block's end the join comes before the releases of its
scope exit; a function that starts a call as a whole statement joins every
context it started at phase 14 before returning at phase 9 [WAIT-3]. A call of
`shared_new` or `shared_share`, as the callee resolves them, creates an
object or a further handle, written to the binding or to a delivery's
receiver, or kept for phase 1 by an assignment or a return [EXEC-2]. As an
expression statement it leaves the handle in a hidden slot, which the
statement releases at phase 15 [STOR-3]. An atomic statement reads its handles,
binds the reference to each object's state and begins; its block's end
completes it (phase 7) and its edge follows (phase 8) [SHARE-2, SHARE-3]. A
break, a continue, a delivery, a return or a propagated failure that leaves
the block evaluates its value and ends the block's bindings, then completes
the statement (phase 12) and takes its own edge (phase 13), which ends the
statement's binding first [STOR-3]. A return ends that binding alone, then
joins (phase 14) where its function starts a call as a whole statement, and
goes on at phase 9. A
`musttail` call evaluates its arguments and transfers to the function's own
entry (`tailRow`); a function that starts a call as a whole statement first
joins every context its activation started, and transfers at phase 16. The
join before the arguments reads and writes nothing they reach: an argument is
an atom, and a started context holds only values [FN-10, WAIT-3]. Inside an
atomic block it has no row: its function waits, so SHARE-2 refuses the
call. -/
def stmtRow {Q : Type} (mk : SourcePt → List Passed → Q) (prm : RowParams) (src : Source) (info : PosLookup)
    (pt : SourcePt) (act : ActId) (f : SourceFn) (pi : PosInfo) : Row Q :=
  let s := pi.stmt
  let scope := pi.scope
  let fuel := pi.fuel
  let tmp := Place.binding act (hiddenName "result" pt.pos)
  let point := fun (q : Arrival) => mk { fn := pt.fn, pos := q.1.1, phase := q.1.2 } q.2
  let resumePoint := point ∘ stmtContinuation info f pt.pos
  let jump := edge mk prm info f act pt.pos pt.phase []
  let next := pi.next
  let again : Q := mk { pt with phase := 1 } []
  let expr? : Tree → Option Tree := fun n => n.kids.find? (·.prod == "expr")
  let callTo := callRow mk prm src act scope fuel
  -- Make an object or a further handle, written at `dest`, and go on at `q`.
  let makeObject : ObjectOp → List Tree → Place → Option Q → Row Q := fun op as dest q =>
    match as, q with
    | [a], some n => withAtom prm src act scope fuel a fun h => op.apply h dest n
    | _, none => .outside whyNormalExit
    | _, _ => .outside "an object's creation or share with other than one argument"
  -- Evaluate an expression, entering a function or making an object
  -- through phase 1.
  let evalThen : Tree → (Held → Row Q) → Row Q := fun e k =>
    match callOf prm src e, objectOf prm src e with
    | some (g, as), _ => callTo g as [tmp] (some again)
    | none, some (op, as) => makeObject op as tmp (some again)
    | none, none =>
      match instanceOf? prm src pt.fn none e with
      | some (t, as) => targetRow mk prm src act scope fuel t as tmp (some again)
      | none => withExpr prm src act scope fuel e k
  let evaluated : Option Tree := (rowExprs s).head?
  let resumed : (Held → Row Q) → Row Q := fun k =>
    let copy : Option Bool :=
      match evaluated.bind (callOf prm src), evaluated.bind (instanceOf? prm src pt.fn none) with
      | some (g, _), _ => prm.copyResult g 0
      | none, some (t, _) => some t.copy
      -- An object operation's handle.
      | none, none => some false
    takeOne tmp copy k
  -- The binding `tmp` of a statement that took its value through phase 1.
  -- It leaves scope on the statement's own edge, so that a loop's next pass
  -- binds it anew.
  let taken := takenNames prm src pt.fn s pt.pos
  let jumpTaken := edge mk prm info f act pt.pos pt.phase taken
  -- A test's row only chooses a successor: an edge that leaves a scope or
  -- enters a block that runs no statement is taken by a row of its own
  -- (`leavePhase`).
  let choose : List String → Nat → Row Q := fun established k =>
    match testTarget info f pt.pos pt.phase (established ++ if pt.phase == 1 then taken else []) s k
        (testEdge f.body pt.pos s next k) with
    | some q => .finish (.goto (point q))
    | none => .outside whyNormalExit
  let branch : Held → Row Q := fun h =>
    match h with
    | .owned (.agg false 1 .nil) => choose [] 0
    | .owned (.agg false 0 .nil) => choose [] 1
    | _ => .outside "a condition that is no Bool"
  -- Write a value over the target `q` of an assignment, then go on with the
  -- release of the value it displaces, read into a temporary first, so that
  -- the target always holds a value [WIN-4, REF-2].
  let assign : Place → Held → (List (Place × (Owned → List ObjId)) → Row Q) → Row Q := fun q h go =>
    match prm.displaced src pt act with
    | none => .outside "whether an assignment's target holds a value waits for part L4"
    | some .vacant => .write q h (go [])
    | some (.held walk) =>
      let old := Place.binding act displacedName
      .read q fun o => .write old o (.write q h (go [(old, walk)]))
  -- The value of a match enters its arm, which binds each payload it
  -- names: its value, or a reference to its place where the value
  -- stays at `through`, selected through a reference [OWN-13].
  let dispatch : Option KeyedPlace → Held → Row Q := fun through h =>
    match h with
    | .owned v =>
      let arms := armsOf s
      match selectArm prm src arms v with
      | .error why => .outside why
      | .ok k =>
        let binders : List (Place × Held) := match arms[k]?, (arms[k]?.bind fun a => firstLeaf? a.kids) with
          | some a, some _ =>
            match prm.arm src a with
            | some (_, fields) =>
              (armBinders a).filterMap fun (fld, b) =>
                (fields.findIdx? (· == fld)).bind fun i =>
                  ((partsOf v)[i]?.bind id).map fun pv =>
                    (Place.binding act (binderName b (pt.pos ++ [k])), match through with
                      | some q => (q.below [i]).borrowed
                      | none => Held.owned pv)
            | _ => []
          | _, _ => []
        writeAll binders (choose ((boundIn s k (pt.pos ++ [k])).map (·.2)) k)
    | _ => .outside "a scrutinee that is a reference its expression does not form"
  let matchOn : Tree → Row Q := fun e =>
    match scrutineeThrough? e with
    | some p =>
      if (measured? prm src p).isSome then withExpr prm src act scope fuel (dispatchedExpr e) (dispatch none)
      else withPlace prm src act scope fuel p fun q => .read q.place (dispatch (some q))
    | none => evalThen e (dispatch none)
  -- A return whose scopes owe a release holds its values in places of its
  -- own, ends the scopes with their releases, and then, at phase 4, takes
  -- the values back and returns them [GRAM-13, STOR-3]. One that owes none
  -- returns at once.
  let kept : List Place := (List.range f.results.length).map fun i =>
    Place.binding act (hiddenName s!"ret{i}" pt.pos)
  let takeKept : (List Held → Row Q) → Row Q :=
    takeHeld ((kept.zip (List.range f.results.length)).map fun (p, i) => (p, prm.copyResult f i))
  let ending : List String := returnScope info f s pt.pos pt.phase (takenAt prm src pt.fn f.body s pt.pos pt.phase)
  let owed := prm.release pt act ending
  let leave : Row Q := .finish (.scopeExit ending owed (mk { pt with phase := 4 } []))
  let giveBack : List Held → Row Q := fun hs =>
    match ownedAll hs with
    | some vs => .finish (.ret vs)
    | none => .outside whyReturnRef
  -- A function that starts a call as a whole statement joins every
  -- context its activation started before it returns, by any edge
  -- [WAIT-3]. A return or propagation inside an atomic block first
  -- completes the atomic statement and ends its binding.
  let returnWith : List Held → Row Q := fun hs =>
    if hs.length != kept.length then .outside "a return of another number of values than its function declares"
    else routeReturn f.body pt.pos
      (fun ph => writeAll (kept.zip hs) ((if pt.phase == 1 then jumpTaken else jump) (some ((pt.pos, ph), []))))
      (fun ph => writeAll (kept.zip hs) (.finish (.goto (mk { pt with phase := ph } []))))
      (if owed.isEmpty then giveBack hs else writeAll (kept.zip hs) leave)
  let startTo : SourceFn → List (String × Tree) → Option Place → Option Q → Row Q :=
    fun g as dest resume =>
    withArgs prm src act scope fuel as fun args =>
      match ownedAll (args.map (·.2)) with
      | none => .outside "a starting call's argument that is a reference"
      | some _ =>
        match resume with
        | some r =>
          let (e, passed) := entryWith g
          let walk := if dest.isNone then prm.resultRelease pt g else none
          .finish (.start (mk e passed) args dest r walk)
        | none => .outside whyNormalExit
  -- The join site of the starting call a binding statement binds:
  -- the starting calls joined there, in order, and where control goes
  -- once they are joined [WAIT-3].
  let site : Option (String × List Nat × Option Nat) :=
    match spawnBinding? s, blockAt f.body pt.pos.dropLast with
    | some (x, _), some ss =>
      let b := pt.pos.dropLast
      let key := siteKey ss (joinSiteOf f.body b ss (pt.pos.getLast?.getD 0) x)
      some (x, joinsAt f.body b ss key, key)
    | _, _ => none
  if leavePhase 0 ≤ pt.phase then
    jumpTaken (testEdge f.body pt.pos s next (pt.phase - leavePhase 0))
  else match s.prod, pt.phase with
  | _, 4 => takeKept giveBack
  | _, 5 =>
    match site with
    | some (x, chain, _) =>
      let i := pt.pos.getLast?.getD 0
      let after : Q := match chain.dropWhile (· != i) with
        | _ :: j :: _ => mk { pt with pos := pt.pos.dropLast ++ [j], phase := 5 } []
        | _ => mk { pt with phase := 6 } []
      .finish (.joinOne (Place.binding act (binderName x pt.pos)) after)
    | none => .outside "a join point of no binding statement's starting call"
  | _, 6 =>
    match site, blockAt f.body pt.pos.dropLast with
    | some (_, _, key), some ss => jump (joinTarget f.body pt.pos.dropLast ss key)
    | _, _ => .outside "a join point of no binding statement's starting call"
  | _, 7 => .finish (.atomicEnd (mk { pt with phase := 8 } []))
  | _, 8 => jump next
  | _, 9 => if owed.isEmpty then takeKept giveBack else leave
  | _, 12 => .finish (.atomicEnd (mk { pt with phase := 13 } []))
  | "return_stmt", 13 | "let_stmt", 13 => jump (some ((pt.pos, if startsWhole f.body then 14 else 9), []))
  | _, 14 =>
    if startsWhole f.body then .finish (.join (mk { pt with phase := 9 } []))
    else .outside "a join in a function that starts no whole statement"
  | "let_stmt", ph =>
    match formOf s, valueForm? s with
    | some (_, "tuple"), _ =>
      let binders := (bindsAfter s).map fun x => Place.binding act (binderName x pt.pos)
      let target? := (s.kids.find? (·.prod == "call")).bind fun c =>
        instanceOf? prm src pt.fn none (.node "expr" [c])
      if ph == 0 then
        match s.kids.find? (·.prod == "call") with
        | some c =>
          match callOf prm src (.node "expr" [c]) with
          | some (g, as) =>
            -- Each declared result goes to its own binder [FN-1].
            if binders.length != g.results.length then .outside "a result list of another length"
            else callTo g as binders (next.map resumePoint)
          | none =>
            match target? with
            | some (t, as) => targetRow mk prm src act scope fuel t as tmp (some again)
            | none => .outside "a result list bound from no function"
        | none => .outside "a result list bound from no call"
      else if target?.isSome then
        -- A function with no source body returns its results as one value,
        -- whose parts go to the binders in order.
        resumed fun h =>
          match h with
          | .owned v =>
            let parts := (partsOf v).filterMap id
            if binders.length != parts.length then .outside "a result list of another length"
            else writeAll (binders.zip (parts.map Held.owned)) (jumpTaken next)
          | _ => .outside "a result list that is a reference"
      else jump next
    | some (_, "destructure"), _ =>
      let ty : List String := match s.kids with
        | _ :: .leaf t :: _ => [t.text]
        | _ :: n :: _ => calleePath fuel n
        | _ => []
      let take : Place → (Held → Row Q) → Row Q :=
        if hasLeaf s.kids "move" then (fun p k => .consume p k) else Row.read
      match s.kids.find? (·.prod == "place") with
      | none => .outside "a destructuring of no place"
      | some p =>
        withPlace prm src act scope fuel p fun q =>
          take q.place fun h =>
            match h, prm.callee src ty with
            | .owned v, .construction _ fields =>
              let fbs : List (String × String) := match s.kids.find? (·.prod == "fieldbind_list") with
                | some fl => (fl.kids.filter (·.prod == "fieldbind")).filterMap fun fb =>
                    match fb.kids with
                    | [.leaf fld, _, .leaf b] => some (fld.text, b.text)
                    | _ => none
                | none => []
              let writes : List (Place × Held) := fbs.filterMap fun (fld, b) =>
                (fields.findIdx? (· == fld)).bind fun i =>
                  ((partsOf v)[i]?.bind id).map fun pv => (Place.binding act (binderName b pt.pos), Held.owned pv)
              writeAll writes (jump next)
            | _, _ => .outside "a destructuring whose type resolves to no struct"
    | _, some v =>
      if ph == 0 then
        match expr? v with
        | some c => if v.prod == "value_if" then evalThen c branch else matchOn c
        | none => .outside "a value form with no condition"
      else resumed (if v.prod == "value_if" then branch else dispatch none)
    | _, none =>
      let x : String := match s.kids with
        | _ :: .leaf t :: _ => t.text
        | _ => ""
      let place := Place.binding act (binderName x pt.pos)
      match s.kids.find? (·.prod == "ordinary_let_rhs"), s.kids.find? (·.prod == "propagate_let_rhs") with
      | some rhs, _ =>
        if ph == 1 then jump next
        else
          match expr? rhs with
          | some e =>
            match callOf prm src e, spawnOf prm src e, objectOf prm src e with
            | some (g, as), _, _ => callTo g as [place] (next.map resumePoint)
            | none, some (g, as), _ => startTo g as (some place) (next.map point)
            | none, none, some (op, as) => makeObject op as place (next.map resumePoint)
            | none, none, none =>
              match instanceOf? prm src pt.fn none e, instanceOf? prm src pt.fn (some "spawn") e with
              | some (t, as), _ => targetRow mk prm src act scope fuel t as place (next.map resumePoint)
              | none, some (t, as) => startTargetRow mk prm src act scope fuel t as (some place) (next.map point)
              | none, none => withExpr prm src act scope fuel e fun h =>
                .write place h (edge mk prm info f act pt.pos pt.phase [] next [] (savedOperandEnds info f pt.pos scope))
          | none => .outside "a binding with no expression"
      | none, some rhs =>
        let settle : Held → Row Q :=
          propagateCont (prm.outcome src)
            (fun x => .write place (.owned x) ((if pt.phase == 1 then jumpTaken else jump) next)) fun h => returnWith [h]
        if ph == 0 then
          match expr? rhs with
          | some e => evalThen e settle
          | none => .outside "a propagation with no expression"
        else resumed settle
      | none, none => .outside "a binding of no form"
  | "value_if", ph =>
    if ph == 0 then
      match expr? s with
      | some c => evalThen c branch
      | none => .outside "a conditional with no condition"
    else resumed branch
  | "set_stmt", ph =>
    let target := s.kids.find? (·.prod == "place")
    let store : Held → Row Q := fun h =>
      match target with
      | some p => withPlace prm src act scope fuel p fun q => assign q.place h fun rel =>
          edge mk prm info f act pt.pos pt.phase (if pt.phase == 1 then taken else []) next rel
      | none => .outside "an assignment with no target"
    match updateOf prm src s with
    | some u =>
      if ph == 0 then updateRow mk prm src act scope fuel u (next.map resumePoint) else jump next
    | none =>
      match targetUpdateOf? prm src pt.fn s with
      | some u =>
        if ph == 0 then targetUpdateRow mk prm src act scope fuel u (next.map resumePoint) else jump next
      | none =>
        if ph == 0 then
          match expr? s with
          | some e => evalThen e store
          | none => .outside "an assignment with no right side"
        else resumed store
  | "expr_stmt", 1 => jump next
  | "expr_stmt", 3 =>
    -- The call's results, held since its return, are released and their
    -- bindings leave scope with the edge [STOR-3, GRAM-13].
    match s.kids.head?.bind fun c => callOf prm src (.node "expr" [c]) with
    | some (g, _) =>
      match prm.discarded { pt with phase := 0 } g with
      | some walks =>
        let names := (List.range g.results.length).map fun i => hiddenName s!"result{i}" pt.pos
        if walks.length != names.length then .outside "a call statement's releases of another number of results"
        else edge mk prm info f act pt.pos pt.phase [] (next.map (stmtContinuation info f pt.pos))
          ((names.map (Place.binding act)).zip walks) names
      | none => .outside "a call statement's results with no release"
    | none => .outside "the results of no call"
  | "expr_stmt", 15 =>
    match s.kids.head?.bind fun c => objectOf prm src (.node "expr" [c]) with
    | some _ => .finish (.scopeExit [hiddenName "result" pt.pos] [(tmp, prm.handleWalk)] again)
    | none =>
      match s.kids.head?.bind fun c => instanceOf? prm src pt.fn none (.node "expr" [c]) with
      | some (t, _) => .finish (.scopeExit [hiddenName "result" pt.pos] [(tmp, t.release)] again)
      | none => .outside "a result of no call to release"
  | "expr_stmt", _ =>
    match s.kids with
    | c :: _ =>
      match callOf prm src (.node "expr" [c]), spawnOf prm src (.node "expr" [c]) with
      | some (g, as), _ =>
        match prm.discarded { pt with phase := 0 } g with
        | some _ =>
          callTo g as ((List.range g.results.length).map fun i => Place.binding act (hiddenName s!"result{i}" pt.pos))
            (next.map fun _ => mk { pt with phase := discardPhase } [])
        | none => callTo g as [] (next.map resumePoint)
      | none, some (g, as) => startTo g as none (next.map resumePoint)
      | none, none =>
        match objectOf prm src (.node "expr" [c]) with
        | some (op, as) => makeObject op as tmp (some (mk { pt with phase := 15 } []))
        | none =>
          match instanceOf? prm src pt.fn none (.node "expr" [c]), instanceOf? prm src pt.fn (some "spawn") (.node "expr" [c]) with
          | some (t, as), _ => targetRow mk prm src act scope fuel t as tmp (some (mk { pt with phase := 15 } []))
          | none, some (t, as) => startTargetRow mk prm src act scope fuel t as none (next.map resumePoint)
          | none, none => withExpr prm src act scope fuel (.node "expr" [c]) fun _ => jump next
    | [] => .outside "an expression statement with no call"
  | "return_stmt", ph =>
    let es := s.kids.filter (·.prod == "expr")
    if ph == 0 || ph == 16 then
      match es with
      | [e] =>
        match tailArgs prm src f e with
        | some as =>
          if (atomicAround f.body pt.pos).isSome then .outside whyTailInAtomic
          else if ph == 0 && startsWhole f.body then .finish (.join (mk { pt with phase := 16 } []))
          else tailRow mk prm src info pt act scope fuel f as
        | none => evalThen e fun h => returnWith [h]
      | _ => withExprs prm src act scope fuel es returnWith
    else if ph == 17 then
      -- Expression `i` has the type of declared result `i` [FN-1].
      takeHeld ((List.range es.length).map fun i => (listSlot act i, prm.copyResult f i)) returnWith
    else resumed fun h => returnWith [h]
  | "give_stmt", ph =>
    match enclosingInit f.body pt.pos, expr? s with
    | some (q, x), some e =>
      let place := Place.binding act (binderName x q)
      let target := followingWith f.body q
      if ph == 1 || ph == 13 then jump target
      else
        match callOf prm src e, objectOf prm src e with
        | some (g, as), _ => callTo g as [place] (target.map resumePoint)
        | none, some (op, as) => makeObject op as place (target.map resumePoint)
        | none, none =>
          match instanceOf? prm src pt.fn none e with
          | some (t, as) => targetRow mk prm src act scope fuel t as place (target.map resumePoint)
          | none => withExpr prm src act scope fuel e fun h => .write place h (jump target)
    | none, _ => .outside "a delivery outside a value initializer"
    | _, none => .outside "a delivery with no expression"
  | "if_stmt", ph =>
    if ph == 0 then
      match expr? s with
      | some c => evalThen c branch
      | none => .outside "a conditional with no condition"
    else resumed branch
  | "match_stmt", ph =>
    if ph == 0 then
      match expr? s with
      | some c => matchOn c
      | none => .outside "a match with no scrutinee"
    else resumed (dispatch none)
  | "loop_stmt", _ => jump (enterWith f.body pt.pos 0)
  | "for_stmt", ph =>
    let binder := Place.binding act (binderName ((bindsIn s 0).headD "") (pt.pos ++ [0]))
    let lower := Place.binding act (hiddenName "lower" pt.pos)
    let upper := Place.binding act (hiddenName "upper" pt.pos)
    let header : Q := mk { pt with phase := 2 } [.header pt.pos]
    if ph == 0 then
      match s.kids.find? (·.prod == "for_binding") with
      | some b =>
        match b.kids.filter (·.prod == "atom") with
        | [lo, hi] =>
          -- Both endpoints are evaluated before a value is written [GRAM-13].
          withAtom prm src act scope fuel lo fun l => withAtom prm src act scope fuel hi fun u =>
            match l, u with
            | .owned (.int 64 false _), .owned (.int 64 false _) =>
              .write lower l (.write upper u (.read lower fun b => .write binder b (.finish (.goto header))))
            | _, _ => .outside "a counted loop endpoint that is no u64"
        | _ => .outside "a counted loop without two endpoints"
      | none => .outside "a counted loop without a binding"
    else if ph == 2 then
      .read binder fun i => .read upper fun u =>
        match i, u with
        | .owned (.int 64 false iv), .owned (.int 64 false uv) =>
          choose [] (if iv < uv then 0 else 1)
        | _, _ => .outside "a counted loop binder that is no u64"
    else
      .read binder fun i =>
        match i with
        | .owned (.int 64 false iv) => assign binder (.owned (.int 64 false (iv + 1))) fun rel =>
          .finish (match rel with
            | [] => .goto header
            | _ => .scopeExit [] rel header)
        | _ => .outside "a counted loop binder that is no u64"
  | "break_stmt", _ =>
    match enclosingLoop f.body pt.pos (labelOf s.kids) with
    | some q => jump (followingWith f.body q)
    | none => .outside "a break outside its loop"
  | "continue_stmt", _ =>
    match enclosingLoop f.body pt.pos (labelOf s.kids) with
    | some q =>
      if (stmtAt f.body q).map (·.stmt.prod) == some "for_stmt" then jump (some ((q, 3), []))
      else jump (enterWith f.body q 0)
    | none => .outside "a continue outside its loop"
  | "invariant_stmt", _ => jump next
  | "atomic_stmt", _ =>
    -- The statement reads its handles in the order written, binds for each a
    -- reference to the whole state of the object it names, and begins on its
    -- target with the others beside it; its guard is the test at its point,
    -- read through those bindings [SHARE-2, SHARE-3].
    let targets := atomicTargets s
    match atomicChoice prm src pt targets.length, enterWith f.body pt.pos 0 with
    | .error why, _ => .outside why
    | .ok _, none => .outside "an atomic statement whose block goes nowhere"
    | .ok (k, readOnly), some entry =>
      withHandles prm src act scope fuel (targets.map (·.2)) fun os =>
        match os[k]? with
        | some o =>
          writeAll ((targets.zip os).map fun t =>
              (Place.binding act (binderName t.1.1 (pt.pos ++ [0])), .ref ⟨.state t.2, []⟩))
            (.finish (.atomicBegin o { atomicHeader prm src pt act pi readOnly with beside := os.eraseIdx k }
              (point entry)))
        | none => .outside "an atomic statement that names no handle"
  | _, _ => .outside "no row at this point"

/-- Evaluate each held atom and write its value to the binding that holds
it, in order, then go on. -/
def holdAll {Q : Type} (prm : RowParams) (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat)
    (pos : SPos) : List (String × Tree) → Row Q → Row Q
  | [], next => next
  | (x, a) :: rest, next => withAtom prm src act scope fuel a fun v =>
      .write (Place.binding act (binderName x pos)) v (holdAll prm src act scope fuel pos rest next)

/-- The first row of a statement that moves a part: its operands' values,
then the release of what is left of the bindings it ends [WIN-3]. -/
def holdRow {Q : Type} (mk : SourcePt → List Passed → Q) (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (pi : PosInfo) (m : PartMove) (second : Nat := afterPartMove) : Row Q :=
  match prm.remaining pt act m.ended with
  | none => .outside "what is left of a binding a part moves out of waits for part L4"
  | some rest => holdAll prm src act pi.scope pi.fuel pt.pos m.held
      (.finish (.scopeExit [] rest (mk { pt with phase := second } [])))

/-- A staged list remains a list during collection and return cleanup. -/
def stagedList? (prm : RowParams) (src : Source) (caller : String) (s : Tree) : Option (List Tree) :=
  if s.prod == "return_stmt" then
    let es := s.kids.filter (·.prod == "expr")
    if 2 ≤ es.length && es.any (fun e => callsFunction prm src caller e || (objectOf prm src e).isSome) then
      some es
    else none
  else none

/-- Phase zero starts item zero. Later items start at 20 + 2 * i.
An odd phase after the start retrieves the operands saved by that item. -/
def listStage? (prm : RowParams) (src : Source) (caller : String) (s : Tree) (ph : Nat) : Option (List Tree × Nat × Bool) :=
  (stagedList? prm src caller s).bind fun es =>
    if ph = 0 then some (es, 0, false)
    else if 20 ≤ ph then some (es, (ph - 20) / 2, (ph - 20) % 2 == 1)
    else none

/-- Inverting a stage identifies both its source expressions and its phase. -/
theorem listStage_eq (prm : RowParams) (src : Source) (caller : String) (s : Tree) (ph : Nat) :
    listStage? prm src caller s ph =
    if s.prod == "return_stmt" then
      let es := s.kids.filter (·.prod == "expr")
      if 2 ≤ es.length && es.any (fun e => callsFunction prm src caller e || (objectOf prm src e).isSome) then
        if ph = 0 then some (es, 0, false)
        else if 20 ≤ ph then some (es, (ph - 20) / 2, (ph - 20) % 2 == 1)
        else none
      else none
    else none := by
  unfold listStage? stagedList?
  split
  · dsimp only
    split <;> rfl
  · rfl

/-- A staged list has no whole-statement rewrite, even at collection. -/
def statementMove? (prm : RowParams) (src : Source) (caller : String) (scope : List (String × String))
    (s : Tree) : Option PartMove :=
  if (stagedList? prm src caller s).isSome then none else partMove? scope s

theorem statementMove_none {scope : List (String × String)} {s : Tree}
    (h : partMove? scope s = none) (prm : RowParams) (src : Source) (caller : String) :
    statementMove? prm src caller scope s = none := by
  simp [statementMove?, h]

theorem statementMove_some {prm : RowParams} {src : Source} {caller : String}
    {scope : List (String × String)} {s : Tree} {m : PartMove}
    (h : statementMove? prm src caller scope s = some m) : partMove? scope s = some m := by
  unfold statementMove? at h
  split at h
  · cases h
  · exact h

theorem statementMove_at_zero {prm : RowParams} {src : Source} {caller : String}
    {s : Tree} {ph : Nat} (first : ph = 0) (inactive : listStage? prm src caller s ph = none)
    (scope : List (String × String)) : statementMove? prm src caller scope s = partMove? scope s := by
  cases staged : stagedList? prm src caller s with
  | none => simp [statementMove?, staged]
  | some es => simp [listStage?, first, staged] at inactive

/-- The original operand names remain local to the rewrite. Only their
bindings in the activation include the result ordinal. -/
def listedKey (i : Nat) (x : String) : String := binderName x [i]

structure ListedItem where
  index : Nat
  expr : Tree
  move? : Option PartMove

def listedItem (scope : List (String × String)) (i : Nat) (e : Tree) : ListedItem :=
  ⟨i, e, partMove? scope (.node "return_stmt" [e])⟩

def ListedItem.resume (item : ListedItem) : Nat := 20 + 2 * item.index + 1

def ListedItem.produces (item : ListedItem) : Nat :=
  if item.move?.isSome then item.resume else if item.index = 0 then 0 else 20 + 2 * item.index

def ListedItem.evaluated (item : ListedItem) (m : PartMove) : Tree :=
  (rowExprs m.stmt).headD item.expr

/-- The saving row uses the qualified names. The consuming row and
`PartMove.written` still read the original, locally numbered rewrite. -/
def PartMove.saved (m : PartMove) (index : Option Nat) : PartMove :=
  let held := match index with
    | none => m.held
    | some i => m.held.map fun (x, a) => (listedKey i x, a)
  { m with held }

def ListedItem.saving (item : ListedItem) (m : PartMove) : PartMove := m.saved (some item.index)

theorem PartMove.saved_atoms (m : PartMove) (index : Option Nat) :
    (m.saved index).held.map Prod.snd = m.held.map Prod.snd := by
  cases index with
  | none => rfl
  | some i => simp only [saved, List.map_map] <;> rfl

theorem PartMove.saved_mem {m : PartMove} (index : Option Nat) {x : String × Tree} (hx : x ∈ m.held) :
    ∃ y ∈ (m.saved index).held, y.2 = x.2 := by
  suffices h : x.2 ∈ (m.saved index).held.map Prod.snd from List.mem_map.mp h
  rw [saved_atoms]
  exact List.mem_map.mpr ⟨x, hx, rfl⟩

theorem PartMove.original_mem {m : PartMove} {index : Option Nat} {y : String × Tree}
    (hy : y ∈ (m.saved index).held) : ∃ x ∈ m.held, x.2 = y.2 := by
  suffices h : y.2 ∈ m.held.map Prod.snd from List.mem_map.mp h
  rw [← saved_atoms m index]
  exact List.mem_map.mpr ⟨y, hy, rfl⟩

def ListedItem.names (item : ListedItem) (pos : SPos) (m : PartMove) : List (String × String) :=
  m.held.map fun (x, _) => (x, binderName (listedKey item.index x) pos)

/-- The phase after expression `i` of a result list of `n`: the next
expression's, or the return of them all. -/
def afterListed (n i : Nat) : Nat := if i + 1 < n then 20 + 2 * (i + 1) else 17

/-- One expression of a result list that holds a call or makes a handle
[GRAM-13]: its value goes to its own hidden slot, written by the row or by the
callee's return, and the next expression follows, after the last the return of
them all. An expression that moves a part first ends the part's owner, as a
statement does, so what an earlier expression reads is still there when it
reads it [WIN-3]. -/
def listRow {Q : Type} (mk : SourcePt → List Passed → Q) (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (pi : PosInfo) (es : List Tree) (i : Nat) (second : Bool) : Row Q :=
  match es[i]? with
  | none => .outside "a result list's stage past its expressions"
  | some e =>
    let next : Q := mk { pt with phase := afterListed es.length i } []
    let value : List (String × String) → Tree → Row Q := fun scope e =>
      match callOf prm src e with
      | some (g, as) => callRow mk prm src act scope pi.fuel g as [listSlot act i] (some next)
      | none =>
        match instanceOf? prm src pt.fn none e with
        | some (t, as) => targetRow mk prm src act scope pi.fuel t as (listSlot act i) (some next)
        | none =>
          match objectOf prm src e with
          | some (op, [a]) => withAtom prm src act scope pi.fuel a fun h => op.apply h (listSlot act i) next
          | some _ => .outside "an object's creation or share with other than one argument"
          | none => withExpr prm src act scope pi.fuel e fun h => .write (listSlot act i) h (.finish (.goto next))
    let item := listedItem pi.scope i e
    match item.move? with
    | none => value pi.scope e
    | some m =>
      if second then value (item.names pt.pos m ++ pi.scope) (item.evaluated m)
      else holdRow mk prm src pt act pi (item.saving m) item.resume

/-- The function name of the points that stand for supplied entries. No
source declares it, since a function's name is an IDENT. -/
def suppliedFn := "%supplied"

/-- Whether a point stands in a function of the source. A point of a
definition the build supplies does not (`suppliedFn`). -/
def Source.has (src : Source) (pt : SourcePt) : Prop := (src.fn? pt.fn).isSome = true

instance (src : Source) (pt : SourcePt) : Decidable (src.has pt) := inferInstanceAs (Decidable (_ = _))

/-- The reason at the entry of a supplied definition in a code that links
none: `LinkedCode` enters the definition instead. -/
def whyUnlinked : String := "a supplied definition the code does not link"

def noFunctionText (fn : String) : String := s!"no function {fn}"

/-- The row at an ordinary source point [GRAM-13]. A member entry first needs
its site to select the saved caller and redirect the successor. A statement
that moves a part out of a binding takes the row that ends the binding and
goes on at `afterPartMove` with its own phase-0 row, over the values that row
holds [WIN-3]. A return whose result list holds a call or makes a handle takes
a stage for each expression (`listRow`). -/
def sourceRowWith {Q : Type} (mk : SourcePt → List Passed → Q) (prm : RowParams) (src : Source) (info : PosLookup)
    (pt : SourcePt) (act : ActId) : Row Q :=
  match pt.caller, src.fn? pt.fn with
  | some _, _ => .outside "a member entry without its site"
  | none, none => .outside (if pt.fn = suppliedFn then whyUnlinked else noFunctionText pt.fn)
  | none, some f =>
    match info f pt.pos with
    | none => .outside whyNormalExit
    | some pi =>
      match listStage? prm src pt.fn pi.stmt pt.phase with
      | some (es, i, second) => listRow mk prm src pt act pi es i second
      | none =>
        match statementMove? prm src pt.fn pi.scope pi.stmt with
        | none => stmtRow mk prm src info pt act f pi
        | some m =>
          if pt.phase = 0 then holdRow mk prm src pt act pi m
          else
            stmtRow mk prm src info { pt with phase := if pt.phase = afterPartMove then 0 else pt.phase } act f
              { pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope }

/-- The row at a point of a source's code, for an activation, with plain
points. -/
def sourceRowOf (prm : RowParams) (src : Source) (info : PosLookup) (pt : SourcePt) (act : ActId) : Row SourcePt :=
  sourceRowWith (fun q _ => q) prm src info pt act

/-- The first point of a source's code: its entry's. -/
def Source.entryPt (src : Source) : SourcePt :=
  match src.fn? "main" with
  | some f => entryOf f
  | none => { fn := "main", pos := [] }

/-- A source's code under the parameters the later parts give, with the
position data its steps look up. -/
structure SourceCode where
  source : Source
  params : RowParams
  memo : Memo := Memo.of source

instance : Code SourceCode SourcePt where
  entry c := c.source.entryPt
  rowAt c pt act := sourceRowOf c.params c.source c.memo.info pt act

/-- A source's code that reads each statement position's data off the
derivation tree (`posInfo`), with no memo: the same rows as `SourceCode`'s,
in a form the kernel evaluates, which a statement about one program names. -/
structure SourceCodeK where
  source : Source
  params : RowParams

instance : Code SourceCodeK SourcePt where
  entry c := c.source.entryPt
  rowAt c pt act := sourceRowOf c.params c.source posInfo pt act

end Kernel

namespace Kernel

namespace FormsProof

variable {fn : SourceFn} {pt : SourcePt} {s0 : Tree}

/-- What a position's data are of the statement there. -/
theorem position_info (stands : stmtAt fn.body pt.pos = some s0) :
    ∃ pi, posInfo fn pt.pos = some pi ∧ pi.stmt = s0.stmt ∧ pi.scope = scopeAt fn pt.pos ∧
      pi.fuel = s0.stmt.tokens.length * 4 + 8 ∧ pi.next = followingWith fn.body pt.pos := by
  cases known : posInfo fn pt.pos with
  | none =>
    unfold posInfo at known
    rw [stands] at known
    cases known
  | some pi =>
    unfold posInfo at known
    rw [stands] at known
    have known := Option.some.inj known
    subst known
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

end FormsProof

end Kernel
