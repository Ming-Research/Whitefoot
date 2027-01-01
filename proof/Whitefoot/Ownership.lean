module

public import Whitefoot.Places

/-!
# A body's ownership events and the judgments of liveness (OWN-1, OWN-16, OWN-17, OWN-13, OWN-11, LIV-1, PROV-6, PROV-7, WIN-3, WIN-4)

A function body, as chapter 7 reads it, is FN-11's conservative structural
graph: nodes in source order, forward edges to later nodes and each loop's
backedge to its head, each node holding the events of GRAM-13's construct
cells that chapter 7 judges, written over the body's written places. Part L2
gives the cells and L6 the graph; here they are the input, `Body`.

This file holds the judgments one event asks of liveness and of the type
property table; `References.lean` resolves places through reference
variables, carries their validity, and runs the judgments over a body.
-/

@[expose] public section


namespace Kernel

/-- How a binding holds: an own-mode binding holds a value; a reference
variable holds a path [REF-1]. -/
inductive BindMode where
  | own
  | ref
  deriving DecidableEq, Repr

/-- How a use of an owned place is spelled: bare, or as a consumption with
`move` [OWN-16]. -/
inductive Spell where
  | bare
  | move
  deriving DecidableEq, Repr

/-- An operand that gives an owned value: a literal temporary, or a use of a
written place. -/
inductive Leaf (Ty : Type) where
  | lit (v : Owned)
  | use (p : RPlace Ty) (sp : Spell)

/-- What a node computes and binds or stores: an operand, an aggregate
built from operands, with its tag and whether it is an allocation of the
heap, or an operation chapter 7 does not model, with its result type and
the operands it reads, whose value the code supplies. -/
inductive Src (Ty : Type) where
  | leaf (l : Leaf Ty)
  | agg (heap : Bool) (tag : Nat) (parts : List (Leaf Ty))
  | op (t : Ty) (operands : List (Leaf Ty))

/-- A call's argument: an owned operand, or a reference: a bare reference
variable, written with its referent step, passes that reference, and any
other written place forms one there [REF-1]. -/
inductive Arg (Ty : Type) where
  | own (l : Leaf Ty)
  | ref (p : RPlace Ty)

/-- What an atomic statement's begin has besides its target: the places its
guard reads, and the bindings of the states beside the target with the places
of their handles, `before` of them written before the target [SHARE-2]. -/
structure AtomicHead (Ty : Type) where
  guard : List (RPlace Ty) := []
  beside : List (String × RPlace Ty) := []
  before : Nat := 0
  /-- Bindings of settling states opened outside the declaring module.
  Keep their names separate from the machine's choice of a target. -/
  externalSettling : List String := []

/-- Every binding of a statement with its handle's place, in written order. -/
def AtomicHead.named {Ty : Type} (g : AtomicHead Ty) (x : String) (h : RPlace Ty) : List (String × RPlace Ty) :=
  g.beside.take g.before ++ (x, h) :: g.beside.drop g.before

-- spec WIN-2 0df6d2cbf794f1ef
/-- One event of a node, as chapter 7 judges it.

- `init x s`: an own-mode binding of the enclosing scope is initialized.
- `assign p s`: `set p = s`; the right-hand side is evaluated first [SET-1].
- `update p f args writes`: the atomic in-place update `set p = f(move p,
  …)` [OP-12], a call of function `f` whose first argument is `p`'s value and
  whose result is committed to `p`; `args` are its other arguments and
  `writes` its effect row's written paths with the actual paths substituted,
  as a call's. The first argument carries the spelling `p`'s class gives
  [OWN-16]: it reads `p` when its type has copy and consumes it otherwise.
  Whether the update is admitted, `f` returning `p`'s type with no failure
  exit and writing, moving out of and freeing no prefix of `p`, is [OP-12]'s
  judgment, part L5.
- `swap p q`: the exchange of two places [OP-11].
- `read p`: a read that takes no owned value, as of a measure or a tested
  Bool.
- `formRef r p`: `r` is bound or rebound to a reference formed to `p`.
- `formRange r b lo hi`: `r` is bound to the range reference `&b[lo..hi]`.
- `formEntries r m ks i`: `r` is bound to `&m[ks]`, with the ordered
  keys captured at symbol `i` and the selecting set retained for validity.
- `test p v`: the selection on the enum at `p` tests for variant `v`; the
  node's first successor takes it, the second does not.
- `selectRef p v bs`: an arm of a selection through a reference; each binder
  becomes a reference to its payload field.
- `select l v bs cov`: an arm of an own-place selection on variant `v`; each
  binder takes its payload field, and `cov` lists the fields its final `..`
  covers [OWN-13].
- `destructure l bs cov`: a struct destructuring with the same shape.
- `call f args writes dests tail`: a call of function `f`; `writes` are its
  effect row's written paths with the actual paths substituted [EFF-5], which
  may name a window's parts as a built-in operation's row does; `dests` are
  the bindings that take its results, one for each in order, or none [FN-1];
  `tail` marks a guaranteed self-tail transfer [FN-10], which the scope exit
  after it completes: the activation ends there and its node has no successor.
- `ret ss r`: a return of a value for each result, in order [FN-1], or of a
  reference `r` [REF-3].
- `storeRef r into`: a reference stored into an aggregate [REF-3].
- `pop b x`: a window operation that removes the last element of `b` into
  `x` [OP-10].
- `share x s t`: an object is created, of the kind the type of `x` names, a
  shared object, a frozen one or a one-word cell, with content of type `t`,
  holding `s`, its handle bound to `x` [EXEC-2, SHARE-1, PRE-1].
- `scopeExit scopes`: the bindings of `scopes` leave scope, innermost scope
  first, each listed in declaration order.
- `branch p`: the node's first successor when the Bool at `p` is true.
- `start f args dest`: a starting call of function `f` starts a strand that
  executes the call, each argument an owned operand moved or copied into it
  [WAIT-3]; `dest` is the binding of a binding statement, which holds the
  call's result from its join on.
- `join`: the activation joins every strand it started by a whole statement,
  as it leaves [WAIT-3].
- `joinOne x`: the activation joins the strand whose result goes to the
  binding `x`, where [WAIT-3] places that join; `x` holds the result from here
  on.
- `input x t`: `x` is bound to a value of type `t` that is an input of the
  execution and no host call's outcome [EXEC-7]. The step's control writes it,
  after the row.
- `handle x h`: `x` is bound to a further handle to the object the handle at
  `h` names, a share of the object [EXEC-2].
- `close x y`: the shared handle the binding `y` holds is closed, and `x`, a
  binding of the option of the object's state type, is bound to the close's
  result [EXEC-2, PRE-1]. The row writes `x` the result of a close that is not
  the last end of a handle, and the control consumes `y`.
- `atomicBegin x h g`: an atomic statement begins on the object the handle at
  `h` names, its target, and on those `g` lists beside it: it reads each
  handle once, in written order, and binds each name `y` to a reference to
  its object's whole state, the path `⟨.state y, []⟩` [SHARE-2]; `g.guard`
  are the places its guard reads, through these bindings [SHARE-3].
- `atomicEnd x`: the atomic statement whose target's binding is `x`
  completes, ending its exclusive access to its states [SHARE-3]; its
  bindings leave scope at the scope exit that follows it.
- `decide h claim`: the handle at `h` is read and the word of the one-word cell
  it names is read once, or, with `claim`, claimed: read and, where the claim
  wins, written, as one shared effect [SHARE-3]. The word is a root of its own
  that no path reaches [EXEC-2], so the event forms no reference. -/
inductive Ev (Ty : Type) where
  | init (x : String) (s : Src Ty)
  | assign (p : RPlace Ty) (s : Src Ty)
  | update (p : RPlace Ty) (f : Nat) (args : List (Arg Ty)) (writes : List (RPlace Ty))
  | swap (p q : RPlace Ty)
  | read (p : RPlace Ty)
  /-- Copy the named holder before launch, without using its referent. -/
  | prepareRef (x : String)
  | formRef (r : String) (p : RPlace Ty)
  | formRange (r : String) (base : RPlace Ty) (lo hi : Sym)
  | formEntries (r : String) (map keys : RPlace Ty) (i : Sym)
  | test (p : RPlace Ty) (v : Nat)
  | selectRef (p : RPlace Ty) (v : Nat) (binders : List (String × Nat))
  | select (l : Leaf Ty) (v : Nat) (binders : List (String × Nat)) (covered : List Nat)
  | destructure (l : Leaf Ty) (binders : List (String × Nat)) (covered : List Nat)
  | call (f : Nat) (args : List (Arg Ty)) (writes : List (RPlace Ty)) (dests : List String)
      (tail : Bool)
  | ret (ss : List (Src Ty)) (r : Option (RPlace Ty))
  | storeRef (r : String) (into : RPlace Ty)
  | pop (base : RPlace Ty) (x : String)
  | share (x : String) (s : Src Ty) (t : Ty)
  | scopeExit (scopes : List (List String))
  | branch (p : RPlace Ty)
  | start (f : Nat) (args : List (Leaf Ty)) (dest : Option String)
  | join
  | joinOne (x : String)
  | input (x : String) (t : Ty)
  | handle (x : String) (h : RPlace Ty)
  | close (x y : String)
  | atomicBegin (x : String) (h : RPlace Ty) (g : AtomicHead Ty)
  | atomicEnd (x : String)
  | decide (h : RPlace Ty) (claim : Bool)

/-- A place that a relation written in the body reads [REL-3], or a step of a
local invariant's certificate or of a loop's separation certificate [PRF-1,
PAR-3], and where in its node the relation or the step is judged. A read of a binding is written
`⟨.binding x, []⟩`, and one through a reference variable `⟨.binding r, [.deref]⟩`
with the steps that name its keys.

The relation stands after the node's first `after` events. Where the next is a
scope exit, it stands after the ends of the innermost `left` of that exit's
scopes: an edge that leaves several blocks passes the invariants at the end of
each before it leaves that block. -/
structure ClauseRead (Ty : Type) where
  place : RPlace Ty
  after : Nat := 0
  left : Nat := 0

/-- A node of the structural graph: its events, its forward successors, the
loop head its backedge returns to, if any, at a counted loop's head the
counted binder, and what the loop's invariants and the local invariants judged
at the node read, the steps of a local invariant's certificate included, and
at a counted loop's head the steps of its separation certificate. A read of a relation is no event: it does nothing when the
program runs. The reads leave out what is no binding of the body's own (a
named constant, a clause's bound variable) and the loop's counted binder. An
entry's and a return's clauses read what a caller passed, whatever the body
binds the parameter to since [MSR-3], and are no reads of the body. -/
structure Node (Ty : Type) where
  evs : List (Ev Ty) := []
  succ : List Nat := []
  back : Option Nat := none
  counted : Option String := none
  reads : List (ClauseRead Ty) := []

/-- What an entry of an effect row declares of its path [EFF-1]. -/
inductive RowCat where
  | reads
  | writes
  deriving DecidableEq, Repr

/-- A step of an effect row's path that this part keeps: a field, a payload
field or a descriptor word. A position a call's substitution keeps rests on a
requirement [EFF-5], which this part does not model, so a row's path is cut
before a subscript, a range or a window's part, which widens it to the place
before, as EFF-5 widens a position it does not keep. -/
inductive RowStep where
  | field (i : Nat)
  | payload (variant i : Nat)
  | measure (m : Nat)
  deriving DecidableEq, Repr

/-- The path of an effect row's entry: a reference parameter's target and
the steps below it. -/
structure RowPath where
  param : String
  steps : List RowStep := []
  deriving DecidableEq, Repr

/-- An entry of a function's effect row: `reads` or `writes` of a path. -/
structure RowEntry where
  cat : RowCat
  path : RowPath
  deriving DecidableEq, Repr

/-- A host function as its caller sees it beside its signature: its qualified
name in its host module [HOST-3], and whether a call of it waits [WAIT-2]. -/
structure HostSig where
  name : String
  waits : Bool
  deriving DecidableEq, Repr

/-- A function body: its parameters and its other bindings with their types
and modes (a reference variable's type is its referent's), the named
constants it reads, the binding each captured symbol is read from at its
formation, the operand of each composite offset and the place each capture reads
(`capturedFrom`), its nodes, node 0 its entry, and its signature's result types, in order
[FN-1], and effect row [EFF-1], facts of the signature its callers read. -/
structure Body (Ty : Type) where
  params : List (String × Ty × BindMode) := []
  locals : List (String × Ty × BindMode) := []
  consts : List (String × Ty) := []
  syms : List (Sym × String) := []
  /-- The place the source reads for each captured symbol, a key set's too, or none for a
  literal's or a constant's, which reads no place. Where an earlier row of the statement holds
  the value [WIN-3], `offsets` and `syms` name the binding that holds it and this the place that
  row read. It lists every captured symbol, so one it does not list is a missing entry and no
  literal. -/
  capturedFrom : List (Sym × Option (RPlace Ty)) := []
  /-- Each composite offset names its operand at the capture's index. Simple
  captures leave an empty slot and may name a binding in `syms`. -/
  offsets : Array (Option (RPlace Ty × Spell)) := #[]
  nodes : List (Node Ty) := []
  results : List Ty := []
  row : List RowEntry := []
  /-- The nodes whose call applies a window row itself [OP-17] and not a
  function, a row that has no event of its own as an end take has (`Ev.pop`):
  a removal at an index or a clearing. A split is not listed: it keeps a
  reference on the terms a function's call does [OP-10]. The lowering lists
  them, since a row's written paths are those of a function that declares the
  same row. -/
  rowCalls : List Nat := []
  /-- The host function whose signature this is, if it is one's: a host module
  has no implementation record, so the body has no node (`hostsFormed`). -/
  host : Option HostSig := none

/-- A loop identity denotes a retained value, never a new evaluation. -/
def Body.offset? {Ty : Type} (b : Body Ty) : Sym → Option (RPlace Ty × Spell)
  | .at n => b.offsets[n]?.join
  | .header .. => none

/-- Simple captures have unique identifiers, including sparse ones.
Children precede the containing selector, excluding cycles even in
unreachable nodes. -/
def Body.offsetsFormed {Ty : Type} (b : Body Ty) : Bool :=
  decide (b.syms.map Prod.fst).Nodup && (List.range b.offsets.size).all fun n =>
    (b.offset? (.at n)).all fun (p, _) =>
      !(b.syms.any (·.1 == .at n)) &&
      (p.steps.flatMap StepR.syms).all fun
        | .at m => m < n
        | .header .. => false

/-- Interpret a written occurrence with the same interpretation available
for each earlier child. The value for a malformed edge is immaterial to
accepted bodies (`Body.offsetsFormed`). -/
def Body.foldOffset {Ty α : Type} (b : Body Ty) (simple : Sym → α)
    (operand : RPlace Ty → Spell → (Sym → α) → α) (i : Sym) : α :=
  match i with
  | .header .. => simple i
  | .at n =>
    match b.offset? (.at n) with
    | none => simple (.at n)
    | some (p, sp) => operand p sp fun
      | .at m => if _h : m < n then b.foldOffset simple operand (.at m) else simple (.at m)
      | j => simple j
termination_by match i with | .at n => n | _ => 0
decreasing_by simp_all

/-- A program: its functions, function 0 the entry. -/
abbrev OwnProgram (Ty : Type) := List (Body Ty)

/-- A source rejection: the rule that forms it, the node it is at, and its
payload. -/
structure OwnRejection where
  rule : String
  node : Nat
  payload : String
  deriving DecidableEq, Repr

/-- A selected target and a key-set place whose write ends that selection.
Pair the two before joining alternatives. A selector confers no access to
the set through the reference. -/
structure SelectionDep (Ty : Type) where
  target : Loc Ty
  selector : Loc Ty
  deriving DecidableEq, Repr

/-- A reference variable the analysis follows: the path set it may name
[REF-1], and the event that ended the validity of some member, if any
[REF-2]. -/
structure Holder (Ty : Type) where
  name : String
  targets : List (Loc Ty)
  invalid : Option String := none
  dependencies : List (SelectionDep Ty) := []
  /-- Every incoming binding captured a range of elements. -/
  capturedRange : Bool := false
  /-- Every way here has bound the variable, whether or not the reference is
  still valid. A variable of which this fails may hold no value. -/
  bound : Bool := true
  deriving DecidableEq, Repr

/-- The binding occurrence a row reads through, with the steps it adds. -/
structure BoundCapture (Ty : Type) where
  holder : String
  generation : Nat
  suffix : List (StepR Ty)
  deriving DecidableEq, Repr

/-- The resolved locations and proof subjects of one exchange operand. -/
structure BoundOperand (Ty : Type) where
  subjects : List (Loc Ty × RPlace Ty)
  capture : Option (BoundCapture Ty)
  deriving DecidableEq, Repr

/-- The source of a captured length and the number of row writes before it
was captured. An entry capture reads its holder at entry, before row writes. -/
structure CapturedLength (Ty : Type) where
  operand : BoundOperand Ty
  writeCount : Nat
  deriving DecidableEq, Repr

/-- The subjects an in-row binding records for later proof queries. -/
structure RefSubjects (Ty : Type) where
  places : List (Loc Ty × RPlace Ty) := []
  lengthOrigin : Option (CapturedLength Ty) := none
  deriving DecidableEq, Repr

/-- A write that can change a length, or an exchange that carries the
values and their lengths to the other targets. -/
inductive BoundWrite (Ty : Type) where
  | write (targets : List (Loc Ty))
  | exchange (left right : BoundOperand Ty)
  deriving DecidableEq, Repr

/-- The state at a program point: the own-mode bindings in scope in
declaration order, those that are live [OWN-17], and the reference variables
in scope. -/
structure AState (Ty : Type) where
  scope : List String := []
  live : List String := []
  holders : List (Holder Ty) := []
  /-- Reference bindings made in this node, newest first. Each keeps its
  entry-relative proof subjects and advances that holder's generation. -/
  refSubjects : List (String × RefSubjects Ty) := []
  /-- The writes since the node's entry, newest first. -/
  boundWrites : List (BoundWrite Ty) := []
  deriving DecidableEq, Repr

/-- What a judgment reads: the type property table's cells, the state's
derivation at each node, the body, the node judged and the counted binders
of the loops around it. -/
structure Ctx (Ty : Type) where
  tc : TypeCells Ty
  pr : Nat → Query Ty → Bool
  body : Body Ty
  node : Nat
  /-- The counted binders of the loops whose body holds the node. -/
  counted : List String := []

variable {Ty : Type} [DecidableEq Ty]

/-- A binding's type and mode. -/
def Body.decl? (b : Body Ty) (x : String) : Option (Ty × BindMode) :=
  ((b.params ++ b.locals).find? (·.1 == x)).map (·.2)

/-- Whether a name is a reference variable of the body. -/
def Body.isRef (b : Body Ty) (x : String) : Bool :=
  (b.decl? x).map (·.2) == some .ref

/-- A read of the reference binding itself, before any referent step. -/
def Ev.preparedName : Ev Ty → Option String
  | .prepareRef x => some x
  | _ => none

omit [DecidableEq Ty] in
theorem Ev.prepareRef_of_name {e : Ev Ty} (named : e.preparedName.isSome = true) : ∃ x, e = .prepareRef x := by
  cases e with
  | prepareRef x => exact ⟨x, rfl⟩
  | _ => simp [Ev.preparedName] at named

/-- A node that prepares no reference. -/
def Node.Ordinary (node : Node Ty) : Prop :=
  ∀ e ∈ node.evs, e.preparedName = none

/-- A node that prepares references does nothing else: every event copies a
reference variable, or none does [PAR-1]. -/
def preparationsAlone (events : List (Ev Ty)) : Bool :=
  events.all (fun e => e.preparedName.isNone) || events.all fun e => e.preparedName.isSome

/-- Compare the entire node before attempting the first access. A normal
evaluation may resolve a holder but cannot contain a preparation event. -/
def Body.matchesPreparation (b : Body Ty) (expected : Option (List String)) (events : List (Ev Ty)) : Bool :=
  match expected with
  | none => events.all fun e => e.preparedName.isNone
  | some names => names.all b.isRef && events.map Ev.preparedName == names.map some

/-- Whether a name is an own-mode binding of the body. -/
def Body.isOwn (b : Body Ty) (x : String) : Bool :=
  (b.decl? x).map (·.2) == some .own

/-- The resolved step a row's step is. -/
def RowStep.toStepR : RowStep → StepR Ty
  | .field i => .field i
  | .payload v i => .payload v i
  | .measure m => .measure m

/-- The part of a value a row's step selects in the machine. -/
def RowStep.part : RowStep → Nat
  | .field i => i
  | .payload _ i => i
  | .measure m => m

/-- The resolved place a row's path names, rooted at its parameter's target. -/
def RowPath.place (e : RowPath) : RPlace Ty := ⟨.refParam e.param, e.steps.map RowStep.toStepR⟩

/-- The machine path below a parameter's target that a row's path selects. -/
def RowPath.below (e : RowPath) : List Nat := e.steps.map RowStep.part

/-- The written place a row's path names at a call whose argument for its
parameter is `p`: `p`, extended by the path's steps [EFF-5]. -/
def RowPath.subst (e : RowPath) (p : RPlace Ty) : RPlace Ty := p.extend (e.steps.map RowStep.toStepR)

/-- Whether the body's effect row has an entry for reference parameter `x`,
which then may reach the storage `x` names: the body reads or writes it,
directly or through a call [EFF-1]. -/
def Body.inRow (b : Body Ty) (x : String) : Bool := b.row.any (·.path.param == x)

/-- The names a call binds in the callee's activation: its parameters, then,
for each reference parameter, the binding that keeps the reference it was
passed (`entryName`). -/
def Body.boundNames (b : Body Ty) : List String :=
  b.params.map (·.1) ++ (b.params.filter (·.2.2 == .ref)).map fun p => entryName p.1

/-- The type of a written place: its root's declared type, through its
steps. No written place is rooted at an object's state, which a source reaches
only through its atomic statement's binding, a reference variable declared
with the state's type [SHARE-2] (`Body.atomicsFormed`). -/
def Body.placeTy (b : Body Ty) (tc : TypeCells Ty) (p : RPlace Ty) : Option Ty :=
  let root : Option Ty :=
    match p.root with
    | .binding x => (b.decl? x).map (·.1)
    | .refParam x => (b.decl? x).map (·.1)
    | .constant c => (b.consts.find? (·.1 == c)).map (·.2)
    | .state _ => none
  root.bind fun t => stepsTy tc t p.steps

/-- The derivation at the node judged. -/
def Ctx.proves (c : Ctx Ty) : Query Ty → Bool := c.pr c.node

/-- The derivation in the state the node's step leaves: at its first
successor, or at the loop head its backedge returns to. A fact it proves
holds on every edge into that node, this one included. -/
def Ctx.after (c : Ctx Ty) : Query Ty → Bool :=
  match c.body.nodes[c.node]? with
  | some n => c.pr ((n.succ.head?).getD (n.back.getD c.node))
  | none => c.proves

/-- A rejection at the node judged. -/
def Ctx.reject (c : Ctx Ty) (rule payload : String) : OwnRejection := ⟨rule, c.node, payload⟩

-- spec OWN-1 bc9dcaa5724e5e5a
-- spec OWN-1 d24a69bbd5f63987
/-- The own-mode binding a written place is rooted in, reached with no
referent step; `none` for a place reached through a reference, a constant or
an object's state. Only such a place has an owner a consumption can end, so
each value has one owner and is consumed only through it. -/
def ownRoot (c : Ctx Ty) (p : RPlace Ty) : Option String :=
  match p.root with
  | .binding x => if c.body.isOwn x && !p.steps.contains .deref then some x else none
  | _ => none

/-- The written place's whole binding. -/
def wholeOf (x : String) : RPlace Ty := ⟨.binding x, []⟩

/-- The list without its element `i`. -/
def others {α : Type} (xs : List α) (i : Nat) : List α := xs.take i ++ xs.drop (i + 1)

-- spec PROV-7 5733fe8123e46bd2
/-- Does the path consume through a declared nodrop owner? Test each
proper prefix before resolving the next step, including the root when
the final type is unknown. The selected value may itself be nodrop. -/
def crossesNodrop (tc : TypeCells Ty) : Ty → List (StepR Ty) → Bool
  | _, [] => false
  | t, s :: rest =>
    tc.declaredNodrop t ||
      match stepTy tc t s with
      | some u => crossesNodrop tc u rest
      | none => false

-- spec PROV-7 f4cdad120dbb91de
/-- The owned parts a consumption of the place at `s` below a value of type
`t` leaves behind, by type: at each step on the path, the other fields of the
struct, or the other fields of the variant's payload; nothing under the
consumed place, and nothing on the path, is left. -/
def leftBehind (tc : TypeCells Ty) : Ty → List (StepR Ty) → List Ty
  | _, [] => []
  | t, s :: rest =>
    let sib : List Ty :=
      match s with
      | .field i => others (tc.fields t) i
      | .payload v i => others (((tc.variants t)[v]?).getD []) i
      | _ => []
    match stepTy tc t s with
    | some u => sib ++ leftBehind tc u rest
    | none => sib

-- spec OWN-1 6baddbad4d6fba65
-- spec OWN-16 e9fa76e9a0b5b0fb
-- spec OWN-16 132a621eb774845d
-- spec OWN-16 536c76c24142c0e3
-- spec OWN-16 2e81203bf3e382b3
/-- The spelling of a use [OWN-16]: a bare use of a place whose type lacks
copy, and a consumption written on a value of a copy type, are each the
rejection. A type's class is read from its two capabilities, copy and drop;
the spelling is judged once per written body, against the cells of the type
as written there, a type parameter's being its bound's. Taking back a
whole temporary created by the construct table has no source spelling
(`#` begins no identifier [FORM-3]). The operand that filled it has its
own spelling check. -/
def spellingRejection (c : Ctx Ty) (p : RPlace Ty) (sp : Spell) : Option OwnRejection :=
  match c.body.placeTy c.tc p, sp with
  | some t, .bare => if c.tc.copy t then none else some (c.reject "OWN-16" "a bare use of a place whose type lacks copy")
  | some t, .move =>
    let temporary := match p.root, p.steps with
      | .binding x, [] => x.startsWith "#"
      | _, _ => false
    if c.tc.copy t && !temporary then some (c.reject "OWN-16" "a consumption written on a value of a copy type")
    else none
  | none, _ => none

-- spec OWN-1 0d78b1052b89a31f
-- spec OWN-1 3087a19758822a39
-- spec WIN-3 54d83f6f4b021641
-- spec WIN-3 5f82cccf7b68498f
-- spec WIN-3 b05bb1afbf2a2c50
-- spec PROV-7 428f0e36bc0cbfcd
/-- The judgments of a consumption written on a place, in the order this
model reports them: a place rooted in no own-mode binding is [OWN-1]'s
rejection, except a place reached through an object's state, which [SHARE-2]
refuses; a consumption out of a slot or an element is [WIN-3]'s; the
spelling is [OWN-16]'s. [PROV-7] checks enclosing declarations before
the parts left behind. The consumed target of an atomic update is no
consumption here (`Ev.update`), and a window operation that moves a boundary
moves a value out of a slot (`Ev.pop`). -/
def consumeRejection (c : Ctx Ty) (p : RPlace Ty) : Option OwnRejection :=
  match ownRoot c p, p.root with
  | none, .state _ => none
  | none, _ => some (c.reject "OWN-1" "a consumption of a place rooted in no own-mode binding")
  | some x, _ =>
    if p.steps.any StepR.isSlot then some (c.reject "WIN-3" "a consumption out of a slot or an element")
    else
      match spellingRejection c p .move with
      | some r => some r
      | none =>
        match c.body.decl? x with
        | some (t, _) =>
          if crossesNodrop c.tc t p.steps then
            some (c.reject "PROV-7" "a consumption through an owner declared nodrop")
          else if (leftBehind c.tc t p.steps).all c.tc.drop then none
          else some (c.reject "PROV-7" "a consumption leaves behind an owned part that lacks drop")
        | none => none

/-- For any path that can contribute a remaining owner to `siblingReleases`,
successful consumption excludes a nodrop declaration on that owner. -/
theorem consumeRejection_noDeclaredNodrop (c : Ctx Ty) (p : RPlace Ty)
    {x : String} {t : Ty} {m : BindMode} (root : ownRoot c p = some x)
    (decl : c.body.decl? x = some (t, m)) (proper : p.steps ≠ [])
    (ok : consumeRejection c p = none) : c.tc.declaredNodrop t = false := by
  cases marked : c.tc.declaredNodrop t with
  | false => rfl
  | true =>
    have blocked : crossesNodrop c.tc t p.steps = true := by
      cases path : p.steps with
      | nil => exact (proper path).elim
      | cons s rest => simp [crossesNodrop, marked]
    cases slots : p.steps.any StepR.isSlot <;>
      cases spelling : spellingRejection c p .move <;>
      simp [consumeRejection, root, slots, spelling, decl, blocked] at ok

-- spec OWN-17 5fab6edb7a21382f
-- spec OWN-17 a4da985390ff846d
-- spec OWN-1 4ff775b75504e75a
/-- A consumption of a place rooted in a binding, of a proper part of it
included, kills the whole binding: the consumption ends the place and its
owned parts, and a consumption out of a field consumes the whole owner. -/
def AState.kill (st : AState Ty) (x : String) : AState Ty := { st with live := st.live.erase x }

/-- A binding comes into scope live, at its initialization. -/
def AState.bind (st : AState Ty) (x : String) : AState Ty :=
  { st with scope := if st.scope.contains x then st.scope else st.scope ++ [x],
            live := if st.live.contains x then st.live else st.live ++ [x] }

-- spec OWN-17 6e670303949d3738
-- spec OWN-17 29bb1cd9f79cf1de
/-- A use of a dead binding, consuming or not, is the rejection, at the use,
with the dead binding as its payload. -/
def deadUseRejection (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : Option OwnRejection :=
  match ownRoot c p with
  | some x => if st.live.contains x then none else some (c.reject "OWN-17" s!"a use of the dead binding {x}")
  | none => none

/-- What an assignment's target is, judged after its right-hand side under
the liveness that holds there [SET-1, LIV-1]. -/
inductive AssignTarget where
  /-- A dead binding's reinitialization, which releases nothing. -/
  | reinit (x : String)
  /-- A live owned place, of a live binding or reached through a valid
  reference, whose old value takes its derived release. -/
  | displaces
  | rejected (r : OwnRejection)

-- spec OWN-1 eaa97c2db9ba71d5
-- spec WIN-4 07b4c61f33439ffb
-- spec WIN-4 dd4d8c87769b99cb
-- spec WIN-4 3f16328a36f3a001
-- spec WIN-4 ae215a7d21e72e53
/-- An assignment's target, resolved without reading, copying or consuming
the selected value or its owner. A dead binding assigned whole is
reinitialized and releases nothing; a write of a place projected from a dead
root is [OWN-17]'s rejection; an assignment over a live owned place releases
the old value when its type has drop, and is [WIN-4]'s rejection when it
lacks drop. -/
def targetJudgment (c : Ctx Ty) (st : AState Ty) (p : RPlace Ty) : AssignTarget :=
  let lacksDrop := match c.body.placeTy c.tc p with
    | some t => !c.tc.drop t
    | none => false
  match ownRoot c p with
  | some x =>
    if st.live.contains x then
      if lacksDrop then .rejected (c.reject "WIN-4" "an assignment over a live owned place whose type lacks drop")
      else .displaces
    else if p.steps.isEmpty then .reinit x
    else .rejected (c.reject "OWN-17" s!"a write of a place projected from the dead binding {x}")
  | none =>
    if lacksDrop then .rejected (c.reject "WIN-4" "an assignment over a live owned place whose type lacks drop")
    else .displaces

-- spec PROV-6 0c49e05ba1184d1c
-- spec PROV-6 9c4e42507177588d
-- spec PROV-6 f79159d0554d8069
-- spec PROV-6 2062400f95790a60
-- spec PROV-6 ee3223bd6dbbfa9a
/-- The bindings that leave scope on an edge: each own-mode binding whose
type lacks drop and that is live there is the rejection, since such a value
leaves its scope only consumed whole or destructured whole. Lacking drop is
read from the type's cell alone, never from the scope; a binding whose type
has drop takes the derived release there instead (`edgeReleases`). -/
def scopeExitRejections (c : Ctx Ty) (st : AState Ty) (names : List String) : List OwnRejection :=
  names.filterMap fun x =>
    match c.body.decl? x with
    | some (t, .own) =>
      if st.live.contains x && !c.tc.drop t then
        some (c.reject "PROV-6" s!"the binding {x}, whose type lacks drop, is live on an edge leaving its scope")
      else none
    | _ => none

-- spec PROV-6 9d665a76bebc3e96
/-- The bindings that leave scope are out of scope after the edge. No
operation releases a value whose type lacks drop: a window of such elements
lacks drop itself, so it reaches this edge only after the operation that
consumes an empty window [OP-14] has consumed it. -/
def AState.exit (st : AState Ty) (names : List String) : AState Ty :=
  { st with scope := st.scope.filter (!names.contains ·),
            live := st.live.filter (!names.contains ·),
            holders := st.holders.filter (!names.contains ·.name),
            boundWrites := .write (names.map fun x => .path (wholeOf x)) :: st.boundWrites }

-- spec WIN-3 628288e4f8f5ca22
-- spec WIN-3 c1eae6724f59332c
-- spec OWN-13 bbe6b8708509c057
-- spec OWN-13 88c1b6f1c3122ff6
-- spec OWN-13 98e0164bbf738ed3
-- spec OWN-13 6825813e138fe1df
/-- The fields a final `..` covers in a consuming arm or destructuring, by
type: each takes its derived release, and one that lacks drop refuses the
arm or the destructuring by [PROV-7]. A copy operand is copied, its source
staying live, and covers nothing that needs release. -/
def coveredRejection (c : Ctx Ty) (fieldTys : List Ty) (covered : List Nat) : Option OwnRejection :=
  if covered.all fun i => ((fieldTys[i]?).map c.tc.drop).getD true then none
  else some (c.reject "PROV-7" "a field the final `..` covers lacks drop")

-- spec LIV-1 8dd3b60b30eab29b
-- spec LIV-1 b5b793a4dc9c1699
-- spec LIV-1 c43a1c895b4d86f0
-- spec LIV-1 7add84ee2791dfd7
/-- The agreement at a join of forward edges, a loop's head included, whose
backedges `loopAgreement` judges: every predecessor agrees on the liveness of
every binding in scope in all of them. A
disagreement is a source rejection, judged before any capability limit could
report the join; the joined state takes a binding as live only where every
predecessor does. -/
def joinLive (c : Ctx Ty) : List (AState Ty) → AState Ty × List OwnRejection
  | [] => ({}, [])
  | s :: rest =>
    rest.foldl (fun (a, rs) b =>
      let both := a.scope.filter b.scope.contains
      let bad := both.filter fun x => a.live.contains x != b.live.contains x
      ({ a with scope := both, live := a.live.filter b.live.contains },
        rs ++ bad.map fun x => c.reject "LIV-1" s!"the predecessors of this join disagree on the liveness of {x}"))
      (s, [])

-- spec OWN-11 a55154ef65bfe818
-- spec OWN-11 19d688a22dae7886
-- spec OWN-11 31919d2276e7753e
-- spec OWN-11 06abca845c9a5dec
-- spec OWN-11 c824b74256fb2f27
-- spec OWN-11 fbeef76b0cb21fc6
-- spec LIV-1 7ee9441a7c7de27c
/-- The loop-head instance of the agreement [OWN-11]: a binding declared
outside the body, in scope at the head when the loop is entered, has the same
liveness on each structural backedge, after its scope exits, as on the
entering edge. The body's own bindings have left scope before the backedge. A
body that consumes such a binding and reinitializes it before the backedge
agrees; one that leaves it dead, falls through or not, does not. -/
def loopAgreement (c : Ctx Ty) (entering back : AState Ty) : List OwnRejection :=
  (entering.scope.filter fun x => entering.live.contains x != back.live.contains x).map fun x =>
    c.reject "OWN-11" s!"the binding {x} has another liveness on the backedge than on the entering edge"

-- spec OWN-11 adbccac64b22de42
-- spec OWN-11 063f0d31af979db0
/-- A counted binder may be copied and may have a reference formed to it, but
a consumption of it, or a call whose row writes it, inside the body of any
loop that counts it is the rejection; each enclosing loop checks its own.
`roots` are the roots of the locations the consumed and written places
resolve to, so a write through a reference to the binder is a write of it. -/
def countedRejection (c : Ctx Ty) (counted : List String) (roots : List SRoot) :
    Option OwnRejection :=
  let hits := roots.any fun r =>
    match r with
    | .binding x => counted.contains x
    | _ => false
  if hits then
    some (c.reject "OWN-11" "a counted binder is consumed or written by a call inside its loop")
  else none

end Kernel
