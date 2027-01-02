module

public import Whitefoot.Effects
public import Whitefoot.Forward
public import Whitefoot.RelLink
public import Whitefoot.Step

/-!
# Calls: the interference of arguments, self-tail transfers, waiting calls
and forwarding (EFF-5, FN-10, WAIT-1, ERR-3, EFF-3)

Each judgment of a call reads the callee's boundary (`boundaryOf`) and the
call site, never the callee's definition. Whether two compared places are
disjoint is OWN-7's judgment (`judge`), which part L4 defines, asked through
`OverlapAt`; at a node of a function its answer to whether two places with
different roots are apart is the function's row and contract (`rowApart`).
The forwarding construct's reading of its operand and its dispatch are in
`Forward.lean`, which part L2's rows share.
-/

@[expose] public section


namespace Kernel

variable {T K : Type}

/-- The spelling of the value a kept position stands for: its first, or a
range's second. -/
def PosFacts.spelled (f : PosFacts) (k : Nat) : String :=
  (f.values[k]?.map termKey).getD ""

/-- Whether EFF-5 keeps a position (`keepOrWiden`). -/
def PosFacts.kept (f : PosFacts) : Bool :=
  !f.boundOrResult && (f.inRequirement || f.closedArithmetic)

-- spec EFF-5 77a6247353fe9a68
/-- A position on a footprint path is kept, standing for its value at the
call, when it depends on neither a clause-bound variable nor the result and
either lies in a requirement or is formed by arithmetic from literals, named
constants, const generics and whole by-value parameters; otherwise it is
widened, standing for the whole run at that position, so the path ends
before it: a path through element `k` of a field, with `k` bound by the
clause, contributes the whole field. -/
def keepOrWiden : List FootStep → List RStep
  | [] => []
  | .plain s :: rest => s :: keepOrWiden rest
  | .position s f :: rest =>
    if f.kept then
      (match s with
       | .index _ => RStep.index (f.spelled 0)
       | .range _ _ => RStep.range (f.spelled 0) (f.spelled 1)
       | .page _ => RStep.page (f.spelled 0)
       | other => other) :: keepOrWiden rest
    else []

/-- Only REF-4 range parameters carry a count independent of storage. -/
def BoundaryParam.capturesLength [TypeSys T] (p : BoundaryParam T) : Bool :=
  p.mode == .rangeRef && TypeSys.rangeReferent p.type

-- spec EFF-5 9e341efd0a0e24fe
/-- Whether a contract read is of the length of a parameter of either
range-reference kind, which the reference's formation captured [REF-4], so
that no write changes it and the read is of no place. -/
def FootRead.isCapturedLength [TypeSys T] (params : List (BoundaryParam T)) (r : FootRead) : Bool :=
  r.steps == [.plain (.measure "len")] && params.any fun p => p.name == r.param && p.capturesLength

/-- The values the kept positions of a path stand for. -/
def keptValues : List FootStep → List Term
  | [] => []
  | .plain _ :: rest => keptValues rest
  | .position _ f :: rest => if f.kept then f.values ++ keptValues rest else []

/-- A written suffix put after a place. -/
def EffStep.onto (t : Term) : EffStep → Term
  | .dot f => .field t f
  | .payload v f => .payload t v f
  | .index i => .index t (.name i)
  | .range lo hi => .index t (.name s!"{lo}..{hi}")

/-- A step of a resolved path put after a place. The unknown descendant of a
loop-header summary, which no source writes, is named by its header and
holder. -/
def RStep.onto (t : Term) : RStep → Term
  | .measure m => .measure t m
  | .below head holder => .index t (.name s!"below {head} {holder}")
  | s => s.spell.foldl EffStep.onto t

/-- A path of a function's code as a place its relations read: one rooted at
a reference parameter begins at the parameter's referent, at the entry's
version where `entry` says so [MSR-3]. -/
def CodePath.asTerm (entry : Bool) (p : CodePath) : Term :=
  p.steps.foldl RStep.onto
    (match p.root with
      | .refParam x => .deref (if entry then .entry (.name x) else .name x)
      | .binding x => .name x
      | .constant x => .name x
      | .state x => .name x)

/-- The argument a call supplies for the callee's parameter `x`. -/
def Boundary.argument (callee : Boundary T K) (args : List CallArg) (x : String) : Option CallArg :=
  (callee.params.findIdx? (·.name == x)).bind fun i => args[i]?

/-- Every choice of one path for each reference parameter among `xs` from
the path set of its argument. -/
def pathChoices (callee : Boundary T K) (args : List CallArg) : List String → List (List (String × CodePath))
  | [] => [[]]
  | x :: xs =>
    match callee.argument args x with
    | some (.ref paths) => paths.flatMap fun p => (pathChoices callee args xs).map ((x, p) :: ·)
    | _ => pathChoices callee args xs

/-- The length that the reference passed for parameter `x` captured where it
was formed [REF-4], for a parameter of either range-reference kind: a value of
the argument, named by its index, and not the length its path has at the call.
Two references to one page have one path and, where an element was placed
between their formations, two lengths. No source name has a space, so it is no
name of the caller's. The reading of the caller's node (#762) gives it the
length its state holds of that reference [STATE-6]. -/
def Boundary.capturedLength [TypeSys T] (callee : Boundary T K) (x : String) : Option Term :=
  (callee.params.findIdx? fun p => p.name == x && p.capturesLength).map fun i =>
    .measure (.name s!"argument {i}") "len"

/-- At entry a length is read from the parameter itself. -/
def positionAtEntry (callee : Boundary T K) (args : List CallArg) (chosen : List (String × CodePath)) :
    Term → Term :=
  Term.atCall (substName callee args) (fun x => (chosen.lookup x).map (CodePath.asTerm true)) (fun _ => none)

/-- A value of a kept position as the caller spells it at the call: each
by-value parameter the value its argument supplies (`substName`), the length
of a range reference the one its argument captured (`capturedLength`), and
each other read of a reference parameter a read of the path chosen for it. In
the callee's own covers (`entry`) that length is the parameter's at the entry,
which is the captured one. -/
def positionAtCall [TypeSys T] (entry : Bool) (callee : Boundary T K) (args : List CallArg) (chosen : List (String × CodePath)) :
    Term → Term :=
  if entry then positionAtEntry callee args chosen
  else Term.atCall (substName callee args) (fun x => (chosen.lookup x).map (CodePath.asTerm false))
    callee.capturedLength

/-- `positionAtCall` for a read of an invariant a type carries, made through
the referent of the parameter `chosen` begins with: only that referent stands
for what the call passes, since every other name is the declaring type's. -/
def typePositionAtCall [TypeSys T] (entry : Bool) (callee : Boundary T K) (chosen : List (String × CodePath)) (t : Term) : Term :=
  match chosen with
  | [] => t
  | (x, p) :: _ => Term.atReferent x (p.asTerm entry) (if entry then none else callee.capturedLength x) t

/-- What the invariants the types of a boundary's reference parameters carry
read [INV-2]: as requirements, those of every reference parameter; as
postconditions, those of each reference parameter the row writes, unless the
build supplies the definition [REL-3]. A by-value parameter's and a result's
are read through no reference parameter. -/
def Boundary.invariantReads [TypeSys T] (b : Boundary T K) (requirement : Bool) : List FootRead :=
  b.params.flatMap fun p =>
    if p.mode != .owned &&
        (requirement || (!b.supplied && b.row.any fun e => e.cat == .writes && e.root == p.name)) then
      TypeSys.invariantReads p.type p.name requirement
    else []

/-- One place a boundary's contract reads through a reference parameter, and
whether an invariant the parameter's type carries reads it, whose names are the
declaring type's and no parameters of the callee. -/
structure ContractRead where
  read : FootRead
  ofType : Bool

/-- What a boundary's requirements and postconditions read through its
reference parameters, the written ones and the invariants its parameters'
types carry. -/
def Boundary.contractReads [TypeSys T] [ContractReads K] (b : Boundary T K) : List ContractRead :=
  (b.requires.flatMap ContractReads.reads).map (⟨·, false⟩) ++ (b.invariantReads true).map (⟨·, true⟩) ++
    ((b.ensures.flatMap ContractReads.reads).map (⟨·, false⟩) ++ (b.invariantReads false).map (⟨·, true⟩))

/-- The reference parameters that the kept positions of a contract read name
beside the one it reads through (`footprintAt`). -/
def ContractRead.others (rd : ContractRead) : List String :=
  if rd.ofType then []
  else (((keptValues rd.read.steps).flatMap Term.names).filter (· != rd.read.param)).eraseDups

/-- The steps of a contract read, its kept positions standing for the values
the arguments give them (`footprintAt`). -/
def ContractRead.stepsAt [TypeSys T] (rd : ContractRead) (entry : Bool) (callee : Boundary T K) (args : List CallArg)
    (chosen : List (String × CodePath)) : List RStep :=
  keepOrWiden (rd.read.steps.map (FootStep.rename
    (if rd.ofType then typePositionAtCall entry callee chosen else positionAtCall entry callee args chosen)))

/-- `footprint`, the places its positions read at the entry's version where
`entry` says so. -/
def footprintAt (entry : Bool) [TypeSys T] [ContractReads K] (callee : Boundary T K) (args : List CallArg) :
    List CallEffect :=
  (callee.contractReads.filter fun rd => !rd.read.isCapturedLength callee.params).flatMap fun rd =>
    match callee.params.findIdx? (·.name == rd.read.param) with
    | none => []
    | some i =>
      match (args[i]? : Option CallArg) with
      | some (.ref paths) =>
        paths.flatMap fun p => (pathChoices callee args rd.others).map fun chosen =>
          ({ arg := i, declared := none,
             access := { write := false,
                         path := { p with
                           steps := p.steps ++ rd.stepsAt entry callee args ((rd.read.param, p) :: chosen) } } }
            : CallEffect)
      | _ => []

-- spec EFF-5 ab17dd8755b9880a
-- spec EFF-5 968170a7cd019d45
/-- The callee's contract-read footprint at a call: every place its
requirements and postconditions read through a reference parameter [REL-1],
the invariants its parameters' types carry among them (`contractReads`),
each rooted at parameter `i` taking actual argument `i`'s path, as a read
supplied by argument `i`, each kept position standing for its value at the
call: the arguments stand in it for the callee's parameters, wherever the
position's term names one. A read whose position names a second reference
parameter is one read for each choice of the two arguments' paths, one path
for a parameter throughout the read. It serves only the comparison of the
call's pairs and the naming `unnamedRead` asks for; the row, its exactness, reference invalidation, the caller's
facts and scheduling use the call's accesses (`callAccesses`). -/
def footprint [TypeSys T] [ContractReads K] (callee : Boundary T K) (args : List CallArg) : List CallEffect :=
  footprintAt false callee args

/-- Whether two steps that differ are fixed as overlapping whatever values
their positions take [OWN-7, WIN-2]: payload steps naming different
variants; an index, range or page position and a window's last or filled
part; a page position and an element index or range position; a window's
next and free parts; or its last and filled parts. -/
def fixedOverlap : RStep → RStep → Bool
  | .payload v _, .payload w _ => v != w
  | .part .next, .part .free => true
  | .part .free, .part .next => true
  | .part .last, .part .filled => true
  | .part .filled, .part .last => true
  | .page _, .index _ => true
  | .page _, .range _ _ => true
  | .index _, .page _ => true
  | .range _ _, .page _ => true
  | x, .part .last => x.isPosition
  | x, .part .filled => x.isPosition
  | .part .last, y => y.isPosition
  | .part .filled, y => y.isPosition
  | _, _ => false

/-- The first pair of steps at which two paths differ. Steps compare as
written, so two positions of one kind are one step exactly when they name the
same value parameters. -/
def firstDiff : List RStep → List RStep → Option (RStep × RStep)
  | a :: p, b :: q => if a = b then firstDiff p q else some (a, b)
  | _, _ => none

-- spec EFF-5 ccc60a5e5d8a7c15
/-- Whether two declared paths rooted at one parameter overlap at every
position: one is the other followed by zero or more suffixes, or the first
pair of steps at which they differ is fixed as overlapping. So a read of
element `i` and a write of element `j` are compared, and so are a read of a
range and a write of an element, while a read of the whole parameter and a
write of one of its elements are not, nor a read of one variant's payload
field and a write of another variant's. This only selects which pairs are
compared; whether a compared pair overlaps is OWN-7's judgment. -/
def overlapEverywhere (p q : List RStep) : Bool :=
  p.isPrefixOf q || q.isPrefixOf p ||
    (match firstDiff p q with
     | some (a, b) => fixedOverlap a b
     | none => false)

-- spec EFF-5 a8ace42e7c397ba5
/-- The key sets the reference arguments of a call depend on [PRE-1], each as
a read the argument supplies. They serve only the comparison of the call's
pairs. -/
def keySetReads (site : CallSite) : List CallEffect :=
  site.selectors.map fun (i, p) => { arg := i, declared := none, access := { write := false, path := p } }

-- spec EFF-5 bd691178cdbcb835
-- spec EFF-5 0ad707ae694d1a17
/-- The compared pairs of a call's effects: every two that different
arguments supply, and every two that one reference argument supplies whose
declared paths do not overlap at every position; a footprint read is
compared only with effects other arguments supply, and a key-set read
(`keySetReads`) with every effect, since an entry an argument reaches may hold
the set that selects it. Two effects of one
argument whose declared paths overlap at every position reach that storage
through one parameter, and the callee's body is checked against both
[EFF-2]. -/
def comparedPairs (effects footprintReads keySets : List CallEffect) : List (CallEffect × CallEffect) :=
  let n := effects.length
  let own := (List.range n).flatMap fun (i : Nat) => (List.range n).filterMap fun (j : Nat) =>
    match (effects[i]? : Option CallEffect), (effects[j]? : Option CallEffect) with
    | some a, some b =>
      if i < j then
        if a.arg != b.arg then some (a, b)
        else
          (match a.declared, b.declared with
           | some p, some q => if overlapEverywhere p q then none else some (a, b)
           | _, _ => none)
      else none
    | _, _ => none
  let feet := footprintReads.flatMap fun f =>
    (effects.filter fun e => e.arg != f.arg).map fun e => (f, e)
  own ++ feet ++ keySets.flatMap fun f => effects.map fun e => (f, e)

/-- An EFF-5 rejection, at the call: both substituted paths of a pair, or the
footprint path the enclosing function does not name, and a repair [DIAG-5]. -/
structure Eff5Fail where
  first : PathAccess
  second : Option PathAccess
  deriving DecidableEq, Repr

/-- The first of a list of compared pairs with a write whose paths the state
does not prove disjoint. -/
def firstOverlap [DecidableEq T] (st : OverlapAt T) (pairs : List (CallEffect × CallEffect)) : Option Eff5Fail :=
  match pairs.find? (fun (a, b) =>
      (a.access.write || b.access.write) && !st.disjoint a.access.path b.access.path) with
  | some (a, b) => some ⟨a.access, some b.access⟩
  | none => none

/-- Offset reads keep the ordinal of the argument that evaluates them. -/
def borrowOffsetEffects (offsets : List (Nat × CodePath)) : List CallEffect :=
  offsets.map fun (i, p) => { arg := i, declared := none, access := { write := false, path := p } }

/-- Compare each offset read with the writes supplied by other arguments. -/
def offsetWritePairs (offsets effects : List CallEffect) : List (CallEffect × CallEffect) :=
  offsets.flatMap fun read =>
    (effects.filter fun e => e.arg != read.arg && e.access.write).map (read, ·)

/-- OP-11 judges the two targets. EFF-5 still compares offset reads against
the other argument's target writes. -/
def exchangeEffects (exchange : ExchangeOperands) : List CallEffect :=
  (exchange.targets.zipIdx).flatMap fun (paths, i) =>
    paths.map fun p => { arg := i, declared := none, access := { write := true, path := p } }

def exchangeOperandCheck [DecidableEq T] (st : OverlapAt T) (exchange : ExchangeOperands) : Option Eff5Fail :=
  firstOverlap st (offsetWritePairs (borrowOffsetEffects exchange.offsets) (exchangeEffects exchange))

-- spec EFF-5 c56b0b0ee2ed0a73
/-- The EFF-5 pairs supplied by borrow offset reads and by field moves.
The latter transfer the selected field and consume its whole owner. -/
def callOperandCheck [DecidableEq T] [TypeSys T] [ContractReads K]
    (st : OverlapAt T) (callee : Boundary T K) (site : CallSite) : Option Eff5Fail :=
  let effects := callAccesses callee site.args
  let offsets := borrowOffsetEffects site.borrowOffsets
  let owners := (byValueEffects site.args).filterMap fun e =>
    if e.access.write && !e.access.path.steps.isEmpty && !(site.updates && e.arg == 0) then
      some { e with access := { e.access with path := { e.access.path with steps := [] } } }
    else none
  let other := effects ++ offsets ++ footprint callee site.args
  let ownerPairs := owners.flatMap fun write =>
    ((other.filter fun e => e.arg != write.arg) ++ keySetReads site).map (write, ·)
  firstOverlap st (offsetWritePairs offsets effects ++ ownerPairs)

-- spec EFF-5 aaa7cb2035fdb3b0
-- spec EFF-5 47e9e243ce979a0e
-- spec EFF-5 b7ea1e7d817c683d
/-- EFF-5's judgment of a call at a point whose state is `st`: every
compared pair with at least one write is proved disjoint by OWN-7's judgment,
by different roots, for two reference parameters of the enclosing function only
along the paths its callers compare (`rowApart`), by index and range positions proved apart, by page
positions proved distinct, or by a position proved apart from a window's
next or free part; a read/read pair is admitted. The built-in swap [OP-11]
is the one operation whose two arguments may name the same place.
Its offset reads are checked by `exchangeOperandCheck`, and that the enclosing
function names what the callee's contract reads by `unnamedRead`. -/
def eff5Check [DecidableEq T] [TypeSys T] [ContractReads K] (st : OverlapAt T) (callee : Boundary T K)
    (site : CallSite) : Option Eff5Fail :=
  firstOverlap st
    (comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site))

/-- `self`'s parameters as the arguments of a call: each reference parameter
passed as its own root and each value parameter as its own value. -/
def selfArgs (self : Boundary T K) : List CallArg :=
  self.params.map fun p =>
    if p.mode == .owned then CallArg.byValue false none [] p.name
    else CallArg.ref [{ root := .refParam p.name, steps := [] }]

/-- What `self`'s own contract reads through each of its reference
parameters, the invariants their types carry among it: the `footprint` of
`self`, called with its own parameters (`selfArgs`), so that a kept position names `self`'s own by-value parameters,
constants and literals, and reads through a reference parameter at the
entry's version, the call's. Each read is a read by the argument at that parameter's index.
Its postconditions count beside its requirements: a caller by name compares
both, and a call through a function parameter or a member compares the
formal's row and footprint, which name every place an actual's requirements
and postconditions read [FN-4] (`Generics.lean`, `refines`); the invariants
are the same for both, since the parameter types are. -/
def selfFootprint [TypeSys T] [ContractReads K] (self : Boundary T K) : List CallEffect :=
  footprintAt true self (selfArgs self)

/-- The paths of `self`'s row, each with whether it is a write. -/
def Boundary.rowCovers (self : Boundary T K) : List (Bool × CodePath) :=
  self.row.map fun e => (e.cat == .writes, { root := .refParam e.root, steps := e.steps })

/-- The paths at `self`'s reference parameters that a caller of `self`
compares across two arguments, each with whether it is a write: the entries
of `self`'s row, and the reads of its own contract (`selfFootprint`). -/
def comparedCovers [TypeSys T] [ContractReads K] (self : Boundary T K) : List (Bool × CodePath) :=
  self.rowCovers ++ (selfFootprint self).map fun f => (false, f.access.path)

/-- Whether a path `c` of a function's code covers a resolved place at the
point: it resolves to a path, that path is at most as long, and OWN-7's judgment, with the
state's own answers, finds it one place with the place's prefix of its
length, the form of part L4's `RowCovers`. -/
def OverlapAt.covers [DecidableEq T] (o : OverlapAt T) (c : CodePath) (p : RPlace T) : Bool :=
  match o.resolve c with
  | some (.path w) => decide (w.steps.length ≤ p.steps.length) && judge o.tc o.pr w (p.take w.steps.length) == .same
  | _ => false

-- spec EFF-5 aaa7cb2035fdb3b0
-- spec EFF-5 47e9e243ce979a0e
-- spec EFF-5 b7ea1e7d817c683d
/-- The first path of a call's contract-read footprint that the substitution
roots at a reference parameter of `self` and that no path of `self`'s row or
of its own contract reads (`comparedCovers`) is at or above [STATE-6]: the
callers of `self` compare nothing else, so they would not see the read,
whatever else the call passes or writes. The place a loop header's summary
stands for is named where its known prefix is, and a path the state does not
resolve is not shown to be named. Every other compared path rooted at a
reference parameter is an access of the body, which EFF-2 makes the row
cover. -/
def unnamedRead [DecidableEq T] [TypeSys T] [ContractReads K] (self : Boundary T K) (o : OverlapAt T)
    (reads : List CallEffect) : Option Eff5Fail :=
  let named := fun (p : RPlace T) =>
    match p.root with
    | .refParam _ => (comparedCovers self).any fun (_, c) => o.covers c p
    | _ => true
  (reads.find? fun e =>
    match o.resolve e.access.path with
    | some (.path p) => !named p
    | some (.cover p ..) => !named p
    | none => true).map fun e => ⟨e.access, none⟩

/-- Whether `p` is rooted at a reference parameter of `self` and `q` at the
state an atomic statement of its body opens (`OverlapAt.opened`), and neither
path holds a referent step, through which it could select another root's
storage. These are the pairs part L4's `apartGround` accepts with no entry of
the row. A state root of any other name is a state the function does not open,
which one of its parameters may name. -/
def besideOpened [DecidableEq T] (self : Boundary T K) (o : OverlapAt T) (p q : RPlace T) : Bool :=
  !p.hasDeref && !q.hasDeref &&
    match p.root, q.root with
    | .refParam x, .state s => self.refParams.contains x && o.openedNames.contains s
    | _, _ => false

/-- Whether `p` and `q` start at distinct bindings of states that atomic statements
of the body open, declared with different types, and neither path holds a referent
step: an object keeps the type it was created with [SHARE-1], so the two
bindings name different objects. Two states of one type may be one object,
which a statement may name twice [SHARE-2]. -/
def statesApart [DecidableEq T] (o : OverlapAt T) (p q : RPlace T) : Bool :=
  !p.hasDeref && !q.hasDeref &&
    match p.root, q.root with
    | .state s, .state u =>
      s != u && o.opened.any fun (x, t) => x == s && o.opened.any fun (y, t') => y == u && t != t'
    | _, _ => false

/-- Whether two places at a point of `self`'s body are apart given that every
caller compared the paths `covers`, a write among each two, across two
arguments. `rowApart` asks it of the paths a caller does compare. -/
def coversApart [DecidableEq T] (covers : List (Bool × CodePath)) (self : Boundary T K) (o : OverlapAt T)
    (p q : RPlace T) : Bool :=
  let under := fun (r : RPlace T) (write : Bool) => covers.any fun (w, c) => (!write || w) && o.covers c r
  !p.hasDeref && !q.hasDeref &&
  match p.root, q.root with
  | .refParam x, .refParam y =>
    x != y && ((under p true && under q false) || (under p false && under q true))
  | .refParam _, .constant _ => under p true
  | .constant _, .refParam _ => under q true
  | .refParam _, .state _ => besideOpened self o p q
  | .state _, .refParam _ => besideOpened self o q p
  | .state _, .state _ => statesApart o p q
  | _, _ => false

-- spec EFF-5 47e9e243ce979a0e
/-- The answer of a node of `self`'s body to OWN-7's question whether two
places with different roots are apart (`Query.apart`): the ground "different
roots" of [EFF-5], with a reference parameter's referent a root of its own
known only along the paths its function's row names [STATE-6]. It is the
node's answer for every judgment that asks OWN-7 at the node, not EFF-5's
alone: chapter 9's judgments read it through `OverlapAt.withRow`; part L4's
validity relations, which read the state through `Ctx.proves`, and part
L12's permission judgment take their answers as a parameter with no boundary
in reach, and read this answer once their answer at a node is built from the
same row; until then they answer that such places overlap, which refuses more
and admits no pair this answer refuses. A place that holds a referent step is
apart from none: the step may select another root's storage. Four cases are
apart.
- The places are rooted at different reference parameters, each lies under a
  path a caller compares at its parameter (`comparedCovers`: an entry of the
  row, or a read of `self`'s own contract), and at least one of the two
  covers is a `writes` entry. Every caller of `self` compared exactly those
  two across the two arguments, two row effects, or a contract read of one
  argument against a row effect of another [EFF-5], so the referents are
  apart along them. Two contract reads are never compared, and two `reads`
  entries may name one storage. A cover is judged with the state's own
  answers, so a kept position covers only where the state proves it equal to
  its value at the call. A position name of the row or of the contract
  stands for the value parameter's value at the call [EFF-1]; where the body
  assigns that parameter, the reading of the body (#762) names the assigned
  value apart, as a version of its own [STATE-6], so a path through it is
  covered only where the state proves the two values equal.
- One is rooted at a reference parameter under a `writes` entry and the other
  at a named constant: no declared row may write a path rooted at a const
  item [CONST-2], so no call passes a constant to a parameter written there.
- One is rooted at a reference parameter of `self` and the other at the state
  an atomic statement of the body opens, neither path with a referent step
  (`besideOpened`): a statement begins only where its strand holds no state,
  so nothing passed to the function names the state it opens [WAIT-1]. No row
  entry is needed.
- They are rooted at two states that atomic statements of the body open, of
  different declared types, neither path with a referent step
  (`statesApart`). No row entry is needed.

Part L6's statement `RowApartSound` says this answer is true in the store of a
machine at which the function runs, also where the function has moved a window
part its row names. Where a parallel group's permission was taken on the way
to the machine, it says so of two reference parameters only if the row names
both (`ParamKept`): a member may move what only another's contract reads. -/
def rowApart [DecidableEq T] [TypeSys T] [ContractReads K] (self : Boundary T K) (o : OverlapAt T)
    (p q : RPlace T) : Bool :=
  coversApart (comparedCovers self) self o p q

/-- The state at a node of `self`'s body with its answer to `Query.apart` the
row's (`rowApart`), and every other question answered by the state's own
answers (parts L8 and L9). -/
def OverlapAt.withRow [DecidableEq T] [TypeSys T] [ContractReads K] (self : Boundary T K) (o : OverlapAt T) :
    OverlapAt T :=
  { o with pr := fun x =>
      match x with
      | .apart p q => rowApart self o p q
      | x => o.pr x }

/-- Which of FN-10's three conditions fails, with the offending argument or
owner. -/
inductive Fn10Fail where
  | notSoleSelfReturn
  | argumentRooted (arg : Nat)
  | ownerRelease (owner : String)
  deriving DecidableEq, Repr

-- spec FN-10 36b654671bc95ca9
-- spec FN-10 2311cc1385a6094f
-- spec FN-10 b6b6a0e28bf485f5
-- spec FN-10 4e670c8aecefa214
-- spec FN-10 6c7e4c0498595ace
/-- FN-10's judgment of a call marked as a guaranteed self-tail transfer: it
is admitted exactly when (1) it is the sole expression of a return statement
and its callee resolves directly to the enclosing function at its own
generic arguments, a call to another function, a mutual-recursion edge and a
call through a function parameter failing; (2) every path of a reference
argument and every key set it depends on is rooted at a reference parameter
of the current function; and (3) every still-live
owned binding admits its ordinary scope release [PROV-6], and no live valid
reference has a path rooted at a binding whose release is nonempty [STOR-3],
since that release runs before the transfer. The rejection, at the marked
call, names the failed condition and the offending argument or owner. -/
def fn10Check (self : Boundary T K) (site : CallSite) (facts : TailFacts) : Option Fn10Fail :=
  if !(facts.soleReturn && facts.directSelf) then some .notSoleSelfReturn
  else
    let rooted := fun (root : SRoot) =>
      (match root with
       | .refParam r => self.refParams.contains r
       | _ => false)
    let args := (List.range site.args.length).zip site.args
    match args.find? (fun (i, a) => match a with
        | .ref paths => !(paths.all fun p => rooted p.root) ||
            site.selectors.any (fun (j, p) => i == j && !rooted p.root)
        | _ => false) with
    | some (i, _) => some (.argumentRooted i)
    | none =>
      match facts.liveOwned.find? (fun (_, admits) => !admits) with
      | some (o, _) => some (.ownerRelease o)
      | none =>
        match facts.liveRefs.find? (fun (_, roots) => roots.any facts.nonemptyRelease.contains) with
        | some (_, roots) =>
          some (.ownerRelease ((roots.find? facts.nonemptyRelease.contains).getD ""))
        | none => none

/-- A WAIT-1 rejection, at the waiting call: the callee, with a repair
[DIAG-5] that declares the enclosing function waiting. -/
structure Wait1Fail where
  callee : String
  deriving DecidableEq, Repr

-- spec WAIT-1 19f0573947cc2621
-- spec WAIT-1 8dbb3a4be1eb1ba0
-- spec WAIT-1 9f07d76a24ec2362
/-- WAIT-1's judgment of a call (`atomicInWaitingFunction` is its judgment of
an atomic statement): a waiting call, one whose callee resolves to
a waiting function directly, through a named interface member or through a
function parameter whose signature waits, is admitted only in the body of a
waiting function. -/
def wait1Check (self callee : Boundary T K) (site : CallSite) : Option Wait1Fail :=
  if callee.waits && !self.waits then some ⟨site.callee⟩ else none

/-- An ERR-3 rejection, at the forwarding construct: the operand's type and
the enclosing function's result types. -/
structure Err3Fail (T : Type) where
  operand : T
  results : List T

-- spec ERR-3 8986ac3274d52137
-- spec ERR-3 f4ae95ee63ea50da
/-- ERR-3's judgment: the forwarding construct is admitted when its operand
is an owned value of the prelude's success-or-failure enum [PRE-1] and the
enclosing function's one result is an owned value of that enum with the same
failure type, with no conversion [TYPE-4]; the binding it introduces is the
owned success payload [TYPE-5]. -/
def err3Check [DecidableEq T] [TypeSys T] (self : Boundary T K) (mode : PassMode) (operand : T) :
    Option (Err3Fail T) :=
  let ok : Bool := match mode, TypeSys.resultParts operand, self.results with
    | .owned, some (_, e), [r] =>
      (match TypeSys.resultParts r with
       | some (_, e') => decide (e = e')
       | none => false)
    | _, _, _ => false
  if ok then none else some ⟨operand, self.results⟩

-- spec EFF-3 8d0361049ee0f58c
-- spec EFF-3 0d2315e704f4e297
-- spec EFF-3 5cba61994223e8c2
/-- Whether a call licenses deduplication with, and reordering past, an
equal call with equal arguments: its row is empty, its boundary reaches no
one-word cell [SHARE-3] (`reachesWord`, which part L3 reads off its types),
it is not a waiting call, and it creates no allocation and no object
[EXEC-2] (`creates`). The ground: the heap a call takes from is finite and a
duplicated take is a different program [STOR-8]; two creations give two
objects with storage of their own [SHARE-1]; and a waiting call's changes
to shared objects, like a one-word cell's reads and claims, take effect in
the execution's order and appear in no row [SHARE-3]. The empty row excludes
state reads and writes and promises no termination. EFF-3's two conditions on
executing the call, that it reads no input of the execution and executes no
starting call, are of the code the callee runs: `LicensedReadsNone` and
`LicensedStartsNone` (`Realize.lean`) say them. -/
def licensed (callee : Boundary T K) (reachesWord creates : Bool) : Bool :=
  callee.row.isEmpty && !reachesWord && !callee.waits && !creates

/-- The functions a body's call nodes name, starting calls included. -/
def BodyView.callees (b : BodyView T) : List String :=
  b.nodes.filterMap fun
    | .call site _ => some site.callee
    | _ => none

/-- The functions reachable from those of `seen` through the call nodes of
their bodies, in at most `fuel` rounds, each round adding the callees not yet
seen; a round that adds none ends the walk. -/
def fnReachFrom (prog : Prog T K) : Nat → List String → List String
  | 0, seen => seen
  | fuel + 1, seen =>
    let next := seen.flatMap fun n =>
      match prog.fn? n with
      | some f => (f.body.map BodyView.callees).getD []
      | none => []
    let seen' := next.foldl (fun acc n => if acc.contains n then acc else acc ++ [n]) seen
    if seen'.length == seen.length then seen else fnReachFrom prog fuel seen'

/-- The functions a call of `callee` may run: `callee` and every function
reachable from its body through call nodes. Each round but the last adds a
function of the program, so as many rounds as the program has functions
reach them all. -/
def fnReach (prog : Prog T K) (callee : String) : List String :=
  fnReachFrom prog prog.length [callee]

-- spec EFF-3 66af17c089ef05ba
-- spec EFF-3 935509aaa8627d40
/-- What a licence permits: deduplicating a call with an equal one, or
reordering it past one. It permits no elimination of an unused call, which
would need a proof of termination that the language has no checker for, and
no erasing, duplicating, speculating or reordering of a call that exhibits a
write or acts on fresh local state, which needs the ordinary overlap,
closed-state, escape, ownership, control, result, release and
surviving-observer proofs of that exact transformation. -/
inductive Licence where
  | dedupe
  | reorder
  deriving DecidableEq, Repr

end Kernel
