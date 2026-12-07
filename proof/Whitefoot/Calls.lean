import Whitefoot.Effects
import Whitefoot.RelLink
import Whitefoot.Step

/-!
# Calls: the interference of arguments, self-tail transfers, waiting calls
and forwarding (EFF-5, FN-10, WAIT-1, ERR-3, EFF-3)

Each judgment of a call reads the callee's boundary (`boundaryOf`) and the
call site, never the callee's definition. Whether two compared places are
disjoint is OWN-7's judgment (`PathOverlap`), which part L4 defines.
-/

namespace Kernel

variable {T K S : Type}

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
    if !f.boundOrResult && (f.inRequirement || f.closedArithmetic) then
      (match s with
       | .index _ => RStep.index (f.values.getD 0 "")
       | .range _ _ => RStep.range (f.values.getD 0 "") (f.values.getD 1 "")
       | .page _ => RStep.page (f.values.getD 0 "")
       | other => other) :: keepOrWiden rest
    else []

-- spec EFF-5 ab17dd8755b9880a
-- spec EFF-5 50e0fbafbfe29966
/-- A footprint step with each value its position stands for taken at the
call: a position name of the callee takes the value its own argument
supplies, as its row's position names do (`substName`). -/
def FootStep.atCall (callee : Boundary T K) (args : List Arg) : FootStep → FootStep
  | .plain s => .plain s
  | .position s f => .position s { f with values := f.values.map (substName callee args) }

/-- The callee's contract-read footprint at a call: every place its
requirements and postconditions read through a reference parameter [REL-1],
each rooted at parameter `i` taking actual argument `i`'s path, as a read
supplied by argument `i`, each kept position standing for its value at the
call. It serves only the comparison of the call's pairs; the row, its
exactness, reference invalidation, the caller's facts and scheduling use the
call's accesses (`callAccesses`). -/
def footprint [ContractReads K] (callee : Boundary T K) (args : List Arg) : List CallEffect :=
  (callee.requires ++ callee.ensures).flatMap fun k =>
    (ContractReads.reads k).flatMap fun r =>
      match callee.params.findIdx? (·.name == r.param) with
      | none => []
      | some i =>
        match (args[i]? : Option Arg) with
        | some (.ref paths) => paths.map fun p =>
            ({ arg := i, declared := none,
               access := { write := false,
                           path := { p with steps :=
                             p.steps ++ keepOrWiden (r.steps.map (FootStep.atCall callee args)) } } }
              : CallEffect)
        | _ => []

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

-- spec EFF-5 bd691178cdbcb835
-- spec EFF-5 0ad707ae694d1a17
/-- The compared pairs of a call's effects: every two that different
arguments supply, and every two that one reference argument supplies whose
declared paths do not overlap at every position; a footprint read is
compared only with effects other arguments supply. Two effects of one
argument whose declared paths overlap at every position reach that storage
through one parameter, and the callee's body is checked against both
[EFF-2]. -/
def comparedPairs (effects footprintReads : List CallEffect) : List (CallEffect × CallEffect) :=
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
  own ++ feet

/-- An EFF-5 rejection, at the call: both substituted paths, and a repair
[DIAG-5]. -/
structure Eff5Fail where
  first : SAccess
  second : SAccess
  deriving DecidableEq, Repr

-- spec EFF-5 251965fbdec39a92
-- spec EFF-5 b4916388d3ef662d
-- spec EFF-5 6976b8d963d284c0
/-- EFF-5's judgment of a call at a point whose state is `st`: every
compared pair with at least one write is proved disjoint by OWN-7's judgment,
by different roots, by index and range positions proved apart, by page
positions proved distinct, or by a position proved apart from a window's
next or free part; a read/read pair is admitted. The built-in swap [OP-11]
is the one operation whose two arguments may name the same place: it is an
operation and no call, so it never meets this judgment. -/
def eff5Check [ContractReads K] [PathOverlap S] (st : S) (callee : Boundary T K) (site : CallSite) :
    Option Eff5Fail :=
  let pairs := comparedPairs (callAccesses callee site.args) (footprint callee site.args)
  match pairs.find? (fun (a, b) =>
      (a.access.write || b.access.write) &&
        PathOverlap.judge st a.access.path b.access.path != OverlapVerdict.disjoint) with
  | some (a, b) => some ⟨a.access, b.access⟩
  | none => none

/-- Which of FN-10's three conditions fails, with the offending argument or
owner. -/
inductive Fn10Fail where
  | notSoleSelfReturn
  | argumentRooted (arg : Nat)
  | ownerRelease (owner : String)
  deriving DecidableEq, Repr

-- spec FN-10 36b654671bc95ca9
-- spec FN-10 2311cc1385a6094f
-- spec FN-10 67f80fc56d5486f9
-- spec FN-10 4e670c8aecefa214
-- spec FN-10 6c7e4c0498595ace
/-- FN-10's judgment of a call marked as a guaranteed self-tail transfer: it
is admitted exactly when (1) it is the sole expression of a return statement
and its callee resolves directly to the enclosing function at its own
generic arguments, a call to another function, a mutual-recursion edge and a
call through a function parameter failing; (2) every path of every reference
argument's path set is rooted at a reference parameter of the current
function, never at storage the activation owns; and (3) every still-live
owned binding admits its ordinary scope release [PROV-6], and no live valid
reference has a path rooted at a binding whose release is nonempty [STOR-3],
since that release runs before the transfer. The rejection, at the marked
call, names the failed condition and the offending argument or owner. -/
def fn10Check (self : Boundary T K) (site : CallSite) (facts : TailFacts) : Option Fn10Fail :=
  if !(facts.soleReturn && facts.directSelf) then some .notSoleSelfReturn
  else
    let rooted := fun (p : SPath) =>
      (match p.root with
       | .formal r => self.refParams.contains r
       | _ => false)
    let args := (List.range site.args.length).zip site.args
    match args.find? (fun (_, a) => match a with
        | .ref paths => !paths.all rooted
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

-- spec WAIT-1 8bb9c265b87833f7
-- spec WAIT-1 8dbb3a4be1eb1ba0
-- spec WAIT-1 41d78378e1aaf263
/-- WAIT-1's judgment of a call: a waiting call, one whose callee resolves to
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

/-- Why a step of the forwarding construct is not defined: its operand is no
value of the success-or-failure enum, which ERR-3's judgment excludes. -/
def whyForwarded : String := "a forwarded operand that is no success-or-failure value"

-- spec ERR-3 c6863e18232d8dbd
-- spec ERR-3 3bef8647628a6787
-- spec ERR-3 5a65ef68c252b0be
/-- What the forwarding construct does with its operand's value, the
success-or-failure enum's success variant `okTag` and failure variant
`errTag`: on success the payload is written to the binding `dest` and
control goes on at `next`; on failure the function returns the failure, an
ordinary return and so an exit of the function, where its postconditions are
owed as at every exit [REL-6]. The derived context record the checked
program attaches to that edge, the function and the node path, is written at
no site and is no part of the external history, so the model's return does
not carry it: it is a reading of the sentence. Forwarding is no exception
construct: it is an ordinary dispatch and an ordinary return. -/
def propagateCont {P : Type} (okTag errTag : Nat) (dest : Place) (next : P) : Held → Row P
  | .owned (.agg h t (.full x .nil)) =>
    if t = okTag then .write dest (.owned x) (.finish (.goto next))
    else if t = errTag then .finish (.ret [.owned (.agg h t (.full x .nil))])
    else .outside whyForwarded
  | _ => .outside whyForwarded

/-- The forwarding construct's row: the operand, evaluated once, is consumed,
and its variant dispatched (`propagateCont`). -/
def propagateRow {P : Type} (okTag errTag : Nat) (operand dest : Place) (next : P) : Row P :=
  .consume operand (propagateCont okTag errTag dest next)

-- spec EFF-3 38210c689a08019b
-- spec EFF-3 602dc1a382a60d3d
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
state reads and writes and promises no termination. -/
def licensed (callee : Boundary T K) (reachesWord creates : Bool) : Bool :=
  callee.row.isEmpty && !reachesWord && !callee.waits && !creates

/-- The functions a body's call nodes name, starting calls included. -/
def Body.callees (b : Body T) : List String :=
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
      | some f => (f.body.map Body.callees).getD []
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
