module

public import Whitefoot.OperandMoves
public import Whitefoot.Sharing

/-!
# The views of chapter 12's judgments, read from a source

The judgments of `Sharing.lean` read views of a program: a starting call, an
atomic statement, a shared object's type argument. This file reads those
views from the same `Source` the rows run (`Rows.lean`), so that a statement
about one program judges and executes one reading of it. What a view needs of
a part not built yet, a type's cells and its drop property (part L3), the
kind of a handle and the types a guard reaches (parts L3 and L4), comes from
a `SourceTyping`; what a name resolves to comes from the rows' own
parameters (`RowParams.callee`).
-/

@[expose] public section


namespace Kernel

/-- What the views read of typing, parts L3 and L4 [TYPE-12, OWN-15]: the
type table; the index of a type a type argument spells; for each handle, by
its place in the list, that the atomic statement at a position of a function
names, its kind and whether its state's settles-once cell holds `yes`; the types of
the paths its guard reaches; whether the declared boundary of the function a
callee's written path names reaches a one-word cell; and whether a function's result type has the
drop property. -/
structure SourceTyping where
  table : TypeTable
  typeOf : String → Nat
  handle : String → SPos → Nat → HandleKind
  settles : String → SPos → Nat → Bool
  guardReaches : String → SPos → List Nat
  reachesCell : List String → Bool
  resultDrops : String → Bool

/-- What the rows read of a state an atomic statement's handle names, whether
it settles once, is what the judgment of SHARE-2 reads of it [TYPE-12]. -/
def SourceTyping.SettlesAsRows (ty : SourceTyping) (prm : RowParams) (src : Source) : Prop :=
  ∀ pt k once, prm.settles src pt k = some once → ty.settles pt.fn pt.pos k = once

/-- Every statement position of a function's body. -/
def SourceFn.positions (f : SourceFn) : List SPos := bodyPositions f.body

/-- The written path of a call node's callee. -/
def callPath (call : Tree) : List String :=
  match call.kids.find? (·.prod == "callee") with
  | some c => calleePath (c.tokens.length * 4 + 8) c
  | none => []

/-- Whether a node is a call marked `spawn`, a starting call [GRAM-5]. -/
def isSpawnCall (n : Tree) : Bool := n.prod == "call" && hasLeaf n.kids "spawn"

/-- The starting call at `location` standing as `place`, as `startingCall`
reads it: its callee's `waits` [WAIT-1] and reference parameters, as the
function the callee resolves to declares them, or as the instance the call in
the function `caller` names has them, and whether its result type
has the drop property. A callee that resolves to neither does not wait. -/
def startingAt (prm : RowParams) (src : Source) (ty : SourceTyping) (caller location : String) (place : StartPlace)
    (n : Tree) : StartingCall :=
  match prm.callee src (callPath n) with
  | .function g =>
    match src.fn? g with
    | some gf =>
      { location, place, calleeWaits := gf.waits, referenceParams := gf.refParams, resultDrops := ty.resultDrops g }
    | none => { location, place, calleeWaits := false }
  | .external g =>
    match instanceAt prm caller n with
    | some t => { location, place, calleeWaits := t.waits, referenceParams := t.referenceParams,
                  resultDrops := ty.resultDrops g }
    | none => { location, place, calleeWaits := false }
  | _ => { location, place, calleeWaits := false }

/-- The name a declaration declares, for a location: the leaf after its
keyword, or its production where it has none. -/
def declName (d : Tree) : String :=
  match (leafTexts d.kids).dropWhile fun t =>
      !["fn", "struct", "enum", "interface", "binding", "const"].contains t with
  | _ :: name :: _ => name
  | _ => d.prod

-- spec WAIT-3 b831ecc6b88c2509
/-- The starting calls of a source, each as `startingAt` reads it: every
call marked `spawn` that a statement of a function body holds of its own,
standing as the whole right side of a binding statement, as a whole
statement, or as an operand of the statement; and every one a declaration
holds outside its function body, in a signature, a contract clause or a type
invariant. -/
def startingCallsOf (prm : RowParams) (src : Source) (ty : SourceTyping) : List StartingCall :=
  (src.fns.flatMap fun f =>
    f.positions.flatMap fun p =>
      match stmtAt f.body p with
      | none => []
      | some s0 =>
        let s := s0.stmt
        let place : StartPlace :=
          if (spawnBinding? s0).isSome then .bindingRhs
          else if (spawnStatement? s0).isSome then .statement
          else .other s!"an operand of a {s.prod}"
        (s.own.filter isSpawnCall).map fun n =>
          startingAt prm src ty f.name s!"{f.name} {p}: spawn {"::".intercalate (callPath n)}" place n) ++
  -- A declaration's own nodes leave out its body's statements, which the
  -- positions above read.
  src.decls.flatMap fun d =>
    (d.own.filter isSpawnCall).map fun n =>
      startingAt prm src ty (declName d) s!"{declName d}: spawn {"::".intercalate (callPath n)}"
        (.other s!"a part of the declaration of {declName d} outside a function body") n

/-- The own nodes of the statements inside the block of the statement at
`q`. -/
def innerNodes (f : SourceFn) (q : SPos) : List Tree :=
  ((positionsUnder f.body q).drop 1).flatMap fun p =>
    match stmtAt f.body p with
    | some s => s.stmt.own
    | none => []

/-- Does this function occurrence declare any write? For a linked
call use the installed name at this caller and token. Missing evidence
is distinct from an empty write row. This checks effects alone, not
whether a fresh input or an observable action is possible. -/
def guardFunctionWrites? (prm : RowParams) (src : Source) (caller : String) (c : Tree) : Option Bool := do
  match prm.callee src (callPath c) with
  | .function name =>
    let d ← src.decls.find? fun d => d.prod == "fn_decl" && (readFn d).name == name
    return !(writtenEffects d "writes").isEmpty
  | .external _ =>
    let t ← instanceAt prm caller c
    let d ← src.linked.lookup t.name
    return d.effects.any Prod.fst
  | _ => none

/-- The source declaration selected for a read-only call has no
written path, including paths below a reference parameter. -/
theorem guard_source_reads {prm : RowParams} {src : Source} {caller name : String} {c : Tree}
    (fn : prm.callee src (callPath c) = .function name)
    (read : guardFunctionWrites? prm src caller c = some false) :
    ∃ d ∈ src.decls, d.prod = "fn_decl" ∧ (readFn d).name = name ∧ writtenEffects d "writes" = [] := by
  cases found : src.decls.find? (fun d => d.prod == "fn_decl" && (readFn d).name == name) with
  | none => simp [guardFunctionWrites?, fn, found] at read
  | some d =>
    have matches_ := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at matches_
    refine ⟨d, List.mem_of_find?_eq_some found, matches_.1, matches_.2, ?_⟩
    cases writes : writtenEffects d "writes" with
    | nil => rfl
    | cons w ws => simp [guardFunctionWrites?, fn, found, writes] at read

/-- An external read-only result identifies a real target and excludes
every write in the declaration selected by that occurrence. -/
theorem guard_external_reads {prm : RowParams} {src : Source} {caller name : String} {c : Tree}
    (external : prm.callee src (callPath c) = .external name)
    (read : guardFunctionWrites? prm src caller c = some false) :
    ∃ t d, instanceAt prm caller c = some t ∧ src.linked.lookup t.name = some d ∧
      ∀ e ∈ d.effects, e.1 = false := by
  cases target : instanceAt prm caller c with
  | none => simp [guardFunctionWrites?, external, target] at read
  | some t =>
    cases decl : src.linked.lookup t.name with
    | none => simp [guardFunctionWrites?, external, target, decl] at read
    | some d =>
      refine ⟨t, d, rfl, decl, fun e mem => ?_⟩
      cases flag : e.1 with
      | false => rfl
      | true =>
        have writes : d.effects.any Prod.fst = true := List.any_eq_true.mpr ⟨e, mem, flag⟩
        simp [guardFunctionWrites?, external, target, decl, writes] at read

/-- What the guard of the atomic statement `s` of the function `caller` writes:
through the exchange or a function with a reference parameter, or by a `move`,
a consumption being a write [EXEC-3]. -/
def guardWritesOf (prm : RowParams) (src : Source) (caller : String) (s : Tree) : List String :=
  match atomicGuard? s with
  | none => []
  | some g =>
    (g.own.filter (·.prod == "call")).filterMap (fun c =>
      match prm.callee src (callPath c) with
      | .exchange => some "the exchange's places"
      | .function g =>
        if (src.fn? g).any (!·.refParams.isEmpty) then some s!"the reference arguments of {g}" else none
      | .external g =>
        if (instanceAt prm caller c).any (!·.referenceParams.isEmpty) then some s!"the reference arguments of {g}"
        else none
      | _ => none) ++
    (movesOf (s.tokens.length * 4 + 8) g).map fun a =>
      s!"the place that {" ".intercalate (a.tokens.map (·.text))} consumes"

-- spec SHARE-2 5bdd0e800c6a6414
/-- The atomic statement at a position of a function, if one is there, as
`atomicRejection` reads it:
the handles it names, each with its kind and its state's settles-once cell,
from typing, and whether the guard or a statement of the block names its
binding, or none where it names no handle, which SHARE-2 refuses; the calls in its
guard and block whose callee is a function of the source, or an instance of
one with no source body, that declares
`waits`; whether its block holds another atomic statement; what its guard
writes (`guardWritesOf`); the types its guard reaches and the calls in its
guard whose
declared boundary reaches a one-word cell, from typing. A statement on a read-only
handle writes nothing here: the paths a call writes through its reference
parameters [EFF-5] wait for part L6. -/
def atomicStmtAt (prm : RowParams) (src : Source) (ty : SourceTyping) (f : SourceFn) (p : SPos) :
    Option AtomicStmt :=
  match stmtAt f.body p with
  | none => none
  | some s0 =>
    let s := s0.stmt
    if s.prod != "atomic_stmt" then none
    else
      let targets := atomicTargets s
      let guard := match atomicGuard? s with
        | some g => g.own
        | none => []
      let inner := innerNodes f p
      let calls := (guard ++ inner).filter (·.prod == "call")
      let waiting := calls.filterMap fun c =>
        match prm.callee src (callPath c) with
        | .function g => if (src.fn? g).any (·.waits) then some g else none
        | .external g => if (instanceAt prm f.name c).any (·.waits) then some g else none
        | _ => none
      let guardCellCalls := ((guard.filter (·.prod == "call")).map callPath).filter ty.reachesCell
      let named := fun (x : String) => (guard.any fun n =>
          n.prod == "pbase" && (match n.kids with
            | [.leaf t] => t.text == x
            | _ => false)) ||
        ((positionsUnder f.body p).drop 1).any fun q =>
          namesBinding f.body q x (binderName x (p ++ [0]))
      some { location := s!"{f.name} {p}: atomic {((targets.map (·.1)).head?).getD ""}", functionWaits := f.waits,
             handles := targets.zipIdx.map fun ((x, _), i) =>
               { kind := ty.handle f.name p i, settles := ty.settles f.name p i, namesBinding := named x },
             waitingCalls := waiting,
             nested := ((positionsUnder f.body p).drop 1).any fun q =>
               (stmtAt f.body q).any (·.stmt.prod == "atomic_stmt"),
             guardWrites := guardWritesOf prm src f.name s, guardReaches := ty.guardReaches f.name p,
             guardCellCalls := guardCellCalls.map ("::".intercalate ·) }

/-- The atomic statements of a source, in the order of its positions. -/
def atomicStmtsOf (prm : RowParams) (src : Source) (ty : SourceTyping) : List AtomicStmt :=
  src.fns.flatMap fun f => f.positions.filterMap (atomicStmtAt prm src ty f)

-- spec SHARE-1 8ebec56cdf30b927
/-- The type arguments of shared objects a source writes, each as
`shareTypes` reads it: the type arguments of each call whose callee makes a
shared object or a further handle to one, as a state, and of each that makes
a frozen object, as a value. -/
def shareCasesOf (prm : RowParams) (src : Source) (ty : SourceTyping) : List ShareCase :=
  src.fns.flatMap fun f =>
    f.positions.flatMap fun p =>
      match stmtAt f.body p with
      | none => []
      | some s0 =>
        s0.stmt.own.filterMap fun n =>
          if n.prod != "call" then none
          else
            let location := s!"{f.name} {p}: {"::".intercalate (callPath n)}"
            let instances := (callTargs n.kids).map ty.typeOf
            let op : Option ObjectOp := match prm.callee src (callPath n) with
              | .object op => some op
              | .external _ => (instanceAt prm f.name n).bind (·.object)
              | _ => none
            match op with
            | some (.create .shared _) => some (.typeArg location .state instances)
            | some (.create .frozen _) => some (.typeArg location .frozen instances)
            | some .share => some (.typeArg location .state instances)
            | _ => none

/-- The rejections chapter 12's judgments give a source: each starting
call's [WAIT-3], each atomic statement's [WAIT-1, SHARE-2] and each shared object's
type argument's [SHARE-1], in that order. -/
def sourceRejections (prm : RowParams) (src : Source) (ty : SourceTyping) : List PermissionRejection :=
  (startingCallsOf prm src ty).filterMap startingCall ++
    (atomicStmtsOf prm src ty).filterMap (atomicRejection ty.table) ++
    (shareCasesOf prm src ty).filterMap (shareTypes ty.table)

end Kernel
