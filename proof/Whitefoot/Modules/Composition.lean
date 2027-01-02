module

import all Init.ShareCommon
public import Whitefoot.Modules.Correspondence
public import Whitefoot.Step
public import Whitefoot.Types

/-!
# Module verdicts, composition and the no-heap requirement (part L13)

A module's source verdict is every judgment on its records [MOD-8]: the
judgments of this chapter and those of the other chapters, which enter as a
parameter. Each judgment gives every rejection it establishes; which one is
reported is DIAG-4's choice, a parameter `Select`. A program
composes when its selected modules' verdicts hold, every declared function
has its definition, every required instance checks and its entry's target
requirement holds [MOD-8, MOD-9, MOD-17]. Execution starts at the selected
function [PROG-3]; a source bundle's heap declaration withdraws the heap
[PROG-5].
-/

@[expose] public section


namespace Kernel.Modules

/-- A judgment on a module's records, of this chapter or another: the stage
that judges it, and every rejection it establishes on the module's records,
one for each subject its rule names, in no meaningful order. -/
structure ModuleJudgment where
  stage : Stage
  judge : Program → ModId → List Rejection

/-- DIAG-4's choice of the reported rejection among those established, each
with its stage: stage precedence, each stage's order of sites,
the citation at one node of the rule this specification defines first, and
the semantic stage's implementation-defined order at distinct nodes. It is
a parameter here: a statement holds for every choice `SelectsByContent`
admits. -/
abbrev Select := List (Stage × Rejection) → Option Rejection

/-- A choice reads the rejections by content alone: it does not depend on
their order in the list, it gives one of them, and it gives none only when
there is none. -/
def SelectsByContent (sel : Select) : Prop :=
  (∀ l l' : List (Stage × Rejection), List.Perm l l' → sel l = sel l') ∧
  (∀ (l : List (Stage × Rejection)) (r : Rejection), sel l = some r → ∃ s, (s, r) ∈ l) ∧
  (∀ l : List (Stage × Rejection), sel l = none ↔ l = [])

/-! ## The heap -/

/-- A type's text, for payloads. -/
def tyText (t : TyRef) : String :=
  " ".intercalate (t.map fun
    | .param k => s!"T{k}"
    | .head n _ => n
    | .const n => toString n
    | .constTerm n _ => n
    | .fnParam k => s!"F{k}"
    | .fn (.decl _ n) _ _ => n
    | .fn (.prel n) _ _ => n)

-- spec PROG-5 25dd7a40886c1091
/-- A heap-allocating operation: a construction record whose declared
result type, before any type argument is substituted, is a type whose own
storage is on the heap, or a row that grows a window. -/
def heapAllocating (pr : Params) : OpKind → TyRef → Bool
  | .construction, t => pr.ownStorageOnHeap t
  | .growsWindow, _ => true
  | .other, _ => false

/-- The walk of a type's parts, taking one part from its queue at each step
of the fuel: `some true` at the first part whose own storage is on the heap,
`some false` when the queue empties with none, and `none` when the fuel runs
out first. -/
def partsLoop (pr : Params) : Nat → List TyRef → List TyRef → Option Bool
  | _, [], _ => some false
  | 0, _ :: _, _ => none
  | k + 1, t :: ts, seen =>
    if pr.ownStorageOnHeap t then some true
    else
      let new := dedup ((pr.partStep t).filter (!seen.contains ·))
      partsLoop pr k (ts ++ new) (seen ++ new)

/-- Whether a type holds, as itself, a field, a payload field or an element
at any depth, private fields included, a type whose own storage is on the
heap [TYPE-12], when the walk of its parts decides it within the fuel. -/
def holdsHeap (pr : Params) (fuel : Nat) (t : TyRef) : Option Bool := partsLoop pr fuel [t] [t]

/-- Whether a source bundle carries the heap declaration. -/
def Program.heapFree (p : Program) (m : ModId) : Bool :=
  p.isBundleModule m && !(heapItems p m).isEmpty

-- spec PROG-5 2d583f2c479c018d
-- spec PROG-5 782310db33c992be
-- spec PROG-5 218b3ba4e38b7278
/-- Every complete written type, a type argument included, whose own storage
is on the heap, and every call of a heap-allocating operation, in a source
bundle that carries the heap declaration. It withdraws exactly those: an
object whose storage the runtime holds [SHARE-1] is not a type whose own
storage is on the heap, so it stays available. -/
def prog5 (pr : Params) (p : Program) (m : ModId) : List Rejection :=
  if !p.heapFree m then []
  else (p.recordsOf m).flatMap fun f => (p.view f).decls.flatMap fun d =>
    let result := d.typingIn m
    (result.written.filterMap fun ts =>
      if pr.ownStorageOnHeap ts.1 then some (rej "PROG-5" ts.2 [tyText ts.1]) else none) ++
    result.calls.filterMap fun c =>
      match c.callee with
      | .op k t => if heapAllocating pr k t then some (rej "PROG-5" c.site [tyText t]) else none
      | _ => none

/-! ## Chapter 5's judgments -/

-- spec PROG-4 cc4202e55760da46
def prog4BundleJudgment : ModuleJudgment := { stage := .declarationPlacement, judge := prog4Bundle }

-- spec PROG-4 cc4202e55760da46
def prog4ModulesJudgment : ModuleJudgment := { stage := .moduleForms, judge := prog4Modules }

-- spec MOD-12 ad1317dbdd0af1b1
def mod12Judgment : ModuleJudgment := { stage := .moduleForms, judge := mod12 }

-- spec MOD-6 ad1317dbdd0af1b1
def mod6Judgment : ModuleJudgment := { stage := .moduleForms, judge := mod6 }

-- spec MOD-7 ad1317dbdd0af1b1
def mod7Judgment : ModuleJudgment := { stage := .moduleForms, judge := mod7 }

-- spec MOD-3 747e12b41846b002
def mod3Judgment : ModuleJudgment := { stage := .inventory, judge := mod3 }

-- spec MOD-4 747e12b41846b002
def mod4Judgment (pr : Params) : ModuleJudgment := { stage := .inventory, judge := mod4 pr }

-- spec MOD-5 1ebd81c4d5ff4414
def mod5Judgment : ModuleJudgment := { stage := .resolution, judge := mod5 }

-- spec MOD-10 f71e6a07550a2c70
def mod10Judgment : ModuleJudgment := { stage := .resolution, judge := mod10StdPrefix }

-- spec MOD-13 13f91179d6756f6d
def mod13SegmentJudgment : ModuleJudgment := { stage := .segmentDerivation, judge := mod13 false }

-- spec MOD-13 13f91179d6756f6d
def mod13CompleteJudgment : ModuleJudgment := { stage := .completeDerivation, judge := mod13 true }

-- spec MOD-14 0cccbe1412da4ce1
def mod14Judgment (pr : Params) : ModuleJudgment := { stage := .signatureClosure, judge := mod14 pr }

-- spec MOD-15 9c2750426cd05809
def mod15Judgment (pr : Params) : ModuleJudgment := { stage := .interfaceCorrespondence, judge := mod15 pr }

-- spec PROG-5 21ab60044be41602
def prog5Judgment (pr : Params) : ModuleJudgment := { stage := .semantic, judge := prog5 pr }

/-- The judgments chapter 5 makes on a module's records. -/
def chapter5Judgments (pr : Params) : List ModuleJudgment :=
  [prog4BundleJudgment, prog4ModulesJudgment, mod12Judgment, mod6Judgment, mod7Judgment,
    mod3Judgment, mod4Judgment pr, mod5Judgment, mod10Judgment, mod13SegmentJudgment,
    mod13CompleteJudgment, mod14Judgment pr, mod15Judgment pr, prog5Judgment pr]

/-- Every rejection a list of judgments establishes on a module, with its
judgment's stage. -/
def tagged (js : List ModuleJudgment) (p : Program) (m : ModId) : List (Stage × Rejection) :=
  js.flatMap fun j => (j.judge p m).map fun r => (j.stage, r)

-- spec MOD-8 6dcc65c3a4583a5b
/-- A module's source verdict: every judgment on its records, this chapter's
and the other chapters', the one DIAG-4 selects reported. It reads no other
module's implementation record. -/
def moduleVerdict (pr : Params) (sel : Select) (others : List ModuleJudgment) (p : Program) (m : ModId) :
    Option Rejection :=
  sel (tagged (chapter5Judgments pr ++ others) p m)

/-! ## What a verdict reads -/

/-- What a module's verdict may read: the build's selection, the host's tree
and every graph record, the module's own records, and the interface record
of each module of a scope. -/
structure ScopeView where
  main : Main
  stdRoot : DirId
  host : Host
  graphs : List (DirId × GraphRecord)
  records : List (FileId × Option RecordView)
  interfaces : List (ModId × Option RecordView)
  deriving BEq

def ScopeView.of (scope : Program → ModId → List ModId) (p : Program) (m : ModId) : ScopeView :=
  { main := p.main, stdRoot := p.stdRoot, host := p.host, graphs := p.graphs,
    records := (p.recordsOf m).map (fun f => (f, (p.records.lookup f).map (·.forModule m))),
    interfaces := (scope p m).map (fun n => (n, (p.records.lookup n.interfaceFile).map (·.forModule n))) }

/-- A judgment reads only a scope's view: two programs with one view of a
module give it the same rejections, up to their order. -/
def ReadsOnly (scope : Program → ModId → List ModId) (j : ModuleJudgment) : Prop :=
  ∀ (p p' : Program) (m : ModId),
    ScopeView.of scope p m = ScopeView.of scope p' m → List.Perm (j.judge p m) (j.judge p' m)

/-! ## Instances and the execution closure -/

/-- A concrete instance of a function: the function, its type actuals and
its function-kind actuals, each itself a concrete instance with its own
actuals [FN-2]. -/
structure Inst where
  fn : DeclRef
  tys : List TyRef := []
  fns : List Inst := []
  deriving Repr

mutual
/-- Equality of instances, field by field: Lean's `DecidableEq` deriving does
not cover a nested inductive (`Ty.beq`). -/
def Inst.decEq : (a b : Inst) → Decidable (a = b)
  | ⟨f, t, g⟩, ⟨f', t', g'⟩ =>
    if hf : f = f' then
      if ht : t = t' then
        match Inst.decEqList g g' with
        | isTrue hg => isTrue (by subst hf; subst ht; subst hg; rfl)
        | isFalse hg => isFalse (fun e => hg (Inst.mk.inj e).2.2)
      else isFalse (fun e => ht (Inst.mk.inj e).2.1)
    else isFalse (fun e => hf (Inst.mk.inj e).1)

def Inst.decEqList : (a b : List Inst) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => nomatch e)
  | _ :: _, [] => isFalse (fun e => nomatch e)
  | a :: as, b :: bs =>
    match withPtrEqDecEq a b (fun _ => Inst.decEq a b) with
    | isFalse h1 => isFalse (fun e => h1 (List.cons.inj e).1)
    | isTrue h1 =>
      match Inst.decEqList as bs with
      | isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h2 => isFalse (fun e => h2 (List.cons.inj e).2)
end

/-- The walk can compare instances built at different calls. Share equal
subtrees across the two keys before comparing their children, and stop at
the first difference. Lean's sharing primitive is logically the identity
and `withPtrEqDecEq` retains the structural decision in full. -/
instance : DecidableEq Inst := fun a b =>
  withPtrEqDecEq a b fun _ =>
    if a.fn != b.fn || a.fns.isEmpty || b.fns.isEmpty then Inst.decEq a b
    else
      let pair := ShareCommon.shareCommon' (a, b)
      cast (by rfl) (Inst.decEq pair.1 pair.2)

mutual
/-- An instance as the tokens of a function argument inside a type. -/
def Inst.toTyRef : Inst → TyRef
  | ⟨r, tys, fns⟩ => .fn r tys.length fns.length :: (tys.flatten ++ Inst.toTyRefList fns)

def Inst.toTyRefList : List Inst → TyRef
  | [] => []
  | i :: is => i.toTyRef ++ Inst.toTyRefList is
end

/-- The value of an operation over the two literals that follow its token. -/
def foldOperands (op : String) : TyRef → Option TyRef
  | .const a :: .const b :: rest => (CArg.foldOp op a b).map fun n => .const n :: rest
  | _ => none

/-- Read one original token with what follows it already substituted. An
operation CONST-1 rejects keeps its token and both operands. -/
def substTok (i : Inst) (tok : TyTok) (rest : TyRef) : TyRef :=
  match tok with
  | .param k => i.tys[k]?.getD [.param k] ++ rest
  | .fnParam k => (i.fns[k]?.map Inst.toTyRef).getD [.fnParam k] ++ rest
  | .constTerm op 2 => (foldOperands op rest).getD (tok :: rest)
  | _ => tok :: rest

/-- A type with the instance's type actuals put for its type and const
parameters and its function actuals for the function parameters a nominal's
list holds, and with each operation whose operands become literals evaluated
[CONST-1]. The fold reads the tokens of `t` alone, never those of an actual. -/
def substTy (i : Inst) (t : TyRef) : TyRef :=
  t.foldr (substTok i) []

/-- The definition of a function: the declaration that writes its body, in
its module's implementation records or a source bundle's. A pending
declaration and a function the build supplies have none here. -/
def definitionOf (p : Program) (r : DeclRef) : Option (ModId × FileId × DeclView) :=
  match r with
  | .prel _ => none
  | .decl n name =>
    (p.implRecords n).findSome? fun f =>
      ((p.view f).decls.find? fun d => d.name == name && d.kind == .func && d.body).map fun d => (n, f, d)

/-- The function a callee path names in record `f` of module `m`. -/
def resolveFn (pr : Params) (p : Program) (m : ModId) (f : FileId) (q : Path) : Option DeclRef :=
  match resolvePath pr p m f .callable q with
  | some (.decl r _) => some r
  | some (.prelude name _) => some (.prel name)
  | _ => none

/-- What one call of an instance's body gives: the instance it calls, or an
operation with its declared result type before substitution. -/
inductive CallStep where
  | inst (i : Inst) (site : Site)
  | op (kind : OpKind) (declared : TyRef) (site : Site)

/-- A memo belongs to one call in one caller instance. Thus the complete
resolved argument determines its substitution. -/
abbrev ActualMemo := List (FnArg × Inst)

mutual
/-- A function-kind argument of a call, in an instance's body, as the
concrete instance it names: a function with the instance's actuals
substituted into its type arguments and its own function-kind arguments, at
every depth; or the function-kind actual the instance names for a formal. -/
def fnActual (i : Inst) : FnArg → StateM ActualMemo (Option Inst)
  | .formal k => pure i.fns[k]?
  | .ref r tys fns => do return some ⟨r, tys.map (substTy i), (← fnActualsWith i fns)⟩

def fnActualsWith (i : Inst) : List FnArg → StateM ActualMemo (List Inst)
  | [] => pure []
  | a :: as => do
    if let some j := (← get).lookup a then return j :: (← fnActualsWith i as)
    let some j ← fnActual i a | return ← fnActualsWith i as
    modify fun memo => (a, j) :: memo
    return j :: (← fnActualsWith i as)
end

/-- Preserve all argument slots. Equal subtrees share their computation,
including when two bindings have separately written the same actual. -/
def fnActuals (i : Inst) (args : List FnArg) : List Inst :=
  (fnActualsWith i (ShareCommon.shareCommon' args)).run' []

/-- Instantiate one call template in the scope of its definition. -/
def stepOf (pr : Params) (p : Program) (m : ModId) (f : FileId) (i : Inst) (c : CallView) :
    Option CallStep :=
  match c.callee with
  | .formal k => (i.fns[k]?).map fun a => .inst a c.site
  | .func q tys fns =>
    (resolveFn pr p m f q).map fun r =>
      .inst ⟨r, tys.map (substTy i), fnActuals i fns⟩ c.site
  | .op k t => some (.op k t c.site)

-- spec MOD-17 2665853b0618d6fb
/-- What an instance's checked body calls, in every branch: each call of a
function as the concrete instance the call selects [FN-2], its type
arguments with the instance's actuals substituted and its function-kind
arguments as the instances they name; each call of a function-kind formal as
the function-kind actual the instance names, with its own actuals; and each
operation. An erased proof annotation writes no call. -/
def callsOf (pr : Params) (p : Program) (i : Inst) : List CallStep :=
  match definitionOf p i.fn with
  | none => []
  | some (n, f, d) => (d.typingIn n).calls.filterMap (stepOf pr p n f i)

/-- The concrete types of an instance's parameters, results and the values
its body evaluates, binds or releases. -/
def typesOf (p : Program) (i : Inst) : List TyRef :=
  match definitionOf p i.fn with
  | none => []
  | some (n, _, d) => (d.typingIn n).types.map (substTy i)

-- spec MOD-17 c7f3b04a8b413f4c
/-- An instance uses the heap on its own when its body calls a
heap-allocating operation, or when a concrete type of its parameters,
results or values holds a type whose own storage is on the heap, since
releasing such a value frees heap storage [STOR-3]. The answer is `some`
when the calls or the walks of the types' parts decide it within the fuel,
and `none` when a walk the answer needs did not end. -/
def usesHeapOnOwn (pr : Params) (fuel : Nat) (p : Program) (i : Inst) : Option Bool :=
  if (callsOf pr p i).any (fun
      | .op k t _ => heapAllocating pr k t
      | _ => false) then some true
  else
    let answers := (typesOf p i).map (holdsHeap pr fuel)
    if answers.contains (some true) then some true
    else if answers.all Option.isSome then some false
    else none

/-- The instances an instance calls. -/
def succsOf (pr : Params) (p : Program) (i : Inst) : List Inst :=
  dedup ((callsOf pr p i).filterMap fun
    | .inst j _ => some j
    | _ => none)

/-- The breadth-first walk from an entry, taking one position from its queue
at each step of the fuel: each instance reached, with the position of the
instance that first called it, and whether the walk ended within the
fuel. -/
def closureLoop (pr : Params) (p : Program) :
    Nat → List Nat → List (Inst × Option Nat) → List (Inst × Option Nat) × Bool
  | _, [], vs => (vs, true)
  | 0, _ :: _, vs => (vs, false)
  | k + 1, q :: qs, vs =>
    match vs[q]? with
    | none => closureLoop pr p k qs vs
    | some iv =>
      let new := (succsOf pr p iv.1).filter fun j => !(vs.any fun x => x.1 == j)
      closureLoop pr p k (qs ++ (List.range new.length).map (· + vs.length))
        (vs ++ new.map fun j => (j, some q))

-- spec MOD-17 2665853b0618d6fb
/-- An entry's execution closure, in breadth-first order from the entry:
the entry function and every instance its checked body reaches through its
calls. Definitions it does not reach impose nothing on the entry. Within a
fuel the walk gives a prefix of it, the whole when `closureEnds` holds. -/
def closure (pr : Params) (fuel : Nat) (p : Program) (e : DeclRef) : List (Inst × Option Nat) :=
  (closureLoop pr p fuel [0] [(⟨e, [], []⟩, none)]).1

/-- Whether an entry's closure walk ended within the fuel: finite
instantiation is FN-6's (part L3), and a statement over the closure takes
it as a premise. -/
def closureEnds (pr : Params) (fuel : Nat) (p : Program) (e : DeclRef) : Bool :=
  (closureLoop pr p fuel [0] [(⟨e, [], []⟩, none)]).2

/-- The instances among `insts` that require the heap: those that use it on
their own, and those that call one that requires it. -/
def requiresSet (next : Inst → List Inst) (own : List Inst) (insts : List Inst) : List Inst :=
  (List.range insts.length).foldl
    (fun s _ => dedup (s ++ insts.filter fun i => (next i).any s.contains)) own

/-- The instances reachable from `i` among `insts`, `i` included. -/
def reachesWithin (next : Inst → List Inst) (insts : List Inst) (i : Inst) : List Inst :=
  (List.range insts.length).foldl
    (fun s _ => dedup (s ++ s.flatMap fun x => (next x).filter insts.contains)) [i]

/-- The component of the closure's call graph that holds `i`. -/
def componentOf (next : Inst → List Inst) (insts : List Inst) (i : Inst) : List Inst :=
  (reachesWithin next insts i).filter fun j => (reachesWithin next insts j).contains i

-- spec MOD-17 276a9679bc4bd074
/-- A component introduces the requirement of the heap when its functions
require it and no function of another component that they call does. -/
def introduces (next : Inst → List Inst) (req : List Inst) (c : List Inst) : Bool :=
  c.all req.contains && c.all fun x => (next x).all fun y => c.contains y || !req.contains y

/-- The site of a function's declaration: its definition's. -/
def declSite (p : Program) (r : DeclRef) : Site :=
  match definitionOf p r with
  | some (_, _, d) => d.site
  | none => default

/-- The instances on the walk's path from the entry to position `k`. -/
def pathLoop (vs : List (Inst × Option Nat)) : Nat → Nat → List Inst → List Inst
  | 0, _, acc => acc
  | fuel + 1, k, acc =>
    match vs[k]? with
    | none => acc
    | some (i, none) => i :: acc
    | some (i, some q) => pathLoop vs fuel q (i :: acc)

/-- The call path from the entry to position `k`, each instance named by
its function. -/
def callPath (vs : List (Inst × Option Nat)) (k : Nat) : List String :=
  (pathLoop vs (vs.length + 1) k []).map fun i => i.fn.name

/-- Cache each answer for both completion and the choice of a report. -/
def heapAnswers (pr : Params) (fuel : Nat) (p : Program) (vs : List (Inst × Option Nat)) :=
  vs.map fun x => (x.1, usesHeapOnOwn pr fuel p x.1)

/-- MOD-17's one rejection for an entry that states the no-heap requirement:
of the first introducing component a breadth-first walk from the entry
reaches, the first function in that walk that uses the heap on its own,
with the call path from the entry. A function counts as using the heap when
its answer within the fuel is `some true`; `check` reads the report only
when every answer is `some`. -/
def chooseHeapReport (pr : Params) (p : Program) (vs : List (Inst × Option Nat))
    (answers : List (Inst × Option Bool)) : Option Rejection :=
  let insts := vs.map (·.1)
  let succs := insts.map fun i => (i, (succsOf pr p i).filter insts.contains)
  let next (i : Inst) : List Inst := (succs.lookup i).getD []
  let users := (answers.filter fun x => x.2 == some true).map Prod.fst
  let req := requiresSet next users insts
  match insts.find? (fun i => introduces next req (componentOf next insts i)) with
  | none => none
  | some i0 =>
    let c := componentOf next insts i0
    match (indexed vs).find? (fun kv => c.contains kv.2.1 && users.contains kv.2.1) with
    | none => none
    | some kv => some (rej "MOD-17" (declSite p kv.2.1.fn) (callPath vs kv.1))

-- spec MOD-17 1e56031bf7490afa
-- spec MOD-17 de127320f804f1a9
def noHeapReport (pr : Params) (fuel : Nat) (p : Program) (e : DeclRef) : Option Rejection :=
  let vs := closure pr fuel p e
  chooseHeapReport pr p vs (heapAnswers pr fuel p vs)

/-! ## Entries and composition -/

-- spec MOD-9 013c4cee41e450d3
/-- The function an entry names: its path's last component in the module its
other components name. -/
def entryFunction (d : DirId) (e : EntryDecl) : DeclRef :=
  .decl ⟨d, e.path.comps.dropLast⟩ (e.path.comps.getLast?.getD "")

/-- The entries a program's build may select: its own graph's named entries,
since a bound package's select nothing, or a source bundle's `main`
[PROG-3]. -/
def namedEntries (p : Program) : List EntryDecl :=
  match p.main with
  | .bundle _ => [{ name := "main", path := ⟨.pkg, ["main"]⟩, site := default }]
  | .graph r => (p.graphAt r).entries

-- spec MOD-9 c836b3c20d964484
/-- The resolution-stage half of MOD-9: an entry names a public, ordinary,
nongeneric function, which the module's interface declares. -/
def entryFunctionFailure (p : Program) (e : EntryDecl) : Option Rejection :=
  match p.main with
  | .bundle _ => none
  | .graph r =>
    let n : ModId := ⟨r, e.path.comps.dropLast⟩
    let name := e.path.comps.getLast?.getD ""
    match (p.view n.interfaceFile).decls.find? (fun d => d.name == name && d.kind == .func) with
    | none => some (rej "MOD-9" e.site [e.name, s!"{n.text} declares no public function {name}"])
    | some d =>
      if !d.isPublic then some (rej "MOD-9" e.site [e.name, s!"{name} is not public"])
      else if d.generic then some (rej "MOD-9" e.site [e.name, s!"{name} is generic"])
      else none

/-- Compare the resolved declaration, including the package, after resolving
any alias in the record that wrote the parameter. -/
def processValue (pr : Params) (p : Program) (m : ModId) (f : FileId) (x : Param) (name : String) : Bool :=
  x.kind == "" && match x.ty with
    | [.name q 0] =>
      match resolvePath pr p m f .typeName q with
      | some (.decl r _) => r == .decl ⟨p.stdRoot, ["process"]⟩ name
      | _ => false
    | _ => false

-- spec PROG-3 74a7ce85170f6135
def processSignature (pr : Params) (p : Program) (m : ModId) (f : FileId) (d : DeclView) : Bool :=
  let inputs := match d.header.params with
    | [] => true
    | [x] => processValue pr p m f x "Inputs"
    | _ => false
  let status := match d.header.results with
    | [x] => processValue pr p m f x "ExitStatus"
    | _ => false
  !d.generic && inputs && status

/-- Public entries are judged at the interface. Private selections and
bundle functions have their signatures in the defining record. -/
def entryDeclaration (p : Program) (r : DeclRef) : Option (ModId × FileId × DeclView) :=
  match r with
  | .prel _ => none
  | .decl m name =>
    let files := if p.isBundleModule m then p.implRecords m else m.interfaceFile :: p.implRecords m
    files.findSome? fun f =>
      ((p.view f).decls.find? fun d => d.name == name && d.kind == .func).map fun d => (m, f, d)

-- spec PROG-3 88a4dc39539bc670
def entrySignatureFailure (pr : Params) (p : Program) (r : DeclRef) : Option Rejection := do
  let (m, f, d) ← entryDeclaration p r
  if processSignature pr p m f d then none
  else some (rej "PROG-3" (d.functionNameSite.getD d.site)
    [reprStr d.header, "nongeneric () or (std::process::Inputs) -> std::process::ExitStatus"])

-- spec MOD-9 69d9567d98f11870
-- spec PROG-3 c624ba8f1c30bcfc
/-- The graph's own entries and any additional selection. A bundle
without a main has no declaration to judge. -/
def entryCandidates (p : Program) (selected : Option DeclRef) : List DeclRef :=
  let named := (namedEntries p).map (entryFunction p.ownRoot)
  match p.main with
  | .bundle _ => named
  | .graph _ => named ++ selected.toList.filter fun r => !named.contains r

def entrySignatureReports (pr : Params) (p : Program) (selected : Option DeclRef) : List (Stage × Rejection) :=
  ((entryCandidates p selected).filterMap (entrySignatureFailure pr p)).map fun r => (.signatureClosure, r)

-- spec MOD-8 6f3444dc38591fc2
-- spec MOD-8 377c4c0540b0763e
-- spec MOD-10 6db2d13ac92f9d0f
/-- Every interface function declaration of a module without a definition:
no body in its module's implementation records and no definition the build
supplies for a host function, which the host modules that appendix B gives
declare [PRE-2]. Such a declaration is pending: callers use its written
boundary, and it blocks only composition. -/
def pendingDecls (p : Program) (supplied : DeclRef → Bool) (m : ModId) : List Rejection :=
  if p.isBundleModule m then []
  else ((p.view m.interfaceFile).decls.filter (·.kind == .func)).filterMap fun d =>
    if (definitionOf p (.decl m d.name)).isSome || supplied (.decl m d.name) then none
    else some (rej "MOD-8" d.site [m.text])

/-- L3 assigns each nominal visit to one requesting function in the
closure. At each index check the function itself (none) and then each
of its assigned instances. L13 need not know the representation of a
nominal request. The schedule is a walk of its own within the fuel, and
says whether it ended. -/
structure InstanceChecks (α : Type) where
  schedule : Nat → Program → List (Inst × Option Nat) → Array (List α) × Bool
  inspect : Program → List (Inst × Option Nat) → Nat → Inst → Option α → List Rejection

/-- Keep the result of each inspection, including successful ones.
The rows follow the same order as the functions. -/
structure EntryRun (α : Type) where
  functions : List (Inst × Option Nat)
  checked : List (List Rejection × List (α × List Rejection))

def inspectVisits {α : Type} (checks : InstanceChecks α) (p : Program)
    (vs : List (Inst × Option Nat)) (visits : Array (List α)) : EntryRun α :=
  let rows := (indexed vs).map fun (k, pair) =>
    let inspect := checks.inspect p vs k pair.1
    (inspect none, ((visits[k]?).getD []).map fun a => (a, inspect (some a)))
  ⟨vs, rows⟩

def runEntry {α : Type} (pr : Params) (fuel : Nat) (checks : InstanceChecks α) (p : Program)
    (fn : DeclRef) : EntryRun α :=
  let vs := closure pr fuel p fn
  inspectVisits checks p vs (checks.schedule fuel p vs).1

/-- Keep the inputs of the inspections and report until all named entries
have finished their walks. An entry without a heap requirement needs no
heap answers. -/
structure EntryWalk (α : Type) where
  functions : List (Inst × Option Nat)
  visits : Array (List α)
  heap : Option (List (Inst × Option Bool))
  ended : Bool

def walkEntry {α : Type} (pr : Params) (fuel : Nat) (checks : InstanceChecks α) (p : Program)
    (e : EntryDecl) : EntryWalk α :=
  let fn := entryFunction p.ownRoot e
  let walk := closureLoop pr p fuel [0] [(⟨fn, [], []⟩, none)]
  let tasks := checks.schedule fuel p walk.1
  let heap := if e.noHeap then some (heapAnswers pr fuel p walk.1) else none
  ⟨walk.1, tasks.1, heap, walk.2 && tasks.2 && heap.all (fun xs => xs.all fun x => x.2.isSome)⟩

/-- Whether the walks an entry's conditions read ended within the fuel: the
closure walk, the schedule of the instance checks and, for an entry that
states the no-heap requirement, the walks that decide each closure
function's use of the heap. -/
def entryWalksEnd {α : Type} (pr : Params) (fuel : Nat) (checks : InstanceChecks α) (p : Program)
    (e : EntryDecl) : Bool :=
  (walkEntry pr fuel checks p e).ended

/-- The flag contributed by the schedule alone, for comparing two sets of
instance checks on their respective programs. -/
def scheduleEnds {α : Type} (pr : Params) (fuel : Nat) (checks : InstanceChecks α) (p : Program)
    (e : EntryDecl) : Bool :=
  (checks.schedule fuel p (closure pr fuel p (entryFunction p.ownRoot e))).2

def EntryRun.reports {α : Type} (run : EntryRun α) : List Rejection :=
  run.checked.flatMap fun (fn, visits) => fn ++ visits.flatMap Prod.snd

/-- An entry's own conditions, each judged in the semantic stage: every
declared function has its definition, every required concrete instance
checks (`instanceCheck`, FN-2 and FN-6, part L3, which reports at the
template's source and names a call that requested the instance), and the
entry's no-heap requirement over its own closure. -/
def finishEntry {α : Type} (pr : Params) (instanceCheck : InstanceChecks α)
    (supplied : DeclRef → Bool) (p : Program) (u : BoundUnit) (walk : EntryWalk α) :
    List (Stage × Rejection) :=
  let run := inspectVisits instanceCheck p walk.functions walk.visits
  (u.modules.flatMap (pendingDecls p supplied) ++ run.reports ++
    (walk.heap.bind (chooseHeapReport pr p walk.functions)).toList).map fun r => (Stage.semantic, r)

def entryConditions {α : Type} (pr : Params) (fuel : Nat) (instanceCheck : InstanceChecks α)
    (supplied : DeclRef → Bool) (p : Program) (u : BoundUnit) (e : EntryDecl) : List (Stage × Rejection) :=
  finishEntry pr instanceCheck supplied p u (walkEntry pr fuel instanceCheck p e)

/-- The verdicts of modules listed in the bound unit's module order, as
MOD-8 orders them within DIAG-4's stages: every rejection of every module in
the frontend stages, those before the semantic stage, goes with `front` to
DIAG-4's choice, since each stage is complete over the unit before the next
begins; after the frontend stages, the modules' semantic-stage verdicts are
judged in the module order, and the first module that rejects reports the
rejection the choice takes among its own. -/
def unitVerdicts (pr : Params) (sel : Select) (others : List ModuleJudgment) (p : Program)
    (ms : List ModId) (front : List (Stage × Rejection)) : Option Rejection :=
  let judged (m : ModId) := tagged (chapter5Judgments pr ++ others) p m
  match sel (front ++ (ms.flatMap judged).filter (·.1 != .semantic)) with
  | some r => some r
  | none => ms.findSome? fun m => sel ((judged m).filter (·.1 == .semantic))

/-- What checking a program gives. -/
inductive Verdict where
  | accept
  | reject (r : Rejection)
  /-- An input-envelope failure [BUILD-1], not a source-language rejection. -/
  | input (why : String)
  /-- The model's walks that the verdict reads did not end within its fuel:
  no source verdict, and no input-envelope failure. -/
  | unfinished
  deriving Repr, BEq

/-- Judge the selected modules once. Only complete walks supply the
entry reports from which DIAG-4 selects a rejection. -/
def composeEntries {α : Type} (pr : Params) (fuel : Nat) (sel : Select) (others : List ModuleJudgment)
    (instanceCheck : InstanceChecks α) (supplied : DeclRef → Bool)
    (p : Program) (u : BoundUnit) (es : List EntryDecl) : Verdict :=
  match unitVerdicts pr sel others p u.modules [] with
  | some r => .reject r
  | none =>
    let walks := es.map (walkEntry pr fuel instanceCheck p)
    if walks.all (·.ended) then
      match sel (walks.flatMap (finishEntry pr instanceCheck supplied p u)) with
      | some r => .reject r
      | none => .accept
    else .unfinished

-- spec MOD-8 d065eb99a184d074
-- spec MOD-8 21ab60044be41602
-- spec MOD-17 21ab60044be41602
-- spec MOD-9 0845ba02273d2bbb
-- spec MOD-10 382c86c3775ac21e
/-- An entry's composition: the selected modules' verdicts, the frontend
stages over every module and then the semantic stage in the bound unit's
module order (`unitVerdicts`), before the entry's own conditions
(`entryConditions`), whose no-heap requirement imposes nothing on another
entry. A standard library module's verdict reads only the library. -/
def composes {α : Type} (pr : Params) (fuel : Nat) (sel : Select) (others : List ModuleJudgment)
    (instanceCheck : InstanceChecks α) (supplied : DeclRef → Bool)
    (p : Program) (u : BoundUnit) (e : EntryDecl) : Verdict :=
  composeEntries pr fuel sel others instanceCheck supplied p u [e]

-- spec MOD-8 0dd9a3c7af40811c
/-- A program's check: graph formation; then the verdict of every module of
its own package and of every package it binds, in the bound unit's module
order (`unitVerdicts`), each named entry's function judged with them in the
resolution stage and every entry signature in signature closure, followed
by each named entry's composition. The selected
modules' verdicts are the same in every entry's composition, so they are
judged once, a standard library module's with the library; the choice among
the entries' own conditions, rejections of the semantic stage at distinct
nodes, is DIAG-4's. The entries' conditions are judged only when every
walk they read ended within the fuel (`entryWalksEnd`); otherwise the check
gives no verdict. -/
def check {α : Type} (pr : Params) (fuel : Nat) (sel : Select) (others : List ModuleJudgment)
    (instanceCheck : InstanceChecks α) (supplied : DeclRef → Bool) (p : Program)
    (selected : Option DeclRef := none) : Verdict :=
  match boundUnit p with
  | .input why => .input why
  | .reject r => .reject r
  | .ok u =>
    let front := ((namedEntries p).filterMap (entryFunctionFailure p)).map (fun r => (Stage.resolution, r))
    match unitVerdicts pr sel others p u.own (front ++ entrySignatureReports pr p selected) with
    | some r => .reject r
    | none =>
      match namedEntries p with
      | [] => .accept
      | es => composeEntries pr fuel sel others instanceCheck supplied p u es

-- spec PROG-3 eb76e4bcff30a476
/-- Execution starts by an ordinary call of the build-selected function, a
source bundle's `main` or a module program's entry (`entryFunction`): the
machine of chapter 2 starts at its code's entry point, where a program's
code makes that call with arguments of the function's ordinary signature.
The signature is checked before composition. Nothing in a call spells the heap. -/
def startCall {C P : Type} [Code C P] (c : C) : P := Code.entry c

end Kernel.Modules
