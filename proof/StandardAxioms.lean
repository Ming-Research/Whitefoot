import Lean
import Whitefoot
import Fixtures

/-!
Every declaration of the model and of its fixtures may depend on no axiom beyond Lean's
standard three. An unproved step (`sorry`, the axiom `sorryAx`), an evaluation
the kernel does not check (`native_decide`, which adds an axiom of its own) or
a new `axiom` would add one, and this file would fail to build.

The check enumerates the declarations of every module under `Whitefoot`, the
model of the specification, and under `Fixtures`, the programs and cases it
is tried on, so nothing has to be listed to be checked and nothing is exempt.
`lake exe coverage` requires `Whitefoot.lean` and `Fixtures.lean` to import
every module file under their directories, so every module is here. Each root must contribute declarations.
-/

open Lean Elab Command

namespace StandardInstances
open Lean Meta Elab Command

-- Only operand positions count. In particular, the index of OfNat and the
-- output of HAdd do not make an operation on a project type a Nat operation.
private def operands (cls : Name) : List Nat :=
  if [``HAdd, ``HSub, ``HMul, ``HDiv, ``HMod, ``HPow, ``Pow, ``SMul, ``HSMul,
      ``HShiftLeft, ``HShiftRight, ``HAnd, ``HOr, ``HXor, ``HAndThen, ``HOrElse,
      ``HAppend, ``Membership, ``Insert, ``Singleton, ``GetElem, ``GetElem?].contains cls then [0, 1]
  else if [``OfNat, ``OfScientific, ``NatCast, ``IntCast, ``Zero, ``One, ``Neg, ``Inv,
      ``Add, ``Sub, ``Mul, ``Div, ``Mod, ``Dvd, ``NatPow, ``HomogeneousPow,
      ``ShiftLeft, ``ShiftRight, ``AndOp, ``OrOp, ``XorOp, ``Complement,
      ``AndThen, ``OrElse, ``Append, ``EmptyCollection, ``Union, ``Inter, ``SDiff,
      ``HasSubset, ``HasSSubset, ``HasEquiv, ``Setoid, ``Min, ``Max,
      ``LT, ``LE, ``Ord, ``BEq, ``Functor, ``Pure, ``Bind, ``Seq, ``SeqLeft, ``SeqRight].contains cls then [0]
  -- The library's `<|>` on an exception monad comes from these.
  else if [``MonadExcept, ``MonadExceptOf, ``EStateM.Backtrackable].contains cls then [1]
  else []

-- A class built from a protected one (Std.PreorderPackage, Monad) supplies it
-- too, and the library's projection to that one is not scanned.
private def positions (cls : Name) : MetaM (List Nat) := do
  let own := operands cls
  if own.isEmpty && isClass (← getEnv) cls && isStructure (← getEnv) cls then
    if (← getAllParentStructures cls).any fun p => !(operands p).isEmpty then return [0]
  return own

private def fromLibrary (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => [`Init, `Std, `Lean].contains env.header.moduleNames[i]!.getRoot
  | none => false

-- Every type of Lean's library is built in, so no list has to follow what the
-- model uses. A type parameter may stand for one. The result of the head must
-- be a sort, which leaves out functions on types such as id and Prod.fst.
private def builtIn (carrier : Expr) : MetaM Bool := do
  let head := carrier.getAppFn
  if head.isFVar then return true
  let some n := head.constName? | return false
  unless fromLibrary (← getEnv) n do return false
  forallTelescopeReducing (← inferType head) fun _ result => return result.isSort

-- Unfold a carrier one definition at a time up to the first built-in head.
-- Full reduction would pass StateT and Id, which are definitions themselves.
-- An alias of a type constructor becomes a lambda, so it is eta reduced.
-- What stays stuck on a parameter, as a field s.History or a match does, can
-- become a built-in type and counts as one, like a type parameter.
private partial def protected? (operand : Expr) : MetaM (Option Expr) := do
  let under (e : Expr) (f : Expr → MetaM Expr) : MetaM Expr :=
    lambdaTelescope e fun xs b => do mkLambdaFVars xs (← f b)
  let settled (e : Expr) : MetaM Expr := return (← under e fun b => do
    if !e.isLambda then return b
    let args ← b.getAppArgs.mapM fun a => do
      let r ← whnf a
      return if r.isFVar then r else a
    return mkAppN b.getAppFn args).eta
  let e ← settled (← under operand (whnfCore ·))
  if ← builtIn e then return some e
  let next ← under e fun b => return (← unfoldDefinition? b).getD b
  if next != e then return ← protected? next
  let last ← settled (← under e (whnf ·))
  if ← builtIn last then return some last
  let settledHead ← lambdaTelescope last fun _ b => do
    if b.isSort || b.isForall then return true
    let some n := b.getAppFn.constName? | return false
    return (← getConstInfo n) matches .inductInfo _ | .opaqueInfo _ | .axiomInfo _
  return if settledHead then none else some last

private structure Candidate where
  cls : Name
  carrier : Expr
  target : Expr

-- A decision is no candidate. Any two values of Decidable p are equal by
-- instSubsingletonDecidable, so its type leaves no room for another meaning.
-- A replaced relation in p (LT, Dvd) is rejected where it is declared.
private def candidate? (ty : Expr) : MetaM (Option Candidate) := do
  let t ← whnf ty
  let some cls := t.getAppFn.constName? | return none
  let mut args := t.getAppArgs
  let mut found := none
  for i in ← positions cls do
    let some operand := args[i]? | throwError "missing operand {i} of {t}"
    if let some carrier ← protected? operand then
      args := args.set! i carrier
      if found.isNone then found := some carrier
    else args := args.set! i (← whnf operand)
  let some carrier := found | return none
  return some { cls, carrier, target := mkAppN t.getAppFn args }

-- The telescope may introduce instance parameters. Keep its free variables
-- in scope for comparison, but never use those parameters as references.
private def forwards (ci : ConstantInfo) (xs : Array Expr) (c : Candidate) : MetaM Bool := do
  let some val := ci.value? | return false
  withLCtx (← getLCtx) #[] do
    let some ref ← synthInstance? c.target | return false
    isDefEq (mkAppN val xs).headBeta ref

-- Whether an argument of a class is a type or a type constructor.
private def isType (e : Expr) : MetaM Bool := do
  forallTelescopeReducing (← inferType e) fun _ sort => return sort.isSort

-- `operands` protects the classes where even a new meaning on a library type
-- would mislead a reader. For every other class of the library an instance may
-- add a meaning, but not replace the one the library supplies. This finds the
-- instances that could: those with a library type, or a parameter that may
-- become one, among the types that choose the instance. A project type beside
-- it changes nothing: `do` blocks read `MonadStateOf TState (StateM TState)`.
-- A class whose values are proofs has no other meaning, as Decidable has none.
private def supplied? (ty : Expr) : MetaM (Option Expr) := do
  let t ← whnf ty
  let some cls := t.getAppFn.constName? | return none
  let env ← getEnv
  unless isClass env cls && fromLibrary env cls && cls != ``Decidable do return none
  if ← isProp t then return none
  let mut args := t.getAppArgs
  let mut rest := (← instantiateTypeLevelParams (← getConstVal cls) t.getAppFn.constLevels!)
  let mut library := false
  for i in [0:args.size] do
    let .forallE _ domain body _ ← whnf rest | break
    let operand := args[i]!
    rest := body.instantiate1 operand
    if domain.isOutParam then continue
    unless ← isType operand do continue
    if let some carrier ← protected? operand then
      args := args.set! i carrier
      library := true
    else
      -- Prop, a universe and a function type are the library's own.
      let last ← whnf operand
      if last.isSort || last.isForall then library := true
  return if library then some (mkAppN t.getAppFn args) else none

private def conversions : List Name :=
  [``Coe, ``CoeTC, ``CoeOut, ``CoeOTC, ``CoeHead, ``CoeHTC, ``CoeTail, ``CoeHTCT, ``CoeSort]

private def dependentConversions : List Name := [``CoeDep, ``CoeT]

-- A conversion takes part in a search over all these classes, so the library's
-- for the same pair is looked for in all of them. The answer is whether the
-- two give the same value, or none where the library converts no such pair.
private def convertsAlike? (cls : Name) (target own : Expr) : MetaM (Option Bool) := do
  let args := target.getAppArgs
  let compare (source value result mine : Expr) : MetaM (Option Bool) := do
    let us := [← getLevel source, ← getLevel result]
    if let some found ← synthInstance? (mkAppN (mkConst ``CoeT us) #[source, value, result]) then
      return some (← isDefEq mine (← mkProjection found `coe))
    if result.isSort then
      if let some found ← synthInstance? (mkAppN (mkConst ``CoeSort us) #[source, result]) then
        return some (← isDefEq mine (mkApp (← mkProjection found `coe) value))
    return none
  if dependentConversions.contains cls then
    return ← compare args[0]! args[1]! args[2]! (← mkProjection own `coe)
  if conversions.contains cls then
    return ← withLocalDeclD `a args[0]! fun a => do
      compare args[0]! a args[1]! (mkApp (← mkProjection own `coe) a)
  return none

-- A lift, too, takes part in a search over two classes. The library lifts
-- through several transformers by joining single lifts: the instance named here
-- puts one before what a further search gives.
private def lifts : List (Name × Name × Name) :=
  [(``MonadLift, ``MonadLiftT, ``instMonadLiftTOfMonadLift),
   (``MonadFunctor, ``MonadFunctorT, ``instMonadFunctorTOfMonadFunctor),
   (``MonadControl, ``MonadControlT, ``instMonadControlTOfMonadControl),
   (``MonadEval, ``MonadEvalT, ``instMonadEvalTOfMonadEval)]

private def liftsAlike? (cls : Name) (target own : Expr) : MetaM (Option Bool) := do
  let some (chain, join) := lifts.lookup cls | return none
  let args := target.getAppArgs
  let some found ← synthInstance? (mkAppN (mkConst chain target.getAppFn.constLevels!) args) | return none
  -- The declaration joined with the lift of its source to itself.
  let some start ← synthInstance? (← mkAppM chain #[args[0]!, args[0]!]) | return some false
  let joined ← mkAppOptM join #[some args[0]!, some args[0]!, some args[1]!, some own, some start]
  return some (← isDefEq joined found)

-- Lean chooses an instance without a look at the outputs of the class, so the
-- library is asked with these left open. `ForIn m (List Nat) Bool` takes the
-- place of the library's loop, whose elements are of type Nat.
private def openOutputs (target : Expr) : MetaM Expr := do
  let f := target.getAppFn
  let mut args := target.getAppArgs
  let mut rest ← inferType f
  for i in [0:args.size] do
    let .forallE _ domain body _ ← whnf rest | break
    if domain.isOutParam then args := args.set! i (← mkFreshExprMVar domain)
    rest := body.instantiate1 args[i]!
  return mkAppN f args

-- `get` asks for `MonadState ?σ m` with the state open and takes the newest
-- `MonadStateOf`, so a second state for a library monad replaces the first one.
private def readers : List (Name × Name) :=
  [(``MonadStateOf, ``MonadState), (``MonadReaderOf, ``MonadReader), (``MonadWithReaderOf, ``MonadWithReader)]

private def asked (cls : Name) (target : Expr) : MetaM Expr :=
  openOutputs (mkAppN (mkConst cls target.getAppFn.constLevels!) target.getAppArgs)

mutual
-- Whether the library's instances could meet all goals at some value of their
-- metavariables. A goal without one is searched for. A goal whose arguments are
-- all open, as `Monad ?m`, tells nothing yet and is left to the last; each is then
-- asked by itself, so goals that hold only at different values count as well.
-- The depth ends chains such as `MonadStateOf` through `MonadLift`.
private partial def mayHold (candidates : NameSet) (goals : List (Expr × Nat)) : MetaM Bool := do
  let goals ← goals.mapM fun (goal, depth) => return (← instantiateMVars goal, depth)
  if let some (goal, _) := goals.find? (!·.1.hasExprMVar) then
    unless (← synthInstance? goal).isSome do return false
    return ← mayHold candidates (goals.filter (·.1 != goal))
  let isOpen (goal : Expr) := goal.getAppArgs.all (·.getAppFn.isMVar)
  if let some (goal, depth) := goals.find? (!isOpen ·.1) then
    return ← mayApply candidates goal depth (goals.filter (·.1 != goal))
  goals.allM fun (goal, _) => do
    return (← (← getGlobalInstancesIndex).getUnify goal).any fun found =>
      found.val.constName?.any (!candidates.contains ·)

-- Whether some instance of the library that `counts` could give the goal, and the
-- rest hold with it. The library's `ForIn` for every container has a `ForIn'` as
-- its premise, and that one names the containers. The index still holds the
-- instances erased from the search, so the candidates are passed over.
private partial def mayApply (candidates : NameSet) (goal : Expr) (depth : Nat) (rest : List (Expr × Nat))
    (counts : Expr → MetaM Bool := fun _ => return true) : MetaM Bool := do
  if depth == 0 then return false
  for found in ← (← getGlobalInstancesIndex).getUnify goal do
    let some name := found.val.constName? | continue
    if candidates.contains name then continue
    let hit ← withoutModifyingState do
      let (given, kinds, theirs) ← forallMetaTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels name))
      unless (← counts theirs) && (← isDefEq theirs goal) do return false
      -- `CoeTail Int R` holds where R has a cast from Int, so not at List Int.
      let mut needs := rest
      for x in given, kind in kinds do
        if kind.isInstImplicit then needs := (← inferType x, depth - 1) :: needs
      mayHold candidates needs
    if hit then return true
  return false
end

-- An instance with a type parameter finds no reference where the library asks
-- more of the parameter (`Hashable α`, or `Hashable (α × β)` with no premise),
-- yet it takes the place of the library's at each type that has one.
private def covers (ci : ConstantInfo) (xs : Array Expr) (target : Expr) (candidates : NameSet) : MetaM Bool := do
  let cls := target.getAppFn.constName!
  let dependent := dependentConversions.contains cls
  let converts := dependent || conversions.contains cls
  -- With no parameter in the target the search has given the whole answer.
  -- A conversion still has its value, and the library's may need `Decidable p`.
  unless converts || target.hasAnyFVar (fun x => xs.contains (.fvar x)) do return false
  let us ← mkFreshLevelMVars ci.levelParams.length
  let (parameters, _, _) ← forallMetaTelescopeReducing (ci.type.instantiateLevelParams ci.levelParams us)
  let own := (target.replaceFVars xs parameters).instantiateLevelParams ci.levelParams us
  unless converts do
    if ← mayApply candidates (← openOutputs own) 4 [] then return true
    let some wider := (lifts.lookup cls).map (·.1) <|> readers.lookup cls | return false
    return ← mayApply candidates (← asked wider own) 4 []
  -- The conversions that name no type only join those of the other classes.
  let named (theirs : Expr) : MetaM Bool :=
    theirs.getAppArgs.anyM fun a => return !a.getAppFn.isMVar && (← isType a)
  let args := own.getAppArgs
  let levels := own.getAppFn.constLevels!
  let result := if dependent then args[2]! else args[1]!
  let value ← if dependent then pure args[1]! else mkFreshExprMVar args[0]!
  if ← conversions.anyM fun c => mayApply candidates (mkAppN (mkConst c levels) #[args[0]!, result]) 4 [] named then
    return true
  dependentConversions.anyM fun c => mayApply candidates (mkAppN (mkConst c levels) #[args[0]!, value, result]) 4 [] named

-- The library's instance for the target. The declaration's own instance
-- parameters stay in scope: `ForIn m (List α) α` needs its `Monad m`. One that
-- answers by itself is not the library's instance and may hide it, as
-- `[Hashable N]` does for an alias N of Nat, so the search goes on without it.
private partial def reference? (target own : Expr) : MetaM (Option Expr) := do
  let some found ← synthInstance? target | return none
  unless found.getAppFn.isFVar do return some found
  if ← isDefEq own found then return some found
  withLCtx (← getLCtx) ((← getLocalInstances).filter (·.fvar != found.getAppFn)) do
    reference? target own

private def replaces (ci : ConstantInfo) (xs : Array Expr) (target : Expr) (candidates : NameSet) :
    MetaM Bool := do
  let some val := ci.value? | return true
  let own := (mkAppN val xs).headBeta
  if let some found ← reference? (← openOutputs target) own then
    return !((← isDefEq (← inferType found) target) && (← isDefEq own found))
  let some cls := target.getAppFn.constName? | return false
  if let some same ← convertsAlike? cls target own then return !same
  if let some same ← liftsAlike? cls target own then return !same
  if let some reader := readers.lookup cls then
    if (← synthInstance? (← asked reader target)).isSome then return true
  covers ci xs target candidates

-- Even unused local instances survive in module data after registration
-- expires. Inline dictionary expressions (for example letI) need definition
-- review since they need not have declarations of their own.
def check (entries : Array (Name × Name)) : CommandElabM Unit := do
  let original ← getEnv
  let candidates ← liftTermElabM do
    withTransparency .all do
      let mut found := #[]
      for (modName, n) in entries do
        let some ci := original.find? n | throwError "missing declaration {modName} {n}"
        if let .thmInfo _ := ci then continue
        let matchesType ← forallTelescopeReducing ci.type fun _ ty => do
          return (← candidate? ty).isSome || (← supplied? ty).isSome
        if matchesType then found := found.push (modName, ci)
      return found
  let names : NameSet := candidates.foldl (fun s entry => s.insert entry.2.name) {}
  try
    modifyEnv fun env => instanceExtension.modifyState env fun state =>
      candidates.foldl (fun s entry =>
        if isInstanceCore original entry.2.name then s.eraseCore entry.2.name else s) state
    -- Start fresh after removing all competing registrations together.
    liftTermElabM do
      withTransparency .all do
        for (modName, ci) in candidates do
          forallTelescopeReducing ci.type fun xs ty => do
            if let some c ← candidate? ty then
              unless ← forwards ci xs c do
                logError m!"prohibited {modName} {ci.name} {c.cls} on {c.carrier} (not a standard instance)"
            else if let some s ← supplied? ty then
              if ← replaces ci xs s names then
                logError m!"prohibited {modName} {ci.name} {s} (replaces the library's instance)"
            else throwError "lost candidate {modName} {ci.name}"
  finally
    setEnv original

end StandardInstances

/-- Fails unless every declaration of every module under `Whitefoot`
and `Fixtures` depends on no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`, and each root contributes at least one
declaration. -/
elab "#require_standard_axioms" : command => do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut entries := #[]
  for root in [`Whitefoot, `Fixtures] do
    let mut checked : Nat := 0
    for i in [0:env.header.moduleNames.size] do
      if root.isPrefixOf env.header.moduleNames[i]! then
        for name in env.header.moduleData[i]!.constNames do
          entries := entries.push (env.header.moduleNames[i]!, name)
          let axioms ← liftCoreM <| collectAxioms name
          let extra := axioms.toList.filter (fun a => !standard.contains a)
          unless extra.isEmpty do
            logError m!"{name} depends on {extra}"
          checked := checked + 1
    if checked == 0 then
      logError m!"found no declaration under {root} to check"
    else
      logInfo m!"{checked} declarations of {root} depend on no axiom beyond the standard three"
  StandardInstances.check entries

#require_standard_axioms
