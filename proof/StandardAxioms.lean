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
  else []

-- A class built from a protected one (Std.PreorderPackage, Monad) supplies it
-- too, and the library's projection to that one is not scanned.
private def positions (cls : Name) : MetaM (List Nat) := do
  let own := operands cls
  if own.isEmpty && isClass (← getEnv) cls && isStructure (← getEnv) cls then
    if (← getAllParentStructures cls).any fun p => !(operands p).isEmpty then return [0]
  return own

-- Carriers arrive reduced, so Unit is PUnit here.
private def builtIn (carrier : Expr) : Bool :=
  let head := carrier.getAppFn
  head.isFVar || [``Nat, ``Int, ``Bool, ``Char, ``String, ``String.Slice, ``Substring.Raw,
    ``List, ``Array, ``ByteArray, ``FloatArray, ``Vector, ``Option, ``Prod, ``Sum, ``PUnit,
    ``Ordering, ``Fin, ``BitVec, ``Float, ``Float32, ``UInt8, ``UInt16, ``UInt32,
    ``UInt64, ``USize, ``Int8, ``Int16, ``Int32, ``Int64, ``ISize].contains
      (head.constName?.getD .anonymous)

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
    let carrier ← whnf operand
    args := args.set! i carrier
    if builtIn carrier && found.isNone then found := some carrier
  let some carrier := found | return none
  return some { cls, carrier, target := mkAppN t.getAppFn args }

-- The telescope may introduce instance parameters. Keep its free variables
-- in scope for comparison, but never use those parameters as references.
private def forwards (ci : ConstantInfo) (xs : Array Expr) (c : Candidate) : MetaM Bool := do
  let some val := ci.value? | return false
  withLCtx (← getLCtx) #[] do
    let some ref ← synthInstance? c.target | return false
    isDefEq (mkAppN val xs).headBeta ref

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
          return (← candidate? ty).isSome
        if matchesType then found := found.push (modName, ci)
      return found
  try
    modifyEnv fun env => instanceExtension.modifyState env fun state =>
      candidates.foldl (fun s entry =>
        if isInstanceCore original entry.2.name then s.eraseCore entry.2.name else s) state
    -- Start fresh after removing all competing registrations together.
    liftTermElabM do
      withTransparency .all do
        for (modName, ci) in candidates do
          forallTelescopeReducing ci.type fun xs ty => do
            let some c ← candidate? ty | throwError "lost candidate {modName} {ci.name}"
            unless ← forwards ci xs c do
              logError m!"prohibited {modName} {ci.name} {c.cls} on {c.carrier} (not a standard instance)"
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
