import Whitefoot.Chapter6
import Whitefoot.Modules.Statements

/-!
# The inputs to typing under a change of entries

A graph walk reads bindings, and module selection and resolution read rows.
These projections also survive replacement of the record views by typing.
At a fixed inventory, a typing context keeps the new program in its scope
and gives the same types and uses. Graph formation and the choice of that
inventory are handled in EntryViews.
-/

namespace Kernel.EntryChange
open Modules (Program EntryDecl withEntries FileId ModId DirId GraphRecord walkFuel Binding
  reach openGraph formFailure Walk walkLoop walk Site depFailure registeredIn
  rowsFailure moduleRecords stdClose inventory visibleDecls Domain lookupIn AliasView
  aliasHome aliasTarget aliasDecl prefixModule aliasModule registeredOr resolveName resolvePath
  DeclRef DeclView Generic CTerm ConstW TyW PlaceW AtomW CallW STok ExprW ArmW StmtW)

variable (p : Program) (es : List EntryDecl)

theorem bundle {rs : List FileId} (hm : p.main = .bundle rs) : withEntries p es = p := by
  simp [withEntries, hm]

theorem mainEq : (withEntries p es).main = p.main := by
  cases h : p.main <;> simp [withEntries, h]

theorem stdEq : (withEntries p es).stdRoot = p.stdRoot := by
  cases h : p.main <;> simp [withEntries, h]

theorem recordsEq : (withEntries p es).records = p.records := by
  cases h : p.main <;> simp [withEntries, h]

private def replace (r : DirId) (es : List EntryDecl) (x : DirId × GraphRecord) :=
  if x.1 == r then (x.1, { x.2 with entries := es }) else x

private theorem lookup_replace (gs : List (DirId × GraphRecord)) (r d : DirId) :
    (gs.map (replace r es)).lookup d =
      (gs.lookup d).map (fun g => if d == r then { g with entries := es } else g) := by
  induction gs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k, g⟩ := x
    by_cases hk : k = d
    · subst k
      by_cases h : d = r <;> simp [replace, List.lookup, h]
    · have hne : (d == k) = false := by simp [Ne.symm hk]
      rw [List.map_cons]
      by_cases h : k = r
      · subst k
        simpa only [replace, beq_self_eq_true, ↓reduceIte, List.lookup, hne] using ih
      · have hkr : (k == r) = false := by simp [h]
        simpa only [replace, hkr, Bool.false_eq_true, ↓reduceIte, List.lookup, hne] using ih

theorem clearedRoot {r : DirId} (hm : p.main = .graph r) :
    ((withEntries p []).graphAt r).entries = [] := by
  rw [withEntries, hm]
  change (((p.graphs.map (replace r [])).lookup r).getD {}).entries = []
  rw [lookup_replace]
  cases p.graphs.lookup r <;> simp [Option.getD]

theorem otherGraph {r d : DirId} (hm : p.main = .graph r) (hd : d ≠ r) :
    (withEntries p es).graphAt d = p.graphAt d := by
  rw [withEntries, hm]
  change ((p.graphs.map (replace r es)).lookup d).getD {} = _
  rw [lookup_replace]
  simp [Program.graphAt, hd]

/-- Replacing the entries twice keeps the second list only. -/
theorem twice (es' : List EntryDecl) : withEntries (withEntries p es) es' = withEntries p es' := by
  obtain ⟨host, std, gs, rs, main⟩ := p
  cases main with
  | bundle fs => rfl
  | graph r =>
    show Program.mk host std ((gs.map (replace r es)).map (replace r es')) rs (.graph r) =
      Program.mk host std (gs.map (replace r es')) rs (.graph r)
    have last : replace r es' ∘ replace r es = replace r es' := by
      funext x
      obtain ⟨d, g⟩ := x
      by_cases hd : d = r <;> simp [replace, hd]
    rw [List.map_map, last]

/-- Data needed by the walk and the row checks, independent of record views. -/
structure SameGraphData (q p : Program) : Prop where
  host : q.host = p.host
  std : q.stdRoot = p.stdRoot
  main : q.main = p.main
  atDir : ∀ d, (q.graphs.lookup d).map (fun g => (g.bindings, g.rows)) =
    (p.graphs.lookup d).map (fun g => (g.bindings, g.rows))
  fuel : walkFuel q = walkFuel p

theorem sameData : SameGraphData (withEntries p es) p := by
  cases hm : p.main with
  | bundle rs =>
    rw [bundle p es hm]
    exact ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩
  | graph r =>
    rw [withEntries, hm]
    refine ⟨rfl, rfl, hm.symm, ?_, ?_⟩
    · intro d
      change ((p.graphs.map (replace r es)).lookup d).map (fun g => (g.bindings, g.rows)) = _
      rw [lookup_replace]
      cases p.graphs.lookup d <;> cases h : (d == r) <;> rfl
    · unfold walkFuel
      change ((p.graphs.map (replace r es)).map fun g => g.2.bindings.length + 1).foldl (· + ·) 0 + 1 = _
      rw [List.map_map]
      have he : (fun x => (replace r es x).2.bindings.length + 1) =
          (fun x : DirId × GraphRecord => x.2.bindings.length + 1) := by
        funext x
        unfold replace
        split <;> rfl
      rw [Function.comp_def, he]

/-- Expose the Boolean before rewriting its inputs, so the rewrite
does not have to transport the decision procedure of the `if`. -/
theorem boolBranch {α : Type} (b : Bool) (x y : α) :
    (if b then x else y) = (match b with | true => x | false => y) := by
  cases b <;> rfl

namespace SameGraphData

variable {p q : Program} (h : SameGraphData q p)
include h

private theorem present (d : DirId) :
    (q.graphs.lookup d).isSome = (p.graphs.lookup d).isSome := by
  simpa using congrArg Option.isSome (h.atDir d)

private theorem parts (d : DirId) :
    ((q.graphAt d).bindings, (q.graphAt d).rows) =
    ((p.graphAt d).bindings, (p.graphAt d).rows) := by
  have a := h.atDir d
  unfold Program.graphAt
  cases hq : q.graphs.lookup d <;> cases hp : p.graphs.lookup d <;>
    simp [hq, hp] at a
  · rfl
  · exact Prod.ext a.1 a.2

theorem rows (d : DirId) : (q.graphAt d).rows = (p.graphAt d).rows :=
  congrArg Prod.snd (h.parts d)

theorem bindings (d : DirId) : (q.graphAt d).bindings = (p.graphAt d).bindings :=
  congrArg Prod.fst (h.parts d)

theorem reachEq (d : DirId) (b : Binding) : reach q d b = reach p d b := by
  simp only [reach, h.host, h.present]

private theorem openEq (d : DirId) : openGraph q d = openGraph p d := by
  have a := h.atDir d
  unfold openGraph
  cases hq : q.graphs.lookup d <;> cases hp : p.graphs.lookup d <;>
    simp [hq, hp] at a
  · rfl
  · simp only [formFailure, h.std, a.1]

private theorem loopEq (n : Nat) (fs : List Modules.Frame) (w : Walk) :
    walkLoop q n fs w = walkLoop p n fs w := by
  induction n generalizing fs w with
  | zero => cases fs <;> rfl
  | succ n ih =>
    cases fs with
    | nil => rfl
    | cons f fs => simp only [walkLoop, h.reachEq, h.openEq, ih]

theorem walkEq (d : DirId) : walk q d = walk p d := by
  simp only [walk, h.openEq, h.fuel, h.loopEq]

private theorem depEq (w : Walk) (d : DirId) (earlier : List (List String)) (row : Modules.Row)
    (qs : List (Modules.Path × Site)) (seen : List Modules.Path) :
    depFailure q w d earlier row qs seen = depFailure p w d earlier row qs seen := by
  induction qs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    cases x
    simp only [depFailure, h.std, registeredIn, h.rows, ih, ↓boolBranch]

theorem rowsEq (w : Walk) (d : DirId) (rs : List Modules.Row) (earlier : List (List String)) :
    rowsFailure q w d rs earlier = rowsFailure p w d rs earlier := by
  induction rs generalizing earlier with
  | nil => rfl
  | cons r rs ih => simp only [rowsFailure, h.depEq, ih]

theorem ownRootEq : q.ownRoot = p.ownRoot := by
  simp only [Program.ownRoot, h.main, h.std]

theorem bundleModuleEq (m : ModId) : q.isBundleModule m = p.isBundleModule m := by
  simp only [Program.isBundleModule, h.main, h.ownRootEq]

theorem recordsOfEq (m : ModId) : q.recordsOf m = p.recordsOf m := by
  simp only [Program.recordsOf, h.bundleModuleEq, h.main, h.host, ↓boolBranch]

theorem moduleRecordsEq (m : ModId) : moduleRecords q m = moduleRecords p m := by
  simp only [moduleRecords, h.recordsOfEq, h.bundleModuleEq, h.host]

theorem closeEq (cs : List (List String)) : stdClose q cs = stdClose p cs := by
  simp only [stdClose, h.std, h.rows]

end SameGraphData

/-! ## Module names -/

theorem viewEq (f : FileId) : (withEntries p es).view f = p.view f := by
  simp only [Program.view, recordsEq]

private theorem boundPackageEq (d : DirId) (n : String) :
    (withEntries p es).boundPackage d n = p.boundPackage d n := by
  have h := sameData p es
  simp only [Program.boundPackage, h.bindings, h.reachEq]

private theorem rootPackageEq (d : DirId) (r : Modules.Root) :
    (withEntries p es).rootPackage d r = p.rootPackage d r := by
  cases r <;> simp only [Program.rootPackage, boundPackageEq, stdEq]

private theorem recordRootEq (m : ModId) (r : Modules.Root) :
    (withEntries p es).recordRoot m r = p.recordRoot m r := by
  cases r <;> simp only [Program.recordRoot, (sameData p es).bundleModuleEq, boundPackageEq, rootPackageEq]

private theorem registeredEq (d : DirId) :
    (withEntries p es).registered d = p.registered d := by
  simp only [Program.registered, mainEq, (sameData p es).ownRootEq, registeredIn, (sameData p es).rows]

private theorem depsEq (m : ModId) : (withEntries p es).deps m = p.deps m := by
  simp only [Program.deps, (sameData p es).bundleModuleEq, registeredEq, stdEq, (sameData p es).rows,
    Program.pathModule, rootPackageEq]

theorem inventoryEq (m : ModId) : inventory (withEntries p es) m = inventory p m := by
  simp only [inventory, moduleDecls, (sameData p es).recordsOfEq, viewEq, (sameData p es).bundleModuleEq]

private theorem visibleEq (m : ModId) (f : FileId) :
    visibleDecls (withEntries p es) m f = visibleDecls p m f := by
  simp only [visibleDecls, (sameData p es).bundleModuleEq, viewEq, inventoryEq]

private theorem lookupInEq (m : ModId) (f : FileId) (n : ModId) (s : String) (dom : Domain) :
    lookupIn (withEntries p es) m f n s dom = lookupIn p m f n s dom := by
  simp only [lookupIn, visibleEq, viewEq]

private theorem aliasHomeEq (m : ModId) (a : AliasView) :
    aliasHome (withEntries p es) m a = aliasHome p m a := by
  simp only [aliasHome, recordRootEq, Program.isRegistered, registeredEq, ↓boolBranch]

private theorem aliasEq (m : ModId) (f : FileId) (a : AliasView) :
    aliasTarget (withEntries p es) m f a = aliasTarget p m f a := by
  simp only [aliasTarget, aliasHomeEq, recordRootEq, Program.mayName, depsEq, aliasDecl, lookupInEq, ↓boolBranch]

private theorem prefixEq (m : ModId) (f : FileId) (r : Modules.Root) (cs : List String) :
    prefixModule (withEntries p es) m f r cs = prefixModule p m f r cs := by
  simp only [prefixModule, aliasModule, viewEq, aliasHomeEq, Program.mayName, depsEq,
    recordRootEq, registeredOr, Program.isRegistered, registeredEq, ↓boolBranch]

private theorem nameEq (pr : Modules.Params) (m : ModId) (f : FileId) (dom : Domain) (s : String) :
    resolveName pr (withEntries p es) m f dom s = resolveName pr p m f dom s := by
  simp only [resolveName, viewEq, aliasEq, visibleEq]

theorem pathEq (pr : Modules.Params) (m : ModId) (f : FileId) (dom : Domain) (a : Modules.Path) :
    resolvePath pr (withEntries p es) m f dom a = resolvePath pr p m f dom a := by
  simp only [resolvePath, nameEq, prefixEq, Program.mayName, depsEq, lookupInEq, ↓boolBranch]

private theorem mod5PathEq (m : ModId) (f : FileId) (dom : Domain) (a : Modules.Path) (s : Site) :
    Modules.mod5Path (withEntries p es) m f dom a s = Modules.mod5Path p m f dom a s := by
  simp only [Modules.mod5Path, stdEq, prefixEq, Program.mayName, depsEq, lookupInEq, ↓boolBranch]

private theorem declSourceEq (r : DeclRef) (d : DeclView) :
    declSource (withEntries p es) r d = declSource p r d := by
  simp only [declSource, (sameData p es).recordsOfEq, viewEq]

theorem countEq : declCount (withEntries p es) = declCount p := by
  simp only [declCount, recordsEq]

theorem bindingBoundEq :
    L3.FullArguments.bound (withEntries p es) = L3.FullArguments.bound p := by
  simp only [L3.FullArguments.bound, recordsEq]

/-! ## Names and declaration scopes -/

def inScope (es : List EntryDecl) (sc : NameScope) : NameScope :=
  { sc with p := withEntries sc.p es }

variable (sc : NameScope)

theorem scProgram : (inScope es sc).p = withEntries sc.p es := rfl
theorem scPr : (inScope es sc).pr = sc.pr := rfl
theorem scL3 : (inScope es sc).l3 = sc.l3 := rfl
private theorem scModule : (inScope es sc).m = sc.m := rfl
private theorem scFile : (inScope es sc).f = sc.f := rfl
theorem scDecl : (inScope es sc).d = sc.d := rfl
private theorem scLocals : (inScope es sc).locals = sc.locals := rfl

theorem ofEq (pr : Modules.Params) (l3 : L3Params) (m : ModId) (f : FileId) (d : DeclView) :
    NameScope.of pr l3 (withEntries p es) m f d = inScope es (NameScope.of pr l3 p m f d) := rfl

theorem boundaryScopeEq (pr : Modules.Params) (l3 : L3Params) (r : DeclRef) :
    L3.boundaryScope pr l3 (withEntries p es) r =
      (L3.boundaryScope pr l3 p r).map (inScope es) := by
  cases r with
  | prel _ => rfl
  | decl m n =>
    simp only [L3.boundaryScope, L3.inventoryScope, inventoryEq, ofEq]
    cases (inventory p m).find? (fun (_, d) => d.name == n && d.kind == .func) with
    | none => rfl
    | some x => cases x; rfl

private theorem moduleCandidatesEq (dom : NameDomain) (s : String) :
    moduleCandidates (inScope es sc) dom s = moduleCandidates sc dom s := by
  simp only [moduleCandidates, scPr, scL3, scProgram, scModule, scFile, nameEq]

private theorem candidatesEq (u : NameUse) :
    (inScope es sc).candidates u = sc.candidates u := by
  simp only [NameScope.candidates, scLocals, scDecl, moduleCandidatesEq]

private theorem qualifiedMissEq (u : NameUse) :
    qualifiedMiss (inScope es sc) u = qualifiedMiss sc u := by
  simp only [qualifiedMiss, scProgram, scPr, scL3, scModule, scFile, stdEq, mod5PathEq, pathEq, ↓boolBranch]

theorem lookupEq (u : NameUse) : lookup (inScope es sc) u = lookup sc u := by
  simp only [lookup, scLocals, scDecl, scProgram, scPr, scL3, scModule, scFile, pathEq,
    candidatesEq, moduleCandidatesEq, qualifiedMissEq, ↓boolBranch]

theorem groupTargetEq (pt : Point) (site : Site) (a : Modules.Path) :
    groupTarget (inScope es sc) pt site a = groupTarget sc pt site a := by
  simp only [groupTarget, lookupEq]

theorem scopeOfEq (r : DeclRef) (d : DeclView) :
    scopeOf (inScope es sc) r d = (scopeOf sc r d).map (inScope es) := by
  simp only [scopeOf, scProgram, scPr, scL3, declSourceEq, ofEq]
  cases declSource sc.p r d with
  | none => rfl
  | some x => cases x; rfl

theorem groupScopeEq (g : Generic) :
    groupScope (inScope es sc) g =
      (groupScope sc g).map (fun a => (a.1, inScope es a.2)) := by
  simp only [groupScope, scPr, scProgram, scModule, scFile, pathEq, scopeOfEq]
  split
  · split
    · split
      · simp only [Option.map_map, Function.comp_def]
      · rfl
    · rfl
  · rfl

private theorem introductionsEq (r : DeclRef) :
    introductions (inScope es sc) r = introductions sc r := by
  simp only [introductions, scDecl, groupScopeEq, Option.map_map, Function.comp_def]

theorem introductionOfEq (r : DeclRef) (xs : List TyW) :
    introductionOf (inScope es sc) r xs = introductionOf sc r xs := by
  simp only [introductionOf, introductionsEq]

/-! ## Elaboration of types and arguments -/

private theorem constValueEq (n : Nat) (r : DeclRef) (d : DeclView) :
    namedConstValue (inScope es sc) n r d = namedConstValue sc n r d := by
  induction n generalizing r d with
  | zero => rfl
  | succ n ih =>
    simp only [namedConstValue, scopeOfEq, ih]
    cases scopeOf sc r d with
    | none => rfl
    | some s =>
      cases (d.kind == .constDecl) <;> cases writtenIntTy d.constTy <;>
        simp only [Option.map_some, lookupEq]

theorem constIntEq (r : DeclRef) (d : DeclView) :
    namedConstInt (inScope es sc) r d = namedConstInt sc r d := by
  simp only [namedConstInt, scProgram, countEq, constValueEq]

private theorem cTermEq (pt : Point) (site : Site) (c : CTerm) :
    elabCTerm (inScope es sc) pt site c = elabCTerm sc pt site c := by
  cases c <;> simp only [elabCTerm, lookupEq, scDecl, constIntEq]

theorem constEq (pt : Point) (site : Site) (c : ConstW) :
    elabConst (inScope es sc) pt site c = elabConst sc pt site c := by
  simp only [elabConst, cTermEq]

private theorem namedEq (f : Found) (xs : List TArg) :
    namedTy f xs (inScope es sc) = namedTy f xs sc := by
  simp only [namedTy, scDecl, scProgram, stdEq]

private theorem itemsEq (read : DeclRef → DeclView → ItemElab (List TArg))
    (pt : Point) (site : Site) (args : Bool) (fuel n : Nat) (ts : TyW) :
    elabItems read (inScope es sc) pt site args fuel n ts =
    elabItems read sc pt site args fuel n ts := by
  induction fuel generalizing args n ts with
  | zero => cases n <;> rfl
  | succ fuel ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases ts with
      | nil => rfl
      | cons t ts =>
        simp only [elabItems, constEq, groupTargetEq, introductionOfEq, scDecl, lookupEq,
          namedEq, ih]

private theorem suppliesEq :
    suppliesFunction (inScope es sc) = suppliesFunction sc := by
  funext ts
  cases ts with
  | nil => rfl
  | cons t ts => cases t <;> simp only [suppliesFunction, scDecl, groupTargetEq]

private theorem mapScopeNone (s : Option NameScope) :
    (s.map (inScope es)).isNone = s.isNone := by cases s <;> rfl

private theorem bindingItemsEq (n : Nat) (r : DeclRef) (d : DeclView) :
    bindingItems n (inScope es sc) r d = bindingItems n sc r d := by
  induction n generalizing sc r d with
  | zero => rfl
  | succ n ih =>
    rw [bindingItems, bindingItems]
    simp only [bindingStep, scopeOfEq]
    cases scopeOf sc r d with
    | none => rfl
    | some s =>
      simp only [Option.map_some, groupTargetEq, scopeOfEq, mapScopeNone, suppliesEq, ih, itemsEq]

private theorem argsEq (pt : Point) (site : Site) (args : Bool) (n : Nat) (ts : TyW) :
    elabArgs (inScope es sc) pt site args n ts = elabArgs sc pt site args n ts := by
  simp only [elabArgs, scProgram, bindingBoundEq, bindingItemsEq, itemsEq]

theorem tyEq (pt : Point) (site : Site) (t : TyW) :
    elabTy (inScope es sc) pt site t = elabTy sc pt site t := by
  simp only [elabTy, argsEq]

theorem tyOrUnitEq (pt : Point) (t : TyW) :
    elabTy! (inScope es sc) pt t = elabTy! sc pt t := by
  simp only [elabTy!, tyEq]

theorem paramsEq (gs : List Generic) :
    expandParams (inScope es sc) gs = expandParams sc gs := by
  unfold expandParams
  apply congrArg (fun f : Nat × Generic → List XParam => (Modules.indexed gs).flatMap f)
  funext x
  obtain ⟨k, g⟩ := x
  simp only [groupScopeEq, tyOrUnitEq]
  cases groupScope sc g with
  | none => rfl
  | some a =>
    cases a
    simp only [Option.map_some, scDecl, tyOrUnitEq]

private theorem boundsEq (d : DeclView) : boundsOf (inScope es sc) d = boundsOf sc d := by
  simp only [boundsOf, paramsEq]

private theorem constParamEq (s : String) :
    constParamTy (inScope es sc) s = constParamTy sc s := by
  simp only [constParamTy, scDecl, paramsEq]

private theorem namedConstEq (m : ModId) (n : String) :
    namedConstTy (inScope es sc) m n = namedConstTy sc m n := by
  simp only [namedConstTy, constantScope, L3.inventoryScope, scPr, scL3, scProgram, inventoryEq]
  cases (inventory sc.p m).find? (fun (_, d) => d.name == n && d.kind == .constDecl) with
  | none => rfl
  | some x =>
    obtain ⟨f, d⟩ := x
    exact congrArg some (tyOrUnitEq es (NameScope.of sc.pr sc.l3 sc.p m f d) none d.constTy)

theorem bindersEq : fnBinders (inScope es sc) = fnBinders sc := by
  simp only [fnBinders, scDecl, paramsEq]

theorem forwardedEq (i : Nat) (g : Generic) :
    forwardedArgs (inScope es sc) i g = forwardedArgs sc i g := by
  simp only [forwardedArgs, scDecl, bindersEq]

private theorem declaredBindingInterfaceEq (r : DeclRef) (b : DeclView) :
    declaredBindingInterface (inScope es sc) r b = declaredBindingInterface sc r b := by
  simp only [declaredBindingInterface, scopeOfEq]
  cases scopeOf sc r b with
  | none => rfl
  | some src =>
    cases b.bindsTo <;> simp [groupTargetEq]

private theorem bindingInterfaceEq (r : DeclRef) (b : DeclView) :
    bindingInterface (inScope es sc) r b = bindingInterface sc r b := by
  simp only [bindingInterface, declaredBindingInterfaceEq, scProgram, bindingBoundEq, bindingItemsEq]

theorem fnArgTargetEq (q : Modules.Path) (pt : Point) (site : Site) (qualifier : List TyW) :
    fnArgTarget (inScope es sc) q pt site qualifier = fnArgTarget sc q pt site qualifier := by
  have group : fnArgGroup (inScope es sc) q pt site = fnArgGroup sc q pt site := by
    unfold fnArgGroup
    cases q.memberQualifier? <;> simp [groupTargetEq]
  simp only [fnArgTarget, group, bindingInterfaceEq, fnArgIntroduction, introductionsEq,
    introductionOfEq, bindersEq, ordinaryFnArgTarget, lookupEq]

theorem takesArgumentsEq (target : FnArgTarget) :
    target.takesArguments (inScope es sc) = target.takesArguments sc := by
  cases target <;> rfl

/-- At one bound on the bindings followed, a written list and the
resolution of its function arguments agree in a scope once that scope's
binding lists do. -/
private theorem layerEq (n : Nat)
    (hB : ∀ r b, bindingArgsAt n (inScope es sc) r b = bindingArgsAt n sc r b) :
    (∀ pt site xs, expandArgsAt n (inScope es sc) pt site xs = expandArgsAt n sc pt site xs) ∧
    ∀ pt site fuel xs,
      resolveFnsAt n (inScope es sc) pt site fuel xs = resolveFnsAt n sc pt site fuel xs := by
  have hI : ∀ pt site t, expandItemAt n (inScope es sc) pt site t = expandItemAt n sc pt site t := by
    intro pt site t
    unfold expandItemAt
    simp only [constEq, fnArgTargetEq, groupTargetEq, hB, introductionOfEq, forwardedEq, tyEq]
  have hA : ∀ pt site xs, expandArgsAt n (inScope es sc) pt site xs = expandArgsAt n sc pt site xs := by
    intro pt site xs
    simp only [expandArgsAt, hI]
  refine ⟨hA, fun pt site fuel => ?_⟩
  induction fuel with
  | zero =>
    intro xs
    induction xs with
    | nil => simp only [resolveFnsAt]
    | cons x rest ih => cases x <;> simp only [resolveFnsAt, ih]
  | succ f ihf =>
    intro xs
    induction xs with
    | nil => simp only [resolveFnsAt]
    | cons x rest ih =>
      cases x <;> simp only [resolveFnsAt, ih, ihf, hA, hB, fnArgTargetEq, takesArgumentsEq]

/-- FN-3's expansion at every bound on the bindings followed, in every
scope: a binding's entries are read in the binding's own scope, one bound
lower. -/
private theorem expansionAtEq (n : Nat) : ∀ s : NameScope,
    (∀ pt site xs, expandArgsAt n (inScope es s) pt site xs = expandArgsAt n s pt site xs) ∧
    ∀ pt site fuel xs,
      resolveFnsAt n (inScope es s) pt site fuel xs = resolveFnsAt n s pt site fuel xs := by
  induction n with
  | zero => exact fun s => layerEq (es := es) (sc := s) 0 fun _ _ => by simp only [bindingArgsAt]
  | succ d ih =>
    refine fun s => layerEq (es := es) (sc := s) (d + 1) fun r b => ?_
    simp only [bindingArgsAt, scopeOfEq, scProgram, bindingBoundEq, bindingItemsEq]
    cases scopeOf s r b with
    | none => rfl
    | some bs => simp only [Option.map_some, (ih bs).1, (ih bs).2]

private theorem expandedEq (pt : Point) (site : Site) (xs : List TyW) :
    expandArgs (inScope es sc) pt site xs = expandArgs sc pt site xs := by
  simp only [expandArgs, scProgram, bindingBoundEq, (expansionAtEq es (L3.FullArguments.bound sc.p + 1) sc).1]

private theorem resolvedEq (pt : Point) (site : Site) (items : List TyW) :
    resolveFns (inScope es sc) pt site items = resolveFns sc pt site items := by
  obtain ⟨expand, resolve⟩ := expansionAtEq es (L3.FullArguments.bound sc.p + 1) sc
  simp only [resolveFns, scProgram, bindingBoundEq, expand, resolve]

theorem elaborateEq (d : DeclView) : elaborate (inScope es sc) d = elaborate sc d := by
  simp only [elaborate, tyOrUnitEq, boundsEq]

/-! ## Typing at a fixed inventory -/

private def inContext (es : List EntryDecl) (cx : TCtx) : TCtx :=
  { cx with sc := inScope es cx.sc }

variable (cx : TCtx)

private theorem cxScope : (inContext es cx).sc = inScope es cx.sc := rfl
private theorem cxInv : (inContext es cx).inv = cx.inv := rfl
private theorem cxBounds : (inContext es cx).bounds = cx.bounds := rfl
private theorem cxLocals : (inContext es cx).locals = cx.locals := rfl

private theorem noteEq (id : DeclId) (k : DeclRef → Modules.UseKind) (site : Site) :
    note (inScope es sc) id k site = note sc id k site := by
  simp only [note, scProgram, stdEq]

private theorem localEq (l : LocalDecl) : (inContext es cx).localTy l = cx.localTy l := rfl

private theorem elabEq (pt : Point) (site : Site) (t : TyW) :
    (inContext es cx).elab pt site t = cx.elab pt site t := by
  simp only [TCtx.elab, cxScope, tyEq]

private theorem placeEq (pt : Point) (pl : PlaceW) (writing : Bool) :
    placeTy (inContext es cx) pt pl writing = placeTy cx pt pl writing := by
  simp only [placeTy, cxScope, lookupEq, constParamEq, localEq, namedConstEq, cxInv, noteEq,
    scModule, ↓boolBranch]

private theorem atomEq (pt : Point) (a : AtomW) :
    atomTy (inContext es cx) pt a = atomTy cx pt a := by
  cases a <;> simp only [atomTy, elabEq, cxBounds, placeEq, cxInv, ↓boolBranch]

private theorem resolveEq (pt : Point) (c : CallW) :
    resolveCallee (inContext es cx) pt c = resolveCallee cx pt c := by
  simp only [resolveCallee, typeCallee, cxScope, lookupEq, scDecl, scProgram, stdEq, declSourceEq, scL3, ↓boolBranch]

private theorem paramEq : paramMT (inScope es sc) = paramMT sc := by
  funext x
  simp only [paramMT, tyOrUnitEq]

private theorem writtenArgsEq (pt : Point) (site : Site) (ts : List TyW) :
    writtenCallArgs (inContext es cx) pt site ts = writtenCallArgs cx pt site ts := by
  simp only [writtenCallArgs, cxScope, expandedEq]

private theorem boundFaultsEq (site : Site) (ps : List XParam) (xs : List XArg) :
    boundFaults (inContext es cx) site ps xs = boundFaults cx site ps xs := by
  simp only [boundFaults, cxInv, cxBounds, ↓boolBranch]

private theorem sourceSigEq (m : ModId) (f : FileId) (d : DeclView) (σ : List Ty) (ρ : List CArg) :
    sourceSig (inContext es cx) m f d σ ρ = sourceSig cx m f d σ ρ := by
  simp only [sourceSig, cxScope, scPr, scL3, scProgram, ofEq, paramEq]

private theorem checkArgsEq (pt : Point) (params : List (String × MT)) (row : List STok)
    (args : List (String × AtomW)) :
    checkArgs (inContext es cx) pt params row args = checkArgs cx pt params row args := by
  simp only [checkArgs, atomEq, placeEq]

private theorem checkOperandsEq (pt : Point) (args : List (String × AtomW)) :
    checkOperands (inContext es cx) pt args = checkOperands cx pt args := by
  simp only [checkOperands, atomEq]

private theorem inferredEq (pt : Point) (c : CallW) (n : String) :
    Prelude.inferredArgs (inContext es cx) pt c n = Prelude.inferredArgs cx pt c n := by
  simp only [Prelude.inferredArgs, cxScope, expandedEq, atomEq, checkOperandsEq]

private theorem operandsEq (pt : Point) (c : CallW) :
    operandTypes (inContext es cx) pt c = operandTypes cx pt c := by
  simp only [operandTypes, atomEq]

theorem inventoryScopeEq (pr : Modules.Params) (l3 : L3Params) (m : Modules.ModId) (n : String) (accept : Modules.DeclKind → Bool) :
    L3.inventoryScope pr l3 (withEntries p es) m n accept =
      (L3.inventoryScope pr l3 p m n accept).map (inScope es) := by
  simp only [L3.inventoryScope, inventoryEq]
  cases (Modules.inventory p m).find? (fun x => x.2.name == n && accept x.2.kind) with
  | none => rfl
  | some x => cases x; rfl

theorem constructionHeaderEq (id : DeclId) :
    L3.constructionHeader (inScope es sc) id = L3.constructionHeader sc id := by
  cases id with
  | program m n =>
    simp only [L3.constructionHeader, scPr, scL3, scProgram, inventoryScopeEq,
      Option.map_map, Function.comp_def, L3.header, scDecl, paramsEq] <;> rfl
  | _ => rfl

theorem nominalHeaderEq (id : DeclId) :
    L3.nominalHeader (inScope es sc) id = L3.nominalHeader sc id := by
  simp only [L3.nominalHeader, constructionHeaderEq]

private theorem constructEq (pt : Point) (c : CallW) (id : DeclId) (v : Option String) :
    constructionTy (inContext es cx) pt c id v = constructionTy cx pt c id v := by
  simp only [constructionTy, cxInv, expandedEq, cxScope, constructionHeaderEq, noteEq,
    checkOperandsEq, checkArgsEq]

theorem memberAppEq (r : DeclRef) (c : CallW) (pt : Point) :
    memberApp (inScope es sc) r c pt = memberApp sc r c pt := by
  simp only [memberApp, introductionsEq, introductionOfEq, scDecl]

private theorem memberEq (pt : Point) (c : CallW) (r : DeclRef) (iface : DeclView) (n : String) :
    memberCall (inContext es cx) pt c r iface n = memberCall cx pt c r iface n := by
  simp only [memberCall, cxScope, memberAppEq, scopeOfEq, scDecl]
  cases scopeOf cx.sc r iface with
  | none => rfl
  | some isc =>
    cases memberApp cx.sc r c pt with
    | error => rfl
    | ok x =>
      cases x
      simp only [Option.map_some, paramEq]

private theorem formalEq (g : Generic) :
    formalSig (inContext es cx) g = formalSig cx g := by
  simp only [formalSig, cxScope, paramEq]

private theorem callEq (pt : Point) (c : CallW) :
    callTy (inContext es cx) pt c = callTy cx pt c := by
  simp only [callTy, resolveEq, constructEq, atomEq, cxScope, scDecl, scL3, memberEq, checkArgsEq,
    formalEq, scPr, scProgram, ofEq, paramsEq, boundFaultsEq, sourceSigEq, expandedEq,
    checkOperandsEq, inferredEq, operandsEq]

private theorem exprEq (pt : Point) (e : ExprW) :
    exprTy (inContext es cx) pt e = exprTy cx pt e := by
  cases e <;> simp only [exprTy, atomEq, cxInv, cxBounds, cxScope, scL3, callEq]

private theorem binderEq (pt : Point) (xs : List String) (c : CallW) :
    binderListTy (inContext es cx) pt xs c = binderListTy cx pt xs c := by
  simp only [binderListTy, callEq]

private theorem assignEq (pt : Point) (pl : PlaceW) (e : ExprW) (live : Bool) :
    assignTy (inContext es cx) pt pl e live = assignTy cx pt pl e live := by
  simp only [assignTy, exprEq, placeEq]

private theorem jumpEq (i : Nat) (label : Option String) (site : Site) :
    jumpTy (inContext es cx) i label site = jumpTy cx i label site := by
  simp only [jumpTy, cxScope, lookupEq, scDecl, ↓boolBranch]

private theorem matchEq (i : Nat) (block : List Nat) (e : ExprW) (arms : List ArmW) :
    matchTy (inContext es cx) i block e arms = matchTy cx i block e arms := by
  simp only [matchTy, exprEq, cxInv, cxScope, lookupEq]

private theorem destrEq (i : Nat) (block : List Nat) (site : Site) (q : Modules.Path)
    (binds : List (String × String)) (rest : Bool) (src : PlaceW) :
    destrTy (inContext es cx) i block site q binds rest src =
    destrTy cx i block site q binds rest src := by
  simp only [destrTy, placeEq, cxScope, lookupEq, cxInv, noteEq, scProgram, stdEq]

private theorem headerEq : headerTy (inScope es sc) = headerTy sc := by
  simp only [headerTy, scDecl, paramEq]

private theorem ctxEq (inv : Inventory) :
    TCtx.of (inScope es sc) inv = inContext es (TCtx.of sc inv) := by
  simp only [TCtx.of, inContext, scDecl, boundsEq, headerEq]

theorem resolveAtEq (inv : Inventory) (pt : Point) (c : CallW) :
    resolveCallee (TCtx.of (inScope es sc) inv) pt c =
      resolveCallee (TCtx.of sc inv) pt c := by
  rw [ctxEq, resolveEq]

private theorem headerFaultsEq : headerFaults (inContext es cx) = headerFaults cx := by
  simp only [headerFaults, cxScope, scDecl, elabEq, cxInv]

/-! ## The statement walk

The walk carries the context and pending value initializers. Its state
contains reports and uses. Change only the context in each loop result,
leaving the state and the pending initializers intact.
-/

private def post {α β : Type} (f : α → β) (x : TM α) : TM β :=
  fun s => (f (x s).1, (x s).2)

private theorem postBind {α β : Type} (f : β → β) (x : TM α) (k : α → TM β) :
    post f (x >>= k) = (x >>= fun a => post f (k a)) := rfl

private theorem bindPost {α β : Type} (f : α → α) (x : TM α) (k : α → TM β) :
    (post f x >>= k) = (x >>= fun a => k (f a)) := rfl

private def stepMap {β : Type} (f : β → β) : ForInStep β → ForInStep β
  | .done b => .done (f b)
  | .yield b => .yield (f b)

private theorem loopMap {α β : Type} (f : β → β) (xs : List α) (b : β)
    (step : α → β → TM (ForInStep β))
    (h : ∀ x a, step x (f a) = post (stepMap f) (step x a)) :
    forIn xs (f b) step = post f (forIn xs b step) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons, h, bindPost, postBind]
    apply congrArg (fun k : ForInStep β → TM β => step x b >>= k)
    funext a
    cases a with
    | done => rfl
    | yield y => exact ih y

private abbrev Pending := List (List Nat × String × Point × List Nat)

private def inLoop (es : List EntryDecl) (a : TCtx × Pending) : TCtx × Pending :=
  (inContext es a.1, a.2)

private theorem bodyMap (xs : List (Nat × StmtW))
    (step : Nat × StmtW → TCtx × Pending → TM (ForInStep (TCtx × Pending)))
    (h : ∀ x a, step x (inLoop es a) = post (stepMap (inLoop es)) (step x a)) :
    (forIn xs (inContext es cx, []) step >>= fun a => pure a.1) =
      post (inContext es) (forIn xs (cx, []) step >>= fun a => pure a.1) := by
  rw [show (inContext es cx, ([] : Pending)) = inLoop es (cx, []) from rfl,
    loopMap _ _ _ _ h, bindPost, postBind]
  rfl

private theorem sameBind {α β : Type} {f : β → β} {x : TM α} {k l : α → TM β}
    (h : ∀ a, k a = post f (l a)) : (x >>= k) = post f (x >>= l) := by
  rw [postBind, show k = (fun a => post f (l a)) from funext h]

set_option maxHeartbeats 2000000 in
private theorem bodyEq : bodyTy (inContext es cx) = post (inContext es) (bodyTy cx) := by
  simp only [bodyTy, cxScope, scDecl]
  refine bodyMap es cx _ _ ?_
  rintro ⟨i, ⟨block, kind, site⟩⟩ ⟨c, pending⟩
  cases kind <;>
    simp only [inLoop, exprEq, cxScope, lookupEq, localEq, cxLocals, binderEq, destrEq,
      assignEq, callEq, atomEq, jumpEq, matchEq, ↓boolBranch]
  all_goals
    repeat' first | rfl | apply sameBind; intro a | split

theorem typeDeclEq (inv : Inventory) :
    typeDeclState (inScope es sc) inv =
      ((typeDeclState sc inv).1, inContext es (typeDeclState sc inv).2) := by
  simp only [typeDeclState, ctxEq, headerFaultsEq, bodyEq]
  rfl

/-! ## Placement at an instance -/

private theorem callTypeSitesEq (i : Nat) (c : CallW) (sub : Ty → Ty) :
    callTypeSites (inContext es cx) i c sub = callTypeSites cx i c sub := by
  simp only [callTypeSites, cxScope, scDecl, scProgram, bindingBoundEq,
    (expansionAtEq es (L3.FullArguments.bound cx.sc.p + 1) cx.sc).1]

private theorem resultTemplatesEq (callee : Option CalleeIs) :
    resultTemplates (inContext es cx) callee = resultTemplates cx callee := by
  cases callee with
  | none => rfl
  | some k =>
    cases k with
    | source =>
      simp only [resultTemplates, cxScope, scPr, scL3, scProgram, ofEq, paramEq]
    | prelude => rfl
    | member r iface name =>
      simp only [resultTemplates, cxScope, scopeOfEq]
      cases scopeOf cx.sc r iface with
      | none => rfl
      | some src =>
        cases iface.members.find? (·.name == name) with
        | none => rfl
        | some mem => simp only [Option.map_some, paramEq]
    | _ => rfl

private theorem bindingSitesEq (i : Nat) (kind : Modules.StmtKind) (sub : Ty → Ty)
    (qs : List LocatedQuestion) :
    bindingSites (inContext es cx) i kind sub qs = bindingSites cx i kind sub qs := by
  simp only [bindingSites, cxScope, scDecl, resolveEq, resultTemplatesEq, callTypeSitesEq, cxInv]

private theorem intermediateQuestionsEq (i : Nat) (s : StmtW) (sub : Ty → Ty) :
    intermediateQuestions (inContext es cx) i s sub = intermediateQuestions cx i s sub := by
  simp only [intermediateQuestions, atomEq, exprEq, resolveEq, callEq, cxInv, cxScope, scL3,
    callTypeSitesEq, resultTemplatesEq]

private theorem rawExchangesEq (sub : Ty → Ty) :
    rawExchanges (inScope es sc) sub = rawExchanges sc sub := by
  simp only [rawExchanges, scDecl, lookupEq, scL3, expandedEq]
  rfl

private theorem introducedExchangesEq (sub : Ty → Ty) :
    introducedExchanges (inScope es sc) sub = introducedExchanges sc sub := by
  unfold introducedExchanges
  apply congrArg (fun f : Nat × Generic → List (Nat × LocatedQuestion) =>
    (Modules.indexed sc.d.header.generics).flatMap f)
  funext x
  obtain ⟨i, g⟩ := x
  simp only [groupScopeEq, forwardedEq]
  cases groupScope sc g with
  | none => rfl
  | some a =>
    obtain ⟨r, isc⟩ := a
    simp only [Option.map_some, rawExchangesEq]

theorem nominalPlacementQuestionsEq (σ : List Ty) (ρ : List CArg) :
    nominalPlacementQuestions (inScope es sc) σ ρ = nominalPlacementQuestions sc σ ρ := by
  simp only [nominalPlacementQuestions, scDecl, tyOrUnitEq, rawExchangesEq, introducedExchangesEq]

theorem functionQuestionsAt (inv : Inventory) (args : Option (List Ty × List CArg)) :
    functionQuestions (typeDecl (inScope es sc) inv).2 args =
      functionQuestions (typeDecl sc inv).2 args := by
  simp only [typeDecl, typeDeclEq, functionQuestions, declarationQuestions, cxScope, scDecl,
    paramEq, rawExchangesEq, introducedExchangesEq, exprEq, cxLocals, bindingSitesEq, intermediateQuestionsEq]
  rfl

/-! ## Data retained in the typed view -/

theorem placesEq : fnPlaces (inContext es cx) = fnPlaces cx := by
  simp only [fnPlaces, cxScope, scDecl, paramEq, cxLocals]

private theorem stmtValuesEq (i : Nat) (s : StmtW) :
    stmtValueTypes (inContext es cx) i s = stmtValueTypes cx i s := by
  simp only [stmtValueTypes, exprEq, atomEq, callEq]

private theorem valuesEq : valueTypes (inContext es cx) = valueTypes cx := by
  simp only [valueTypes, placesEq, cxScope, scDecl, stmtValuesEq]

private theorem calleeEq (nt i : Nat) (c : CallW) :
    calleeView (inScope es sc) nt i c = calleeView sc nt i c := by
  simp only [calleeView, bindersEq, lookupEq, memberAppEq, scL3, resolvedEq]

theorem typedDeclEq (pr : Modules.Params) (l3 : L3Params) (inv : Inventory)
    (m : ModId) (f : FileId) (d : DeclView) :
    typedDecl pr l3 inv (withEntries p es) m f d = typedDecl pr l3 inv p m f d := by
  simp only [typedDecl, ofEq, tyEq, typeDeclEq, calleeEq, valuesEq]

end Kernel.EntryChange
