module

public import Whitefoot.Chapter6

/-!
# Elaboration under a change of scope

A change of scope that keeps the declaration, what its names and groups
resolve to, and the scopes those lead to, up to the same change, keeps
every elaborated type, argument list and nominal declaration. Replacing the
program's entries is one such change (`EntryCongruence`), and replacing the
parameters of part L13 is another (`paramsInventory`).
-/

@[expose] public section


namespace Kernel
open Modules (Program FileId ModId DeclRef DeclView Generic CTerm ConstW TyW Site)

/-- What a change of scope must keep. The scopes that a binding, an
interface or a cached list leads to undergo the same change. -/
structure ScopeMap (φ : NameScope → NameScope) : Prop where
  declEq : ∀ sc, (φ sc).d = sc.d
  tablesEq : ∀ sc, (φ sc).l3 = sc.l3
  stdEq : ∀ sc, (φ sc).p.stdRoot = sc.p.stdRoot
  boundEq : ∀ sc, L3.FullArguments.bound (φ sc).p = L3.FullArguments.bound sc.p
  lookupEq : ∀ sc u, lookup (φ sc) u = lookup sc u
  groupTargetEq : ∀ sc pt site a, groupTarget (φ sc) pt site a = groupTarget sc pt site a
  scopeOfEq : ∀ sc r d, scopeOf (φ sc) r d = (scopeOf sc r d).map φ
  groupScopeEq : ∀ sc g, groupScope (φ sc) g = (groupScope sc g).map fun a => (a.1, φ a.2)
  originEq : ∀ sc, L3.FullArguments.key (φ sc) = L3.FullArguments.key sc
  keyEq : ∀ sc (k : L3.FullArguments.Key), k.scope (φ sc) = φ (k.scope sc)

/-- Each parameter's head, its source scope changed. -/
def headIn (φ : NameScope → NameScope) : ParamHead → ParamHead
  | .c n (some (src, w)) => .c n (some (φ src, w))
  | h => h

section Elaboration
variable {φ : NameScope → NameScope} (S : ScopeMap φ) (sc : NameScope)
include S

theorem ScopeMap.introductionsEq (r : DeclRef) :
    introductions (φ sc) r = introductions sc r := by
  simp only [introductions, S.declEq, S.groupScopeEq, Option.map_map, Function.comp_def]

theorem ScopeMap.introductionOfEq (r : DeclRef) (xs : List TyW) :
    introductionOf (φ sc) r xs = introductionOf sc r xs := by
  simp only [introductionOf, S.introductionsEq]

/-! ## Elaboration of types and arguments -/

theorem ScopeMap.constValueEq (n : Nat) (r : DeclRef) (d : DeclView) :
    namedConstValue (φ sc) n r d = namedConstValue sc n r d := by
  induction n generalizing r d with
  | zero => rfl
  | succ n ih =>
    simp only [namedConstValue, S.scopeOfEq, ih]
    cases scopeOf sc r d with
    | none => rfl
    | some s =>
      cases (d.kind == .constDecl) <;> cases writtenIntTy d.constTy <;>
        simp only [Option.map_some, S.lookupEq]

theorem ScopeMap.constIntEq (r : DeclRef) (d : DeclView) :
    namedConstInt (φ sc) r d = namedConstInt sc r d := by
  simp only [namedConstInt, S.boundEq, S.constValueEq]

theorem ScopeMap.cTermEq (pt : Point) (site : Site) (c : CTerm) :
    elabCTerm (φ sc) pt site c = elabCTerm sc pt site c := by
  cases c <;> simp only [elabCTerm, S.lookupEq, S.declEq, S.constIntEq]

theorem ScopeMap.constEq (pt : Point) (site : Site) (c : ConstW) :
    elabConst (φ sc) pt site c = elabConst sc pt site c := by
  simp only [elabConst, S.cTermEq]

theorem ScopeMap.namedEq (f : Found) (xs : List TArg) :
    namedTy f xs (φ sc) = namedTy f xs sc := by
  simp only [namedTy, S.declEq, S.stdEq]

theorem ScopeMap.itemsEq (read : DeclRef → DeclView → ItemElab (List TArg))
    (pt : Point) (site : Site) (args : Bool) (fuel n : Nat) (ts : TyW) :
    shapeItems read (φ sc) pt site args fuel n ts =
    shapeItems read sc pt site args fuel n ts := by
  induction fuel generalizing args n ts with
  | zero => cases n <;> rfl
  | succ fuel ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases ts with
      | nil => rfl
      | cons t ts =>
        simp only [shapeItems, S.constEq, S.groupTargetEq, S.introductionOfEq, S.declEq, S.lookupEq,
          S.namedEq, ih]

theorem ScopeMap.suppliesEq :
    suppliesFunction (φ sc) = suppliesFunction sc := by
  funext ts
  cases ts with
  | nil => rfl
  | cons t ts => cases t <;> simp only [suppliesFunction, S.declEq, S.groupTargetEq]

omit S in
private theorem mapScopeNone (s : Option NameScope) :
    (s.map φ).isNone = s.isNone := by cases s <;> rfl

theorem ScopeMap.bindingItemsEq (n : Nat) (r : DeclRef) (d : DeclView) :
    bindingShapes n (φ sc) r d = bindingShapes n sc r d := by
  induction n generalizing sc r d with
  | zero => rfl
  | succ n ih =>
    rw [bindingShapes, bindingShapes]
    simp only [bindingShapeStep, S.scopeOfEq]
    cases scopeOf sc r d with
    | none => rfl
    | some s =>
      simp only [Option.map_some, S.groupTargetEq, S.scopeOfEq, mapScopeNone, S.suppliesEq, ih, S.itemsEq]

theorem ScopeMap.argsEq (pt : Point) (site : Site) (args : Bool) (n : Nat) (ts : TyW) :
    shapeArgs (φ sc) pt site args n ts = shapeArgs sc pt site args n ts := by
  simp only [shapeArgs, S.boundEq, S.bindingItemsEq, S.itemsEq]

theorem ScopeMap.shapeTyEq (pt : Point) (site : Site) (t : TyW) :
    shapeTy (φ sc) pt site t = shapeTy sc pt site t := by
  simp only [shapeTy, S.argsEq]

/-! ## Positions of a generic list -/

theorem ScopeMap.headsEq (gs : List Generic) :
    paramHeads (φ sc) gs = (paramHeads sc gs).map (headIn φ) := by
  unfold paramHeads
  rw [List.map_flatMap]
  congr 1
  funext x
  obtain ⟨k, g⟩ := x
  simp only [S.groupScopeEq]
  split
  · cases groupScope sc g with
    | none =>
      simp only [Option.map_none, List.map_map]
      refine List.map_congr_left fun b _ => ?_
      simp only [Function.comp_apply]
      split <;> rfl
    | some a =>
      obtain ⟨r, isc⟩ := a
      simp only [Option.map_some, S.declEq, List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      obtain ⟨j, b⟩ := x
      simp only [Function.comp_apply]
      cases isc.d.header.generics[j]? with
      | none => simp only []; split <;> rfl
      | some h =>
        simp only []
        split
        · rfl
        · split <;> rfl
  · split
    · rfl
    · split <;> rfl

theorem ScopeMap.headKinds (gs : List Generic) :
    (paramHeads (φ sc) gs).map ParamHead.kind = (paramHeads sc gs).map ParamHead.kind := by
  rw [S.headsEq, List.map_map]
  refine List.map_congr_left fun h _ => ?_
  rcases h with _ | ⟨_, _ | _⟩ | _ <;> rfl

theorem ScopeMap.typeHeaderEq : L3.header (φ sc) = L3.header sc := by
  simp only [L3.header, S.declEq, S.headKinds]

theorem ScopeMap.bindersEq : fnBinders (φ sc) = fnBinders sc := by
  simp only [fnBinders, S.declEq, S.headsEq, List.filterMap_map]
  congr 1
  funext h
  rcases h with _ | ⟨_, _ | _⟩ | _ <;> rfl

theorem ScopeMap.declaredBindingInterfaceEq (r : DeclRef) (b : DeclView) :
    declaredBindingInterface (φ sc) r b = declaredBindingInterface sc r b := by
  simp only [declaredBindingInterface, S.scopeOfEq]
  cases scopeOf sc r b with
  | none => rfl
  | some src =>
    cases b.bindsTo <;> simp [S.groupTargetEq]

theorem ScopeMap.bindingInterfaceEq (r : DeclRef) (b : DeclView) :
    bindingInterface (φ sc) r b = bindingInterface sc r b := by
  simp only [bindingInterface, S.declaredBindingInterfaceEq, S.boundEq, S.bindingItemsEq]

theorem ScopeMap.fnArgTargetEq (q : Modules.Path) (pt : Point) (site : Site) (qualifier : List TyW) :
    fnArgTarget (φ sc) q pt site qualifier = fnArgTarget sc q pt site qualifier := by
  have group : fnArgGroup (φ sc) q pt site = fnArgGroup sc q pt site := by
    unfold fnArgGroup
    cases q.memberQualifier? <;> simp [S.groupTargetEq]
  simp only [fnArgTarget, group, S.bindingInterfaceEq, fnArgIntroduction, S.introductionsEq,
    S.introductionOfEq, S.bindersEq, ordinaryFnArgTarget, S.lookupEq]

theorem ScopeMap.takesArgumentsEq (target : FnArgTarget) :
    target.takesArguments (φ sc) = target.takesArguments sc := by
  cases target <;> simp only [FnArgTarget.takesArguments, S.tablesEq]

/-! ## The complete reader of an argument list -/

theorem ScopeMap.typedHeadEq (pt : Point) (s : Site) (w : TyW) :
    L3.FullArguments.typed (φ sc) pt s w = L3.FullArguments.typed sc pt s w := by
  simp only [L3.FullArguments.typed, S.shapeTyEq]

theorem ScopeMap.forwardsEq (gi : Nat) (g : Generic) :
    L3.forwards (φ sc) gi g = L3.forwards sc gi g := by
  simp only [L3.forwards, S.declEq, S.bindersEq]

theorem ScopeMap.namedHeadEq (pt : Point) (s : Site) (q : Modules.Path) (n : Nat) (rest : TyW) :
    L3.FullArguments.named (φ sc) pt s q n rest =
      L3.FullArguments.named sc pt s q n rest := by
  simp only [L3.FullArguments.named, S.groupTargetEq, S.typedHeadEq, S.introductionOfEq, S.forwardsEq,
    S.scopeOfEq]
  cases groupTarget sc pt s q with
  | none => rfl
  | some target =>
    cases target with
    | iface => rfl
    | binding r b =>
      simp only []
      split
      · cases scopeOf sc r b <;> simp only [Option.map_some, Option.map_none, S.originEq]
      · rfl

theorem ScopeMap.callableEq (pt : Point) (s : Site) (q : Modules.Path) (n a : Nat) (rest : TyW) :
    L3.FullArguments.callable (φ sc) pt s q n a rest =
      L3.FullArguments.callable sc pt s q n a rest := by
  simp only [L3.FullArguments.callable, S.fnArgTargetEq, S.takesArgumentsEq, S.scopeOfEq]
  split
  · cases fnArgTarget sc q pt s with
    | error => rfl
    | ok target =>
      cases target with
      | member r b j =>
        simp only []
        split
        · cases scopeOf sc r b <;> simp only [Option.map_some, Option.map_none, S.originEq]
        · rfl
      | _ => rfl
  · rfl

theorem ScopeMap.decodeEq (pt : Point) (s : Site) :
    L3.FullArguments.decode (φ sc) pt s = L3.FullArguments.decode sc pt s := by
  funext w
  unfold L3.FullArguments.decode
  simp only [S.constEq, S.callableEq, S.namedHeadEq, S.typedHeadEq]

theorem ScopeMap.readItemsEq (t : L3.FullArguments.Table) (pt : Point) (s : Site) (n : Nat) :
    L3.FullArguments.items t (φ sc) pt s n = L3.FullArguments.items t sc pt s n := by
  induction n with
  | zero => funext ws; rfl
  | succ n ih =>
    funext ws
    simp only [L3.FullArguments.items, S.decodeEq, ih]

theorem ScopeMap.readListEq (t : L3.FullArguments.Table) (pt : Point) (s : Site) (ws : List TyW) :
    L3.FullArguments.readList t (φ sc) pt s ws =
      L3.FullArguments.readList t sc pt s ws := by
  simp only [L3.FullArguments.readList, S.readItemsEq]

theorem ScopeMap.destinationEq (q : Modules.Path) :
    L3.FullArguments.destination (φ sc) q =
      (L3.FullArguments.destination sc q).map φ := by
  simp only [L3.FullArguments.destination, S.groupTargetEq, S.declEq, S.scopeOfEq]
  cases groupTarget sc none (sc.d.sitesAt 0 0 sc.d.site).argument q with
  | none => rfl
  | some target => cases target <;> rfl

theorem ScopeMap.bodyEq (t : L3.FullArguments.Table) :
    L3.FullArguments.body t (φ sc) = L3.FullArguments.body t sc := by
  simp only [L3.FullArguments.body, S.declEq, S.destinationEq, S.readListEq]
  cases sc.d.bindsTo with
  | none => rfl
  | some x =>
    obtain ⟨target, args⟩ := x
    simp only []
    cases L3.FullArguments.destination sc target <;>
      simp only [Option.map_some, Option.map_none, S.declEq]

theorem ScopeMap.attemptEq (t : L3.FullArguments.Table) :
    L3.FullArguments.attempt (φ sc) t = L3.FullArguments.attempt sc t := by
  funext k
  have same : k.scope (φ sc) = φ (k.scope sc) := S.keyEq sc k
  simp only [L3.FullArguments.attempt, same, S.bodyEq]

theorem ScopeMap.advanceEq (t : L3.FullArguments.Table) (a : L3.FullArguments.Answer) :
    L3.FullArguments.advance (φ sc) t a = L3.FullArguments.advance sc t a := by
  simp only [L3.FullArguments.advance, S.attemptEq]

theorem ScopeMap.settleEq (root : L3.FullArguments.Table → L3.FullArguments.Answer) (n : Nat)
    (t : L3.FullArguments.Table) :
    L3.FullArguments.settle (φ sc) root n t = L3.FullArguments.settle sc root n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [L3.FullArguments.settle, S.advanceEq, ih]

theorem ScopeMap.readFullEq (pt : Point) (s : Site) (ws : List TyW) :
    L3.FullArguments.read (φ sc) pt s ws = L3.FullArguments.read sc pt s ws := by
  simp only [L3.FullArguments.read, L3.FullArguments.run, S.boundEq, S.readListEq,
    S.advanceEq, S.settleEq]

theorem ScopeMap.referentItemsEq (pt : Point) (s : Site) (w : TyW) :
    L3.referentItems (φ sc) pt s w = L3.referentItems sc pt s w := by
  unfold L3.referentItems
  simp only [S.lookupEq]

theorem ScopeMap.readTyEq (pt : Point) (site : Site) (t : TyW) (shape : Ty) :
    readTy (φ sc) pt site t shape = readTy sc pt site t shape := by
  induction t generalizing shape with
  | nil => cases shape <;> simp only [readTy, S.referentItemsEq, S.readFullEq]
  | cons tok rest ih =>
    cases tok <;> cases shape <;> simp only [readTy, S.referentItemsEq, S.readFullEq, ih]

theorem ScopeMap.tyEq (pt : Point) (site : Site) (t : TyW) :
    elabTy (φ sc) pt site t = elabTy sc pt site t := by
  simp only [elabTy, S.shapeTyEq, S.readTyEq]

theorem ScopeMap.formTyEq (pt : Point) (site : Site) (t : TyW) :
    formTy (φ sc) pt site t = formTy sc pt site t := by
  simp only [formTy, S.tyEq, S.shapeTyEq]

theorem ScopeMap.writtenFnsEq (pt : Point) (site : Site) (ts : List TyW) :
    writtenFns (φ sc) pt site ts = writtenFns sc pt site ts := by
  simp only [writtenFns, S.readFullEq]

theorem ScopeMap.applicationEq (b : DeclView) :
    bindingApplication (φ sc) b = bindingApplication sc b := by
  simp only [bindingApplication, S.readFullEq]

theorem ScopeMap.tyOrUnitEq (pt : Point) (t : TyW) :
    elabTy! (φ sc) pt t = elabTy! sc pt t := by
  simp only [elabTy!, S.tyEq]

theorem ScopeMap.declaredTyEq (t : TyW) : declaredTy (φ sc) t = declaredTy sc t := by
  simp only [declaredTy, S.tyEq]

theorem ScopeMap.paramsEq (gs : List Generic) :
    expandParams (φ sc) gs = expandParams sc gs := by
  simp only [expandParams, S.headsEq, List.map_map]
  refine List.map_congr_left fun h _ => ?_
  rcases h with _ | ⟨_, _ | ⟨src, w⟩⟩ | _ <;>
    simp only [Function.comp_apply, headIn, S.tyOrUnitEq]

theorem ScopeMap.boundsEq (d : DeclView) : boundsOf (φ sc) d = boundsOf sc d := by
  simp only [boundsOf, S.paramsEq]

theorem ScopeMap.constParamEq (s : String) :
    constParamTy (φ sc) s = constParamTy sc s := by
  simp only [constParamTy, S.declEq, S.paramsEq]

theorem ScopeMap.forwardedEq (i : Nat) (g : Generic) :
    forwardedArgs (φ sc) i g = forwardedArgs sc i g := by
  simp only [forwardedArgs, S.declEq, S.bindersEq]

theorem ScopeMap.itemAtEq (n : Nat)
    (hB : ∀ r b, bindingArgsAt n (φ sc) r b = bindingArgsAt n sc r b)
    (pt : Point) (site : Site) (t : TyW) :
    expandItemAt n (φ sc) pt site t = expandItemAt n sc pt site t := by
  unfold expandItemAt expandItemWith
  simp only [S.constEq, S.fnArgTargetEq, S.groupTargetEq, hB, S.introductionOfEq, S.forwardedEq, S.tyEq]

/-- At one bound on the bindings followed, a written list and the
resolution of its function arguments agree in a scope once that scope's
binding lists do. -/
theorem ScopeMap.layerEq (n : Nat)
    (hB : ∀ r b, bindingArgsAt n (φ sc) r b = bindingArgsAt n sc r b) :
    (∀ pt site xs, expandArgsAt n (φ sc) pt site xs = expandArgsAt n sc pt site xs) ∧
    ∀ pt site fuel xs,
      resolveFnsAt n (φ sc) pt site fuel xs = resolveFnsAt n sc pt site fuel xs := by
  have hA : ∀ pt site xs, expandArgsAt n (φ sc) pt site xs = expandArgsAt n sc pt site xs := by
    intro pt site xs
    simp only [expandArgsAt_eq, S.itemAtEq sc n hB]
  refine ⟨hA, fun pt site fuel => ?_⟩
  induction fuel with
  | zero =>
    intro xs
    induction xs with
    | nil => simp only [resolveFnsAt_nil]
    | cons x rest ih => cases x <;> simp only [resolveFnsAt_cons, ih]
  | succ f ihf =>
    intro xs
    induction xs with
    | nil => simp only [resolveFnsAt_nil]
    | cons x rest ih =>
      cases x <;> simp only [resolveFnsAt_cons, ih, ihf, hA, hB, S.fnArgTargetEq, S.takesArgumentsEq]

/-- A binding's list at every bound on the bindings followed, in every
scope: its entries are read in its own scope, one bound lower. -/
theorem ScopeMap.bindingAtEq (n : Nat) : ∀ (s : NameScope) (r : DeclRef) (b : DeclView),
    bindingArgsAt n (φ s) r b = bindingArgsAt n s r b := by
  induction n with
  | zero => exact fun s r b => by simp only [bindingArgsAt]
  | succ d ih =>
    intro s r b
    simp only [bindingArgsAt_succ, S.scopeOfEq, S.boundEq, S.bindingItemsEq]
    cases scopeOf s r b with
    | none => rfl
    | some bs =>
      simp only [Option.map_some, S.applicationEq, (S.layerEq bs d (ih bs)).1, (S.layerEq bs d (ih bs)).2]

/-- FN-3's expansion at every bound on the bindings followed, in every scope. -/
theorem ScopeMap.expansionAtEq (n : Nat) (s : NameScope) :
    (∀ pt site xs, expandArgsAt n (φ s) pt site xs = expandArgsAt n s pt site xs) ∧
    ∀ pt site fuel xs,
      resolveFnsAt n (φ s) pt site fuel xs = resolveFnsAt n s pt site fuel xs :=
  S.layerEq s n (S.bindingAtEq n s)

theorem ScopeMap.expandedEq (pt : Point) (site : Site) (xs : List TyW) :
    expandArgs (φ sc) pt site xs = expandArgs sc pt site xs := by
  simp only [expandArgs, S.boundEq, (S.expansionAtEq (L3.FullArguments.bound sc.p + 1) sc).1]

theorem ScopeMap.itemKindsEq (pt : Point) (site : Site) (w : TyW) :
    itemKinds (φ sc) pt site w = itemKinds sc pt site w := by
  funext e
  cases e <;> simp only [itemKinds, S.shapeTyEq]

theorem ScopeMap.kindsEq (pt : Point) (site : Site) (xs : List TyW) :
    argumentKinds (φ sc) pt site xs = argumentKinds sc pt site xs := by
  simp only [argumentKinds, S.boundEq, S.itemKindsEq,
    S.itemAtEq sc (L3.FullArguments.bound sc.p + 1) (S.bindingAtEq _ sc)]

theorem ScopeMap.judgedEq (pt : Point) (site : Site) (xs : List TyW) :
    judgedArgs (φ sc) pt site xs = judgedArgs sc pt site xs := by
  have each : judgedItem (φ sc) pt site = judgedItem sc pt site := by
    funext w
    simp only [judgedItem, S.expandedEq, S.shapeTyEq]
  simp only [judgedArgs, S.expandedEq, each]

theorem ScopeMap.mismatchEq (pt : Point) (site : Site) (xs : List TyW) (ks : List L3.Kind) :
    kindMismatch (φ sc) pt site xs ks = kindMismatch sc pt site xs ks := by
  simp only [kindMismatch, S.kindsEq]

theorem ScopeMap.resolvedEq (pt : Point) (site : Site) (items : List TyW) :
    resolveFns (φ sc) pt site items = resolveFns sc pt site items := by
  obtain ⟨expand, resolve⟩ := S.expansionAtEq (L3.FullArguments.bound sc.p + 1) sc
  simp only [resolveFns, S.boundEq, expand, resolve]

theorem ScopeMap.elaborateEq (d : DeclView) : elaborate (φ sc) d = elaborate sc d := by
  simp only [elaborate, S.tyOrUnitEq, S.declaredTyEq, S.boundsEq, S.headKinds]

end Elaboration

/-! ## The parameters of part L13

Name resolution reads the prelude's names from the parameters and never the
two TYPE-12 columns part L3 supplies. -/

private theorem paramsLookup (pr : Modules.Params) (sc : NameScope) (u : NameUse) :
    lookup { sc with pr } u = lookup sc u := by
  have name (dom : Modules.Domain) (n : String) : Modules.resolveName pr sc.p sc.m sc.f dom n =
      Modules.resolveName sc.pr sc.p sc.m sc.f dom n := rfl
  have path (dom : Modules.Domain) (q : Modules.Path) : Modules.resolvePath pr sc.p sc.m sc.f dom q =
      Modules.resolvePath sc.pr sc.p sc.m sc.f dom q := rfl
  have classes (t : Modules.Target) : targetClasses pr sc.l3 t = targetClasses sc.pr sc.l3 t := by
    cases t <;> rfl
  have each : targetClasses pr sc.l3 = targetClasses sc.pr sc.l3 := funext classes
  have modules (dom : NameDomain) (n : String) :
      moduleCandidates { sc with pr } dom n = moduleCandidates sc dom n := by
    simp only [moduleCandidates, name, each]
  have candidates : NameScope.candidates { sc with pr } u = sc.candidates u := by
    simp only [NameScope.candidates, modules]
  have missed : qualifiedMiss { sc with pr } u = qualifiedMiss sc u := by
    simp only [qualifiedMiss, path, each]
  simp only [lookup, path, each, modules, candidates, missed]

private theorem paramsScope (pr : Modules.Params) (sc : NameScope) (r : DeclRef) (d : DeclView) :
    scopeOf { sc with pr } r d = (scopeOf sc r d).map fun s => { s with pr } := by
  unfold scopeOf
  dsimp only
  cases declSource sc.p r d with
  | none => rfl
  | some x => cases x; rfl

private theorem paramsGroup (pr : Modules.Params) (sc : NameScope) (g : Generic) :
    groupScope { sc with pr } g = (groupScope sc g).map fun a => (a.1, { a.2 with pr }) := by
  have path (dom : Modules.Domain) (q : Modules.Path) : Modules.resolvePath pr sc.p sc.m sc.f dom q =
      Modules.resolvePath sc.pr sc.p sc.m sc.f dom q := rfl
  simp only [groupScope, path, paramsScope]
  split
  · split
    · split
      · simp only [Option.map_map, Function.comp_def]
      · rfl
    · rfl
  · rfl

private theorem paramsScopes (pr : Modules.Params) : ScopeMap (fun sc => { sc with pr }) where
  declEq _ := rfl
  tablesEq _ := rfl
  stdEq _ := rfl
  boundEq _ := rfl
  lookupEq := paramsLookup pr
  groupTargetEq sc pt site a := by
    show groupTarget { sc with pr } pt site a = _
    simp only [groupTarget, paramsLookup]
  scopeOfEq := paramsScope pr
  groupScopeEq := paramsGroup pr
  originEq _ := rfl
  keyEq _ _ := rfl

/-- A program's inventory does not depend on the parameters of part L13. -/
theorem paramsInventory (pr changed : Modules.Params) (l3 : L3Params) (p : Program) :
    Inventory.ofProgram changed l3 p = Inventory.ofProgram pr l3 p := by
  have same (m : ModId) (f : FileId) (d : DeclView) :
      elaborate (NameScope.of changed l3 p m f d) d = elaborate (NameScope.of pr l3 p m f d) d :=
    (paramsScopes changed).elaborateEq (NameScope.of pr l3 p m f d) d
  simp only [Inventory.ofProgram, Inventory.ofNominals, same]

end Kernel
