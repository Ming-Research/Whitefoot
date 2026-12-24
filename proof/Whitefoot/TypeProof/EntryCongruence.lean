import Whitefoot.TypeProof.ReadCongruence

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


/-! ## Module names -/

theorem viewEq (f : FileId) : (withEntries p es).view f = p.view f := by
  simp only [Program.view, recordsEq]

/-- Every record agrees, so every read of name resolution does. -/
private theorem readsAll (m : ModId) (f : FileId) : RecordReads (withEntries p es) p m f :=
  ⟨sameData p es, ⟨viewEq p es f, fun _ g _ => viewEq p es g⟩,
    fun _ _ _ _ _ _ _ => congrArg Modules.RecordView.decls (viewEq p es _)⟩

private theorem pathsAll (m : ModId) (f : FileId) (a : Modules.Path) :
    PathReads (withEntries p es) p m f a :=
  fun _ _ _ _ => congrArg Modules.RecordView.decls (viewEq p es _)

theorem inventoryEq (m : ModId) : inventory (withEntries p es) m = inventory p m :=
  (sameData p es).inventoryEq fun g _ => viewEq p es g

theorem pathEq (pr : Modules.Params) (m : ModId) (f : FileId) (dom : Domain) (a : Modules.Path) :
    resolvePath pr (withEntries p es) m f dom a = resolvePath pr p m f dom a :=
  (readsAll p es m f).resolvePathEq (pathsAll p es m f a) pr dom

private theorem declSourceEq (r : DeclRef) (d : DeclView) :
    declSource (withEntries p es) r d = declSource p r d := by
  cases r with
  | prel _ => rfl
  | decl n name => exact (sameData p es).declSourceEq (fun g _ => viewEq p es g) name d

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

theorem lookupEq (u : NameUse) : lookup (inScope es sc) u = lookup sc u :=
  RecordReads.lookupEq sc (readsAll sc.p es sc.m sc.f) (pathsAll sc.p es sc.m sc.f u.path)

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
  simp only [namedConstInt, scProgram, bindingBoundEq, constValueEq]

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
    shapeItems read (inScope es sc) pt site args fuel n ts =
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
        simp only [shapeItems, constEq, groupTargetEq, introductionOfEq, scDecl, lookupEq,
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
    bindingShapes n (inScope es sc) r d = bindingShapes n sc r d := by
  induction n generalizing sc r d with
  | zero => rfl
  | succ n ih =>
    rw [bindingShapes, bindingShapes]
    simp only [bindingShapeStep, scopeOfEq]
    cases scopeOf sc r d with
    | none => rfl
    | some s =>
      simp only [Option.map_some, groupTargetEq, scopeOfEq, mapScopeNone, suppliesEq, ih, itemsEq]

private theorem argsEq (pt : Point) (site : Site) (args : Bool) (n : Nat) (ts : TyW) :
    shapeArgs (inScope es sc) pt site args n ts = shapeArgs sc pt site args n ts := by
  simp only [shapeArgs, scProgram, bindingBoundEq, bindingItemsEq, itemsEq]

theorem shapeTyEq (pt : Point) (site : Site) (t : TyW) :
    shapeTy (inScope es sc) pt site t = shapeTy sc pt site t := by
  simp only [shapeTy, argsEq]

/-! ## Positions of a generic list -/

private def headIn : ParamHead → ParamHead
  | .c n (some (src, w)) => .c n (some (inScope es src, w))
  | h => h

private theorem headsEq (gs : List Generic) :
    paramHeads (inScope es sc) gs = (paramHeads sc gs).map (headIn es) := by
  unfold paramHeads
  rw [List.map_flatMap]
  congr 1
  funext x
  obtain ⟨k, g⟩ := x
  simp only [groupScopeEq]
  split
  · cases groupScope sc g with
    | none =>
      simp only [Option.map_none, List.map_map]
      refine List.map_congr_left fun b _ => ?_
      simp only [Function.comp_apply]
      split <;> rfl
    | some a =>
      obtain ⟨r, isc⟩ := a
      simp only [Option.map_some, scDecl, List.map_append, List.map_map]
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

private theorem headKinds (gs : List Generic) :
    (paramHeads (inScope es sc) gs).map ParamHead.kind = (paramHeads sc gs).map ParamHead.kind := by
  rw [headsEq, List.map_map]
  refine List.map_congr_left fun h _ => ?_
  rcases h with _ | ⟨_, _ | _⟩ | _ <;> rfl

theorem typeHeaderEq : L3.header (inScope es sc) = L3.header sc := by
  simp only [L3.header, scDecl, headKinds]

theorem bindersEq : fnBinders (inScope es sc) = fnBinders sc := by
  simp only [fnBinders, scDecl, headsEq, List.filterMap_map]
  congr 1
  funext h
  rcases h with _ | ⟨_, _ | _⟩ | _ <;> rfl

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

/-! ## The complete reader of an argument list -/

private theorem typedHeadEq (pt : Point) (s : Site) (w : TyW) :
    L3.FullArguments.typed (inScope es sc) pt s w = L3.FullArguments.typed sc pt s w := by
  simp only [L3.FullArguments.typed, shapeTyEq]

private theorem forwardsEq (gi : Nat) (g : Generic) :
    L3.forwards (inScope es sc) gi g = L3.forwards sc gi g := by
  simp only [L3.forwards, scDecl, bindersEq]

private theorem namedHeadEq (pt : Point) (s : Site) (q : Modules.Path) (n : Nat) (rest : TyW) :
    L3.FullArguments.named (inScope es sc) pt s q n rest =
      L3.FullArguments.named sc pt s q n rest := by
  simp only [L3.FullArguments.named, groupTargetEq, typedHeadEq, introductionOfEq, forwardsEq,
    scopeOfEq]
  cases groupTarget sc pt s q with
  | none => rfl
  | some target =>
    cases target with
    | iface => rfl
    | binding r b =>
      simp only []
      split
      · cases scopeOf sc r b <;> rfl
      · rfl

private theorem callableEq (pt : Point) (s : Site) (q : Modules.Path) (n a : Nat) (rest : TyW) :
    L3.FullArguments.callable (inScope es sc) pt s q n a rest =
      L3.FullArguments.callable sc pt s q n a rest := by
  simp only [L3.FullArguments.callable, fnArgTargetEq, takesArgumentsEq, scopeOfEq]
  split
  · cases fnArgTarget sc q pt s with
    | error => rfl
    | ok target =>
      cases target with
      | member r b j =>
        simp only []
        split
        · cases scopeOf sc r b <;> rfl
        · rfl
      | _ => rfl
  · rfl

private theorem decodeEq (pt : Point) (s : Site) :
    L3.FullArguments.decode (inScope es sc) pt s = L3.FullArguments.decode sc pt s := by
  funext w
  unfold L3.FullArguments.decode
  simp only [constEq, callableEq, namedHeadEq, typedHeadEq]

private theorem readItemsEq (t : L3.FullArguments.Table) (pt : Point) (s : Site) (n : Nat) :
    L3.FullArguments.items t (inScope es sc) pt s n = L3.FullArguments.items t sc pt s n := by
  induction n with
  | zero => funext ws; rfl
  | succ n ih =>
    funext ws
    simp only [L3.FullArguments.items, decodeEq, ih]

private theorem readListEq (t : L3.FullArguments.Table) (pt : Point) (s : Site) (ws : List TyW) :
    L3.FullArguments.readList t (inScope es sc) pt s ws =
      L3.FullArguments.readList t sc pt s ws := by
  simp only [L3.FullArguments.readList, readItemsEq]

private theorem destinationEq (q : Modules.Path) :
    L3.FullArguments.destination (inScope es sc) q =
      (L3.FullArguments.destination sc q).map (inScope es) := by
  simp only [L3.FullArguments.destination, groupTargetEq, scDecl, scopeOfEq]
  cases groupTarget sc none (sc.d.sitesAt 0 0 sc.d.site).argument q with
  | none => rfl
  | some target => cases target <;> rfl

private theorem bodyEq (t : L3.FullArguments.Table) :
    L3.FullArguments.body t (inScope es sc) = L3.FullArguments.body t sc := by
  simp only [L3.FullArguments.body, scDecl, destinationEq, readListEq]
  cases sc.d.bindsTo with
  | none => rfl
  | some x =>
    obtain ⟨target, args⟩ := x
    simp only []
    cases L3.FullArguments.destination sc target <;> rfl

private theorem attemptEq (t : L3.FullArguments.Table) :
    L3.FullArguments.attempt (inScope es sc) t = L3.FullArguments.attempt sc t := by
  funext k
  have same : k.scope (inScope es sc) = inScope es (k.scope sc) := rfl
  simp only [L3.FullArguments.attempt, same, bodyEq]

private theorem advanceEq (t : L3.FullArguments.Table) (a : L3.FullArguments.Answer) :
    L3.FullArguments.advance (inScope es sc) t a = L3.FullArguments.advance sc t a := by
  simp only [L3.FullArguments.advance, attemptEq]

private theorem settleEq (root : L3.FullArguments.Table → L3.FullArguments.Answer) (n : Nat)
    (t : L3.FullArguments.Table) :
    L3.FullArguments.settle (inScope es sc) root n t = L3.FullArguments.settle sc root n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [L3.FullArguments.settle, advanceEq, ih]

theorem readFullEq (pt : Point) (s : Site) (ws : List TyW) :
    L3.FullArguments.read (inScope es sc) pt s ws = L3.FullArguments.read sc pt s ws := by
  simp only [L3.FullArguments.read, L3.FullArguments.run, scProgram, bindingBoundEq, readListEq,
    advanceEq, settleEq]

private theorem referentItemsEq (pt : Point) (s : Site) (w : TyW) :
    L3.referentItems (inScope es sc) pt s w = L3.referentItems sc pt s w := by
  unfold L3.referentItems
  simp only [lookupEq]

private theorem readTyEq (pt : Point) (site : Site) (t : TyW) (shape : Ty) :
    readTy (inScope es sc) pt site t shape = readTy sc pt site t shape := by
  induction t generalizing shape with
  | nil => cases shape <;> simp only [readTy, referentItemsEq, readFullEq]
  | cons tok rest ih =>
    cases tok <;> cases shape <;> simp only [readTy, referentItemsEq, readFullEq, ih]

theorem tyEq (pt : Point) (site : Site) (t : TyW) :
    elabTy (inScope es sc) pt site t = elabTy sc pt site t := by
  simp only [elabTy, shapeTyEq, readTyEq]

private theorem formTyEq (pt : Point) (site : Site) (t : TyW) :
    formTy (inScope es sc) pt site t = formTy sc pt site t := by
  simp only [formTy, tyEq, shapeTyEq]

private theorem writtenFnsEq (pt : Point) (site : Site) (ts : List TyW) :
    writtenFns (inScope es sc) pt site ts = writtenFns sc pt site ts := by
  simp only [writtenFns, readFullEq]

private theorem applicationEq (b : DeclView) :
    bindingApplication (inScope es sc) b = bindingApplication sc b := by
  simp only [bindingApplication, readFullEq]

theorem tyOrUnitEq (pt : Point) (t : TyW) :
    elabTy! (inScope es sc) pt t = elabTy! sc pt t := by
  simp only [elabTy!, tyEq]

theorem declaredTyEq (t : TyW) : declaredTy (inScope es sc) t = declaredTy sc t := by
  simp only [declaredTy, tyEq]

theorem paramsEq (gs : List Generic) :
    expandParams (inScope es sc) gs = expandParams sc gs := by
  simp only [expandParams, headsEq, List.map_map]
  refine List.map_congr_left fun h _ => ?_
  rcases h with _ | ⟨_, _ | ⟨src, w⟩⟩ | _ <;>
    simp only [Function.comp_apply, headIn, tyOrUnitEq]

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
    exact declaredTyEq es (NameScope.of sc.pr sc.l3 sc.p m f d) d.constTy

theorem forwardedEq (i : Nat) (g : Generic) :
    forwardedArgs (inScope es sc) i g = forwardedArgs sc i g := by
  simp only [forwardedArgs, scDecl, bindersEq]

private theorem itemAtEq (n : Nat)
    (hB : ∀ r b, bindingArgsAt n (inScope es sc) r b = bindingArgsAt n sc r b)
    (pt : Point) (site : Site) (t : TyW) :
    expandItemAt n (inScope es sc) pt site t = expandItemAt n sc pt site t := by
  unfold expandItemAt
  simp only [constEq, fnArgTargetEq, groupTargetEq, hB, introductionOfEq, forwardedEq, tyEq]

/-- At one bound on the bindings followed, a written list and the
resolution of its function arguments agree in a scope once that scope's
binding lists do. -/
private theorem layerEq (n : Nat)
    (hB : ∀ r b, bindingArgsAt n (inScope es sc) r b = bindingArgsAt n sc r b) :
    (∀ pt site xs, expandArgsAt n (inScope es sc) pt site xs = expandArgsAt n sc pt site xs) ∧
    ∀ pt site fuel xs,
      resolveFnsAt n (inScope es sc) pt site fuel xs = resolveFnsAt n sc pt site fuel xs := by
  have hA : ∀ pt site xs, expandArgsAt n (inScope es sc) pt site xs = expandArgsAt n sc pt site xs := by
    intro pt site xs
    simp only [expandArgsAt, itemAtEq es sc n hB]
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

/-- A binding's list at every bound on the bindings followed, in every
scope: its entries are read in its own scope, one bound lower. -/
private theorem bindingAtEq (n : Nat) : ∀ (s : NameScope) (r : DeclRef) (b : DeclView),
    bindingArgsAt n (inScope es s) r b = bindingArgsAt n s r b := by
  induction n with
  | zero => exact fun s r b => by simp only [bindingArgsAt]
  | succ d ih =>
    intro s r b
    simp only [bindingArgsAt, scopeOfEq, scProgram, bindingBoundEq, bindingItemsEq]
    cases scopeOf s r b with
    | none => rfl
    | some bs =>
      simp only [Option.map_some, applicationEq, (layerEq es bs d (ih bs)).1, (layerEq es bs d (ih bs)).2]

/-- FN-3's expansion at every bound on the bindings followed, in every scope. -/
private theorem expansionAtEq (n : Nat) (s : NameScope) :
    (∀ pt site xs, expandArgsAt n (inScope es s) pt site xs = expandArgsAt n s pt site xs) ∧
    ∀ pt site fuel xs,
      resolveFnsAt n (inScope es s) pt site fuel xs = resolveFnsAt n s pt site fuel xs :=
  layerEq es s n (bindingAtEq es n s)

private theorem expandedEq (pt : Point) (site : Site) (xs : List TyW) :
    expandArgs (inScope es sc) pt site xs = expandArgs sc pt site xs := by
  simp only [expandArgs, scProgram, bindingBoundEq, (expansionAtEq es (L3.FullArguments.bound sc.p + 1) sc).1]

private theorem itemKindsEq (pt : Point) (site : Site) (w : TyW) :
    itemKinds (inScope es sc) pt site w = itemKinds sc pt site w := by
  funext e
  cases e <;> simp only [itemKinds, shapeTyEq]

private theorem kindsEq (pt : Point) (site : Site) (xs : List TyW) :
    argumentKinds (inScope es sc) pt site xs = argumentKinds sc pt site xs := by
  simp only [argumentKinds, scProgram, bindingBoundEq, itemKindsEq,
    itemAtEq es sc (L3.FullArguments.bound sc.p + 1) (bindingAtEq es _ sc)]

private theorem judgedEq (pt : Point) (site : Site) (xs : List TyW) :
    judgedArgs (inScope es sc) pt site xs = judgedArgs sc pt site xs := by
  have each : judgedItem (inScope es sc) pt site = judgedItem sc pt site := by
    funext w
    simp only [judgedItem, expandedEq, shapeTyEq]
  simp only [judgedArgs, expandedEq, each]

private theorem mismatchEq (pt : Point) (site : Site) (xs : List TyW) (ks : List L3.Kind) :
    kindMismatch (inScope es sc) pt site xs ks = kindMismatch sc pt site xs ks := by
  simp only [kindMismatch, kindsEq]

private theorem resolvedEq (pt : Point) (site : Site) (items : List TyW) :
    resolveFns (inScope es sc) pt site items = resolveFns sc pt site items := by
  obtain ⟨expand, resolve⟩ := expansionAtEq es (L3.FullArguments.bound sc.p + 1) sc
  simp only [resolveFns, scProgram, bindingBoundEq, expand, resolve]

theorem elaborateEq (d : DeclView) : elaborate (inScope es sc) d = elaborate sc d := by
  simp only [elaborate, tyOrUnitEq, declaredTyEq, boundsEq, headKinds]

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

private theorem formEq (pt : Point) (site : Site) (t : TyW) :
    (inContext es cx).form pt site t = cx.form pt site t := by
  simp only [TCtx.form, cxScope, formTyEq]

private theorem baseEq (found : Found) : baseTy (inContext es cx) found = baseTy cx found := by
  unfold baseTy
  simp only [cxScope, constParamEq, localEq, namedConstEq]

private theorem stepsEq (pt : Point) (pl : PlaceW) :
    typedSteps (inContext es cx) pt pl = typedSteps cx pt pl := by
  have each : indexMT (inContext es cx) pt = indexMT cx pt := by
    funext i
    cases i <;> simp only [indexMT, cxScope, lookupEq, baseEq]
  simp only [typedSteps, each]

private theorem placeEq (pt : Point) (pl : PlaceW) (writing : Bool) :
    placeTy (inContext es cx) pt pl writing = placeTy cx pt pl writing := by
  simp only [placeTy, offsetMisses, cxScope, lookupEq, baseEq, stepsEq, cxInv, noteEq,
    scModule, ↓boolBranch]

private theorem atomEq (pt : Point) (a : AtomW) :
    atomTy (inContext es cx) pt a = atomTy cx pt a := by
  cases a <;> simp only [atomTy, elabEq, cxBounds, placeEq, cxInv, ↓boolBranch]

private theorem resolveEq (pt : Point) (c : CallW) :
    resolveCallee (inContext es cx) pt c = resolveCallee cx pt c := by
  simp only [resolveCallee, typeCallee, cxScope, lookupEq, scDecl, scProgram, stdEq, declSourceEq, scL3, ↓boolBranch]

private theorem paramEq : paramMT (inScope es sc) = paramMT sc := by
  funext x
  simp only [paramMT, declaredTyEq]

private theorem writtenArgsEq (pt : Point) (site : Site) (ts : List TyW) :
    writtenCallArgs (inContext es cx) pt site ts = writtenCallArgs cx pt site ts := by
  simp only [writtenCallArgs, cxScope, expandedEq, writtenFnsEq]

private theorem boundFaultsEq (site : Site) (ps : List XParam) (xs : List XArg) :
    boundFaults (inContext es cx) site ps xs = boundFaults cx site ps xs := by
  simp only [boundFaults, cxInv, cxBounds, ↓boolBranch]

private theorem writtenBoundsEq (pt : Point) (site : Site) (ps : List XParam) (items : List TyW) :
    writtenBoundFaults (inContext es cx) pt site ps items = writtenBoundFaults cx pt site ps items := by
  simp only [writtenBoundFaults, cxScope, judgedEq, boundFaultsEq]

private theorem sourceSigEq (m : ModId) (f : FileId) (d : DeclView) (σ : List Ty) (ρ : List CArg) (φ : List FnTy) :
    sourceSig (inContext es cx) m f d σ ρ φ = sourceSig cx m f d σ ρ φ := by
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
  simp only [Prelude.inferredArgs, atomEq, checkOperandsEq]

private theorem callArgsEq (pt : Point) (c : CallW) (n : String) (ps : List XParam) :
    Prelude.callArgs (inContext es cx) pt c n ps = Prelude.callArgs cx pt c n ps := by
  simp only [Prelude.callArgs, Prelude.writtenArgs, inferredEq, boundFaultsEq, cxScope, mismatchEq,
    writtenBoundsEq, expandedEq, writtenFnsEq, checkOperandsEq]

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
      Option.map_map, Function.comp_def, typeHeaderEq, scDecl]
  | _ => rfl

theorem nominalHeaderEq (id : DeclId) :
    L3.nominalHeader (inScope es sc) id = L3.nominalHeader sc id := by
  simp only [L3.nominalHeader, constructionHeaderEq]

private theorem constructedEq (pt : Point) (c : CallW) (id : DeclId) (v : Option String) :
    constructedTy (inContext es cx) pt c id v = constructedTy cx pt c id v := by
  simp only [constructedTy, cxInv, expandedEq, kindsEq, cxScope, constructionHeaderEq, noteEq,
    writtenFnsEq, checkOperandsEq, checkArgsEq]

private theorem constructEq (pt : Point) (c : CallW) (id : DeclId) (v : Option String) :
    constructionTy (inContext es cx) pt c id v = constructionTy cx pt c id v := by
  simp only [constructionTy, constructedEq, cxInv]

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
  simp only [callTy, resolveEq, constructEq, cxScope, scDecl, scL3, memberEq, checkArgsEq,
    formalEq, scPr, scProgram, ofEq, paramsEq, writtenBoundsEq, sourceSigEq, expandedEq,
    kindsEq, mismatchEq, writtenFnsEq, checkOperandsEq, callArgsEq, operandsEq, cxInv, cxBounds]

private theorem exprEq (pt : Point) (e : ExprW) :
    exprTy (inContext es cx) pt e = exprTy cx pt e := by
  cases e <;> simp only [exprTy, atomEq, cxInv, cxBounds, callEq]

private theorem binderEq (pt : Point) (xs : List String) (c : CallW) :
    binderListTy (inContext es cx) pt xs c = binderListTy cx pt xs c := by
  simp only [binderListTy, callEq]

private theorem rootGivenEq (pt : Point) (p : PlaceW) (borrowed : Bool) :
    rootGiven (inScope es sc) pt p borrowed = rootGiven sc pt p borrowed := by
  simp only [rootGiven, lookupEq]

private theorem exprGivenEq (pt : Point) (selected : Bool) (e : ExprW) :
    exprGiven (inContext es cx) pt selected e = exprGiven cx pt selected e := by
  rcases e with (_ | p | p | p) | _ | _ <;> simp only [exprGiven, crossed, cxScope, rootGivenEq, placeEq]

private theorem rebindsEq (i : Nat) (s : StmtW) : rebinds (inContext es cx) i s = rebinds cx i s := by
  unfold rebinds
  simp only [exprGivenEq, cxScope, rootGivenEq, scDecl]

private theorem barriersEq : bodyBarriers (inContext es cx) = bodyBarriers cx := by
  simp only [bodyBarriers, cxScope, scDecl, rebindsEq]

private theorem setConditionsEq (pt : Point) (target : PlaceW) (pl : PlaceTy) (live : Bool) :
    setConditions (inContext es cx) pt target pl live = setConditions cx pt target pl live := by
  have root : writableRooted (inContext es cx) pt target pl = writableRooted cx pt target pl := by
    obtain ⟨mt, root⟩ := pl
    cases root <;> simp only [writableRooted, cxScope, scDecl, rootGivenEq, barriersEq]
  unfold setConditions
  rw [root]

private theorem writesEq : judgeWrites (inContext es cx) = judgeWrites cx := by
  have through : writtenThrough (inContext es cx) = writtenThrough cx := by
    funext w
    simp only [writtenThrough, cxScope, rootGivenEq, cxLocals]
  have fault : barrierFault (inContext es cx) = barrierFault cx := by
    funext settled w
    simp only [barrierFault, through, cxScope, scDecl]
  simp only [judgeWrites, writeFaults, through, fault, barriersEq]

private theorem assignEq (pt : Point) (pl : PlaceW) (e : ExprW) (live : Bool) :
    assignTy (inContext es cx) pt pl e live = assignTy cx pt pl e live := by
  simp only [assignTy, exprEq, placeEq, setConditionsEq]

private theorem jumpEq (i : Nat) (label : Option String) (site : Site) :
    jumpTy (inContext es cx) i label site = jumpTy cx i label site := by
  simp only [jumpTy, cxScope, lookupEq, scDecl, ↓boolBranch]

private theorem matchEq (i : Nat) (block : List Nat) (e : ExprW) (arms : List ArmW) :
    matchTy (inContext es cx) i block e arms = matchTy cx i block e arms := by
  simp only [matchTy, armNameTy, exprEq, cxInv, cxScope, lookupEq]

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

private theorem headerType8Eq (inv : Inventory) (position : Option String) (root : Nat) (parent : Site)
    (w : TyW) (t : Ty) :
    headerType8Faults (inScope es sc) inv position root parent w t =
      headerType8Faults sc inv position root parent w t := by
  simp only [headerType8Faults, argumentShapes, argsEq, scDecl]

private theorem headerFaultsEq : headerFaults (inContext es cx) = headerFaults cx := by
  simp only [headerFaults, cxScope, scDecl, formEq, cxInv, headerType8Eq]

private theorem exprMTEq (pt : Point) (e : ExprW) : exprMT (inContext es cx) pt e = exprMT cx pt e := by
  simp only [exprMT, exprEq]

private theorem operandFaultsEq (pt : Point) : operandFaults (inContext es cx) pt = operandFaults cx pt := by
  funext e
  cases e <;> simp only [operandFaults, exprMTEq, resolveEq, cxScope, cxInv, cxBounds, expandedEq]

private theorem statementFaultsEq (pt : Point) (s : StmtW) :
    statementFaults (inContext es cx) pt s = statementFaults cx pt s := by
  simp only [statementFaults, exprMTEq, cxScope, cxInv, scDecl, tyEq]

private theorem referencesEq (pt : Point) (s : StmtW) :
    checkReferences (inContext es cx) pt s = checkReferences cx pt s := by
  simp only [checkReferences, statementFaultsEq, operandFaultsEq]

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
private theorem bodyTyEq : bodyTy (inContext es cx) = post (inContext es) (bodyTy cx) := by
  simp only [bodyTy, cxScope, scDecl]
  refine bodyMap es cx _ _ ?_
  rintro ⟨i, ⟨block, kind, site⟩⟩ ⟨c, pending⟩
  simp only [inLoop, referencesEq]
  refine sameBind fun _ => ?_
  cases kind
  case give e =>
    simp only [exprEq, cxLocals]
    refine sameBind fun m => ?_
    split
    · rename_i path x xpt xsc _
      by_cases absent : (c.locals.lookup (x, xpt, .block xsc)).isNone = true
      · simp only [absent, ↓reduceIte]
        cases m <;> rfl
      · simp only [absent, ↓reduceIte, Bool.false_eq_true]
        rfl
    · rfl
  all_goals
    simp only [exprEq, cxScope, lookupEq, localEq, cxLocals, binderEq, destrEq,
      assignEq, callEq, atomEq, jumpEq, matchEq, ↓boolBranch]
  all_goals
    repeat' first | rfl | apply sameBind; intro a | split

theorem typeDeclEq (inv : Inventory) :
    typeDeclState (inScope es sc) inv =
      ((typeDeclState sc inv).1, inContext es (typeDeclState sc inv).2) := by
  simp only [typeDeclState, declTy, ctxEq, headerFaultsEq, bodyTyEq, bindPost, writesEq]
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
  simp only [intermediateQuestions, exchangeOperand, atomEq, exprEq, resolveEq, callEq, cxInv, cxScope, scL3,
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

theorem nominalPlacementQuestionsEq (σ : List Ty) (ρ : List CArg) (φ : List FnTy) :
    nominalPlacementQuestions (inScope es sc) σ ρ φ = nominalPlacementQuestions sc σ ρ φ := by
  simp only [nominalPlacementQuestions, scDecl, tyOrUnitEq, rawExchangesEq, introducedExchangesEq]

theorem functionQuestionsAt (inv : Inventory) (args : Option (List Ty × List CArg × List FnTy)) :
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
  have resolved : calleeOf (inScope es sc) (some i) c = calleeOf sc (some i) c :=
    congrArg (fun x : TM (Option CalleeIs) => (Id.run (x.run {})).1)
      (resolveEq (es := es) (cx := { sc, inv := ⟨[]⟩, bounds := [] }) (some i) c)
  simp only [calleeView, resolved, bindersEq, memberAppEq, scL3, functionView, resolvedEq, ↓boolBranch]

private theorem writtenPartsEq (nt : Nat) :
    writtenParts (inScope es sc) nt = writtenParts sc nt := by
  funext root typed item
  simp only [writtenParts, formTyEq, scDecl]

theorem typedDeclEq (pr : Modules.Params) (l3 : L3Params) (inv : Inventory)
    (m : ModId) (f : FileId) (d : DeclView) :
    typedDecl pr l3 inv (withEntries p es) m f d = typedDecl pr l3 inv p m f d := by
  simp only [typedDecl, ofEq, writtenPartsEq, typeDeclEq, calleeEq, valuesEq]

end Kernel.EntryChange
