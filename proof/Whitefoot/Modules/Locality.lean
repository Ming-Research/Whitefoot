import Whitefoot.TypeProof.EntryCongruence
import Whitefoot.TypeProof.ModuleLookups

/-!
# What chapter 5's judgments of a module read (part L13)

`Agree q p m` lists what the judgments of chapter 5 on module `m` read of a
program: the module's records and their views, its row, the packages its
paths can start in, and the interface records of the modules it may name.
Two programs that agree give every judgment the same rejections. A module
verdict's scope, the standard library's part of a program and a change of
entries each give that agreement.
-/

namespace Kernel.Modules

open EntryChange (SameGraphData boolBranch flatMap_agree find?_agree)

structure Agree (q p : Program) (m : ModId) : Prop where
  std : q.stdRoot = p.stdRoot
  bundle : q.isBundleModule m = p.isBundleModule m
  records : q.recordsOf m = p.recordsOf m
  views : ∀ f ∈ p.recordsOf m, q.view f = p.view f
  face : q.view m.interfaceFile = p.view m.interfaceFile
  deps : q.deps m = p.deps m
  root : ∀ r, q.recordRoot m r = p.recordRoot m r
  registered : ∀ r d, p.recordRoot m r = some d → q.registered d = p.registered d
  bindings : (q.graphAt m.pkg).bindings = (p.graphAt m.pkg).bindings
  others : ∀ n ∈ p.deps m, q.view n.interfaceFile = p.view n.interfaceFile

theorem mem_indexed {α : Type} {xs : List α} {x : Nat × α} (h : x ∈ indexed xs) : x.2 ∈ xs :=
  (List.of_mem_zip (a := x.1) (b := x.2) h).2

theorem filterMap_agree {α β : Type} {xs : List α} {f g : α → Option β}
    (agree : ∀ a ∈ xs, f a = g a) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons, List.filterMap_cons, agree x List.mem_cons_self,
      ih (fun a ha => agree a (List.mem_cons_of_mem _ ha))]

/-- A located alias starts in the package its path's root names. -/
theorem home_root {p : Program} {m n : ModId} {al : AliasView} {slot : AliasSlot}
    (h : aliasHome p m al = some (n, slot)) : p.recordRoot m al.path.root = some n.pkg := by
  unfold aliasHome at h
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  rw [hd]
  dsimp only at h
  split at h
  · have h := Option.some.inj h
    cases h
    rfl
  split at h
  · have h := Option.some.inj h
    cases h
    rfl
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · have h := Option.some.inj h
    cases h
    rfl
  · cases h

theorem module_root {p : Program} {m x : ModId} {f : FileId} {n : String}
    (h : aliasModule p m f n = some x) : ∃ r, p.recordRoot m r = some x.pkg := by
  unfold aliasModule at h
  obtain ⟨al, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨y, slot⟩, hh, h⟩ := Option.bind_eq_some_iff.mp h
  cases slot with
  | module =>
    dsimp only at h
    split at h
    · cases h
      exact ⟨_, home_root hh⟩
    · cases h
  | item | variant => cases h

namespace Agree

variable {q p : Program} {m : ModId} (a : Agree q p m)
include a

theorem regAt {r : Root} {d : DirId} (h : p.recordRoot m r = some d) (cs : List String) :
    q.isRegistered ⟨d, cs⟩ = p.isRegistered ⟨d, cs⟩ := by
  simp only [Program.isRegistered, a.registered r d h]

theorem mayNameEq (n : ModId) : q.mayName m n = p.mayName m n := by
  simp only [Program.mayName, a.deps]

theorem aliasHomeEq (al : AliasView) : aliasHome q m al = aliasHome p m al := by
  unfold aliasHome
  rw [a.root]
  cases h : p.recordRoot m al.path.root with
  | none => rfl
  | some d => simp only [Option.bind_eq_bind, Option.bind_some, a.regAt h, ↓boolBranch]

theorem aliasModuleEq {f : FileId} (hf : q.view f = p.view f) (n : String) :
    aliasModule q m f n = aliasModule p m f n := by
  simp only [aliasModule, hf, a.aliasHomeEq, a.mayNameEq, ↓boolBranch]

theorem prefixEq {f : FileId} (hf : q.view f = p.view f) (r : Root) (cs : List String) :
    prefixModule q m f r cs = prefixModule p m f r cs := by
  cases r with
  | here => rfl
  | pkg | std =>
    simp only [prefixModule, a.root]
    split
    next d h => simp only [registeredOr, a.regAt h, ↓boolBranch]
    next => rfl
  | ident n =>
    simp only [prefixModule, a.aliasModuleEq hf, a.root]
    cases h : aliasModule p m f n with
    | some x =>
      obtain ⟨r, hr⟩ := module_root h
      simp only [registeredOr, a.regAt hr, ↓boolBranch]
    | none =>
      cases hr : p.recordRoot m (.ident n) with
      | some d => simp only [registeredOr, a.regAt hr, ↓boolBranch]
      | none => rfl

/-! ## Declarations -/

theorem inventoryEq : inventory q m = inventory p m := by
  have all : moduleDecls q m = moduleDecls p m := by
    unfold moduleDecls
    rw [a.records]
    exact flatMap_agree fun g hg => by rw [a.views g hg]
  simp only [inventory, all, a.bundle]

theorem visibleEq {f : FileId} (hf : q.view f = p.view f) : visibleDecls q m f = visibleDecls p m f := by
  simp only [visibleDecls, a.bundle, a.inventoryEq, hf]

theorem other {n : ModId} (hn : p.mayName m n = true) (ne : (n == m) = false) :
    q.view n.interfaceFile = p.view n.interfaceFile := by
  simp only [Program.mayName, ne, Bool.false_or] at hn
  exact a.others n (List.contains_iff_mem.mp hn)

theorem lookupInEq {f : FileId} (hf : q.view f = p.view f) {n : ModId} (hn : p.mayName m n = true)
    (s : String) (dom : Domain) : lookupIn q m f n s dom = lookupIn p m f n s dom := by
  simp only [lookupIn]
  cases hb : n == m
  · simp only [Bool.false_eq_true, ↓reduceIte, a.other hn hb]
  · simp only [↓reduceIte, a.visibleEq hf]

theorem aliasTargetEq {f : FileId} (hf : q.view f = p.view f) (al : AliasView) :
    aliasTarget q m f al = aliasTarget p m f al := by
  unfold aliasTarget
  rw [a.aliasHomeEq, a.root]
  cases hh : aliasHome p m al with
  | none => rfl
  | some x =>
    obtain ⟨n, slot⟩ := x
    simp only [a.mayNameEq]
    cases hn : p.mayName m n
    · simp only [Bool.not_false, ↓reduceIte]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, aliasDecl, a.lookupInEq hf hn]

theorem resolveNameEq {f : FileId} (hf : q.view f = p.view f) (pr : Params) (dom : Domain) (s : String) :
    resolveName pr q m f dom s = resolveName pr p m f dom s := by
  simp only [resolveName, hf, a.aliasTargetEq hf, a.visibleEq hf]

theorem resolvePathEq {f : FileId} (hf : q.view f = p.view f) (pr : Params) (dom : Domain) (path : Path) :
    resolvePath pr q m f dom path = resolvePath pr p m f dom path := by
  unfold resolvePath
  cases path.root == Root.here
  · simp only [Bool.false_eq_true, ↓reduceIte, a.prefixEq hf]
    cases prefixModule p m f path.root path.comps.dropLast with
    | module n =>
      simp only [a.mayNameEq]
      cases hn : p.mayName m n
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte, a.lookupInEq hf hn]
    | unbound _ => rfl
    | unregistered _ => rfl
  · cases path.single? <;> simp only [↓reduceIte, Option.bind_none, Option.bind_some, a.resolveNameEq hf]

theorem mod5PathEq {f : FileId} (hf : q.view f = p.view f) (dom : Domain) (path : Path) (site : Site) :
    mod5Path q m f dom path site = mod5Path p m f dom path site := by
  unfold mod5Path
  rw [a.std, a.prefixEq hf]
  cases prefixModule p m f path.root path.comps.dropLast with
  | module n =>
    simp only [a.mayNameEq]
    cases hn : p.mayName m n
    · simp only [Bool.not_false, ↓reduceIte]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, a.lookupInEq hf hn]
  | unbound _ => rfl
  | unregistered _ => rfl

/-! ## Fields and uses -/

theorem publishedEq {n : ModId} (hn : (p.deps m).contains n = true) (s : String) :
    q.publishedFields n s = p.publishedFields n s := by
  simp only [Program.publishedFields, a.others n (List.contains_iff_mem.mp hn)]

theorem mod5UseEq {f : FileId} (hf : q.view f = p.view f) (u : Use) : mod5Use q m f u = mod5Use p m f u := by
  unfold mod5Use
  cases u.kind with
  | path dom path => exact a.mod5PathEq hf dom path u.site
  | field owner name =>
    cases owner with
    | prel _ => rfl
    | decl n s =>
      simp only [mod5Field, a.deps]
      cases hn : (p.deps m).contains n
      · simp only [Bool.not_false, ↓reduceIte]
      · simp only [a.publishedEq hn]
  | construct owner named =>
    cases owner with
    | prel _ => rfl
    | decl n s =>
      simp only [mod5Fields, a.deps]
      cases hn : (p.deps m).contains n
      · simp only [Bool.not_false, ↓reduceIte]
      · simp only [a.publishedEq hn]
  | destructure owner named rest =>
    cases owner with
    | prel _ => rfl
    | decl n s =>
      simp only [mod5Fields, a.deps]
      cases hn : (p.deps m).contains n
      · simp only [Bool.not_false, ↓reduceIte]
      · simp only [a.publishedEq hn]

theorem clientTargetEq (t : Target) : clientTarget q m t = clientTarget p m t := by
  cases t with
  | decl r d => cases r <;> simp only [clientTarget, a.deps]
  | variant r d n => cases r <;> simp only [clientTarget, a.deps]
  | _ => rfl

theorem clientFieldEq (owner : DeclRef) (name : String) :
    clientField q m owner name = clientField p m owner name := by
  cases owner with
  | prel _ => rfl
  | decl n s =>
    simp only [clientField, Program.declOf, a.deps]
    cases hm : n == m
    · cases hn : (p.deps m).contains n
      · simp only [Bool.or_self, Bool.false_and]
      · simp only [Bool.false_eq_true, ↓reduceIte, a.others n (List.contains_iff_mem.mp hn)]
    · simp only [↓reduceIte, a.inventoryEq]

theorem clientUseEq {f : FileId} (hf : q.view f = p.view f) (pr : Params) (u : Use) :
    clientUse pr q m f u = clientUse pr p m f u := by
  unfold clientUse
  cases u.kind with
  | path dom path =>
    have same : clientTarget q m = clientTarget p m := funext a.clientTargetEq
    simp only [a.resolvePathEq hf, same]
  | field owner name => exact a.clientFieldEq owner name
  | _ => rfl

/-! ## The judgments -/

theorem heapItemsEq : heapItems q m = heapItems p m := by
  unfold heapItems
  rw [a.records]
  exact flatMap_agree fun rf h => by rw [a.views _ (mem_indexed h)]

theorem prog4BundleEq : prog4Bundle q m = prog4Bundle p m := by
  simp only [prog4Bundle, a.bundle, a.heapItemsEq]

theorem prog4ModulesEq : prog4Modules q m = prog4Modules p m := by
  simp only [prog4Modules, a.bundle, a.heapItemsEq]

theorem mod12Eq : mod12 q m = mod12 p m := by
  unfold mod12
  rw [a.records]
  exact flatMap_agree fun f hf => by rw [a.views f hf]

theorem interfaceEq (f : FileId) : q.isInterfaceOf m f = p.isInterfaceOf m f := by
  simp only [Program.isInterfaceOf, a.bundle]

theorem mod6Eq : mod6 q m = mod6 p m := by
  unfold mod6
  rw [a.records]
  exact flatMap_agree fun f hf => by rw [a.views f hf, a.interfaceEq f]

theorem mod7Eq : mod7 q m = mod7 p m := by
  unfold mod7
  rw [a.records]
  exact flatMap_agree fun f hf => by rw [a.views f hf, a.interfaceEq f, a.bundle]

theorem mod3Eq : mod3 q m = mod3 p m := by
  have own (cs : List String) : q.isRegistered ⟨m.pkg, cs⟩ = p.isRegistered ⟨m.pkg, cs⟩ :=
    a.regAt (r := .pkg) rfl cs
  simp only [mod3, a.inventoryEq, own]

theorem mod4Eq (pr : Params) : mod4 pr q m = mod4 pr p m := by
  unfold mod4
  rw [a.records]
  refine flatMap_agree fun f hf => ?_
  have hv := a.views f hf
  have coll (earlier : List AliasView) (al : AliasView) (t : Target) :
      aliasCollision pr q m f earlier al t = aliasCollision pr p m f earlier al t := by
    simp only [aliasCollision, a.aliasTargetEq hv, a.inventoryEq, hv, a.bundle, a.bindings]
  simp only [hv, a.aliasTargetEq hv, coll]

theorem mod5Eq : mod5 q m = mod5 p m := by
  unfold mod5
  rw [a.records]
  refine flatMap_agree fun f hf => ?_
  have hv := a.views f hf
  have uses : mod5Use q m f = mod5Use p m f := funext (a.mod5UseEq hv)
  simp only [hv, a.aliasTargetEq hv, uses]

theorem mod10Eq : mod10StdPrefix q m = mod10StdPrefix p m := by
  unfold mod10StdPrefix
  rw [a.records, a.std]
  congr 1
  exact flatMap_agree fun f hf => by rw [a.views f hf]

theorem mod13Eq (complete : Bool) : mod13 complete q m = mod13 complete p m := by
  unfold mod13
  rw [a.records]
  exact flatMap_agree fun f hf => by rw [a.views f hf]

theorem mod14Eq (pr : Params) : mod14 pr q m = mod14 pr p m := by
  simp only [mod14, a.bundle, a.face, a.clientUseEq a.face]

theorem implEq : q.implRecords m = p.implRecords m := by
  simp only [Program.implRecords, a.records, a.bundle]

theorem impl_view {f : FileId} (hf : f ∈ p.implRecords m) : q.view f = p.view f :=
  a.views f (List.mem_filter.mp hf).1

theorem identityEq {f : FileId} (hf : q.view f = p.view f) (pr : Params) :
    identity pr q m f = identity pr p m f := by
  funext path
  simp only [identity, a.resolvePathEq hf]

theorem mod15Eq (pr : Params) : mod15 pr q m = mod15 pr p m := by
  have defs : ((q.implRecords m).flatMap fun f =>
      ((q.view f).decls.filter fun d => d.kind == .func && d.body).map (f, ·)) =
      (p.implRecords m).flatMap fun f =>
        ((p.view f).decls.filter fun d => d.kind == .func && d.body).map (f, ·) := by
    rw [a.implEq]
    exact flatMap_agree fun f hf => by rw [a.impl_view hf]
  unfold mod15
  simp only [a.bundle, defs, a.face]
  congr 1
  refine flatMap_agree fun dcl _ => ?_
  split
  · rfl
  next first more found =>
    have mem : first ∈ (p.implRecords m).flatMap fun f =>
        ((p.view f).decls.filter fun d => d.kind == .func && d.body).map (f, ·) :=
      (List.mem_filter.mp (found ▸ List.mem_cons_self)).1
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp mem
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
    simp only [a.identityEq a.face, a.identityEq (a.impl_view hf)]

theorem prog5Eq (pr : Params) : prog5 pr q m = prog5 pr p m := by
  simp only [prog5, Program.heapFree, a.bundle, a.heapItemsEq, a.records]
  congr 1
  exact flatMap_agree fun f hf => by rw [a.views f hf]

/-- Every judgment of chapter 5 gives the same rejections, in one order. -/
theorem chapter5 (pr : Params) : ∀ j ∈ chapter5Judgments pr, j.judge q m = j.judge p m := by
  intro j hj
  simp only [chapter5Judgments, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a.prog4BundleEq
  · exact a.prog4ModulesEq
  · exact a.mod12Eq
  · exact a.mod6Eq
  · exact a.mod7Eq
  · exact a.mod3Eq
  · exact a.mod4Eq pr
  · exact a.mod5Eq
  · exact a.mod10Eq
  · exact a.mod13Eq false
  · exact a.mod13Eq true
  · exact a.mod14Eq pr
  · exact a.mod15Eq pr
  · exact a.prog5Eq pr

end Agree

/-! ## Agreement from one graph -/

/-- Programs of one graph agree on a module where they agree on its
records and on the interface of each module it may name. -/
theorem Agree.ofGraph {q p : Program} {m : ModId} (g : SameGraphData q p)
    (own : ∀ f ∈ p.recordsOf m, q.view f = p.view f)
    (named : ∀ n ∈ namedScope p m, q.view n.interfaceFile = p.view n.interfaceFile) : Agree q p m where
  std := g.std
  bundle := g.bundleModuleEq m
  records := g.recordsOfEq m
  views := own
  face := named m List.mem_cons_self
  deps := g.depsEq m
  root := g.recordRootEq m
  registered := fun _ d _ => g.registeredEq d
  bindings := g.bindings m.pkg
  others := fun n hn => named n (List.mem_cons_of_mem _ hn)

theorem Agree.ofView {scope : Program → ModId → List ModId} {q p : Program} {m : ModId}
    (named : ∀ n ∈ namedScope p m, n ∈ scope p m)
    (h : ScopeView.of scope q m = ScopeView.of scope p m) : Agree q p m := by
  have g : SameGraphData q p := L3.ModuleInput.sameGraphOf (congrArg ScopeView.host h)
    (congrArg ScopeView.stdRoot h) (congrArg ScopeView.main h) (congrArg ScopeView.graphs h)
  have records : (p.recordsOf m).map (fun f => (f, p.records.lookup f)) =
      (q.recordsOf m).map (fun f => (f, q.records.lookup f)) := (congrArg ScopeView.records h).symm
  have faces : (scope p m).map (fun n => (n, p.records.lookup n.interfaceFile)) =
      (scope q m).map (fun n => (n, q.records.lookup n.interfaceFile)) :=
    (congrArg ScopeView.interfaces h).symm
  refine .ofGraph g (fun f hf => ?_) fun n hn => ?_
  · simp only [Program.view, L3.ModuleInput.mapPairs records f hf]
  · simp only [Program.view,
      L3.ModuleInput.mapPairs (a := fun n : ModId => p.records.lookup n.interfaceFile)
        (b := fun n : ModId => q.records.lookup n.interfaceFile) faces n (named n hn)]

theorem ch5JudgmentsReadNamedInterfaces : Ch5JudgmentsReadNamedInterfaces := by
  intro pr j hj p p' m h
  rw [(Agree.ofView (fun _ hn => hn) h).chapter5 pr j hj]

/-! ## Verdicts -/

private theorem tagged_perm {js : List ModuleJudgment} {q p : Program} {m : ModId}
    (h : ∀ j ∈ js, List.Perm (j.judge q m) (j.judge p m)) : List.Perm (tagged js q m) (tagged js p m) := by
  induction js with
  | nil => exact .refl _
  | cons j js ih =>
    exact ((h j List.mem_cons_self).map _).append (ih fun k hk => h k (List.mem_cons_of_mem _ hk))

private theorem verdict_agree {pr : Params} {sel : Select} {others : List ModuleJudgment} {q p : Program}
    {m : ModId} (hs : SelectsByContent sel) (a : Agree q p m)
    (ho : ∀ j ∈ others, List.Perm (j.judge q m) (j.judge p m)) :
    moduleVerdict pr sel others q m = moduleVerdict pr sel others p m := by
  refine hs.1 _ _ (tagged_perm fun j hj => ?_)
  rcases List.mem_append.mp hj with hj | hj
  · rw [a.chapter5 pr j hj]
  · exact ho j hj

theorem moduleVerdictReadsOnlyInterfaces : ModuleVerdictReadsOnlyInterfaces := by
  intro pr sel others hs ho p p' m h
  refine verdict_agree hs (Agree.ofView (fun n hn => ?_) h) fun j hj => ho j hj p p' m h
  rcases List.mem_cons.mp hn with rfl | hn
  · exact L3.ModuleInput.reach_seen p' _ _ _ _ List.mem_cons_self
  · exact L3.ModuleInput.deps_reach p' hn

/-! ## The standard library -/

private theorem filter_narrow {α : Type} {P Q : α → Bool} (sub : ∀ x, P x = true → Q x = true) (xs : List α) :
    (xs.filter Q).filter P = xs.filter P := by
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  cases h : P x
  · rfl
  · rw [sub x h]; rfl

private theorem lookup_filter {d : FileId} {P : FileId × RecordView → Bool} (keep : ∀ r, P (d, r) = true)
    (rs : List (FileId × RecordView)) : (rs.filter P).lookup d = rs.lookup d := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨k, r⟩ := r
    by_cases e : d = k
    · subst e
      rw [List.filter_cons_of_pos (keep r)]
      simp
    · have ne : (d == k) = false := by simp [e]
      rw [List.filter_cons]
      split
      · rw [List.lookup_cons, List.lookup_cons, ne]
        exact ih
      · rw [List.lookup_cons, ne]
        exact ih

private theorem library_module {p : Program} {m : ModId} (hm : m.pkg = p.stdRoot) (ne : p.stdRoot ≠ p.ownRoot) :
    p.isBundleModule m = false := by
  unfold Program.isBundleModule
  split
  · have : m ≠ ⟨p.ownRoot, []⟩ := fun e => ne (hm ▸ congrArg ModId.pkg e)
    simp [this]
  · rfl

private theorem library_registered {p : Program} (ne : p.stdRoot ≠ p.ownRoot) :
    p.registered p.stdRoot = registeredIn (p.graphAt p.stdRoot) := by
  unfold Program.registered
  split
  · have : (p.stdRoot == p.ownRoot) = false := by simp [ne]
    simp only [this, Bool.false_eq_true, ↓reduceIte]
  · rfl

private theorem library_root {p : Program} (bare : (p.graphAt p.stdRoot).bindings = []) (r : Root) :
    p.rootPackage p.stdRoot r = match r with
      | .pkg | .std => some p.stdRoot
      | _ => none := by
  cases r with
  | ident n => simp only [Program.rootPackage, Program.boundPackage, bare, List.find?_nil]
  | _ => rfl

private theorem library_agree {q p : Program} {m : ModId} (hm : m.pkg = p.stdRoot)
    (np : p.stdRoot ≠ p.ownRoot) (nq : q.stdRoot ≠ q.ownRoot)
    (bare : (p.graphAt p.stdRoot).bindings = []) (h : stdPart q = stdPart p) : Agree q p m := by
  obtain ⟨dir, path⟩ := m
  cases (show dir = p.stdRoot from hm)
  have std : q.stdRoot = p.stdRoot := congrArg StdPart.root h
  have graph : q.graphAt p.stdRoot = p.graphAt p.stdRoot := by
    have g : q.graphs.lookup q.stdRoot = p.graphs.lookup p.stdRoot := congrArg StdPart.graph h
    rw [std] at g
    simp only [Program.graphAt, g]
  have files : (q.host.files.filter fun f => p.stdRoot.isPrefixOf f.1) =
      p.host.files.filter fun f => p.stdRoot.isPrefixOf f.1 := by
    have f : (q.host.files.filter fun f => q.stdRoot.isPrefixOf f.1) = _ := congrArg StdPart.files h
    rw [std] at f
    exact f
  have records : (q.records.filter fun r => p.stdRoot.isPrefixOf r.1.1) =
      p.records.filter fun r => p.stdRoot.isPrefixOf r.1.1 := by
    have f : (q.records.filter fun r => q.stdRoot.isPrefixOf r.1.1) = _ := congrArg StdPart.records h
    rw [std] at f
    exact f
  have below (cs : List String) : p.stdRoot.isPrefixOf (p.stdRoot ++ cs) = true :=
    List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)
  have view (cs : List String) (n : String) : q.view (p.stdRoot ++ cs, n) = p.view (p.stdRoot ++ cs, n) := by
    unfold Program.view
    rw [← lookup_filter (P := fun r => p.stdRoot.isPrefixOf r.1.1) (fun _ => below cs) q.records,
      records, lookup_filter (fun _ => below cs)]
  have bp : p.isBundleModule ⟨p.stdRoot, path⟩ = false := library_module rfl np
  have bq : q.isBundleModule ⟨p.stdRoot, path⟩ = false := library_module std.symm nq
  have here (fs : List FileId) : fs.filter (·.1 == p.stdRoot ++ path) =
      (fs.filter fun f => p.stdRoot.isPrefixOf f.1).filter (·.1 == p.stdRoot ++ path) :=
    (filter_narrow (fun f e => by rw [beq_iff_eq.mp e]; exact below path) fs).symm
  have own : q.recordsOf ⟨p.stdRoot, path⟩ = p.recordsOf ⟨p.stdRoot, path⟩ := by
    unfold Program.recordsOf
    rw [bp, bq]
    simp only [Bool.false_eq_true, ↓reduceIte, ModId.dir, here q.host.files, here p.host.files, files]
  have root : ∀ r, q.rootPackage p.stdRoot r = p.rootPackage p.stdRoot r := by
    intro r
    rw [library_root bare]
    have k := library_root (p := q) (by rw [std, graph]; exact bare) r
    rw [std] at k
    exact k
  have start : ∀ r, q.recordRoot ⟨p.stdRoot, path⟩ r = p.recordRoot ⟨p.stdRoot, path⟩ r := by
    intro r
    cases r with
    | ident n =>
      simp only [Program.recordRoot, bp, bq, Bool.false_eq_true, ↓reduceIte]
      exact root (.ident n)
    | pkg => exact root .pkg
    | std => exact root .std
    | here => exact root .here
  have deps : q.deps ⟨p.stdRoot, path⟩ = p.deps ⟨p.stdRoot, path⟩ := by
    simp only [Program.deps, bp, bq, Bool.false_eq_true, ↓reduceIte, graph, Program.pathModule, root]
  refine ⟨std, bq.trans bp.symm, own, ?_, view path _, deps, start, ?_, by rw [graph], ?_⟩
  · intro f hf
    simp only [Program.recordsOf, bp, Bool.false_eq_true, ↓reduceIte] at hf
    rcases List.mem_append.mp hf with hf | hf
    · split at hf
      · cases List.mem_singleton.mp hf
        exact view path _
      · cases hf
    · obtain ⟨n, _, rfl⟩ := List.mem_map.mp hf
      exact view path n
  · intro r d hr
    have at_ : d = p.stdRoot := by
      have k : p.rootPackage p.stdRoot r = some d := by
        cases r with
        | ident n =>
          simp only [Program.recordRoot, bp, Bool.false_eq_true, ↓reduceIte] at hr
          exact hr
        | _ => exact hr
      rw [library_root bare] at k
      cases r <;> first | exact (Option.some.inj k).symm | cases k
    subst at_
    have k := library_registered nq
    rw [std, graph] at k
    rw [k, library_registered np]
  · intro n hn
    obtain ⟨_, _, _, a, _, found⟩ := Selection.listed_dep bp hn
    have k : ∃ cs, n = ⟨p.stdRoot, cs⟩ := by
      unfold Program.pathModule at found
      rw [library_root bare] at found
      cases hr : a.1.root <;> rw [hr] at found
      · exact ⟨_, (Option.some.inj found).symm⟩
      · exact ⟨_, (Option.some.inj found).symm⟩
      · cases found
      · cases found
    obtain ⟨cs, rfl⟩ := k
    exact view cs _

theorem stdVerdictIndependentOfProgram : StdVerdictIndependentOfProgram := by
  intro pr sel others hs ho p p' m hm np nq bare h
  have std : p'.stdRoot = p.stdRoot := (congrArg StdPart.root h).symm
  exact (verdict_agree hs (library_agree hm np nq bare h.symm) fun j hj =>
    (ho j hj p p' m hm np nq h).symm).symm

end Kernel.Modules
