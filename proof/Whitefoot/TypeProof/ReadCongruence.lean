import Whitefoot.Chapter6
import Whitefoot.Modules.Statements

/-!
# What name resolution reads of a program

Graph data decides selection and naming permissions. A lookup in record
`f` of module `m` reads that record, the records of `m` that the record
sees, the declarations of the interface record of each module an alias of
`f` names, and for a qualified path those of its prefix module. The lemmas
take agreement on exactly those reads, so both a change of entries and a
restriction of the record store use them.
-/

namespace Kernel.EntryChange
open Modules (Program FileId ModId DirId Binding reach openGraph formFailure Walk walkLoop walk
  Site depFailure registeredIn rowsFailure moduleRecords stdClose inventory visibleDecls Domain
  lookupIn aliasHome aliasTarget aliasDecl prefixModule aliasModule registeredOr resolveName
  resolvePath DeclRef DeclView walkFuel)

/-- Data needed by the walk and the row checks, independent of record views. -/
structure SameGraphData (q p : Program) : Prop where
  host : q.host = p.host
  std : q.stdRoot = p.stdRoot
  main : q.main = p.main
  atDir : ∀ d, (q.graphs.lookup d).map (fun g => (g.bindings, g.rows)) =
    (p.graphs.lookup d).map (fun g => (g.bindings, g.rows))
  fuel : walkFuel q = walkFuel p

/-- Expose the Boolean before rewriting its inputs, so the rewrite
does not have to transport the decision procedure of the `if`. -/
theorem boolBranch {α : Type} (b : Bool) (x y : α) :
    (if b then x else y) = (match b with | true => x | false => y) := by
  cases b <;> rfl

theorem flatMap_agree {α β : Type} {xs : List α} {f g : α → List β}
    (agree : ∀ a ∈ xs, f a = g a) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, agree x List.mem_cons_self,
      ih (fun a ha => agree a (List.mem_cons_of_mem _ ha))]

theorem filterMap_agree {α β : Type} {xs : List α} {f g : α → Option β}
    (agree : ∀ a ∈ xs, f a = g a) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons, List.filterMap_cons, agree x List.mem_cons_self,
      ih (fun a ha => agree a (List.mem_cons_of_mem _ ha))]

theorem append_agree {α : Type} {a b c d : List α} (h1 : a = c) (h2 : b = d) : a ++ b = c ++ d := by
  rw [h1, h2]

theorem find?_agree {α : Type} {xs : List α} {f g : α → Bool}
    (agree : ∀ a ∈ xs, f a = g a) : xs.find? f = xs.find? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.find?_cons, List.find?_cons, agree x List.mem_cons_self,
      ih (fun a ha => agree a (List.mem_cons_of_mem _ ha))]

theorem take_next {α : Type} {xs : List α} {c : Nat} {v : α} (get : xs[c]? = some v) :
    xs.take (c + 1) = xs.take c ++ [v] := by
  induction xs generalizing c with
  | nil => simp at get
  | cons x xs ih =>
    cases c with
    | zero => simp [show x = v by simpa using get]
    | succ c =>
      rw [List.getElem?_cons_succ] at get
      rw [List.take_succ_cons, List.take_succ_cons, ih get, List.cons_append]

/-- What a record of module `m` sees of its own module: the record, and
every record of `m` unless it is an interface record, which sees only
itself. -/
structure Sees (q p : Program) (m : ModId) (f : FileId) : Prop where
  record : q.view f = p.view f
  own : (Modules.isInterface f && !p.isBundleModule m) = false →
    ∀ g ∈ p.recordsOf m, q.view g = p.view g

/-- What a lookup in record `f` of module `m` reads at module level before
its path: its own module as the record sees it and the interface
declarations of each other module that an alias of the record names and
may name. -/
structure RecordReads (q p : Program) (m : ModId) (f : FileId) : Prop where
  graph : SameGraphData q p
  sees : Sees q p m f
  aliases : ∀ a ∈ (p.view f).aliases, ∀ n slot, aliasHome p m a = some (n, slot) →
    p.mayName m n = true → (n == m) = false →
    (q.view n.interfaceFile).decls = (p.view n.interfaceFile).decls

/-- What a qualified path reads beyond its record: the interface
declarations of the other module that its prefix names, when the record
may name it. -/
def PathReads (q p : Program) (m : ModId) (f : FileId) (path : Modules.Path) : Prop :=
  ∀ n, prefixModule p m f path.root path.comps.dropLast = .module n →
    p.mayName m n = true → (n == m) = false →
    (q.view n.interfaceFile).decls = (p.view n.interfaceFile).decls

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

/-! ## Packages, rows and naming permissions -/

theorem boundPackageEq (d : DirId) (n : String) : q.boundPackage d n = p.boundPackage d n := by
  simp only [Program.boundPackage, h.bindings, h.reachEq]

theorem rootPackageEq (d : DirId) (r : Modules.Root) : q.rootPackage d r = p.rootPackage d r := by
  cases r <;> simp only [Program.rootPackage, h.boundPackageEq, h.std]

theorem recordRootEq (m : ModId) (r : Modules.Root) : q.recordRoot m r = p.recordRoot m r := by
  cases r <;> simp only [Program.recordRoot, h.bundleModuleEq, h.boundPackageEq, h.rootPackageEq]

theorem registeredEq (d : DirId) : q.registered d = p.registered d := by
  simp only [Program.registered, h.main, h.ownRootEq, registeredIn, h.rows]

theorem depsEq (m : ModId) : q.deps m = p.deps m := by
  simp only [Program.deps, h.bundleModuleEq, h.registeredEq, h.std, h.rows, Program.pathModule,
    h.rootPackageEq]

theorem mayNameEq (m n : ModId) : q.mayName m n = p.mayName m n := by
  simp only [Program.mayName, h.depsEq]

theorem aliasHomeEq (m : ModId) (a : Modules.AliasView) : aliasHome q m a = aliasHome p m a := by
  simp only [aliasHome, h.recordRootEq, Program.isRegistered, h.registeredEq, ↓boolBranch]

/-! ## Records -/

theorem prefixEq {f : FileId} (hf : q.view f = p.view f) (m : ModId) (r : Modules.Root)
    (cs : List String) : prefixModule q m f r cs = prefixModule p m f r cs := by
  simp only [prefixModule, aliasModule, hf, h.aliasHomeEq, Program.mayName, h.depsEq,
    h.recordRootEq, registeredOr, Program.isRegistered, h.registeredEq, ↓boolBranch]

/-- The modules a record names by an alias or a qualified path. -/
theorem recordModulesEq {f : FileId} (hf : q.view f = p.view f) (m : ModId) :
    Modules.recordModules q m f = Modules.recordModules p m f := by
  simp only [Modules.recordModules, hf, h.aliasHomeEq, h.prefixEq hf]

theorem bundleSeedsEq {rs : List FileId} (hv : ∀ g ∈ rs, q.view g = p.view g) :
    Modules.bundleSeeds q rs = Modules.bundleSeeds p rs := by
  unfold Modules.bundleSeeds
  rw [h.ownRootEq, h.std, flatMap_agree fun g hg => h.recordModulesEq (hv g hg) ⟨p.ownRoot, []⟩]

theorem moduleDeclsEq {m : ModId} (hv : ∀ g ∈ p.recordsOf m, q.view g = p.view g) :
    moduleDecls q m = moduleDecls p m := by
  unfold moduleDecls
  rw [h.recordsOfEq]
  exact flatMap_agree fun g hg => by rw [hv g hg]

theorem inventoryEq {m : ModId} (hv : ∀ g ∈ p.recordsOf m, q.view g = p.view g) :
    inventory q m = inventory p m := by
  simp only [inventory, h.moduleDeclsEq hv, h.bundleModuleEq]

theorem visibleEq {m : ModId} {f : FileId} (s : Sees q p m f) :
    visibleDecls q m f = visibleDecls p m f := by
  unfold visibleDecls
  rw [h.bundleModuleEq]
  cases hc : (Modules.isInterface f && !p.isBundleModule m)
  · simp only [Bool.false_eq_true, ↓reduceIte, h.inventoryEq (s.own hc)]
  · simp only [↓reduceIte, s.record]

theorem lookupInEq {m n : ModId} {f : FileId} (own : (n == m) = true → Sees q p m f)
    (other : (n == m) = false → (q.view n.interfaceFile).decls = (p.view n.interfaceFile).decls)
    (s : String) (dom : Domain) : lookupIn q m f n s dom = lookupIn p m f n s dom := by
  simp only [lookupIn]
  cases hb : (n == m)
  · simp only [Bool.false_eq_true, ↓reduceIte, other hb]
  · simp only [↓reduceIte, h.visibleEq (own hb)]

theorem aliasDeclEq {m n : ModId} {f : FileId} (own : (n == m) = true → Sees q p m f)
    (other : (n == m) = false → (q.view n.interfaceFile).decls = (p.view n.interfaceFile).decls)
    (s : String) (doms : List Domain) : aliasDecl q m f n s doms = aliasDecl p m f n s doms := by
  simp only [aliasDecl, h.lookupInEq own other]

theorem declSourceEq {n : ModId} (hv : ∀ g ∈ p.recordsOf n, q.view g = p.view g)
    (name : String) (d : DeclView) :
    declSource q (.decl n name) d = declSource p (.decl n name) d := by
  simp only [declSource, h.recordsOfEq]
  rw [find?_agree fun g hg => by rw [hv g hg]]

end SameGraphData

/-! ## Lookups -/

namespace RecordReads

variable {p q : Program} {m : ModId} {f : FileId} (r : RecordReads q p m f)
include r

theorem aliasTargetEq {a : Modules.AliasView} (ha : a ∈ (p.view f).aliases) :
    aliasTarget q m f a = aliasTarget p m f a := by
  unfold aliasTarget
  rw [r.graph.aliasHomeEq, r.graph.recordRootEq]
  cases hh : aliasHome p m a with
  | none => rfl
  | some x =>
    obtain ⟨n, slot⟩ := x
    simp only [r.graph.mayNameEq]
    cases hn : p.mayName m n
    · simp only [Bool.not_false, ↓reduceIte]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        r.graph.aliasDeclEq (fun _ => r.sees) (r.aliases a ha n slot hh hn)]

theorem resolveNameEq (pr : Modules.Params) (dom : Domain) (s : String) :
    resolveName pr q m f dom s = resolveName pr p m f dom s := by
  unfold resolveName
  rw [r.sees.record]
  cases hf : (p.view f).aliases.find? (·.name == s) with
  | some a => simp only [r.aliasTargetEq (List.mem_of_find?_eq_some hf)]
  | none => simp only [r.graph.visibleEq r.sees]

theorem resolvePathEq {path : Modules.Path} (hp : PathReads q p m f path)
    (pr : Modules.Params) (dom : Domain) :
    resolvePath pr q m f dom path = resolvePath pr p m f dom path := by
  unfold resolvePath
  cases hroot : (path.root == Modules.Root.here)
  · simp only [Bool.false_eq_true, ↓reduceIte, r.graph.prefixEq r.sees.record]
    cases hx : prefixModule p m f path.root path.comps.dropLast with
    | module n =>
      simp only [r.graph.mayNameEq]
      cases hn : p.mayName m n
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte, r.graph.lookupInEq (fun _ => r.sees) (hp n hx hn)]
    | unbound _ => rfl
    | unregistered _ => rfl
  · cases path.single? <;> simp only [↓reduceIte, Option.bind_none, Option.bind_some, r.resolveNameEq]

theorem mod5PathEq {path : Modules.Path} (hp : PathReads q p m f path) (dom : Domain) (site : Site) :
    Modules.mod5Path q m f dom path site = Modules.mod5Path p m f dom path site := by
  unfold Modules.mod5Path
  rw [r.graph.std, r.graph.prefixEq r.sees.record]
  cases hx : prefixModule p m f path.root path.comps.dropLast with
  | module n =>
    simp only [r.graph.mayNameEq]
    cases hn : p.mayName m n
    · simp only [Bool.not_false, ↓reduceIte]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        r.graph.lookupInEq (fun _ => r.sees) (hp n hx hn)]
  | unbound _ => rfl
  | unregistered _ => rfl

end RecordReads

/-- A path written alone reads nothing beyond its record. -/
theorem pathReadsHere {q p : Program} {m : ModId} {f : FileId} {path : Modules.Path}
    (h : path.root = Modules.Root.here) : PathReads q p m f path := by
  intro n hx
  rw [h] at hx
  simp [prefixModule] at hx

/-! ## Name scopes -/

/-- A scope read in another program. -/
def reading (q : Program) (sc : NameScope) : NameScope := { sc with p := q }

section
variable (q : Program) (sc : NameScope)

theorem readingP : (reading q sc).p = q := rfl
theorem readingPr : (reading q sc).pr = sc.pr := rfl
theorem readingL3 : (reading q sc).l3 = sc.l3 := rfl
theorem readingM : (reading q sc).m = sc.m := rfl
theorem readingF : (reading q sc).f = sc.f := rfl
theorem readingD : (reading q sc).d = sc.d := rfl
theorem readingLocals : (reading q sc).locals = sc.locals := rfl

end

namespace RecordReads

variable {q : Program}

theorem moduleCandidatesEq (sc : NameScope) (r : RecordReads q sc.p sc.m sc.f)
    (dom : NameDomain) (s : String) :
    moduleCandidates (reading q sc) dom s = moduleCandidates sc dom s := by
  simp only [moduleCandidates, readingPr, readingL3, readingP, readingM, readingF,
    r.resolveNameEq]

theorem candidatesEq (sc : NameScope) (r : RecordReads q sc.p sc.m sc.f) (u : NameUse) :
    (reading q sc).candidates u = sc.candidates u := by
  simp only [NameScope.candidates, readingLocals, readingD, moduleCandidatesEq sc r]

theorem qualifiedMissEq (sc : NameScope) (r : RecordReads q sc.p sc.m sc.f) {u : NameUse}
    (hp : PathReads q sc.p sc.m sc.f u.path) :
    qualifiedMiss (reading q sc) u = qualifiedMiss sc u := by
  simp only [qualifiedMiss, readingP, readingPr, readingL3, readingM, readingF, r.graph.std,
    r.mod5PathEq hp, r.resolvePathEq hp, ↓boolBranch]

theorem lookupEq (sc : NameScope) (r : RecordReads q sc.p sc.m sc.f) {u : NameUse}
    (hp : PathReads q sc.p sc.m sc.f u.path) :
    lookup (reading q sc) u = lookup sc u := by
  simp only [lookup, readingLocals, readingD, readingP, readingPr, readingL3, readingM, readingF,
    r.resolvePathEq hp, candidatesEq sc r, moduleCandidatesEq sc r, qualifiedMissEq sc r hp,
    ↓boolBranch]

end RecordReads

end Kernel.EntryChange
