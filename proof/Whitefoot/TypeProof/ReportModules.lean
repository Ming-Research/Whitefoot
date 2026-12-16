import Whitefoot.TypeProof.EntryCongruence
import Whitefoot.TypeProof.Instances

/-! # Modules and names after erasing a program's typing results

Erasure keeps the declarations and their order. In a bundle it can drop
standard library paths that only a call record supplied. Every remaining
path and its dependencies were selected before erasure. -/

namespace Kernel.ReportModules

open Modules (BoundUnit ModId FileId RecordView DeclView AliasView AliasResult Domain)

variable {q : Modules.Program} {m : ModId}

private theorem lookupRecord (rs : List (FileId × RecordView)) (f : FileId) :
    (rs.map fun (k, r) => (k, r.untyped)).lookup f = (rs.lookup f).map RecordView.untyped := by
  induction rs with
  | nil => rfl
  | cons pair rs ih =>
    obtain ⟨k, r⟩ := pair
    cases h : f == k <;> simp [List.lookup, h, ih]

private theorem view (p : Modules.Program) (f : FileId) :
    p.untyped.view f = (p.view f).untyped := by
  unfold Modules.Program.view Modules.Program.untyped
  rw [lookupRecord]
  cases p.records.lookup f <;> rfl

private theorem paths (p : Modules.Program) (f : FileId) :
    (p.untyped.view f).paths ⊆ (p.view f).paths := by
  rw [view]
  intro a ha
  rcases List.mem_append.mp ha with use | item
  · obtain ⟨u, hu, eq⟩ := List.mem_filterMap.mp use
    exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨u, (List.mem_filter.mp hu).1, eq⟩)
  · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp item
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨j, hj, ?_⟩
    cases j with
    | decl d => exact False.elim (List.not_mem_nil h)
    | aliasItem | heap => exact h

/-! ## Module selection -/

private theorem steps (deps : List String → List (List String)) (ns : List Nat)
    {xs ys : List (List String)} (h : xs ⊆ ys) :
    let step := fun (s : List (List String)) (_ : Nat) => Modules.dedup (s ++ s.flatMap deps)
    ns.foldl step xs ⊆ ns.foldl step ys := by
  induction ns generalizing xs ys with
  | nil => exact h
  | cons n ns ih =>
    apply ih
    intro x hx
    rw [L3.mem_dedup, List.mem_append] at hx ⊢
    rcases hx with old | new
    · exact .inl (h old)
    · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp new
      exact .inr (List.mem_flatMap.mpr ⟨a, h ha, hx⟩)

private theorem closed (p : Modules.Program) {xs ys : List (List String)} (h : xs ⊆ ys) :
    Modules.stdClose p xs ⊆ Modules.stdClose p ys := by
  unfold Modules.stdClose
  intro x hx
  obtain ⟨registered, selected⟩ := List.mem_filter.mp hx
  apply List.mem_filter.mpr
  refine ⟨registered, ?_⟩
  rw [List.contains_iff_mem] at selected ⊢
  exact steps _ _ h selected

private def named (p : Modules.Program) (rs : List FileId) :=
  (rs.flatMap fun f => (p.view f).paths).filterMap fun a =>
    if a.root == .std then Modules.stdModuleOf p a.comps else none

private theorem names (p : Modules.Program) (rs : List FileId) :
    named p.untyped rs ⊆ named p rs := by
  intro a ha
  obtain ⟨path, hp, eq⟩ := List.mem_filterMap.mp ha
  obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hp
  exact List.mem_filterMap.mpr ⟨path, List.mem_flatMap.mpr ⟨f, hf, paths p f hx⟩, eq⟩

private theorem bindOk {α β : Type} {a : Modules.Formed α} {k : α → Modules.Formed β} {b : β}
    (h : (a >>= k) = .ok b) : ∃ x, a = .ok x ∧ k x = .ok b := by
  cases a with
  | ok x => exact ⟨x, rfl, h⟩
  | reject | input => cases h

private theorem bundle {p : Modules.Program} {u : BoundUnit} {fs : List FileId}
    (hm : p.main = .bundle fs) (h : Modules.boundUnit p = .ok u) :
    ∃ rs, Modules.moduleRecords p ⟨[], []⟩ = .ok rs ∧
      u.modules = ⟨[], []⟩ :: (Modules.stdClose p (named p rs)).map (fun c => ⟨p.stdRoot, c⟩) := by
  rw [Modules.boundUnit, hm] at h
  obtain ⟨rs, hr, h⟩ := bindOk h
  obtain ⟨_, _, h⟩ := bindOk h
  obtain ⟨_, _, h⟩ := bindOk h
  cases h
  exact ⟨rs, hr, rfl⟩

private theorem same (p : Modules.Program) : EntryChange.SameGraphData p.untyped p :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩

private theorem formation (p : Modules.Program) (d : Modules.DirId) :
    Modules.graphFormation p.untyped d = Modules.graphFormation p d := by
  simp only [Modules.graphFormation, (same p).walkEq, (same p).rows, (same p).rowsEq]
  <;> rfl

private theorem graph {p : Modules.Program} {d : Modules.DirId} (hm : p.main = .graph d) :
    Modules.boundUnit p.untyped = Modules.boundUnit p := by
  have h := same p
  simp only [Modules.boundUnit, h.main, hm, formation, Modules.registeredIn, h.rows, h.std,
    h.closeEq, Modules.stdFormation, h.moduleRecordsEq, ↓EntryChange.boolBranch]

theorem selected {u : BoundUnit} (bound : Modules.boundUnit q = .ok u) :
    q.untyped.unitModules ⊆ u.modules := by
  intro n hn
  unfold Modules.Program.unitModules at hn
  cases hs : Modules.boundUnit q.untyped with
  | reject | input => rw [hs] at hn; contradiction
  | ok v =>
    rw [hs] at hn
    change n ∈ v.modules at hn
    cases hm : q.main with
    | graph root =>
      rw [graph hm, bound] at hs
      cases hs
      exact hn
    | bundle fs =>
      obtain ⟨rs, hr, hu⟩ := bundle hm bound
      obtain ⟨rs', hr', hv⟩ := bundle (p := q.untyped) hm hs
      rw [(same q).moduleRecordsEq, hr] at hr'
      cases hr'
      rw [hu]
      rw [hv] at hn
      rcases List.mem_cons.mp hn with root | lib
      · exact List.mem_cons.mpr (.inl root)
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp lib
        exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨c, closed q (names q rs) hc, rfl⟩))

/-! ## Declaration lookup and aliases -/

private theorem decls (r : RecordView) : r.untyped.decls = r.decls.map DeclView.untyped := by
  simp only [RecordView.decls, RecordView.untyped, Modules.itemDecls, List.filterMap_map,
    List.map_filterMap]
  congr 1
  funext i
  cases i <;> rfl

private theorem aliases (r : RecordView) : r.untyped.aliases = r.aliases := by
  simp only [RecordView.aliases, RecordView.untyped, List.filterMap_map]
  congr 1
  funext i
  cases i <;> rfl

private theorem locals (r : RecordView) : r.untyped.locals = r.locals := by
  let get := fun (d : DeclView) =>
    d.localDecls.filterMap fun l => if l.sort == .result then none else l.domain.map (l.name, ·)
  change r.untyped.decls.flatMap get = r.decls.flatMap get
  rw [decls, List.flatMap_map]
  rfl

private theorem records (p : Modules.Program) (n : ModId) : p.untyped.recordsOf n = p.recordsOf n := rfl

private theorem inventory (p : Modules.Program) (n : ModId) :
    Modules.inventory p.untyped n = (Modules.inventory p n).map (fun x => (x.1, x.2.untyped)) := by
  let erase := fun x : FileId × DeclView => (x.1, x.2.untyped)
  have all : ((p.untyped.recordsOf n).flatMap fun f => (p.untyped.view f).decls.map (f, ·)) =
      ((p.recordsOf n).flatMap fun f => (p.view f).decls.map (f, ·)).map erase := by
    simp only [records, view, decls, List.map_flatMap, List.map_map, Function.comp_def, erase]
  unfold Modules.inventory
  simp only [all, List.filter_map, List.any_map, Function.comp_def, erase, DeclView.untyped]
  <;> rfl

private theorem visible (p : Modules.Program) (n : ModId) (f : FileId) :
    Modules.visibleDecls p.untyped n f = (Modules.visibleDecls p n f).map DeclView.untyped := by
  unfold Modules.visibleDecls
  change (if Modules.isInterface f && !p.isBundleModule n then _ else _) = _
  split <;> simp only [view, decls, inventory, List.map_map, Function.comp_def]

private theorem lookup (p : Modules.Program) (n : ModId) (f : FileId) (dst : ModId)
    (name : String) (dom : Domain) :
    Modules.lookupIn p.untyped n f dst name dom =
      (Modules.lookupIn p n f dst name dom).map DeclView.untyped := by
  unfold Modules.lookupIn
  split <;> simp only [view, decls, visible, List.find?_map] <;> rfl

private theorem aliasDecl (p : Modules.Program) (n : ModId) (f : FileId) (dst : ModId)
    (name : String) (ds : List Domain) :
    Modules.aliasDecl p.untyped n f dst name ds =
      (Modules.aliasDecl p n f dst name ds).map DeclView.untyped := by
  unfold Modules.aliasDecl
  have eq : (ds.filterMap fun dom => Modules.lookupIn p.untyped n f dst name dom) =
      (ds.filterMap fun dom => Modules.lookupIn p n f dst name dom).map DeclView.untyped := by
    simp only [lookup, List.map_filterMap]
  rw [eq, List.find?_map]
  <;> rfl

private def eraseTarget : Modules.Target → Modules.Target
  | .decl ref d => .decl ref d.untyped
  | .variant ref d name => .variant ref d.untyped name
  | t => t

private def eraseAlias : AliasResult → AliasResult
  | .target t => .target (eraseTarget t)
  | .fails s => .fails s
  | .notNameable n => .notNameable n

private theorem domains (t : Modules.Target) : (eraseTarget t).domains = t.domains := by
  cases t <;> rfl

private theorem target (p : Modules.Program) (n : ModId) (f : FileId) (a : AliasView) :
    Modules.aliasTarget p.untyped n f a = eraseAlias (Modules.aliasTarget p n f a) := by
  simp only [Modules.aliasTarget, aliasDecl,
    show ∀ d x, p.untyped.rootPackage d x = p.rootPackage d x from fun _ _ => rfl,
    show ∀ b, p.untyped.mayName n b = p.mayName n b from fun _ => rfl,
    show ∀ b, p.untyped.isRegistered b = p.isRegistered b from fun _ => rfl]
  split
  · rfl
  · rename_i d _
    let name := a.path.comps.getLast?.getD ""
    let outer : ModId := ⟨d, a.path.comps.dropLast⟩
    let parent : ModId := ⟨d, a.path.comps.dropLast.dropLast⟩
    split
    · rfl
    split
    · cases Modules.aliasDecl p n f outer name [.callable, .value] <;>
        simp only [Option.map_some, Option.map_none, DeclView.untyped] <;>
        repeat' first | rfl | split
    split
    · cases Modules.aliasDecl p n f outer name [.typeName] <;>
        simp only [Option.map_some, Option.map_none] <;>
        repeat' first | rfl | split
    · cases Modules.aliasDecl p n f parent (a.path.comps.dropLast.getLast?.getD "") [.typeName] <;>
        simp only [Option.map_some, Option.map_none, DeclView.untyped] <;>
        repeat' first | rfl | split

private theorem collision (pr : Modules.Params) (p : Modules.Program) (n : ModId) (f : FileId)
    (earlier : List AliasView) (a : AliasView) (t : Modules.Target) :
    Modules.aliasCollision pr p.untyped n f earlier a (eraseTarget t) =
      Modules.aliasCollision pr p n f earlier a t := by
  let repeats (q : Modules.Program) (b : AliasView) :=
    b.name == a.name &&
      match Modules.aliasTarget q n f b with
      | .target t' => Modules.overlaps t.domains t'.domains
      | _ => true
  have old : repeats p.untyped = repeats p := by
    funext b
    unfold repeats
    rw [target]
    cases Modules.aliasTarget p n f b <;> simp only [eraseAlias, domains]
  simp only [Modules.aliasCollision, domains, inventory, List.any_map, view, locals,
    Function.comp_def, DeclView.untyped]
  change (if earlier.any (repeats p.untyped) then _ else _) =
    (if earlier.any (repeats p) then _ else _)
  rw [old]
  <;> rfl

theorem mod4 (pr : Modules.Params) (clean : Modules.mod4 pr q m = []) :
    Modules.mod4 pr q.untyped m = [] := by
  simp only [Modules.mod4, records, view, aliases, List.flatMap_eq_nil_iff,
    List.filterMap_eq_nil_iff] at clean ⊢
  intro f hf ia hi
  specialize clean f hf ia hi
  rw [target]
  cases eq : Modules.aliasTarget q m f ia.2 <;>
    simp only [eq, eraseAlias, collision] at clean ⊢ <;> assumption

private theorem aliasModule (p : Modules.Program) (n : ModId) (f : FileId) (name : String) :
    Modules.aliasModule p.untyped n f name = Modules.aliasModule p n f name := by
  simp only [Modules.aliasModule, view, aliases, target]
  split
  · rfl
  · rename_i a _
    cases Modules.aliasTarget p n f a with
    | target t => cases t <;> rfl
    | _ => rfl

private theorem prefixEq (p : Modules.Program) (n : ModId) (f : FileId) (a : Modules.Path) :
    Modules.prefixModule p.untyped n f a.root a.comps.dropLast =
      Modules.prefixModule p n f a.root a.comps.dropLast := by
  cases a with
  | mk root cs =>
    cases root <;> simp only [Modules.prefixModule, aliasModule] <;> rfl

private theorem path (p : Modules.Program) (n : ModId) (f : FileId) (dom : Domain) (a : Modules.Path)
    (s : Modules.Site) : Modules.mod5Path p.untyped n f dom a s = Modules.mod5Path p n f dom a s := by
  simp only [Modules.mod5Path, prefixEq, lookup, show p.untyped.stdRoot = p.stdRoot from rfl,
    show ∀ b, p.untyped.mayName n b = p.mayName n b from fun _ => rfl]
  split
  · rfl
  split
  · rfl
  · rfl
  · rename_i dst _
    cases Modules.lookupIn p n f dst (a.comps.getLast?.getD "") dom <;> rfl

theorem mod5 (clean : Modules.mod5 q m = []) : Modules.mod5 q.untyped m = [] := by
  simp only [Modules.mod5, records, view, aliases, List.flatMap_eq_nil_iff,
    List.append_eq_nil_iff, List.filterMap_eq_nil_iff] at clean ⊢
  intro f hf
  obtain ⟨ha, hu⟩ := clean f hf
  constructor
  · intro a h
    specialize ha a h
    rw [target]
    cases eq : Modules.aliasTarget q m f a <;> simp only [eq, eraseAlias] at ha ⊢ <;> assumption
  · intro u h
    obtain ⟨mem, keep⟩ := List.mem_filter.mp h
    specialize hu u mem
    unfold Modules.mod5Use at hu ⊢
    cases eq : u.kind <;> simp [eq, Modules.UseKind.path?, path] at keep hu ⊢
    exact hu

theorem mod10 (clean : Modules.mod10StdPrefix q m = []) : Modules.mod10StdPrefix q.untyped m = [] := by
  unfold Modules.mod10StdPrefix at clean ⊢
  change (if m.pkg != q.stdRoot then _ else _) = _
  split
  · rfl
  rename_i lib
  rw [if_neg lib] at clean
  simp only [records, List.flatMap_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at clean ⊢
  intro f hf a ha
  exact clean f hf a (paths q f ha)

theorem checkedPaths (access : Modules.mod5 q m = []) (prefixes : Modules.mod10StdPrefix q m = []) :
    ∀ f ∈ q.recordsOf m, ∀ u ∈ (q.view f).uses, ∀ dom a, u.kind = .path dom a →
      Modules.mod5Path q m f dom a u.site = none ∧ (a.root = .std → m.pkg ≠ q.stdRoot) := by
  intro f hf u hu dom a ha
  have ok := List.filterMap_eq_nil_iff.mp
    (List.append_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp access f hf)).2 u hu
  refine ⟨by simpa only [Modules.mod5Use, ha] using ok, ?_⟩
  intro std lib
  have present : a ∈ (q.view f).paths := List.mem_append_left _
    (List.mem_filterMap.mpr ⟨u, hu, by rw [ha]; rfl⟩)
  simp only [Modules.mod10StdPrefix, lib, show (q.stdRoot != q.stdRoot) = false by simp, Bool.false_eq_true, ↓reduceIte,
    List.flatMap_eq_nil_iff, List.map_eq_nil_iff] at prefixes
  have bad : a ∈ (q.view f).paths.filter (·.root == .std) :=
    List.mem_filter.mpr ⟨present, by rw [std]; rfl⟩
  rw [prefixes f hf] at bad
  contradiction

end Kernel.ReportModules
