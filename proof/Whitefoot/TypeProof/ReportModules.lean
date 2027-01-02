module

public import Whitefoot.Modules.Selection
public import Whitefoot.TypeProof.EntryCongruence

/-! # Modules and names after erasing a program's typing results

Erasure keeps the declarations and their order. In a bundle it can drop
standard library paths that only a call record supplied. Every remaining
path and its dependencies were selected before erasure. -/

@[expose] public section


namespace Kernel.ReportModules

open Modules (BoundUnit ModId FileId RecordView DeclView AliasView AliasResult Domain)

variable {q : Modules.Program} {m : ModId}

theorem lookupRecord (rs : List (FileId × RecordView)) (f : FileId) :
    (rs.map fun (k, r) => (k, r.untyped)).lookup f = (rs.lookup f).map RecordView.untyped := by
  induction rs with
  | nil => rfl
  | cons pair rs ih =>
    obtain ⟨k, r⟩ := pair
    cases h : f == k <;> simp [List.lookup, h, ih]

theorem view (p : Modules.Program) (f : FileId) :
    p.untyped.view f = (p.view f).untyped := by
  unfold Modules.Program.view Modules.Program.untyped
  rw [lookupRecord]
  cases p.records.lookup f <;> rfl

theorem decls (r : RecordView) : r.untyped.decls = r.decls.map DeclView.untyped := by
  simp only [RecordView.decls, RecordView.untyped, Modules.itemDecls, List.filterMap_map,
    List.map_filterMap]
  congr 1
  funext i
  cases i <;> rfl

theorem aliases (r : RecordView) : r.untyped.aliases = r.aliases := by
  simp only [RecordView.aliases, RecordView.untyped, List.filterMap_map]
  congr 1
  funext i
  cases i <;> rfl

/-! ## Module selection -/

/-- Only the initial call templates can disappear. The calls, signatures,
bindings and raw arguments written in the declaration remain. -/
private theorem declPaths (d : DeclView) : d.untyped.pathsIn m ⊆ d.pathsIn m := by
  intro a ha
  exact List.mem_append_right _ (show a ∈ d.paths from ha)

private theorem references (r : RecordView) : r.untyped.references m ⊆ r.references m := by
  simp only [RecordView.references, decls]
  intro a ha
  rcases List.mem_append.mp ha with use | item
  · obtain ⟨u, hu, eq⟩ := List.mem_filterMap.mp use
    exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨u, (List.mem_filter.mp hu).1, eq⟩)
  · obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp item
    obtain ⟨src, hsrc, rfl⟩ := List.mem_map.mp hd
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨src, hsrc, declPaths (m := m) src h⟩)

private theorem home (p : Modules.Program) (n : ModId) (a : AliasView) :
    Modules.aliasHome p.untyped n a = Modules.aliasHome p n a := rfl

private theorem aliasModule (p : Modules.Program) (n : ModId) (f : FileId) (name : String) :
    Modules.aliasModule p.untyped n f name = Modules.aliasModule p n f name := by
  simp only [Modules.aliasModule, view, aliases, home,
    show ∀ b, p.untyped.mayName n b = p.mayName n b from fun _ => rfl]

private theorem prefixEq (p : Modules.Program) (n : ModId) (f : FileId) (a : Modules.Path) :
    Modules.prefixModule p.untyped n f a.root a.comps.dropLast =
      Modules.prefixModule p n f a.root a.comps.dropLast := by
  cases a with
  | mk root cs =>
    cases root <;> simp only [Modules.prefixModule, aliasModule] <;> rfl

private theorem recordModules (p : Modules.Program) (m : ModId) (f : FileId) :
    Modules.recordModules p.untyped m f ⊆ Modules.recordModules p m f := by
  simp only [Modules.recordModules, view, aliases, home, prefixEq]
  intro n hn
  rcases List.mem_append.mp hn with halias | href
  · exact List.mem_append_left _ halias
  · obtain ⟨a, ha, eq⟩ := List.mem_filterMap.mp href
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨a, references (m := m) _ ha, eq⟩)

private theorem names (p : Modules.Program) (rs : List FileId) :
    Modules.bundleSeeds p.untyped rs ⊆ Modules.bundleSeeds p rs := by
  intro a ha
  obtain ⟨n, hn, eq⟩ := List.mem_filterMap.mp ha
  obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp hn
  exact List.mem_filterMap.mpr ⟨n, List.mem_flatMap.mpr ⟨f, hf, recordModules p _ f h⟩, eq⟩

open Modules.Selection (Paths scan bind_ok)

/-- A row selected with fewer requested paths is selected with more,
adding the same dependencies to the requests for earlier rows. -/
private theorem step (r : Modules.Row) {a b : Paths × Paths}
    (h : a.1 ⊆ b.1 ∧ a.2 ⊆ b.2) :
    (Modules.selectRow r a).1 ⊆ (Modules.selectRow r b).1 ∧
    (Modules.selectRow r a).2 ⊆ (Modules.selectRow r b).2 := by
  by_cases ha : (r.path.root == .pkg && a.1.contains r.path.comps) = true
  · have hb : (r.path.root == .pkg && b.1.contains r.path.comps) = true := by
      simp only [Bool.and_eq_true, List.contains_iff_mem] at ha ⊢
      exact ⟨ha.1, h.1 ha.2⟩
    simp only [Modules.selectRow, ha, hb, ↓reduceIte]
    constructor
    · intro x hx
      exact List.mem_append.mpr ((List.mem_append.mp hx).imp_right fun hx => h.1 hx)
    · intro x hx
      exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right fun hx => h.2 hx)
  · unfold Modules.selectRow
    rw [ite_eq_right ha]
    split
    · constructor
      · intro x hx
        exact List.mem_append_right _ (h.1 hx)
      · intro x hx
        exact List.mem_cons_of_mem _ (h.2 hx)
    · exact h

private theorem steps {xs ys : Paths} (h : xs ⊆ ys) (rs : List Modules.Row) :
    (scan rs xs).1 ⊆ (scan rs ys).1 ∧ (scan rs xs).2 ⊆ (scan rs ys).2 := by
  induction rs with
  | nil => exact ⟨h, fun {_} hx => hx⟩
  | cons r rs ih => exact step r (a := scan rs xs) (b := scan rs ys) ih

private theorem bundle {p : Modules.Program} {u : BoundUnit} {fs : List FileId}
    (hm : p.main = .bundle fs) (h : Modules.boundUnit p = .ok u) :
    ∃ rs, Modules.moduleRecords p ⟨p.ownRoot, []⟩ = .ok rs ∧
      u.modules = ⟨p.ownRoot, []⟩ ::
        (Modules.stdClose p (Modules.bundleSeeds p rs)).map (fun c => ⟨p.stdRoot, c⟩) := by
  rw [Modules.boundUnit, hm] at h
  obtain ⟨rs, hr, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h
  exact ⟨rs, hr, rfl⟩

private theorem same (p : Modules.Program) : EntryChange.SameGraphData p.untyped p :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩

theorem formation (p : Modules.Program) (d : Modules.DirId) :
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
      rw [(same q).moduleRecordsEq, (same q).ownRootEq, hr] at hr'
      cases hr'
      rw [hu]
      rw [hv] at hn
      rcases List.mem_cons.mp hn with root | lib
      · exact List.mem_cons.mpr (.inl root)
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp lib
        have closed := (steps (names q rs) (q.graphAt q.stdRoot).rows).2
        exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨c, closed hc, rfl⟩))

/-- Erasure also keeps the selected modules in the reverse direction
when every reference used for selection already occurs in the source. -/
theorem selected_of_references {u v : BoundUnit}
    (bound : Modules.boundUnit q = .ok u) (raw : Modules.boundUnit q.untyped = .ok v)
    (refs : ∀ m, ∀ f ∈ q.recordsOf m, (q.view f).references m ⊆ (q.untyped.view f).references m) :
    u.modules ⊆ v.modules := by
  cases hm : q.main with
  | graph root =>
    rw [graph hm, bound] at raw
    cases raw
    intro n hn
    exact hn
  | bundle fs =>
    obtain ⟨rs, hr, hu⟩ := bundle hm bound
    obtain ⟨rs', hr', hv⟩ := bundle (p := q.untyped) hm raw
    rw [(same q).moduleRecordsEq, (same q).ownRootEq, hr] at hr'
    cases hr'
    let own : ModId := ⟨q.ownRoot, []⟩
    have files : rs = q.recordsOf own := by
      change Modules.moduleRecords q own = .ok rs at hr
      have yes : q.isBundleModule own = true := by simp [Modules.Program.isBundleModule, hm, own]
      simp only [Modules.moduleRecords, yes, ↓reduceIte] at hr
      cases h : q.recordsOf own with
      | nil => rw [h] at hr; cases hr
      | cons f fs => rw [h] at hr; exact (Modules.Formed.ok.inj hr).symm
    have seeds : Modules.bundleSeeds q rs ⊆ Modules.bundleSeeds q.untyped rs := by
      intro a ha
      obtain ⟨n, hn, eq⟩ := List.mem_filterMap.mp ha
      obtain ⟨f, hf, hit⟩ := List.mem_flatMap.mp hn
      refine List.mem_filterMap.mpr ⟨n, List.mem_flatMap.mpr ⟨f, hf, ?_⟩, eq⟩
      have keep := refs own f (files ▸ hf)
      rw [view] at keep
      change n ∈ Modules.recordModules q.untyped own f
      simp only [Modules.recordModules, view, aliases, home, prefixEq]
      rcases List.mem_append.mp hit with halias | path
      · exact List.mem_append_left _ halias
      · obtain ⟨a, ha, found⟩ := List.mem_filterMap.mp path
        exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨a, keep ha, found⟩)
    intro n hn
    rw [hu] at hn
    rw [hv]
    rcases List.mem_cons.mp hn with root | lib
    · exact List.mem_cons.mpr (.inl root)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp lib
      have closed := (steps seeds (q.graphAt q.stdRoot).rows).2
      exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨c, closed hc, rfl⟩))

/-- A graph keeps its bound unit. The bundle proof needs only the root,
since erasure need not retain every standard module in the closure. -/
theorem entryModule {v : BoundUnit} (bound : Modules.boundUnit q.untyped = .ok v)
    (member : m ∈ q.unitModules)
    (root : ∀ files, q.main = .bundle files → m = ⟨q.ownRoot, []⟩) :
    m ∈ q.untyped.unitModules := by
  cases hm : q.main with
  | graph dir =>
    unfold Modules.Program.unitModules
    rw [graph hm]
    exact member
  | bundle files =>
    obtain ⟨_, _, order⟩ := bundle (p := q.untyped) hm bound
    simp only [Modules.Program.unitModules, bound, order]
    exact List.mem_cons.mpr (.inl (root files hm))

/-! ## Declaration lookup and aliases -/

private theorem locals (r : RecordView) : r.untyped.locals = r.locals := by
  let get := fun (d : DeclView) =>
    d.localDecls.filterMap fun l => l.domain.map (l.name, ·)
  change r.untyped.decls.flatMap get = r.decls.flatMap get
  rw [decls, List.flatMap_map]
  rfl

private theorem records (p : Modules.Program) (n : ModId) : p.untyped.recordsOf n = p.recordsOf n := rfl

theorem inventory (p : Modules.Program) (n : ModId) :
    Modules.inventory p.untyped n = (Modules.inventory p n).map (fun x => (x.1, x.2.untyped)) := by
  let erase := fun x : FileId × DeclView => (x.1, x.2.untyped)
  have all : ((p.untyped.recordsOf n).flatMap fun f => (p.untyped.view f).decls.map (f, ·)) =
      ((p.recordsOf n).flatMap fun f => (p.view f).decls.map (f, ·)).map erase := by
    simp only [records, view, decls, List.map_flatMap, List.map_map, Function.comp_def, erase]
  unfold Modules.inventory moduleDecls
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

def eraseTarget : Modules.Target → Modules.Target
  | .decl ref d => .decl ref d.untyped
  | .variant ref d name => .variant ref d.untyped name
  | t => t

def eraseAlias : AliasResult → AliasResult
  | .target t => .target (eraseTarget t)
  | .fails s => .fails s
  | .notNameable n => .notNameable n

private theorem domains (t : Modules.Target) : (eraseTarget t).domains = t.domains := by
  cases t <;> rfl

theorem target (p : Modules.Program) (n : ModId) (f : FileId) (a : AliasView) :
    Modules.aliasTarget p.untyped n f a = eraseAlias (Modules.aliasTarget p n f a) := by
  simp only [Modules.aliasTarget, home, aliasDecl,
    show ∀ b, p.untyped.recordRoot n b = p.recordRoot n b from fun _ => rfl,
    show ∀ b, p.untyped.mayName n b = p.mayName n b from fun _ => rfl]
  split
  · split <;> rfl
  · rename_i dst slot _
    split
    · rfl
    let name := a.path.comps.getLast?.getD ""
    cases slot with
    | «module» => rfl
    | item =>
      dsimp only
      split
      · cases Modules.aliasDecl p n f dst name [.callable, .value] <;>
          simp only [Option.map_some, Option.map_none, DeclView.untyped] <;>
          repeat' first | rfl | split
      · cases Modules.aliasDecl p n f dst name [.typeName] <;> rfl
    | variant =>
      dsimp only
      cases Modules.aliasDecl p n f dst (a.path.comps.dropLast.getLast?.getD "") [.typeName] with
      | none => rfl
      | some e =>
        have kind : e.untyped.kind = e.kind := rfl
        have names : e.untyped.variants = e.variants := rfl
        have same : e.untyped.generic = e.generic := rfl
        simp only [Option.map_some, kind, names, same]
        by_cases missing : (e.kind != .enum || !e.variants.contains (a.path.comps.getLast?.getD "")) = true
        · simp only [missing, ↓reduceIte] <;> rfl
        · by_cases params : e.generic = true
          · simp only [missing, params, Bool.false_eq_true, ↓reduceIte] <;> rfl
          · simp only [missing, params, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem collision (pr : Modules.Params) (p : Modules.Program) (n : ModId) (f : FileId)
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

theorem path (p : Modules.Program) (n : ModId) (f : FileId) (dom : Domain) (a : Modules.Path)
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

private theorem erasedUses (r : RecordView) :
    r.untyped.usesIn m = r.uses.filter (fun u => u.kind.path?.isSome) := by
  have empty : (r.untyped.decls.flatMap fun d => (d.typingIn m).uses) = [] := by
    rw [decls, List.flatMap_eq_nil_iff]
    intro d hd
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd
    rfl
  rw [RecordView.usesIn, empty, List.append_nil]
  <;> rfl

theorem mod5 (clean : Modules.mod5 q m = []) : Modules.mod5 q.untyped m = [] := by
  simp only [Modules.mod5, records, view, aliases, erasedUses, List.flatMap_eq_nil_iff,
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
    specialize hu u (List.mem_append_left _ mem)
    unfold Modules.mod5Use at hu ⊢
    cases eq : u.kind <;> simp [eq, Modules.UseKind.path?, path] at keep hu ⊢
    exact hu

/-! ## Standard library prefixes -/

/-- Removing non-path uses leaves the same explicit spans, including
their order. A written path therefore keeps the same enclosing fallback. -/
private theorem filteredUses {α : Type} (us : List Modules.Use) (site : Modules.Use → Option α)
    (skip : ∀ u, u.kind.path? = none → site u = none) :
    (us.filter fun u => u.kind.path?.isSome).filterMap site = us.filterMap site := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases h : u.kind.path? with
    | none => simp [h, skip u h, ih]
    | some a => simp [List.filterMap_cons, h, ih]

private theorem declSites (d : DeclView) (uses : List (Modules.Path × Modules.Site)) :
    d.untyped.pathSites m uses ⊆ d.pathSites m uses := by
  simp only [DeclView.pathSites, List.append_assoc]
  intro a ha
  apply List.mem_append_right
  exact ha

private theorem sites (r : RecordView) : r.untyped.pathSites m ⊆ r.pathSites m := by
  simp only [RecordView.pathSites, RecordView.untyped]
  rw [filteredUses]
  · intro a ha
    rcases List.mem_append.mp ha with use | item
    · exact List.mem_append_left _ use
    obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp item
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨j, hj, ?_⟩
    cases j with
    | decl d => exact declSites (m := m) d _ h
    | aliasItem | heap => exact h
  · intro u hu
    change u.kind.path?.map (·, u.site) = none
    simp only [hu, Option.map_none]

/-- Deduplication always keeps the first occurrence. -/
private theorem dedupEmpty {α : Type} [BEq α] (xs : List α) :
    Modules.dedup xs = [] ↔ xs = [] := by
  have aux (ys acc : List α) :
      ys.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc = [] → acc = [] := by
    induction ys generalizing acc with
    | nil => exact id
    | cons y ys ih =>
      intro h
      rw [List.foldl_cons] at h
      have z := ih _ h
      split at z
      · exact z
      · exact (List.append_eq_nil_iff.mp z).1
  constructor
  · intro h
    cases xs with
    | nil => rfl
    | cons x xs =>
      have z : [x] = [] := aux xs [x] h
      contradiction
  · rintro rfl
    rfl

theorem mod10 (clean : Modules.mod10StdPrefix q m = []) : Modules.mod10StdPrefix q.untyped m = [] := by
  unfold Modules.mod10StdPrefix at clean ⊢
  change (if m.pkg != q.stdRoot then _ else _) = _
  split
  · rfl
  rename_i lib
  rw [ite_eq_right lib] at clean
  simp only [records, view, List.flatMap_eq_nil_iff, List.map_eq_nil_iff, dedupEmpty,
    List.filter_eq_nil_iff] at clean ⊢
  intro f hf a ha
  exact clean f hf a (sites (m := m) _ ha)

theorem checkedPaths (access : Modules.mod5 q m = []) (prefixes : Modules.mod10StdPrefix q m = []) :
    ∀ f ∈ q.recordsOf m, ∀ u ∈ (q.view f).uses, ∀ dom a, u.kind = .path dom a →
      Modules.mod5Path q m f dom a u.site = none ∧ (a.root = .std → m.pkg ≠ q.stdRoot) := by
  intro f hf u hu dom a ha
  have ok := List.filterMap_eq_nil_iff.mp
    (List.append_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp access f hf)).2 u (List.mem_append_left _ hu)
  refine ⟨by simpa only [Modules.mod5Use, ha] using ok, ?_⟩
  intro std lib
  have present : (a, u.site) ∈ (q.view f).pathSites m := by
    unfold RecordView.pathSites
    apply List.mem_append_left
    refine List.mem_filterMap.mpr ⟨u, hu, ?_⟩
    change u.kind.path?.map (·, u.site) = some (a, u.site)
    simp only [ha, Modules.UseKind.path?, Option.map_some]
  simp only [Modules.mod10StdPrefix, lib, show (q.stdRoot != q.stdRoot) = false by simp,
    Bool.false_eq_true, ↓reduceIte, List.flatMap_eq_nil_iff, List.map_eq_nil_iff, dedupEmpty] at prefixes
  have bad : (a, u.site) ∈ ((q.view f).pathSites m).filter (·.1.root == .std) :=
    List.mem_filter.mpr ⟨present, by change (a.root == .std) = true; rw [std]; rfl⟩
  rw [prefixes f hf] at bad
  contradiction

/-! ## Signature correspondence

MOD-15 resolves paths in the two records separately. Removing derived
fields preserves the target text, including for aliases of variants. -/

private theorem resolve (pr : Modules.Params) (p : Modules.Program) (n : ModId) (f : FileId)
    (dom : Domain) (name : String) :
    Modules.resolveName pr p.untyped n f dom name =
      (Modules.resolveName pr p n f dom name).map eraseTarget := by
  have found :
      (Modules.visibleDecls p.untyped n f).find? (fun d => d.name == name && d.kind.domain == dom) =
        ((Modules.visibleDecls p n f).find? (fun d => d.name == name && d.kind.domain == dom)).map
          DeclView.untyped := by rw [visible, List.find?_map]; rfl
  simp only [Modules.resolveName, view, aliases, found, target]
  split
  next a _ =>
    cases Modules.aliasTarget p n f a <;> simp only [eraseAlias, domains] <;>
      first | rfl | split <;> rfl
  · cases (Modules.visibleDecls p n f).find? (fun d => d.name == name && d.kind.domain == dom) with
    | some => rfl
    | none => simp only [Option.map_none]; split <;> rfl

theorem resolvedPath (pr : Modules.Params) (p : Modules.Program) (n : ModId) (f : FileId)
    (dom : Domain) (a : Modules.Path) :
    Modules.resolvePath pr p.untyped n f dom a =
      (Modules.resolvePath pr p n f dom a).map eraseTarget := by
  simp only [Modules.resolvePath, prefixEq, lookup,
    show ∀ dst, p.untyped.mayName n dst = p.mayName n dst from fun _ => rfl]
  split
  · cases a.single? with
    | none => rfl
    | some name => exact resolve pr p n f dom name
  split
  next dst _ =>
    try dsimp only
    split
    · cases Modules.lookupIn p n f dst (a.comps.getLast?.getD "") dom <;> rfl
    · rfl
  · rfl

/-- Resolving a direct call reads only written declarations and aliases.
In particular a path never needs the callee's own typing results. -/
theorem resolveFn (pr : Modules.Params) (p : Modules.Program) (n : ModId) (f : FileId)
    (a : Modules.Path) :
    Modules.resolveFn pr p.untyped n f a = Modules.resolveFn pr p n f a := by
  unfold Modules.resolveFn
  rw [resolvedPath]
  cases Modules.resolvePath pr p n f .callable a with
  | none => rfl
  | some t => cases t <;> rfl

private theorem eraseText (t : Modules.Target) : (eraseTarget t).text = t.text := by
  cases t <;> rfl

private theorem identities (pr : Modules.Params) (p : Modules.Program) (n : ModId) (f : FileId) :
    Modules.identity pr p.untyped n f = Modules.identity pr p n f := by
  funext a
  have first (ds : List Domain) :
      (ds.findSome? fun dom => Modules.resolvePath pr p.untyped n f dom a) =
      (ds.findSome? fun dom => Modules.resolvePath pr p n f dom a).map eraseTarget := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      rw [List.findSome?_cons, List.findSome?_cons, resolvedPath]
      cases Modules.resolvePath pr p n f d a <;> first | rfl | exact ih
  unfold Modules.identity
  rw [first]
  cases [Domain.typeName, .callable, .value].findSome? (fun dom => Modules.resolvePath pr p n f dom a) with
  | none =>
    cases a.memberQualifier? with
    | none => rfl
    | some g =>
      simp only [Option.map_none, resolvedPath, Option.map_map, Function.comp_def, eraseText]
  | some t => exact eraseText t

theorem mod15 (pr : Modules.Params) (p : Modules.Program) (n : ModId) :
    Modules.mod15 pr p.untyped n = Modules.mod15 pr p n := by
  let bodies (q : Modules.Program) := (q.implRecords n).flatMap fun f =>
    ((q.view f).decls.filter fun d => d.kind == .func && d.body).map (f, ·)
  let erase := fun x : FileId × DeclView => (x.1, x.2.untyped)
  have defs : bodies p.untyped = (bodies p).map erase := by
    simp only [bodies, show p.untyped.implRecords n = p.implRecords n from rfl, view, decls,
      List.filter_map, List.map_flatMap, List.map_map, Function.comp_def, erase, DeclView.untyped]
  unfold bodies at defs
  simp only [Modules.mod15, show p.untyped.isBundleModule n = p.isBundleModule n from rfl, defs]
  split
  · rfl
  simp only [view, decls, List.filter_map, List.flatMap_map, Function.comp_def, identities,
    erase, DeclView.untyped]
  congr 1
  funext d
  cases (bodies p).filter (·.2.name == d.name) <;>
    simp only [List.map_cons, List.map_nil, List.map_map, Function.comp_def] <;> rfl

/-- MOD-7 reads a function item's kind, body, `doc` and site, which erasure
keeps. -/
theorem mod7 (p : Modules.Program) (n : ModId) : Modules.mod7 p.untyped n = Modules.mod7 p n := by
  simp only [Modules.mod7, show p.untyped.recordsOf n = p.recordsOf n from rfl,
    show ∀ f, p.untyped.isInterfaceOf n f = p.isInterfaceOf n f from fun _ => rfl,
    show p.untyped.isBundleModule n = p.isBundleModule n from rfl, view, decls, List.filter_map,
    List.filterMap_map, Function.comp_def, DeclView.untyped]
  rfl

end Kernel.ReportModules
