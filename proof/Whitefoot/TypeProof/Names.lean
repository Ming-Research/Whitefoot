module

public import Whitefoot.TypeProof.ModuleReports
public import Whitefoot.Chapter6Statements

/-! # TYPE-6 lookup and declaration conditions

A successful lookup can be traced back through the class filter and the
removal of duplicate candidates to the resolution that supplied it. -/

@[expose] public section


namespace Kernel

open Modules (Target DeclView FileId ModId Program Params indexed)

theorem lookupUnique : LookupUnique := by
  intro sc u x ne single h
  unfold lookup at h
  split at h
  next path => simp [path] at single
  next name path =>
    dsimp only at h
    split at h
    next label => exact (ne (eq_of_beq label)).elim
    · try dsimp only at h
      split at h
      next y eq => cases h; exact eq
      · try dsimp only at h
        split at h <;> contradiction

theorem lookupByRoleOnly : LookupByRoleOnly := by
  intro sc u v path dom admits point
  simp only [lookup, qualifiedMiss, NameScope.candidates, path, dom, admits, point]

private theorem from_candidates {xs acc : List Found} {x : Found}
    (h : x ∈ xs.foldl (fun (l : List Found) y =>
      if l.any (·.key == y.key) then l else l ++ [y]) acc) :
    x ∈ acc ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => exact Or.inl h
  | cons y ys ih =>
    rw [List.foldl_cons] at h
    rcases ih h with h | h
    · split at h
      · exact Or.inl h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))
    · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem candidate {sc : NameScope} {dom : NameDomain} {name : String}
    {t : Target} {cls : DeclClass}
    (h : Found.target t cls ∈ moduleCandidates sc dom name) :
    (∃ md ∈ dom.moduleDomains, Modules.resolveName sc.pr sc.p sc.m sc.f md name = some t) ∨
      (name, cls) ∈ sc.l3.prelExtra ∧ t = .prelude name .typeName := by
  unfold moduleCandidates at h
  rcases from_candidates h with h | h
  · contradiction
  rcases List.mem_append.mp h with h | h
  · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨c, _, eq⟩ := List.mem_map.mp hm
    cases eq
    exact Or.inl (List.mem_filterMap.mp hx)
  · right
    cases dom with
    | constructor | builtinBound =>
      obtain ⟨⟨n, c⟩, mem, eq⟩ := List.mem_map.mp h
      cases eq
      obtain ⟨extra, yes⟩ := List.mem_filter.mp mem
      have e : n = name := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1).1
      subst n
      exact ⟨extra, rfl⟩
    | _ => exact (List.not_mem_nil h).elim

private theorem singleton_mem {α : Type} {l : List α} {x : α} (h : l = [x]) : x ∈ l := by
  rw [h]; simp

theorem lookupExtendsResolve : LookupExtendsResolve := by
  intro sc use t cls h
  unfold lookup at h
  split at h
  next single =>
    rw [single]
    dsimp only at h
    split at h
    next x he =>
      cases h
      obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp (singleton_mem he)
      obtain ⟨c, _, eq⟩ := List.mem_map.mp hmem
      cases eq
      exact List.mem_filterMap.mp ha
    · contradiction
  next name single =>
    rw [single]
    dsimp only at h
    split at h
    · split at h
      · cases h
      · split at h <;> contradiction
    · try dsimp only at h
      split at h
      next x he =>
        cases h
        have hm : Found.target t cls ∈ sc.candidates use := by rw [he]; simp
        simp only [NameScope.candidates, single] at hm
        rcases List.mem_append.mp (List.mem_filter.mp hm).1 with hl | ht
        · obtain ⟨l, _, eq⟩ := List.mem_map.mp hl
          contradiction
        · exact candidate ht
      · try dsimp only at h
        split at h <;> contradiction

/-! ## Names in a single module -/

namespace L3

theorem indexed_iff {α : Type} {xs : List α} {i : Nat} {x : α} :
    (i, x) ∈ indexed xs ↔ xs[i]? = some x := by
  unfold indexed
  constructor
  · intro h
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hj
    have bound : j < xs.length := by simpa using lt
    rw [List.getElem_zip, List.getElem_range] at eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact List.getElem?_eq_getElem bound
  · intro h
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp h
    have bound : i < ((List.range xs.length).zip xs).length := by simpa using lt
    simpa [List.getElem_zip] using List.getElem_mem bound

namespace Names

/-- Functions and constants share a spelling space. The remaining
top-level kinds all provide a type name, even when they add a constructor. -/
def key (d : DeclView) := (d.name, d.kind.domain == .typeName)

private theorem compete (a b : Modules.DeclKind) :
    ((kindClasses a).any fun c => (kindClasses b).any fun c' => competes c c' true) = true ↔
    (a.domain == .typeName) = (b.domain == .typeName) := by
  cases a <;> cases b <;> decide

private theorem fresh (xs : List DeclView) (d : DeclView) :
    (xs.find? fun x => x.name == d.name &&
      (kindClasses x.kind).any fun c => (kindClasses d.kind).any fun c' => competes c c' true) = none ↔
    key d ∉ xs.map key := by
  simp only [List.find?_eq_none, Bool.and_eq_true, beq_iff_eq, compete]
  simp [key]

private theorem top (pr : Params) (l3 : L3Params) (xs : List DeclView) (d : DeclView) :
    topCondition pr l3 xs d = none ↔ topCondition pr l3 [] d = none ∧ key d ∉ xs.map key := by
  rw [← fresh]
  unfold topCondition
  dsimp only
  split
  · simp
  split
  · simp
  cases xs.find? (fun x => x.name == d.name &&
    (kindClasses x.kind).any fun c => (kindClasses d.kind).any fun c' => competes c c' true) <;> simp

private theorem fresh_iff {α β : Type} (f : α → β) (xs : List α) :
    (∀ i x, xs[i]? = some x → f x ∉ (xs.take i).map f) ↔ (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.nodup_cons, ← ih]
    constructor
    · intro h
      constructor
      · intro ha
        obtain ⟨x, hx, same⟩ := List.mem_map.mp ha
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
        exact h (i+1) x hi (List.mem_cons.mpr (.inl same))
      · intro i x hx mem
        exact h (i+1) x hx (List.mem_cons_of_mem _ mem)
    · rintro ⟨ha, h⟩ (_ | i) x hx
      · simp
      · rw [List.getElem?_cons_succ] at hx
        rw [List.take_succ_cons, List.map_cons, List.mem_cons]
        exact fun mem => mem.elim
          (fun eq => ha (List.mem_map.mpr ⟨x, List.mem_iff_getElem?.mpr ⟨i, hx⟩, eq⟩))
          (h i x hx)

private theorem tops (pr : Params) (l3 : L3Params) (xs : List DeclView) :
    ((indexed xs).filterMap fun (i, x) => topCondition pr l3 (xs.take i) x) = [] ↔
    (∀ x ∈ xs, topCondition pr l3 [] x = none) ∧ (xs.map key).Nodup := by
  rw [List.filterMap_eq_nil_iff, ← fresh_iff]
  constructor
  · intro h
    have check := fun i x (hx : xs[i]? = some x) =>
      (top pr l3 (xs.take i) x).mp (h (i, x) (indexed_iff.mpr hx))
    constructor
    · intro x hx
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
      exact (check i x hi).1
    · exact fun i x hx => (check i x hx).2
  · rintro ⟨each, unique⟩ ⟨i, x⟩ h
    have hx := indexed_iff.mp h
    exact (top pr l3 (xs.take i) x).mpr
      ⟨each x (List.mem_iff_getElem?.mpr ⟨i, hx⟩), unique i x hx⟩

theorem keys {pr : Params} {l3 : L3Params} {p : Program} {m : ModId}
    (clean : type6Inventory pr l3 p m = []) :
    ((Modules.inventory p m).map fun x => key x.2).Nodup := by
  have nd := ((tops pr l3 _).mp (List.append_eq_nil_iff.mp clean).1).2
  simpa only [List.map_map, Function.comp_def] using nd

theorem unique {α β : Type} {xs : List α} {f : α → β} {x y : α}
    (nd : (xs.map f).Nodup) (hx : x ∈ xs) (hy : y ∈ xs) (same : f x = f y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | xt <;> rcases hy with rfl | yt
    · rfl
    · exact (nd.1 (List.mem_map.mpr ⟨_, yt, same.symm⟩)).elim
    · exact (nd.1 (List.mem_map.mpr ⟨_, xt, same⟩)).elim
    · exact ih nd.2 xt yt
end Names
end L3

theorem inventoryConditionsGiveOnce : InventoryConditionsGiveOnce := by
  intro pr l3 p m clean x hx y hy name dom
  apply L3.Names.unique (L3.Names.keys clean) hx hy
  simp only [L3.Names.key, name, dom]

namespace L3.Names

open Modules (RecordView ItemView)

/-! ## Permuting one record

The first conflicting spelling in a report can change. Only the absence
of conflicts is invariant. -/

private theorem edit (rs : List (FileId × RecordView)) (f g : FileId) (items : List ItemView) :
    (rs.map fun (k, v) => if k = f then (k, { v with items }) else (k, v)).lookup g =
    (rs.lookup g).map (fun v => if g = f then { v with items } else v) := by
  induction rs with
  | nil => rfl
  | cons pair rs ih =>
    obtain ⟨k, v⟩ := pair
    by_cases a : g = k
    · subst k
      by_cases b : g = f <;> simp [List.lookup, b]
    · have ne : (g == k) = false := by simp [a]
      by_cases b : k = f
      · subst k
        simp [List.lookup, ne, ih, a]
      · simp [List.lookup, ne, ih, b]

private theorem written (p : Program) (m : ModId) (f : FileId) (r : RecordView)
    (items : List ItemView) (atFile : p.records.lookup f = some r) (order : items.Perm r.items) :
    (moduleDecls { p with records := p.records.map fun (g, x) =>
        if g = f then (g, { x with items }) else (g, x) } m).Perm (moduleDecls p m) := by
  let q : Program := { p with records := p.records.map fun (g, x) =>
        if g = f then (g, { x with items }) else (g, x) }
  have decls (g : FileId) : (q.view g).decls.Perm (p.view g).decls := by
    simp only [Modules.Program.view, q, edit]
    by_cases h : g = f
    · subst g
      simp only [atFile, Option.map_some, Option.getD_some, RecordView.decls, Modules.itemDecls]
      exact order.filterMap _
    · cases p.records.lookup g <;> simp [h]
  change ((p.recordsOf m).flatMap fun g => (q.view g).decls.map (g, ·)).Perm
    ((p.recordsOf m).flatMap fun g => (p.view g).decls.map (g, ·))
  induction p.recordsOf m with
  | nil => exact .nil
  | cons g gs ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact ((decls g).map _).append ih

private theorem retained {p q : Program} {m : ModId}
    (raw : (moduleDecls q m).Perm (moduleDecls p m))
    (same : q.isBundleModule m = p.isBundleModule m) :
    (Modules.inventory q m).Perm (Modules.inventory p m) := by
  let paired := fun x : FileId × DeclView =>
    Modules.isInterface x.1 && !p.isBundleModule m && x.2.kind == .func
  have eq (name : String) :
      ((moduleDecls q m).filter paired).any (·.2.name == name) =
      ((moduleDecls p m).filter paired).any (·.2.name == name) := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_filter, raw.mem_iff]
  unfold Modules.inventory
  unfold paired at eq
  simp only [same, eq]
  exact raw.filter _

private theorem shadows {xs ys : List DeclView} (perm : xs.Perm ys)
    (stmts : List Modules.StmtW) (others : List LocalDecl) (same : Bool) (l : LocalDecl)
    (x : DeclClass × String) :
    x ∈ shadowed stmts others xs same l ↔ x ∈ shadowed stmts others ys same l := by
  simp only [shadowed, List.mem_append, List.mem_flatMap, List.mem_filter, perm.mem_iff]

private theorem second {xs ys : List (DeclClass × String)} (mem : ∀ x, x ∈ xs ↔ x ∈ ys)
    (l : LocalDecl) : cond2 xs l = none ↔ cond2 ys l = none := by
  have eq (p : DeclClass × String → Bool) : xs.find? p = none ↔ ys.find? p = none := by
    simp only [List.find?_eq_none, mem]
  unfold cond2
  split
  · rfl
  split
  · rfl
  split
  · rfl
  specialize eq (fun x => competes x.1 l.cls false)
  cases h : xs.find? (fun x => competes x.1 l.cls false) <;>
    cases g : ys.find? (fun x => competes x.1 l.cls false) <;> simp [h, g] at eq ⊢

private theorem localCheck {xs ys : List DeclView} (perm : xs.Perm ys)
    (pr : Params) (l3 : L3Params) (stmts : List Modules.StmtW) (all : List LocalDecl)
    (k : Nat) (l : LocalDecl) :
    localCondition pr l3 stmts xs all k l = none → localCondition pr l3 stmts ys all k l = none := by
  have c2 := second (shadows perm stmts (all.eraseIdx k) true l) l
  have empty : shadowed stmts (all.eraseIdx k) xs false l = [] →
      shadowed stmts (all.eraseIdx k) ys false l = [] := by
    intro hx
    cases hy : shadowed stmts (all.eraseIdx k) ys false l with
    | nil => rfl
    | cons a as =>
      have present := (shadows perm stmts (all.eraseIdx k) false l a).mpr (by rw [hy]; simp)
      rw [hx] at present
      contradiction
  simp only [localCondition]
  split
  · exact fun h => h
  cases e : cond2 (shadowed stmts (all.eraseIdx k) xs true l) l with
  | some => intro h; contradiction
  | none =>
    simp only [c2.mp e]
    split
    · split
      · exact fun h => h
      split
      · intro h; contradiction
      next hx => simp [empty hx]
    split
    · exact fun h => h
    split
    · exact fun h => h
    split
    · intro h; contradiction
    next hx => simp [empty hx]

private theorem clean {p q : Program} {m : ModId} {pr : Params} {l3 : L3Params}
    (raw : (moduleDecls q m).Perm (moduleDecls p m))
    (inv : (Modules.inventory q m).Perm (Modules.inventory p m))
    (ok : type6Inventory pr l3 q m = []) : type6Inventory pr l3 p m = [] := by
  have perm := inv.map Prod.snd
  simp only [type6Inventory, List.append_eq_nil_iff, tops, List.flatMap_eq_nil_iff] at ok ⊢
  simp only [recordLocalFaults, List.append_eq_nil_iff, List.filterMap_eq_nil_iff] at ok ⊢
  refine ⟨⟨fun x hx => ok.1.1 x (perm.mem_iff.mpr hx), (perm.map key).nodup ok.1.2⟩, ?_⟩
  intro x hx
  have check := ok.2 x (raw.mem_iff.mpr hx)
  exact ⟨check.1, fun z hz => localCheck perm _ _ _ _ _ _ (check.2 z hz)⟩

end L3.Names

theorem inventoryOrderFree : InventoryOrderFree := by
  intro pr l3 p m f r items atFile order
  have raw := L3.Names.written p m f r items atFile order
  have inv := L3.Names.retained raw rfl
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff]
  exact ⟨L3.Names.clean raw inv, L3.Names.clean raw.symm inv.symm⟩

namespace L3.Names
open Modules (frame component declarationKey)

/-! ## Recovering package and module boundaries -/

private theorem frames {α : Type} {write : α → List Char → List Char}
    (element : ∀ x y a b, write x a = write y b → x = y ∧ a = b)
    (xs ys : List α) (a b : List Char) (eq : frame write xs a = frame write ys b) :
    xs = ys ∧ a = b := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [frame] at eq <;> simp [eq]
  | cons x xs ih =>
    cases ys with
    | nil => simp [frame] at eq
    | cons y ys =>
      obtain ⟨rfl, rest⟩ := element x y _ _ (List.cons.inj eq).2
      obtain ⟨rfl, rfl⟩ := ih ys rest
      exact ⟨rfl, rfl⟩

private theorem components (x y : String) (a b : List Char) (eq : component x a = component y b) :
    x = y ∧ a = b := by
  obtain ⟨chars, tail⟩ := frames (write := List.cons) (fun _ _ _ _ h => List.cons.inj h)
    x.toList y.toList a b eq
  exact ⟨String.toList_injective chars, tail⟩

theorem key_injective {m n : ModId} {s t : String}
    (same : declarationKey m s = declarationKey n t) : m = n ∧ s = t := by
  obtain ⟨pkg, path⟩ := m
  obtain ⟨pkg', path'⟩ := n
  have chars := congrArg String.toList same
  simp only [declarationKey, String.toList_append, String.toList_ofList,
    show ":".toList = [':'] from rfl, List.cons_append, List.nil_append] at chars
  obtain ⟨rfl, rest⟩ := frames components pkg pkg' _ _ (List.cons.inj chars).2
  obtain ⟨rfl, names⟩ := frames components path path' _ _ rest
  exact ⟨rfl, String.toList_injective names⟩

/-! ## The inventory of nominal types -/

private theorem distinct {α β γ : Type} {xs : List α} {f : α → β} {g : α → γ}
    (nd : (xs.map f).Nodup) (same : ∀ x ∈ xs, ∀ y ∈ xs, g x = g y → f x = f y) :
    (xs.map g).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨fresh, more⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_, ih more (fun u hu v hv =>
      same u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))⟩
    intro bad
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp bad
    exact fresh (List.mem_map.mpr ⟨y, hy, same y (List.mem_cons_of_mem _ hy) x List.mem_cons_self eq⟩)

def nominal (x : FileId × DeclView) : Bool :=
  x.2.kind == .struct || x.2.kind == .enum

/-- Combining function declarations and definitions never discards a
nominal. Thus distinctness in the checked list applies to the raw list. -/
private theorem moduleKeys {pr : Params} {l3 : L3Params} {p : Program} {m : ModId}
    (ok : type6Inventory pr l3 p m = []) :
    (((moduleDecls p m).filter nominal).map fun x => (m, x.2.name)).Nodup := by
  have kept : (Modules.inventory p m).filter nominal = (moduleDecls p m).filter nominal := by
    simp only [Modules.inventory, List.filter_filter]
    congr 1
    funext x
    by_cases h : nominal x = true
    · have keep : (x.2.kind != .func) = true := by
        unfold nominal at h
        cases e : x.2.kind <;> rw [e] at h <;> first | rfl | contradiction
      simp [h, keep]
    · simp [h]
  rw [← kept]
  have nd : (((Modules.inventory p m).filter nominal).map fun x => key x.2).Nodup :=
    List.Pairwise.sublist (List.Sublist.map _ List.filter_sublist) (keys ok)
  apply distinct nd
  intro x hx y hy same
  have typed (z : FileId × DeclView) (h : z ∈ (Modules.inventory p m).filter nominal) :
      z.2.kind.domain = .typeName := by
    have k := (List.mem_filter.mp h).2
    unfold nominal at k
    cases e : z.2.kind <;> rw [e] at k <;> first | rfl | contradiction
  simp only [key, typed x hx, typed y hy, (Prod.mk.inj same).2]

abbrev Source := ModId × FileId × DeclView
def sourceKey (x : Source) := (x.1, x.2.2.name)

private theorem nominalKeys {pr : Params} {l3 : L3Params} {p : Program}
    (ok : ∀ m ∈ p.unitModules, type6Inventory pr l3 p m = []) :
    (p.nominals.map sourceKey).Nodup := by
  let rows := fun m => ((moduleDecls p m).filter nominal).map fun x => (m, x.2.name)
  have all (bound : Nat) (ms : List ModId) (le : ms.length ≤ bound) (sub : ms ⊆ p.unitModules) :
      (ms.eraseDups.flatMap rows).Nodup := by
    induction bound generalizing ms with
    | zero => cases ms <;> simp_all
    | succ bound ih =>
      cases ms with
      | nil => exact .nil
      | cons m ms =>
        rw [List.eraseDups_cons, List.flatMap_cons]
        refine List.nodup_append.mpr ⟨moduleKeys (ok m (sub List.mem_cons_self)), ?_, ?_⟩
        · apply ih
          · exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ le)
          · exact fun {_} hx => sub (List.mem_cons_of_mem _ (List.mem_filter.mp hx).1)
        · intro x hx y hy eq
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨n, hn, mem⟩ := List.mem_flatMap.mp hy
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
          have same := (Prod.mk.inj eq).1
          rw [List.mem_eraseDups, List.mem_filter] at hn
          simp [same] at hn
  simp only [Modules.Program.nominals, nominalsFrom, List.map_flatMap, List.map_map,
    Function.comp_def, sourceKey]
  exact all _ p.unitModules (Nat.le_refl _) (fun {_} h => h)

abbrev Own := ModId × String × Decl

def own (pr : Params) (l3 : L3Params) (p : Program) : Source → Option Own
  | (m, f, d) =>
    match DeclId.ofRef p.stdRoot (.decl m d.name) with
    | .program n s => some (n, s, elaborate (NameScope.of pr l3 p m f d) d)
    | _ => none

def row (x : Own) := (DeclId.program x.1 x.2.1, x.2.2)

private theorem rows (pr : Params) (l3 : L3Params) (p : Program) :
    (Inventory.ofProgram pr l3 p).decls = Prelude.decls ++ Host.decls ++
      (p.nominals.filterMap (own pr l3 p)).map row := by
  simp only [Inventory.ofProgram, Inventory.ofNominals, List.map_filterMap]
  congr 2
  funext x
  obtain ⟨m, f, d⟩ := x
  simp only [own]
  cases DeclId.ofRef p.stdRoot (.decl m d.name) <;> rfl

private theorem ownKey {pr : Params} {l3 : L3Params} {p : Program} {x : Source} {a : Own}
    (h : own pr l3 p x = some a) : sourceKey x = (a.1, a.2.1) := by
  obtain ⟨m, f, d⟩ := x
  have ref := DeclId.toRef_ofRef p.stdRoot (.decl m d.name)
  simp only [own] at h
  split at h
  next n s eq =>
    cases h
    rw [eq] at ref
    obtain ⟨rfl, rfl⟩ := Modules.DeclRef.decl.inj ref
    rfl
  · contradiction

private theorem ownText (pr : Params) (l3 : L3Params) (p : Program) (xs : List Source)
    (nd : (xs.map sourceKey).Nodup) :
    ((xs.filterMap (own pr l3 p)).map fun a => (row a).1.text).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨fresh, more⟩ := List.nodup_cons.mp nd
    rw [List.filterMap_cons]
    cases h : own pr l3 p x with
    | none => exact ih more
    | some a =>
      refine List.nodup_cons.mpr ⟨?_, ih more⟩
      intro bad
      obtain ⟨b, hb, eq⟩ := List.mem_map.mp bad
      obtain ⟨y, hy, hyb⟩ := List.mem_filterMap.mp hb
      obtain ⟨moduleEq, name⟩ := key_injective (m := b.1) (n := a.1) (s := b.2.1) (t := a.2.1) eq
      exact fresh (List.mem_map.mpr ⟨y, hy, by rw [ownKey hyb, ownKey h, moduleEq, name]⟩)

private theorem texts {pr : Params} {l3 : L3Params} {p : Program}
    (ok : ∀ m ∈ p.unitModules, type6Inventory pr l3 p m = []) :
    ((Inventory.ofProgram pr l3 p).decls.map fun x => x.1.text).Nodup := by
  rw [rows, List.map_append, List.map_map]
  refine List.nodup_append.mpr ⟨by decide +kernel, ownText pr l3 p _ (nominalKeys ok), ?_⟩
  intro s hs t ht same
  have fixed : ((Prelude.decls ++ Host.decls).map fun x => x.1.text).all
      (fun s => s.toList.head? != some ':') = true := by decide +kernel
  have different := List.all_eq_true.mp fixed s hs
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
  rw [same] at different
  simp [row, DeclId.text, Modules.DeclRef.text, declarationKey,
    String.toList_append, show ":".toList = [':'] by rfl] at different

private theorem find {inv : Inventory} (nd : (inv.decls.map Prod.fst).Nodup)
    (id : DeclId) (d : Decl) (mem : (id, d) ∈ inv.decls) : inv.find? id = some d := by
  unfold Inventory.find?
  cases h : inv.decls.find? (·.1 == id) with
  | none =>
    have miss := List.find?_eq_none.mp h (id, d) mem
    simp at miss
  | some x =>
    have eq : x.1 = id := by simpa using List.find?_some h
    rw [unique nd (List.mem_of_find?_eq_some h) mem eq]
    rfl

/-- Every written declaration has its own local check, including an
implementation whose signature supplies the module inventory entry. -/
theorem checkedScope {pr : Params} {l3 : L3Params} {p : Program} {m : ModId} {f : FileId} {d : DeclView}
    (hm : m ∈ p.unitModules) (clean : type6Inventory pr l3 p m = []) (hd : (f, d) ∈ moduleDecls p m) :
    CheckedScope (NameScope.of pr l3 p m f d) (Inventory.ofProgram pr l3 p) := by
  have check := List.flatMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp clean).2 (f, d) hd
  exact ⟨hm, hd, rfl, check, clean, rfl⟩

end L3.Names

open L3.Names in
theorem inventorySources_of (sources : ModuleReportSources) : InventorySources := by
  constructor
  · intro pr l3 p
    exact ⟨_, rows pr l3 p⟩
  intro pr l3 sel p u pass
  let inv := Inventory.ofProgram pr l3 p
  have reports := sources pr l3 sel p u pass
  have ok := fun m hm => (reports m hm).2.inventory
  have text := texts ok
  have ids : (inv.decls.map Prod.fst).Nodup :=
    distinct text (fun _ _ _ _ h => congrArg DeclId.text h)
  refine ⟨ids, text, find ids, ?_⟩
  intro m hm
  have all := L3.cleanJudgments (u := u) pass.raw.selects pass.raw.verdict m (reports m hm).1
  have paired : Modules.mod15 pr (p.typed pr l3) m = [] :=
    all (Modules.mod15Judgment pr) (List.mem_append_left _ (by simp [Modules.chapter5Judgments]))
  rw [← ReportModules.mod15, L3.roundTrip pr l3 p pass.source] at paired
  have clean := ok m hm
  refine ⟨clean, paired, ?_⟩
  intro f d hd
  have scope := checkedScope hm clean hd
  exact ⟨scope.2.2.2.1, scope⟩

end Kernel
