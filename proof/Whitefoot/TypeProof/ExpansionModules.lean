module

public import Whitefoot.TypeProof.ExpansionCover
public import Whitefoot.TypeProof.RecursionSources

/-! # A module's limit read by the modules that use its interface

A check of `m` repeats the interface part of the verdict of each module `n`
whose interface it reads. The two inputs hold different records, so both are
first read in the program itself. From a declaration of `n`'s interface,
applications lead only to `n` and the interfaces `n` reads. `m` reads all of
those, and `m` itself is none of them, since the module graph has no cycle.
So both graphs hold the same applications wherever such a declaration
leads. -/

@[expose] public section


namespace Kernel

namespace L3.ExpansionLimit

open Modules (ModId DeclRef Params Program isInterface closureScope)
open WrittenGraph (Template templates edgesOf ontoT)
open ModuleInput (read onto Kept Supply)
open WrittenCycles (Along)

variable {pr : Params} {l3 : L3Params} {p : Program} {m n k : ModId}

/-! ## The modules an interface leads to -/

/-- A module reads every interface that an interface it reads can name. -/
theorem reads_closed (hs : SourceFormat p) (hm : m ∈ p.unitModules)
    (hn : n ∈ (read p m).interfaces) {x : ModId} (hx : x ∈ p.deps n) :
    x ∈ (read p m).interfaces := by
  cases hb : p.isBundleModule m with
  | true =>
    obtain ⟨he, ⟨files, hmain⟩, hz, _⟩ := ModuleInput.bundle_of hm hb
    exact ModuleInput.bundle_req hs hmain he hz hn hx
  | false =>
    refine ((ModuleInput.supply hs hm).near n hn x hx).resolve_left fun e => ?_
    rw [e] at hx
    obtain ⟨T, sc⟩ := ModuleInput.scope_of hm hb
    obtain ⟨ne, reached, _⟩ := ModuleInput.req_out hs hn
    -- The part of the closure scope that rows lead to is closed, so it is all of it.
    have along : ∀ y ∈ closureScope p m, Along p m y := by
      classical
      intro y hy
      have closed := ModuleInput.closure_closed p T sc.closed
        (fun y hy => ModuleInput.listed_of p (sc.listed y hy)) sc.self
      have self : m ∈ closureScope p m := by
        rw [ModuleInput.closure_step]
        exact ModuleInput.reach_seen p _ _ _ _ (List.mem_append_left _ (List.mem_singleton.mpr rfl))
      have all := ModuleInput.closure_sound p
        ((closureScope p m).filter fun y => decide (Along p m y))
        (fun a ha b hb => by
          obtain ⟨inside, path⟩ := List.mem_filter.mp ha
          exact List.mem_filter.mpr ⟨closed a inside b hb,
            decide_eq_true ((of_decide_eq_true path).trans (.inr (.step hb)))⟩)
        (List.mem_filter.mpr ⟨self, decide_eq_true (.inl rfl)⟩) y hy
      exact of_decide_eq_true (List.mem_filter.mp all).2
    obtain ⟨u, hu, _⟩ := ModuleInput.unit_ok hm
    exact ne (WrittenCycles.same_module Modules.acceptedGraphAcyclic hu hm
      ((ModuleInput.supply hs hm).unit n hn) (along n reached) (.inr (.step hx))).symm

/-- `n` and the modules whose interfaces `n` reads. -/
def Near (p : Program) (n k : ModId) : Prop := k = n ∨ k ∈ (read p n).interfaces

theorem near_read (hs : SourceFormat p) (hm : m ∈ p.unitModules)
    (hn : n ∈ (read p m).interfaces) (h : Near p n k) : k ∈ (read p m).interfaces := by
  rcases h with h | h
  · rw [h]
    exact hn
  · exact ModuleInput.closure_sound p (read p m).interfaces
      (fun _ hx _ hy => reads_closed hs hm hx hy) hn k (ModuleInput.req_out hs h).2.1

theorem near_step (hs : SourceFormat p) (hn : n ∈ p.unitModules) (plain : p.isBundleModule n = false)
    (h : Near p n k) {x : ModId} (hx : x ∈ p.deps k) : Near p n x := by
  rcases h with h | h
  · rw [h] at hx
    by_cases e : x = n
    · exact .inl e
    · exact .inr (ModuleInput.req_plain plain (ModuleInput.deps_reach p hx) e)
  · exact .inr (reads_closed hs hn h hx)

theorem near_along (hs : SourceFormat p) (hn : n ∈ p.unitModules) (plain : p.isBundleModule n = false)
    {x : ModId} (path : Along p k x) (h : Near p n k) : Near p n x := by
  rcases path with rfl | path
  · exact h
  · induction path with
    | step edge => exact near_step hs hn plain h edge
    | trans edge _ ih => exact ih (near_step hs hn plain h edge)

/-! ## The records of an input, read in the program -/

/-- The records of `m`'s input, as the program reads them. -/
def keptTemplates (pr : Params) (l3 : L3Params) (p : Program) (m : ModId) : List Template :=
  templates pr l3 p [m] ++ interfaceTemplates pr l3 p (read p m).interfaces

theorem mem_interfaceTemplates {ms : List ModId} {t : Template} :
    t ∈ interfaceTemplates pr l3 p ms ↔ ∃ n ∈ ms, ∃ f d, (f, d) ∈ moduleDecls p n ∧
      (d.kind = .func ∨ d.kind = .struct ∨ d.kind = .enum) ∧ isInterface f = true ∧
      t = (.decl n d.name, NameScope.of pr l3 p n f d) := by
  simp only [interfaceTemplates, templates, List.mem_filter, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨⟨n, hn, ⟨f, d⟩, hd, h⟩, hi⟩
    try dsimp only at h
    split at h
    · rename_i hk
      cases h
      exact ⟨n, hn, f, d, hd, hk, hi, rfl⟩
    · contradiction
  · rintro ⟨n, hn, f, d, hd, hk, hi, rfl⟩
    exact ⟨⟨n, hn, (f, d), hd, by simp [hk]⟩, hi⟩

theorem interface_kept (sp : Supply p m) {t : Template}
    (h : t ∈ interfaceTemplates pr l3 p (read p m).interfaces) : Kept pr l3 p m t.2 := by
  obtain ⟨n, hn, f, d, hd, _, hi, rfl⟩ := mem_interfaceTemplates.mp h
  refine ⟨n, f, d, .inr ⟨hn, ?_⟩, rfl⟩
  rw [ModuleInput.iface_decls (sp.plain n hn)]
  exact List.mem_filter.mpr ⟨hd, hi⟩

theorem templates_kept (hs : SourceFormat p) (hm : m ∈ p.unitModules) {t : Template}
    (h : t ∈ keptTemplates pr l3 p m) : Kept pr l3 p m t.2 := by
  rcases List.mem_append.mp h with h | h
  · exact ModuleInput.template_kept hm h
  · exact interface_kept (ModuleInput.supply hs hm) h

private theorem interface_filter {q : Program} (ds : List (Modules.FileId × Modules.DeclView)) :
    (ds.filterMap fun (f, d) =>
      if d.kind = .func ∨ d.kind = .struct ∨ d.kind = .enum then
        some ((DeclRef.decl n d.name, NameScope.of pr l3 q n f d) : Template)
      else none).filter (fun t => isInterface t.2.f) =
    ((ds.filter fun x => isInterface x.1).filterMap fun (f, d) =>
      if d.kind = .func ∨ d.kind = .struct ∨ d.kind = .enum then
        some ((DeclRef.decl n d.name, NameScope.of pr l3 p n f d) : Template)
      else none).map (ontoT q) := by
  induction ds with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨f, d⟩ := x
    by_cases hk : d.kind = .func ∨ d.kind = .struct ∨ d.kind = .enum <;>
      cases hi : isInterface f <;>
      simp only [List.filterMap_cons, List.filter_cons, hk, hi, ↓reduceIte, Bool.false_eq_true,
        NameScope.of, List.map_cons] at ih ⊢ <;>
      first | exact ih | exact congrArg (List.cons _) ih

theorem interface_onto (sp : Supply p m) (look : ModuleInput.Lookups pr l3 p m) :
    ∀ ms : List ModId, (∀ n ∈ ms, n ∈ (read p m).interfaces) →
    interfaceTemplates pr l3 (read p m).program ms =
      (interfaceTemplates pr l3 p ms).map (ontoT (read p m).program)
  | [], _ => rfl
  | n :: ms, sub => by
    have hn := sub n List.mem_cons_self
    have rest := interface_onto sp look ms fun x hx => sub x (List.mem_cons_of_mem _ hx)
    have plain := sp.plain n hn
    have here := (look.foreign n hn).2
    rw [ModuleInput.iface_decls (((ModuleInput.readData p m).bundleModuleEq n).trans plain),
      ModuleInput.iface_decls plain] at here
    unfold interfaceTemplates templates at rest ⊢
    rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, List.filter_append,
      List.map_append, rest]
    refine congrArg (· ++ _) ?_
    have reader := interface_filter (pr := pr) (l3 := l3) (p := p) (n := n) (q := (read p m).program)
      (moduleDecls (read p m).program n)
    have program := interface_filter (pr := pr) (l3 := l3) (p := p) (n := n) (q := p) (moduleDecls p n)
    rw [here] at reader
    refine reader.trans (Eq.trans ?_ (congrArg (List.map (ontoT (read p m).program)) program).symm)
    rw [List.map_map]
    rfl

theorem own_interface_onto (look : ModuleInput.Lookups pr l3 p m) :
    interfaceTemplates pr l3 (read p m).program [m] =
      (interfaceTemplates pr l3 p [m]).map (ontoT (read p m).program) := by
  unfold interfaceTemplates
  rw [ModuleInput.templates_onto look, List.filter_map]
  rfl

theorem moduleTemplates_onto (hs : SourceFormat p) (hm : m ∈ p.unitModules) :
    moduleTemplates pr l3 p m = (keptTemplates pr l3 p m).map (ontoT (read p m).program) := by
  have look := ModuleInput.lookups_of (pr := pr) (l3 := l3) hs hm
  have sp := ModuleInput.supply hs hm
  unfold moduleTemplates keptTemplates
  dsimp only
  rw [List.map_append, ModuleInput.templates_onto look,
    interface_onto sp look _ fun _ h => h]

private theorem onto_flat {α : Type} {f : Template → Template} {F : Template → List α} :
    ∀ {l : List Template}, (∀ t ∈ l, F (f t) = F t) → (l.map f).flatMap F = l.flatMap F
  | [], _ => rfl
  | t :: l, h => by
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, h t List.mem_cons_self,
      onto_flat fun u hu => h u (List.mem_cons_of_mem _ hu)]

theorem applications_onto (hs : SourceFormat p) (hm : m ∈ p.unitModules) {ts : List Template}
    (kept : ∀ t ∈ ts, Kept pr l3 p m t.2) :
    applications (ts.map (ontoT (read p m).program)) = applications ts := by
  unfold applications openEdges
  rw [onto_flat fun t ht => ?_]
  have same := ModuleInput.edgesOf_onto (ModuleInput.lookups_of hs hm) hs
    (ModuleInput.supply hs hm) (kept t ht)
  obtain ⟨r, sc⟩ := t
  dsimp only [ontoT] at same ⊢
  rw [same]

theorem within_onto (hs : SourceFormat p) (hm : m ∈ p.unitModules) {ts judged : List Template}
    (kept : ∀ t ∈ ts, Kept pr l3 p m t.2) (own : ∀ t ∈ judged, Kept pr l3 p m t.2) :
    Within (ts.map (ontoT (read p m).program)) (judged.map (ontoT (read p m).program)) ↔
      Within ts judged := by
  have same : ∀ t ∈ judged, parameters (ontoT (read p m).program t).2 = parameters t.2 := by
    intro t ht
    unfold parameters
    rw [ModuleInput.header_onto (ModuleInput.lookups_of hs hm) (own t ht)]
  unfold Within
  rw [applications_onto hs hm kept]
  constructor
  · intro h t ht
    have one := h _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
    rw [same t ht] at one
    exact one
  · intro h t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    rw [same u hu]
    exact h u hu

/-! ## What a reader and the module itself judge -/

theorem reads_within (hs : SourceFormat p) (hm : m ∈ p.unitModules) :
    readsRefusal pr l3 p m = none ↔
      Within (keptTemplates pr l3 p m) (interfaceTemplates pr l3 p (read p m).interfaces) := by
  have sp := ModuleInput.supply hs hm
  unfold readsRefusal
  dsimp only
  rw [refusal_none, moduleTemplates_onto hs hm,
    interface_onto sp (ModuleInput.lookups_of hs hm) _ fun _ h => h]
  exact within_onto hs hm (fun t h => templates_kept hs hm h) fun t h => interface_kept sp h

theorem interface_cons {ms : List ModId} : interfaceTemplates pr l3 p (n :: ms) =
    interfaceTemplates pr l3 p [n] ++ interfaceTemplates pr l3 p ms := by
  unfold interfaceTemplates templates
  rw [List.flatMap_cons, List.filter_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem interface_within (hs : SourceFormat p) (hn : n ∈ p.unitModules) :
    interfaceRefusal pr l3 p n = none ↔
      Within (interfaceTemplates pr l3 p (n :: (read p n).interfaces))
        (interfaceTemplates pr l3 p [n]) := by
  have look := ModuleInput.lookups_of (pr := pr) (l3 := l3) hs hn
  have sp := ModuleInput.supply hs hn
  have own : ∀ t ∈ interfaceTemplates pr l3 p [n], Kept pr l3 p n t.2 := fun t h =>
    ModuleInput.template_kept hn (List.mem_filter.mp h).1
  unfold interfaceRefusal
  dsimp only
  rw [refusal_none, interface_cons, own_interface_onto look, interface_onto sp look _ fun _ h => h,
    ← List.map_append, ← interface_cons]
  refine within_onto hs hn (fun t h => ?_) own
  rw [interface_cons] at h
  exact (List.mem_append.mp h).elim (own t) (interface_kept sp)

/-! ## The two graphs agree where the interface leads -/

/-- An application of the kept records whose writer is near `n` is one that
`n`'s interface input writes, and its target is near `n` too. -/
theorem near_application (hs : SourceFormat p) (hm : m ∈ p.unitModules)
    (hn : n ∈ (read p m).interfaces) {e : Application} (he : e ∈ applications (keptTemplates pr l3 p m))
    (home : ∀ k name, e.src = .decl k name → Near p n k) :
    e ∈ applications (interfaceTemplates pr l3 p (n :: (read p n).interfaces)) ∧
      ∀ k name, e.dst = .decl k name → Near p n k := by
  have sp := ModuleInput.supply hs hm
  obtain ⟨⟨a, s⟩, ha, rfl⟩ := List.mem_map.mp he
  obtain ⟨t, ht, hw⟩ := List.mem_flatMap.mp ha
  obtain ⟨w, written, eq⟩ : ∃ w ∈ edgesOf t.2, a = ⟨t.1, w.dst, w.args⟩ := by
    obtain ⟨r, sc⟩ := t
    obtain ⟨w, written, eq⟩ := List.mem_filterMap.mp hw
    refine ⟨w, written, ?_⟩
    dsimp only at eq ⊢
    split at eq
    · split at eq
      · cases eq
      · exact (Prod.mk.inj (Option.some.inj eq)).1.symm
    · cases eq
  have src : a.src = t.1 := by rw [eq]
  -- The record is an interface record, since `m` is not near `n`.
  have near : ∃ k, Near p n k ∧ t.2.p = p ∧ t.2.m = k ∧
      t ∈ interfaceTemplates pr l3 p (n :: (read p n).interfaces) := by
    rcases List.mem_append.mp ht with own | iface
    · obtain ⟨scope, hin⟩ := (WrittenGraph.mem_templates (r := t.1) (sc := t.2)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact hm)).mp own
      have close := home t.2.m t.2.d.name (src.trans (GeneratedProof.scope_name scope).2)
      have hr := near_read hs hm hn close
      rw [List.mem_singleton.mp hin] at hr
      exact absurd rfl (ModuleInput.req_out hs hr).1
    · obtain ⟨k, _, f, d, hd, hk, hi, rfl⟩ := mem_interfaceTemplates.mp iface
      have close := home k d.name src
      refine ⟨k, close, rfl, rfl, mem_interfaceTemplates.mpr ⟨k, ?_, f, d, hd, hk, hi, rfl⟩⟩
      exact List.mem_cons.mpr close
  obtain ⟨k, close, prog, at_, mem⟩ := near
  refine ⟨List.mem_map.mpr ⟨(a, s), List.mem_flatMap.mpr ⟨t, mem, hw⟩, rfl⟩, fun x name dst => ?_⟩
  obtain ⟨target, args, site, origin⟩ := w
  have target_eq : target = .decl x name := by
    rw [eq] at dst
    exact dst
  subst target_eq
  -- A written application names a module along the rows of its writer's.
  have path := WrittenCycles.written_from lookupExtendsResolve
    (written_iff_located.mpr ⟨_, WrittenGraph.mem_edgesOf.mp written⟩)
  rw [prog, at_] at path
  exact near_along hs (sp.unit n hn) (sp.plain n hn) path close

theorem interface_application (hs : SourceFormat p) (hm : m ∈ p.unitModules)
    (hn : n ∈ (read p m).interfaces) {e : Application}
    (he : e ∈ applications (interfaceTemplates pr l3 p (n :: (read p n).interfaces))) :
    e ∈ applications (keptTemplates pr l3 p m) := by
  obtain ⟨⟨a, s⟩, ha, rfl⟩ := List.mem_map.mp he
  obtain ⟨t, ht, hw⟩ := List.mem_flatMap.mp ha
  refine List.mem_map.mpr ⟨(a, s), List.mem_flatMap.mpr ⟨t, List.mem_append_right _ ?_, hw⟩, rfl⟩
  obtain ⟨k, hk, rest⟩ := mem_interfaceTemplates.mp ht
  exact mem_interfaceTemplates.mpr ⟨k, near_read hs hm hn (List.mem_cons.mp hk), rest⟩

/-- At a declaration of `n`'s interface, the two graphs give one limit. -/
theorem within_near (hs : SourceFormat p) (hm : m ∈ p.unitModules)
    (hn : n ∈ (read p m).interfaces) {name : String} {start : List Argument} :
    WithinLimit (applications (keptTemplates pr l3 p m)) (.decl n name) start ↔
      WithinLimit (applications (interfaceTemplates pr l3 p (n :: (read p n).interfaces)))
        (.decl n name) start := by
  have close : ∀ {x y : DeclRef}, Walk (Step (applications (keptTemplates pr l3 p m))) x y →
      (∀ k name, x = .decl k name → Near p n k) → ∀ k name, y = .decl k name → Near p n k := by
    intro x y path
    induction path with
    | refl => exact id
    | next _ _ _ step _ ih =>
      obtain ⟨e, he, rfl, rfl⟩ := step
      exact fun home => ih (near_application hs hm hn he home).2
  have here : ∀ k x, DeclRef.decl n name = .decl k x → Near p n k := by
    rintro k x eq
    exact .inl (Modules.DeclRef.decl.inj eq).1.symm
  have keep := fun e (he : e ∈ applications (keptTemplates pr l3 p m)) path =>
    (near_application hs hm hn he (close path here)).1
  have back := fun e he (_ : Walk (Step (applications
      (interfaceTemplates pr l3 p (n :: (read p n).interfaces)))) (.decl n name) e.src) =>
    interface_application (pr := pr) (l3 := l3) hs hm hn (e := e) he
  exact ⟨within_reached keep back, within_reached back keep⟩

end L3.ExpansionLimit

open L3.ExpansionLimit

theorem expansionReadsInterfaces : ExpansionReadsInterfaces := by
  intro pr l3 p q m same
  have input := moduleInputDetermined p q m same
  constructor
  · simp only [moduleRefusal, interfaceRefusal, wholeRefusal, moduleTemplates, ownTemplates, input]
  · simp only [readsRefusal, moduleTemplates, input]

theorem expansionInterfacesAgree : ExpansionInterfacesAgree := by
  intro pr l3 p m hs hm
  have sp := L3.ModuleInput.supply hs hm
  rw [reads_within hs hm]
  constructor
  · intro h n hn
    refine (interface_within hs (sp.unit n hn)).mpr fun t ht => ?_
    obtain ⟨k, hk, rest⟩ := mem_interfaceTemplates.mp ht
    have limit := h t (mem_interfaceTemplates.mpr ⟨k, by rw [List.mem_singleton.mp hk]; exact hn, rest⟩)
    obtain ⟨f, d, _, _, _, rfl⟩ := rest
    cases List.mem_singleton.mp hk
    exact (within_near hs hm hn).mp limit
  · intro h t ht
    obtain ⟨n, hn, rest⟩ := mem_interfaceTemplates.mp ht
    have limit := (interface_within hs (sp.unit n hn)).mp (h n hn) t
      (mem_interfaceTemplates.mpr ⟨n, List.mem_singleton.mpr rfl, rest⟩)
    obtain ⟨f, d, _, _, _, rfl⟩ := rest
    exact (within_near hs hm hn).mpr limit

end Kernel
