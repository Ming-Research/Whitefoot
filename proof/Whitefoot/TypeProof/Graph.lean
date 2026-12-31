module

public import Whitefoot.TypeProof.GraphEdges

/-! # FN-6 is decided by the written graph (L3, piece 12)

The two report directions need no formation premise. The argument checks
in Formed let us isolate these reports in chapter 6's ordered list. -/

@[expose] public section


namespace Kernel
namespace L3.WrittenGraph
open Modules (ModId DeclRef)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : ModId}
  {es : List Dependency} {e : Dependency} {i : Nat} {a : Argument}

theorem mem_changes : (i, a) ∈ changes e ↔
    e.args[i]? = some a ∧ admitted (header e.scope) (header e.receiver) i a = false := by
  simp only [changes, Discovery.mem_positions, ArgumentTable.closed_roots]
  constructor
  · rintro ⟨j, b, hb, h⟩
    rw [ArgumentTable.check_eq _ _ _ j b (List.mem_of_getElem? hb)] at h
    cases eq : admitted (header e.scope) (header e.receiver) j b <;> simp [eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hb, eq⟩
  · rintro ⟨ha, bad⟩
    exact ⟨i, a, ha, by rw [ArgumentTable.check_eq _ _ _ i a (List.mem_of_getElem? ha), bad]; simp⟩

theorem mem_candidates : (e, i, a) ∈ candidates es m ↔
    e ∈ es ∧ e.scope.m = m ∧ e.args[i]? = some a ∧
      admitted (header e.scope) (header e.receiver) i a = false := by
  constructor
  · intro h
    obtain ⟨d, hd, hx⟩ := List.mem_flatMap.mp h
    split at hx
    · rename_i hm
      obtain ⟨ia, hi, eq⟩ := List.mem_map.mp hx
      cases eq
      exact ⟨hd, hm, mem_changes.mp hi⟩
    · contradiction
  · rintro ⟨he, hm, ha⟩
    refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
    simp only [hm, ↓reduceIte]
    exact List.mem_map.mpr ⟨_, mem_changes.mpr ha, rfl⟩

private theorem arc_iff (edges : ∀ e, e ∈ es ↔ DependencyIn pr l3 p [m] e) (x y : DeclRef) :
    (x, y) ∈ es.map (fun d => (d.src, d.dst)) ↔ Arc pr l3 p m x y := by
  simp only [List.mem_map, Prod.mk.injEq, edges, Arc]

private theorem routes (edges : ∀ e, e ∈ es ↔ DependencyIn pr l3 p [m] e)
    (q x : DeclRef) (qs : List DeclRef) :
    let ps := paths (es.map fun d => (d.src, d.dst)) qs
    (∀ path, ((q, x), path) ∈ ps → q ∈ qs ∧ Walk (Arc pr l3 p m) x q ∧
      Route (Arc pr l3 p m) q x path) ∧
    (q ∈ qs → Walk (Arc pr l3 p m) x q → ∃ path, ((q, x), path) ∈ ps) :=
  paths_spec (q := q) (route := Route (Arc pr l3 p m) q) qs (arc_iff edges)
    rfl (fun _ _ _ h t => ⟨h, t⟩) x

theorem report_complete (edges : ∀ e, e ∈ es ↔ DependencyIn pr l3 p [m] e)
    (bad : Invalid pr l3 p e i) (hm : e.scope.m = m) :
    ∃ r, (Modules.Stage.semantic, r) ∈ faults es m ∧ ReportsChange pr l3 p e i r := by
  subst m
  obtain ⟨he, back, a, ha, no⟩ := bad
  have hc := mem_candidates.mpr ⟨(edges e).mpr he, rfl, ha, no⟩
  have search := routes edges e.src e.dst ((candidates es e.scope.m).map fun b => b.1.src)
  obtain ⟨path, hp⟩ := search.2 (List.mem_map.mpr ⟨(e, i, a), hc, rfl⟩) back
  refine ⟨report e i a path, ?_, rfl, rfl, rfl, path, a, (search.1 _ hp).2.2, ha, rfl⟩
  exact List.mem_flatMap.mpr ⟨(e, i, a), hc, List.mem_map.mpr ⟨path, mem_atKey.mpr hp, rfl⟩⟩

theorem report_sound (edges : ∀ e, e ∈ es ↔ DependencyIn pr l3 p [m] e)
    {x : Staged} (hx : x ∈ faults es m) :
    x.1 = .semantic ∧ ∃ e : Dependency, ∃ i, e.scope.m = m ∧
      Invalid pr l3 p e i ∧ ReportsChange pr l3 p e i x.2 := by
  obtain ⟨⟨e, i, a⟩, hc, hr⟩ := List.mem_flatMap.mp hx
  obtain ⟨path, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨he, hm, ha, no⟩ := mem_candidates.mp hc
  subst m
  have search := routes edges e.src e.dst ((candidates es e.scope.m).map fun b => b.1.src)
  obtain ⟨_, back, route⟩ := search.1 path (mem_atKey.mp hp)
  exact ⟨rfl, e, i, rfl, ⟨(edges _).mp he, back, a, ha, no⟩, rfl, rfl, rfl, path, a, route, ha, rfl⟩

theorem supplier_module {ms : List ModId} {r : DeclRef} {sc : NameScope} {s : Modules.Site}
    (h : Supplies pr l3 p ms r i sc s a) : sc.m ∈ p.unitModules ∧ sc.m ∈ ms := by
  induction h with
  | binds _ _ _ _ _ _ _ _ hs hm _ _ => exact ⟨(GeneratedProof.scope_name hs).1, hm⟩
  | forward _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

theorem dependency_module {ms : List ModId} (h : DependencyIn pr l3 p ms e) :
    e.scope.m ∈ p.unitModules ∧ e.scope.m ∈ ms := by
  obtain ⟨src, hs, _, hm, _, (⟨eq, _⟩ | ⟨_, _, supply⟩)⟩ := h
  · rw [eq]
    exact ⟨(GeneratedProof.scope_name hs).1, hm⟩
  · exact supplier_module supply

/-! ## Isolating the ordered FN-6 subsequence -/

private theorem slotRule (slot : ConstSlot) {x : Staged} (hx : x ∈ slot.faults) :
    x.2.rule = "CONST-1" := by
  simp only [ConstSlot.faults, constSemantics] at hx
  split at hx
  · rw [List.mem_singleton.mp hx] <;> rfl
  split at hx
  · obtain ⟨_, _, ht⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hx)
    split at ht <;> try contradiction
    split at ht <;> try contradiction
    rw [← Option.some.inj ht] <;> rfl
  split at hx
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    rw [Option.mem_toList, constTermFault] at hr
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hr
    rfl
  split at hx
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    rw [Option.mem_toList, const4Fault] at hr
    split at hr <;> try contradiction
    cases hr
    rfl
  · contradiction

private theorem placementRule {inv : Inventory} {S : PlaceTable} {qs : List LocatedQuestion} {r : Modules.Rejection}
    (h : r ∈ placementReportsIn inv S qs) : r.rule = "TYPE-9" := by
  rw [placementReportsIn, Option.mem_toList] at h
  obtain ⟨⟨q, site⟩, _, hx⟩ := List.exists_of_findSome?_eq_some h
  simp only [judgeType9In, List.map_cons, List.map_nil] at hx
  repeat' first | contradiction | (cases hx; rfl) | split at hx

private theorem from_dedup {α : Type} [BEq α] {xs : List α} {x : α}
    (h : x ∈ Modules.dedup xs) : x ∈ xs := by
  suffices ∀ acc : List α, x ∈ xs.foldl (fun a b => if a.contains b then a else a ++ [b]) acc →
      x ∈ acc ∨ x ∈ xs by
    exact (this [] h).resolve_left (by simp)
  clear h
  induction xs with
  | nil => exact fun _ hx => .inl hx
  | cons a xs ih =>
    intro acc hx
    rw [List.foldl_cons] at hx
    rcases ih _ hx with first | rest
    · split at first
      · exact .inl first
      · rcases List.mem_append.mp first with old | new
        · exact .inl old
        · exact .inr (List.mem_cons.mpr (.inl (List.mem_singleton.mp new)))
    · exact .inr (List.mem_cons_of_mem _ rest)

private theorem layoutRule {inv : Inventory} {ds : List (ModId × Modules.FileId × Modules.DeclView)}
    {order : Modules.FileId → Nat} {r : Modules.Rejection}
    (h : r ∈ layoutCycleFaults pr l3 p inv ds order m) : r.rule = "TYPE-2" := by
  simp only [layoutCycleFaults, LayoutReports.faults] at h
  obtain ⟨_, _, eq⟩ := List.mem_filterMap.mp (from_dedup h)
  split at eq <;> try contradiction
  simp only [LayoutReports.report] at eq
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq
  rfl

private theorem constRule {inv : Inventory} {cp : ConstProgram} {rule st site payload repair}
    (h : judgeConst2 inv cp = .reject rule st site payload repair) : rule = "CONST-2" := by
  simp only [judgeConst2] at h
  repeat' first | contradiction | (cases h; rfl) | split at h

def isFN6 (x : Staged) := x.2.rule == "FN-6"

def Other (xs : List Staged) : Prop := ∀ x ∈ xs, x.2.rule ≠ "FN-6"

private theorem otherEmpty {xs : List Staged} (h : xs = []) : Other xs := by
  subst xs
  simp [Other]

private theorem otherSingle {x : Staged} (h : x.2.rule ≠ "FN-6") : Other [x] := by
  simpa [Other] using h

private theorem otherAppend {xs ys : List Staged} (h : Other xs) (k : Other ys) :
    Other (xs ++ ys) :=
  fun x hx => (List.mem_append.mp hx).elim (h x) (k x)

private theorem otherFlat {α : Type} {xs : List α} {f : α → List Staged}
    (h : ∀ a ∈ xs, Other (f a)) : Other (xs.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, mem⟩ := List.mem_flatMap.mp hx
  exact h a ha x mem

private theorem otherSemantic {rs : List Modules.Rejection}
    (h : ∀ r ∈ rs, r.rule ≠ "FN-6") :
    Other (rs.map fun r => (Modules.Stage.semantic, r)) := by
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact h r hr

private theorem otherConst (inv : Inventory) (ds : List (Modules.FileId × Modules.DeclView))
    (written : List (String × Modules.Site)) (cp : ConstProgram) :
    Other (constReports inv ds written cp) := by
  unfold constReports
  dsimp only
  split
  · rename_i h
    refine otherSingle ?_
    exact fun eq => (by decide : "CONST-2" ≠ "FN-6") ((constRule h).symm.trans eq)
  · exact otherEmpty rfl

private theorem otherParams (sc : NameScope) : Other (constParamFaults sc) := by
  refine otherFlat fun g _ => ?_
  dsimp only
  have fault : Other [((.semantic, condRej "CONST-1" 5 (g.site.getD sc.d.site)
      [g.name, argumentSpelling g.ty]) : Staged)] :=
    otherSingle (by decide : "CONST-1" ≠ "FN-6")
  split
  · split
    · exact otherEmpty rfl
    · exact fault
  · exact fault
  · exact otherEmpty rfl

private theorem onlyFinal {xs ys : List Staged} (h : Other xs)
    (all : ys.filter isFN6 = ys) : ys = (xs ++ ys).filter isFN6 := by
  have empty : xs.filter isFN6 = [] :=
    List.filter_eq_nil_iff.mpr fun x hx yes => h x hx (beq_iff_eq.mp yes)
  rw [List.filter_append, empty, List.nil_append, all]

theorem single_unit (hm : m ∈ p.unitModules) : ∀ n ∈ [m], n ∈ p.unitModules := by
  intro n hn
  rw [List.mem_singleton.mp hn]
  exact hm

theorem module_filter (args : ArgumentsPass pr l3 p) (hm : m ∈ p.unitModules) :
    faults (build pr l3 p [m]) m = (moduleStaged pr l3 p m).filter isFN6 := by
  let facts := args m hm
  have all : (faults (build pr l3 p [m]) m).filter isFN6 = faults (build pr l3 p [m]) m := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨_, _, _, _, _, rep⟩ := report_sound (pr := pr) (l3 := l3) (p := p) (m := m)
      (fun _ => mem_build (single_unit hm)) hx
    exact beq_iff_eq.mpr rep.1
  simp only [moduleStaged]
  refine onlyFinal (otherAppend (otherAppend (otherAppend ?_ (otherEmpty facts.2.1)) ?_) ?_) all
  · refine otherFlat ?_
    intro row hrow
    obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨⟨f, d⟩, hd, rfl⟩ := List.mem_map.mp hp
    refine otherAppend (otherAppend (otherAppend (otherEmpty (facts.2.2 f d hd).2.2) ?_) ?_)
      (otherParams _)
    · refine otherFlat ?_
      intro slot _ x hx
      rw [slotRule slot hx]
      decide
    · refine otherSemantic ?_
      intro r hr
      rw [placementRule hr]
      decide
  · refine otherSemantic ?_
    intro r hr
    rw [layoutRule hr]
    decide
  · unfold ModuleChecks.const2
    split <;> exact otherConst _ _ _ _

def decision : GraphOps := ⟨build, faults⟩

theorem decides (args : ArgumentsPass pr l3 p) : GraphDecides decision pr l3 p := by
  -- Name `build` and `faults` directly, so no unification unfolds either.
  simp only [GraphDecides, decision]
  refine ⟨fun e => mem_build (fun _ h => h), fun m hm => ?_⟩
  have edges : ∀ e, e ∈ build pr l3 p [m] ↔ DependencyIn pr l3 p [m] e :=
    fun e => mem_build (single_unit hm)
  exact ⟨edges, module_filter args hm,
    fun _ _ h he => report_complete edges h he,
    fun _ hx => report_sound edges hx⟩

theorem passes_iff (args : ArgumentsPass pr l3 p) :
    PassesFN6 pr l3 p ↔ ∀ e i, ¬ Invalid pr l3 p e i := by
  constructor
  · intro pass e i bad
    have hm := (dependency_module bad.1).1
    obtain ⟨r, hr, _⟩ := report_complete
      (es := build pr l3 p [e.scope.m]) (fun _ => mem_build (single_unit hm)) bad rfl
    rw [module_filter args hm] at hr
    have hx := List.mem_filter.mp hr
    exact pass _ hm _ hx.1 (beq_iff_eq.mp hx.2)
  · intro legal m hm x hx eq
    have mem : x ∈ faults (build pr l3 p [m]) m := by
      rw [module_filter args hm]
      exact List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr eq⟩
    obtain ⟨_, e, i, _, bad, _⟩ := report_sound (fun _ => mem_build (single_unit hm)) mem
    exact legal e i bad

end L3.WrittenGraph

theorem writtenEdges : WrittenEdges :=
  ⟨L3.WrittenGraph.decision, fun _ _ _ h =>
    ⟨L3.WrittenGraph.decides h.arguments, L3.WrittenGraph.passes_iff h.arguments⟩⟩

end Kernel
