import Whitefoot.TypeProof.ReportModules
import Whitefoot.TypeProof.ReportStages

/-! # Part L3, piece 11, part 4b (#1327)

The reports a passing verdict clears, and the source records that erasing a
typed program recovers. `ModuleInputCompose.lean` joins them to give
`ModuleReportSources`. -/

namespace Kernel
namespace L3

open Modules (ModId FileId BoundUnit ModuleJudgment Select ItemView RecordView)

variable {pr : Modules.Params} {l3 : L3Params} {sel : Select} {q : Modules.Program} {u : BoundUnit}

private theorem noMembers {α : Type} {xs : List α} (h : ∀ x ∈ xs, False) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x _ => exact (h x List.mem_cons_self).elim

/-- The first selection covers the whole unit before semantics. The
second selection covers one module at a time, until a rejection. -/
theorem cleanJudgments {others : List ModuleJudgment}
    (selects : Modules.SelectsByContent sel)
    (verdict : Modules.unitVerdicts pr sel others q u.modules [] = none)
    (m : ModId) (hm : m ∈ u.modules) :
    ∀ j ∈ Modules.chapter5Judgments pr ++ others, j.judge q m = [] := by
  let js := Modules.chapter5Judgments pr ++ others
  let reports := Modules.tagged js q
  simp only [Modules.unitVerdicts] at verdict
  split at verdict
  · contradiction
  rename_i front
  have early := (selects.2.2 _).mp front
  have late := (selects.2.2 _).mp (List.findSome?_eq_none_iff.mp verdict m hm)
  have clean : reports m = [] := by
    apply noMembers
    intro x hx
    cases stage : x.1 == Modules.Stage.semantic with
    | true =>
      have bad : x ∈ (reports m).filter (·.1 == .semantic) := List.mem_filter.mpr ⟨hx, stage⟩
      rw [late] at bad
      contradiction
    | false =>
      have bad : x ∈ [] ++ (u.modules.flatMap reports).filter (·.1 != .semantic) :=
        List.mem_append_right _ (List.mem_filter.mpr
          ⟨List.mem_flatMap.mpr ⟨m, hm, hx⟩, by
            change (!(x.1 == Modules.Stage.semantic)) = true
            rw [stage]
            rfl⟩)
      rw [early] at bad
      contradiction
  intro j hj
  exact List.map_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp clean j hj)

/-- An occurrence-level lookup replaces a coarse CONST-1 report only
when it also contributes a report to the final list. -/
private theorem noTyping {sc : NameScope} {inv : Inventory} {typed : List Staged}
    (h : argumentReports sc inv typed = []) : typed = [] := by
  simp only [argumentReports] at h
  obtain ⟨coarse, names⟩ := List.append_eq_nil_iff.mp h
  have keep (xs : List Staged) : xs.filter (fun _ => true) = xs :=
    List.filter_eq_self.mpr fun _ _ => rfl
  simp only [names, List.any_nil, Bool.and_false, Bool.not_false, keep,
    List.append_eq_nil_iff] at coarse
  exact coarse.1.1.1.1.1.1.1.1

private theorem noQuestion {α β : Type} {xs : List α} {f : α → Option β}
    (h : (xs.findSome? f).toList = []) : ∀ x ∈ xs, f x = none := by
  apply List.findSome?_eq_none_iff.mp
  cases e : xs.findSome? f with
  | none => rfl
  | some _ => rw [e] at h; contradiction

theorem details {p : Modules.Program} {m : ModId} (h : moduleStaged pr l3 p m = []) :
    bindingCycleFaults pr l3 p m = [] ∧
    ∀ f d, (f, d) ∈ moduleDecls p m → DeclarationReports (NameScope.of pr l3 p m f d) := by
  simp only [moduleStaged, ModuleChecks.staged, moduleChecks] at h
  obtain ⟨rest, _⟩ := List.append_eq_nil_iff.mp h
  obtain ⟨rest, _⟩ := List.append_eq_nil_iff.mp rest
  obtain ⟨rest, _⟩ := List.append_eq_nil_iff.mp rest
  obtain ⟨per, cycles⟩ := List.append_eq_nil_iff.mp rest
  refine ⟨cycles, ?_⟩
  intro f d hd
  let sc := NameScope.of pr l3 p m f d
  let inv := Inventory.ofProgram pr l3 p
  have check := List.flatMap_eq_nil_iff.mp per (sc, d, typeDeclState sc inv)
    (List.mem_map.mpr ⟨(sc, d), List.mem_map.mpr ⟨(f, d), hd, rfl⟩, rfl⟩)
  obtain ⟨argsSlots, questions⟩ := List.append_eq_nil_iff.mp check
  obtain ⟨args, slots⟩ := List.append_eq_nil_iff.mp argsSlots
  refine ⟨args, noTyping args, List.flatMap_eq_nil_iff.mp slots, ?_⟩
  intro _ q s mem
  exact noQuestion (List.map_eq_nil_iff.mp questions) (q, s) mem

theorem allStages {xs : List Staged} (stages : TypingState.Stages xs)
    (res : (xs.filter (·.1 == .resolution)).map (·.2) = [])
    (sem : (xs.filter (·.1 == .semantic)).map (·.2) = []) :
    xs = [] := by
  apply noMembers
  intro x hx
  rcases stages x hx with h | h
  · exact List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp res) x hx (by rw [h]; rfl)
  · exact List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp sem) x hx (by rw [h]; rfl)

/-! ## Recovering the source -/

private def fill (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) (f : FileId) :
    ItemView → ItemView × List Modules.Use := fun
  | .decl d =>
    let (d', us) := typedDecl pr l3 (Inventory.ofProgram pr l3 p) p m f d
    (.decl d', us)
  | it => (it, [])

private theorem filled (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) (f : FileId)
    (i : ItemView) :
    (fill pr l3 p m f i).1.untyped = i.untyped ∧
      ∀ u ∈ (fill pr l3 p m f i).2, u.kind.path? = none := by
  cases i with
  | aliasItem | heap => exact ⟨rfl, fun _ h => nomatch h⟩
  | decl d =>
    simp only [fill, typedDecl]
    split
    · exact ⟨rfl, (TypingState.declarationOutputs _ _).2⟩
    · exact ⟨rfl, fun _ h => nomatch h⟩

private theorem record (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) (m : ModId) (f : FileId)
    (r : RecordView) :
    let items := r.items.map (fill pr l3 p m f)
    ({ r with items := items.map (·.1), uses := r.uses ++ items.flatMap (·.2) } : RecordView).untyped =
      r.untyped := by
  have items : ((r.items.map (fill pr l3 p m f)).map (·.1)).map ItemView.untyped =
      r.items.map ItemView.untyped := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun i _ => (filled pr l3 p m f i).1
  have uses : (((r.items.map (fill pr l3 p m f)).flatMap (·.2)).filter
      fun u => u.kind.path?.isSome) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro u hu
    obtain ⟨x, hx, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    simp [(filled pr l3 p m f i).2 u hu]
  simp only [RecordView.untyped, items, List.filter_append, uses, List.append_nil]

/-- Filling a view preserves its written projection, even if the input
already contained results of typing. -/
theorem untypedTyped (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program) :
    (p.typed pr l3).untyped = p.untyped := by
  have same : (p.typed pr l3).untyped.records = p.untyped.records := by
    simp only [Modules.Program.untyped, Modules.Program.typed]
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨f, r⟩ _
    dsimp only [Function.comp_apply]
    split
    · rename_i m _
      exact congrArg (fun t => (f, t)) (record pr l3 p m f r)
    · rfl
  have e : (p.typed pr l3).untyped = { p with records := (p.typed pr l3).untyped.records } := rfl
  exact e.trans (congrArg (fun rs => { p with records := rs }) same)

theorem SourceFormat.untyped_eq {p : Modules.Program} (src : SourceFormat p) : p.untyped = p := by
  have e : p.untyped = { p with records := p.untyped.records } := rfl
  rw [e, src.unfilled]

theorem roundTrip (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program)
    (src : SourceFormat p) : (p.typed pr l3).untyped = p :=
  (untypedTyped pr l3 p).trans src.untyped_eq

end L3

end Kernel
