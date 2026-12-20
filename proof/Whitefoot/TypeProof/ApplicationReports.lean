import Whitefoot.TypeProof.ArgumentChecks
import Whitefoot.TypeProof.ConstSources

/-! # Reports of the written applications in a module -/

namespace Kernel.L3.ApplicationReports
open Modules (Program Params ModId FileId DeclView Site TyW WTok)

variable {pr : Params} {l3 : L3Params} {p : Program} {m : ModId}
  {f : FileId} {d : DeclView} {sc : NameScope}

/-- Reuse the very typing state whose staged list feeds argumentReports. -/
theorem staged_mem (hd : (f, d) ∈ moduleDecls p m) {bad : Staged}
    (h : bad ∈ argumentFaults (NameScope.of pr l3 p m f d)) :
    bad ∈ moduleStaged pr l3 p m := by
  let scope := NameScope.of pr l3 p m f d
  let inv := Inventory.ofProgram pr l3 p
  unfold moduleStaged
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(scope, d, typeDeclState scope inv), ?_, ?_⟩))))
  · exact List.mem_map.mpr ⟨(scope, d), List.mem_map.mpr ⟨(f, d), hd, rfl⟩, rfl⟩
  · exact List.mem_append_left _ (List.mem_append_left _ h)

/-- The filter only drops a resolution candidate with a matching
CONST-1 payload. Keep the precise occurrence in that case. -/
theorem typed_mem {inv : Inventory} {typed : List Staged} {stage : Modules.Stage}
    {r : Modules.Rejection} (h : (stage, r) ∈ typed) :
    (stage, r) ∈ argumentReports sc inv typed ∨
    (stage = .resolution ∧ r.rule = "CONST-1" ∧ ∃ precise ∈ constResolution sc,
      precise.2.payload = r.payload ∧ precise ∈ argumentReports sc inv typed) := by
  by_cases replaced : (stage == .resolution && r.rule == "CONST-1" &&
      (constResolution sc).any fun x => x.2.payload == r.payload) = true
  · have stageEq : (stage == .resolution) = true ↔ stage = .resolution := by
      cases stage <;> decide
    simp only [Bool.and_eq_true, List.any_eq_true, stageEq, beq_iff_eq] at replaced
    obtain ⟨⟨s, rule⟩, precise, mem, payload⟩ := replaced
    exact .inr ⟨s, rule, precise, mem, payload, List.mem_append_right _ mem⟩
  · left
    unfold argumentReports
    refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, ?_⟩)
    · simp only [List.mem_append, h, true_or]
    · simp only [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr replaced

theorem typed_semantic {r : Modules.Rejection}
    (h : (Modules.Stage.semantic, r) ∈
      (typeDecl sc (Inventory.ofProgram sc.pr sc.l3 sc.p)).1) :
    (Modules.Stage.semantic, r) ∈ argumentFaults sc := by
  exact (typed_mem (sc := sc) (inv := Inventory.ofProgram sc.pr sc.l3 sc.p) h).resolve_right
    (fun bad => by cases bad.1)

private theorem application_mem {r : Modules.Rejection}
    (h : (Modules.Stage.semantic, r) ∈ applicationFaults sc sc.d) :
    (Modules.Stage.semantic, r) ∈ argumentFaults sc := by
  unfold argumentFaults argumentReports
  refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, rfl⟩)
  simp only [List.mem_append, h, or_true, true_or]

theorem introduction_reports (sc : NameScope) : IntroductionReports sc := by
  intro root pt parent pre q k rest written role r d group items tail take missing
  let site := (sc.d.sitesAt root pre.length parent).argument
  let bad := (Modules.Stage.semantic, condRej "FN-3" 3 site
    [q.text, "the application names no introduction in scope"])
  have localFault : introductionFault sc site r q k rest = some bad := by
    simp only [introductionFault, take, Option.bind_some, missing] <;> rfl
  have skip : (root == 0 && pre.length == 0 && sc.d.bindsTo.isSome) = false := by
    rcases role with h | h | h <;> simp [h]
  have report : bad ∈ applicationFaults sc sc.d := by
    unfold applicationFaults
    refine List.mem_flatMap.mpr ⟨_, indexed_iff.mpr written,
      List.mem_filterMap.mpr ⟨pre.length, List.mem_range.mpr ?_, ?_⟩⟩
    · simp
    · simp only [List.drop_left, skip, Bool.false_eq_true, ite_false, group]
      exact localFault
  exact ⟨localFault, report, application_mem report⟩

private theorem binding_use_report {root j : Nat} {pt w parent q n r b}
    (written : sc.d.constRoots[root]? = some (pt, w, parent)) (pos : 0 < j)
    (hit : w[j]? = some (WTok.name q n))
    (group : groupTarget sc pt parent q = some (.binding r b)) (nonempty : n ≠ 0) :
    Cites (argumentFaults sc) (sc.d.sitesAt root j parent).argument "FN-3" 3 := by
  refine ⟨[q.text, "a binding name takes no arguments"], application_mem ?_⟩
  unfold applicationFaults
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hit
  refine List.mem_flatMap.mpr ⟨_, indexed_iff.mpr written,
    List.mem_filterMap.mpr ⟨j, List.mem_range.mpr lt, ?_⟩⟩
  rw [List.drop_eq_getElem_cons lt, eq]
  simp [Nat.ne_of_gt pos, group, nonempty]

theorem binding_uses (hm : m ∈ p.unitModules) (hd : (f, d) ∈ moduleDecls p m) :
    let scope := NameScope.of pr l3 p m f d
    BindingUses scope (argumentFaults scope) := by
  intro scope root j pt w parent q n r b written pos hit target
  have refused := binding_use_report (sc := scope) written pos hit target
  refine ⟨?_, refused⟩
  intro pass
  by_cases h : n = 0
  · exact h
  obtain ⟨payload, mem⟩ := refused h
  have clean : argumentFaults scope = [] := ((pass m hm).2.2 f d hd).2.2
  rw [clean] at mem
  contradiction

end Kernel.L3.ApplicationReports
