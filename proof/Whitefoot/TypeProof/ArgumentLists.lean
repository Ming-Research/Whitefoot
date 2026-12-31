module

public import Whitefoot.TypeProof.ArgumentInduction
public import Whitefoot.TypeProof.ArgumentSlices
public import Whitefoot.TypeProof.TypingState
public import Whitefoot.TypeProof.ElaboratedShapes

/-! # The argument lists checked as whole items by TYPE-8 -/

@[expose] public section


namespace Kernel.L3.ArgumentExpansion

open Modules (CallW DeclView Site TyW WTok)
variable {d : DeclView} {sc : NameScope} {pt : Point} {s : Site} {ws : List TyW} {w : TyW}

/-- Each list is read at the point and enclosing site of its writer.
An entry qualifier belongs to the introduction, outside its trailing list. -/
inductive Actuals (d : DeclView) : Point → Site → List TyW → Prop where
  | binding {s : Site} {ws : List TyW} : BindingList d s ws → Actuals d none s ws
  | initializer (c : CallW) : c ∈ d.initializerCalls → Actuals d none c.site c.bare
  | call (i : Nat) (c : CallW) {ws : List TyW} : (i, c) ∈ d.writtenCalls →
      (ws = c.bare ∨ ws = c.targs) → Actuals d (some i) c.site ws

theorem Actuals.complete (role : Actuals d pt s ws) (shape : SourceRecord.shape d = true) :
    ∀ w ∈ ws, SourceRecord.arguments 1 w = true := by
  cases role with
  | binding list => exact list.complete shape
  | initializer c hc => exact List.all_eq_true.mp (Resolution.call_shape shape hc).2
  | call i c hc which =>
    simp only [SourceRecord.shape, Bool.and_eq_true, and_assoc] at shape
    obtain ⟨_, _, _, _, _, _, _, _, calls, _⟩ := shape
    have ok := List.all_eq_true.mp calls (i, c) hc
    simp only [Bool.and_eq_true] at ok
    rcases which with rfl | rfl
    · exact List.all_eq_true.mp ok.1.2
    · exact List.all_eq_true.mp ok.2

private theorem written_call {i : Nat} {c : CallW} (hc : (i, c) ∈ d.writtenCalls)
    (mem : w ∈ c.bare ++ c.targs) : (some i, w, c.site) ∈ nonInitializerItems d := by
  simp only [nonInitializerItems, Modules.DeclView.writtenTypes, List.mem_append]
  exact .inl (.inl (.inl (.inl (.inr (List.mem_flatMap.mpr
    ⟨(i, c), hc, List.mem_map.mpr ⟨w, mem, rfl⟩⟩)))))

theorem Actuals.written (role : Actuals d pt s ws) (mem : w ∈ ws) :
    (pt, w, s) ∈ expansionItems d := by
  cases role with
  | binding list => exact List.mem_append_left _ (list.written mem)
  | initializer c hc => exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨c, hc, List.mem_map.mpr ⟨w, mem, rfl⟩⟩)
  | call i c hc which =>
    apply List.mem_append_left
    apply written_call hc
    rcases which with rfl | rfl
    · exact List.mem_append_left _ mem
    · exact List.mem_append_right _ mem

theorem expansion_row (mem : (pt, w, s) ∈ expansionItems d) :
    ∃ pre tail : TyW, (pt, pre ++ (w ++ tail), s) ∈ rawItems d := by
  rcases List.mem_append.mp mem with row | init
  · exact ⟨[], [], by simpa using
      (show (pt, w, s) ∈ rawItems d from List.mem_append_left _ row)⟩
  obtain ⟨c, hc, inner⟩ := List.mem_flatMap.mp init
  obtain ⟨v, hv, eq⟩ := List.mem_map.mp inner
  cases eq
  obtain ⟨before, after, cut⟩ := List.append_of_mem hv
  refine ⟨.name c.callee c.bare.length :: before.flatten, after.flatten, List.mem_append_right _
    (List.mem_map.mpr ⟨c, hc, ?_⟩)⟩
  simp only [cut, List.flatten_append, List.flatten_cons, List.cons_append]

/-- A child has at least the synthetic head in front of it. Hence
applicationFaults visits it even when the head has a separate judgment. -/
theorem argument_slice (written : (pt, w, s) ∈ expansionItems d)
    (head : WTok) (mem : w ∈ ws) (root : (pt, head :: ws.flatten, s) ∈ d.constRoots) :
    Slice d pt s w := by
  obtain ⟨j, pos⟩ := List.mem_iff_getElem?.mp root
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  refine ⟨expansion_row written, j, head :: before.flatten, after.flatten, ?_, .inl (by simp)⟩
  simpa only [List.flatten_append, List.flatten_cons, List.cons_append] using pos

private theorem in_roots {row : ConstRoot} (mem : row ∈ d.applicationRoots) : row ∈ d.constRoots := by
  simp only [Modules.DeclView.constRoots, List.mem_append, mem, or_true, true_or]

theorem entry_slice {e : Modules.BindEntry} (he : e ∈ d.entries)
    (mem : w ∈ e.qualifier ++ e.targs) : Slice d none e.site w := by
  have written : (none, w, e.site) ∈ expansionItems d :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨w, mem, rfl⟩⟩)))
  exact argument_slice written (.fnArg e.fn e.targs.length e.qualifier.length) mem
    (in_roots (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)))

theorem Actuals.slice (role : Actuals d pt s ws) (mem : w ∈ ws) : Slice d pt s w := by
  have written := role.written mem
  cases role with
  | binding list =>
    rcases list with ⟨rfl, q, app⟩ | ⟨e, he, rfl, rfl⟩
    · apply argument_slice written (.name q ws.length) mem
      simp [Modules.DeclView.constRoots, Modules.DeclView.constHeader,
        Modules.DeclView.constHeaderPrefix, app, appRoot]
    · exact entry_slice he (List.mem_append_right _ mem)
  | initializer c hc =>
    apply argument_slice written (.name c.callee c.bare.length) mem
    apply in_roots
    simp only [Modules.DeclView.applicationRoots, List.mem_append]
    exact .inl (.inl (.inl (List.mem_map.mpr ⟨c, hc, rfl⟩)))
  | call i c hc which =>
    have ne : ws.isEmpty = false := by cases ws <;> first | contradiction | rfl
    rcases which with rfl | rfl
    · apply argument_slice written (.name c.callee c.bare.length) mem
      apply in_roots
      simp only [Modules.DeclView.applicationRoots, List.mem_append]
      refine .inl (.inl (.inr (List.mem_flatMap.mpr ⟨(i, c), hc, ?_⟩)))
      apply List.mem_append_right
      simp [ne, appRoot]
    · apply argument_slice written (.fnArg c.callee c.targs.length) mem
      apply in_roots
      simp only [Modules.DeclView.applicationRoots, List.mem_append]
      refine .inl (.inl (.inr (List.mem_flatMap.mpr ⟨(i, c), hc, ?_⟩)))
      apply List.mem_append_left
      simp [ne, appRoot]

theorem Actuals.placed (role : Actuals sc.d pt s ws) (checks : Clean sc)
    (mem : w ∈ ws) {t : Ty} (ok : shapeTy sc pt s w = .ok t) :
    noPlaceForms (Inventory.ofProgram sc.pr sc.l3 sc.p) t = [] := by
  have all := checks.forms
  simp only [writtenType8Faults, List.append_eq_nil_iff] at all
  have each := List.flatMap_eq_nil_iff.mp all.1.1.1.1.1.1
  have valid := each (pt, w, s) (by
    simp only [List.mem_append]
    cases role with
    | binding list =>
      rcases list with ⟨rfl, q, app⟩ | ⟨e, he, rfl, rfl⟩
      · exact .inl (.inl (.inr (List.mem_map.mpr ⟨w, by simpa [app] using mem, rfl⟩)))
      · exact .inl (.inr (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨w, mem, rfl⟩⟩))
    | initializer c hc =>
      exact .inr (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨w, mem, rfl⟩⟩)
    | call i c hc which =>
      refine .inl (.inl (.inl (.inl (List.mem_flatMap.mpr
        ⟨(i, c), hc, List.mem_map.mpr ⟨w, ?_, rfl⟩⟩))))
      rcases which with rfl | rfl
      · exact List.mem_append_left _ mem
      · exact List.mem_append_right _ mem)
  refine noPlaceForms_written ok fun u read => ?_
  simp only [read, List.map_eq_nil_iff] at valid
  exact TypingState.placed_of_type8 valid

end Kernel.L3.ArgumentExpansion
