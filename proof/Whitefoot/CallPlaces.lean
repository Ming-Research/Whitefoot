import Whitefoot.WriteActs
import Whitefoot.StateCallsAgree
import Whitefoot.DescribeProof.Returns.Positions

/-!
# From declared regions to substituted effects (EFF-1, EFF-5)

A region has at most one selection. Its code forgets whether an index
selects a segment, but keeps every position name. The supporting word of
a page count has already been chosen by Boundary.regionsRead.
-/

namespace Kernel.CallPlaces

open DescribeProof.Returns.Positions

private theorem plain (p : SPath) :
    (p.map SStep.code).map declaredStep = (p.map Sum.inl : List DeclaredStep).map some := by
  induction p with
  | nil => rfl
  | cons h t ih => cases h <;> simp only [List.map_cons, ih] <;> rfl

private theorem named {r : RowRegion} {p : List RStep} (h : writtenAs r p = true)
    {s : SRowSelection} (sel : r.selection = s) (one : s.declared = [.inr s]) :
    ∃ a, declaredStep a = some (.inr s) := by
  have eq := of_decide_eq_true h
  have mem : some (.inr s) ∈ p.map declaredStep := by
    rw [eq]
    simp [RowRegion.declared, sel, one]
  obtain ⟨a, _, ha⟩ := List.mem_map.mp mem
  exact ⟨a, ha⟩

private theorem unique {p q : List RStep} {ds : List DeclaredStep}
    (hp : p.map declaredStep = ds.map some) (hq : q.map declaredStep = ds.map some) : p = q := by
  induction ds generalizing p q with
  | nil => exact (List.map_eq_nil_iff.mp hp).trans (List.map_eq_nil_iff.mp hq).symm
  | cons d ds ih =>
    cases p <;> cases q <;> simp only [List.map_cons, List.cons.injEq, reduceCtorEq] at hp hq
    all_goals try contradiction
    exact congrArg₂ List.cons (declaredStep_injective (by rw [hp.1]; rfl) (hp.1.trans hq.1.symm)) (ih hp.2 hq.2)

/-- Each complete declared region has exactly the steps of its entry. -/
theorem code_of_written {r : RowRegion} {p : List RStep} (h : writtenAs r p = true) :
    r.code = some p := by
  obtain ⟨a, sel, b⟩ := r
  have make : ∀ xs : List RStep, xs.map declaredStep = sel.declared.map some →
      a.map SStep.code ++ xs ++ b.map SStep.code = p := by
    intro xs eq
    apply unique (ds := (RowRegion.mk a sel b).declared) _ (of_decide_eq_true h)
    simp only [RowRegion.declared, List.map_append, plain, eq]
  cases sel with
  | all =>
    obtain ⟨s, hs⟩ := named h (s := .all) rfl rfl
    cases s <;> simp [declaredStep] at hs
  | window x =>
    obtain ⟨s, hs⟩ := named h (s := .window x) rfl rfl
    cases s <;> simp [declaredStep] at hs
    case part w =>
      subst x
      have part : windowPart? (partWord w) = some w := by cases w <;> rfl
      simp only [RowRegion.code, part, Option.map_some]
      exact congrArg some (make [.part w] rfl)
  | whole => exact congrArg some (make [] rfl)
  | page i => exact congrArg some (make [.page i] rfl)
  | interval l u => exact congrArg some (make [.range l u] rfl)
  | segment i => exact congrArg some (make [.index i] rfl)
  | measure m => exact congrArg some (make [.measure m] rfl)

/-- Region comparison keeps the full list, including its order and multiplicities. -/
theorem codes_of_regions {ds : List (String × RowRegion)} {ps : List (String × List RStep)}
    (h : regionsWritten ds ps = true) :
    ds.map (fun (x, r) => (x, r.code)) = ps.map (fun (x, p) => (x, some p)) := by
  induction ds generalizing ps with
  | nil => cases ps <;> simp_all [regionsWritten]
  | cons d ds ih =>
    obtain ⟨x, r⟩ := d
    cases ps with
    | nil => simp [regionsWritten] at h
    | cons a ps =>
      obtain ⟨y, p⟩ := a
      simp only [regionsWritten, Bool.and_eq_true, beq_iff_eq] at h
      rw [List.map_cons, List.map_cons, ih h.2]
      simp only [h.1.1, code_of_written h.1.2]

/-- Positions take their actual values, and a body's window parts stand
for all slots it may reach. -/
def atCall (body : Bool) (f : String → String) : RStep → RStep
  | .index x => .index (f x)
  | .range l u => .range (f l) (f u)
  | .page x => .page (f x)
  | s => if body then s.duringCall else s

private theorem path_code (p : SPath) (body : Bool) (f : String → String) :
    (p.map (step f)).map SStep.code = (p.map SStep.code).map (atCall body f) := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro s _
  cases s <;> cases body <;> rfl

theorem substitute_code (body : Bool) (f : String → String) (r : RowRegion)
    {p : List RStep} (h : r.code = some p) :
    (if body then (substitute f r).reached else substitute f r).code = some (p.map (atCall body f)) := by
  obtain ⟨a, sel, b⟩ := r
  have paths := fun q => path_code q body f
  have window : ∀ x w, windowPart? x = some w → x = partWord w := by
    intro x w e
    unfold windowPart? at e
    split at e <;> simp_all [partWord]
  have both : ∀ xs ys : List RStep, ys = xs.map (atCall body f) →
      (a.map (step f)).map SStep.code ++ ys ++ (b.map (step f)).map SStep.code =
        (a.map SStep.code ++ xs ++ b.map SStep.code).map (atCall body f) := by
    intro xs ys same
    rw [paths, paths, same, List.map_append, List.map_append]
  cases sel with
  | window x =>
    cases e : windowPart? x with
    | none => simp [RowRegion.code, e] at h
    | some w =>
      have eq := window x w e
      subst x
      simp only [RowRegion.code, e, Option.map_some, Option.some.injEq] at h
      subst p
      have same := both [.part w] _ rfl
      cases w <;> cases body <;> exact congrArg some same
  | all => cases h
  | whole =>
    cases h
    cases body <;> exact congrArg some (both [] _ rfl)
  | interval l u =>
    cases h
    cases body <;> exact congrArg some (both [.range l u] _ rfl)
  | measure m =>
    cases h
    cases body <;> exact congrArg some (both [.measure m] _ rfl)
  | page i =>
    cases h
    cases body <;> exact congrArg some (both [.page i] _ rfl)
  | segment i =>
    cases h
    cases body <;> exact congrArg some (both [.index i] _ rfl)

end Kernel.CallPlaces
