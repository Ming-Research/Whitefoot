import Whitefoot.ReadProgram.StateInputs
import Whitefoot.ReadProgram.SourceProof
import Whitefoot.WindowRecords
import Whitefoot.WriteActs

/-! # The PRE-1 record of each application (OP-17) -/

namespace Kernel.ReadProgram

open WindowRecords

private def refIndices (ps : List Modules.Param) (n : Nat := 0) :=
  (ps.zipIdx n).filterMap fun (p, i) => if p.kind == "&" then some (p.name, i) else none

private def effects (op : WinOp) : EffRow :=
  (windowWrites op).map fun (x, r) => { cat := .writes, root := x, steps := r.code.getD [] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem records (op : WinOp) :
    ((Prelude.function? op.spelling).map fun f => (refIndices f.header.params, f.effectRow)) =
      some (windowRefs op, some (effects op)) := by
  cases op <;> decide +kernel

private def refsAt (ps : List (BoundaryParam Ty)) (n : Nat) :=
  (ps.zipIdx n).filterMap fun (p, i) => if p.mode == .owned then none else some (p.name, i)

private theorem params {read : Modules.Param → Option (BoundaryParam Ty)}
    (keeps : ∀ x p, read x = some p → p.name = x.name ∧ (p.mode == .owned) = !(x.kind == "&"))
    {xs : List Modules.Param} {ps : List (BoundaryParam Ty)} (h : xs.mapM read = some ps) (n : Nat) :
    refsAt ps n = refIndices xs n := by
  induction xs generalizing ps n with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨qs, hq, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨name, mode⟩ := keeps x p hp
    have tail := ih hq (n+1)
    unfold refsAt refIndices at tail ⊢
    simp only [List.zipIdx_cons, List.filterMap_cons, mode, name, tail]
    cases k : x.kind == "&" <;> rfl

private theorem specialized {op : WinOp} {ts : List Ty} {cs : List CArg} {inv : Inventory}
    {s : Prelude.Specialization} (h : Prelude.specializationOf op.spelling ts cs inv = some s) :
    windowParams s = windowRefs op ∧ s.fn.boundary.row = effects op ∧
    (∀ e ∈ s.fn.boundary.row, ∃ t, (s.fn.boundary.params.map fun p => (p.name, p.type)).lookup e.root = some t) := by
  obtain ⟨f, hf, found⟩ := Option.bind_eq_some_iff.mp h
  have record := records op
  rw [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at record
  unfold Prelude.Function.instantiate at found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨ps, hp, found⟩ := Option.bind_eq_some_iff.mp found
  have same : refsAt ps 0 = refIndices f.header.params := by
    refine params ?_ hp 0
    intro x p got
    obtain ⟨t, _, got⟩ := Option.bind_eq_some_iff.mp got
    cases got
    constructor
    · rfl
    · cases t <;> cases k : x.kind == "&" <;> rfl
  split at found
  · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨row, hr, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, guardOk, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    refine ⟨same.trans record.1, Option.some.inj (hr.symm.trans record.2), ?_⟩
    intro e he
    have valid : (row.all fun e => ps.any fun p => p.name == e.root && p.mode != .owned) = true := by
      unfold guard at guardOk
      split at guardOk
      · assumption
      · contradiction
    obtain ⟨p, mem, test⟩ := List.any_eq_true.mp (List.all_eq_true.mp valid e he)
    have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).1
    change ∃ t, (ps.map fun q => (q.name, q.type)).lookup e.root = some t
    cases lookup : (ps.map fun q => (q.name, q.type)).lookup e.root with
    | some t => exact ⟨t, rfl⟩
    | none =>
      have mem' : (e.root, p.type) ∈ ps.map fun q => (q.name, q.type) := List.mem_map.mpr ⟨p, mem, by rw [eq]⟩
      have off := List.lookup_eq_none_iff.mp lookup _ mem'
      simp at off
  · contradiction

private def project (inv : Inventory) (ps : List (String × Ty)) (es : EffRow) :=
  (es.filter (·.cat == .writes)).filterMap fun e =>
    ((ps.lookup e.root).bind (regionOf inv · e.steps)).map (e.root, ·)

/-- Unlike a general source row, these regions read back at any operand type. -/
private theorem project_effects (inv : Inventory) (ps : List (String × Ty)) (op : WinOp)
    (roots : ∀ e ∈ effects op, ∃ t, ps.lookup e.root = some t) :
    project inv ps (effects op) = windowWrites op := by
  have atRoot : ∀ x, (∃ e ∈ effects op, e.root = x) → ∃ t, ps.lookup x = some t := by
    rintro x ⟨e, he, rfl⟩
    exact roots e he
  cases op
  all_goals first
    | rfl
    | (obtain ⟨_, h⟩ := atRoot "window" ⟨_, List.mem_cons_self, rfl⟩
       unfold project
       simp only [effects, windowWrites, List.map_cons, List.map_nil, List.filter_cons,
         List.filter_nil, List.filterMap_cons, List.filterMap_nil, h, beq_self_eq_true, ↓reduceIte]
       rfl)
    | (obtain ⟨_, h⟩ := atRoot "cell" ⟨_, List.mem_cons_self, rfl⟩
       unfold project
       simp only [effects, windowWrites, List.map_cons, List.map_nil, List.filter_cons,
         List.filter_nil, List.filterMap_cons, List.filterMap_nil, h, beq_self_eq_true, ↓reduceIte]
       rfl)
    | (obtain ⟨_, h⟩ := atRoot "source" (by simp [effects, windowWrites])
       obtain ⟨_, k⟩ := atRoot "destination" (by simp [effects, windowWrites])
       unfold project
       simp only [effects, windowWrites, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
         List.filter_cons, List.filter_nil, List.filterMap_cons, List.filterMap_nil, h, k, beq_self_eq_true, ↓reduceIte]
       rfl)

end Kernel.ReadProgram
