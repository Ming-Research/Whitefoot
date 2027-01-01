module

public import Whitefoot.ReadProgram.ReaderProof

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
local instance nameTableEq : DecidableEq Ty := Ty.decEq

private theorem keys {α β : Type} {xs : List α} {ys : List (String × β)}
    {f : α → Option (String × β)} (name : α → String)
    (ok : ∀ x y, f x = some y → y.1 = name x) (read : xs.mapM f = some ys) :
    ys.map Prod.fst = xs.map name := by
  induction xs generalizing ys with
  | nil => cases read; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at read
    obtain ⟨y, hy, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨ys, rest, read⟩ := Option.bind_eq_some_iff.mp read
    cases read
    rw [List.map_cons, List.map_cons, ok x y hy, ih rest]

theorem signature_keys {b : Built} {o : Outer} {prm : RowParams} {I : ChapterInput}
    {inp : ReadBodies.Inputs Ty} (read : bodyInputs b o prm I = some inp) :
    inp.sigs.map Prod.fst = (functionsOf b o (fun _ => none)).map Fn.name := by
  unfold bodyInputs at read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, signatures, eq⟩ := Option.bind_eq_some_iff.mp read
  cases eq
  refine keys Fn.name ?_ signatures
  intro f y hy
  dsimp only at hy
  split at hy
  · obtain ⟨_, _, hy⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp hy
    cases eq
    rfl
  · obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp hy
    cases eq
    rfl

theorem body_keys {inp : ReadBodies.Inputs Ty} {place : ReadBodies.Placing Ty}
    {bs : ReadBodies.ReadBodies Ty} (ok : ReadBodies.readBodies inp place = .ok bs) :
    bs.parts.map Prod.fst = inp.sigs.map Prod.fst ∧ bs.prog.length = bs.parts.length := by
  unfold ReadBodies.readBodies at ok
  dsimp only at ok
  split at ok
  · cases ok
    simp only [List.map_map, List.length_map]
    exact ⟨rfl,trivial⟩
  · cases ok

set_option maxHeartbeats 1200000 in
theorem point_keys {b : Built} {o : Outer} {ss : List SourceSite} {ps : Points}
    (read : readPointsChecked b o ss = .ok ps) :
    ps.bodies.parts.map Prod.fst = (functionsOf b o (fun _ => none)).map Fn.name ∧
      ps.bodies.prog.length = ps.bodies.parts.length := by
  unfold readPointsChecked at read
  dsimp only at read
  split at read
  · rename_i inp eq
    rw [← signature_keys eq]
    split at read
    · cases h : ReadBodies.readBodies inp with
      | error => rw [h] at read; cases read
      | ok => rw [h] at read; cases read; exact body_keys h
    · cases h : ReadBodies.readLaunched inp ss with
      | error => rw [h] at read; cases read
      | ok =>
        rw [h] at read
        cases read
        unfold ReadBodies.readLaunched at h
        have result := body_keys h
        exact result
  · cases read

private theorem same_keys (b : Built) (o : Outer) (views : String → Option (BodyView Ty)) :
    (functionsOf b o views).map Fn.name = (functionsOf b o (fun _ => none)).map Fn.name := by
  unfold functionsOf
  rw [List.map_append, List.map_append, List.map_filterMap, List.map_filterMap]
  congr 2
  funext c
  cases hc : c.bodied <;> simp [Function.comp_def]

variable {g : Given} {p : SourceProgram} {std : Modules.DirId}

theorem mapped_names (ok : (reader g std).Accepts p) :
    let r := project g p
    (List.range r.calls.points.bodies.prog.length).map r.mapping.name =
      r.calls.functions.map Fn.name := by
  let r := project g p
  have funs := functions_read (calls_read ok)
  obtain ⟨names, lengths⟩ := point_keys funs.2.1
  dsimp only
  rw [funs.1, same_keys, ← names, lengths]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.length_map, List.length_range] at hi
    simp [Parallel.mapping, List.getElem?_eq_getElem hi]

theorem function_match (ok : (reader g std).Accepts p) :
    let r := project g p
    functionsAgree r.calls.points.bodies.prog r.calls.functions r.mapping = true ↔
      (r.calls.functions.map Fn.name).Nodup := by
  let r := project g p
  have names := mapped_names ok
  dsimp only
  unfold functionsAgree
  rw [names]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun h => h.1.1, fun distinct => ⟨⟨distinct,?_⟩,?_⟩⟩
  · apply List.all_eq_true.mpr
    intro i hi
    have mem := List.mem_map_of_mem (f := r.mapping.name) hi
    rw [names] at mem
    obtain ⟨f, member, eq⟩ := List.mem_map.mp mem
    change (r.calls.functions.find? _).isSome = true
    cases h : r.calls.functions.find? (·.name == r.mapping.name i) with
    | some => rfl
    | none =>
      have miss := List.find?_eq_none.mp h f member
      simp [eq] at miss
  · apply List.all_eq_true.mpr
    intro f hf
    have mem := List.mem_map_of_mem (f := Fn.name) hf
    rw [← names] at mem
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp mem
    exact List.any_eq_true.mpr ⟨i,hi,beq_iff_eq.mpr eq⟩
end Kernel.ReadProgram
