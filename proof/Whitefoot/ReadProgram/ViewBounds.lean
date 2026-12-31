module

public import Whitefoot.ReadProgram.Table
public import Whitefoot.ReadProgram.Parameters

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}
local instance viewEq : DecidableEq Ty := Ty.decEq

private theorem part_eq {inp : ReadBodies.Inputs Ty} {place : ReadBodies.Placing Ty}
    {bs : ReadBodies.ReadBodies Ty} {i : Nat} {name : String} {part : ReadBodies.ReadBody Ty}
    (ok : ReadBodies.readBodies inp place = .ok bs)
    (get : bs.parts[i]? = some (name,some part)) :
    bs.prog[i]? = some part.body := by
  unfold ReadBodies.readBodies at ok
  dsimp only at ok
  split at ok
  · cases ok
    simp only [List.getElem?_map] at get ⊢
    obtain ⟨⟨_,_,result⟩,hit,eq⟩ := Option.map_eq_some_iff.mp get
    rw [hit]
    rcases result with _ | (_ | _) <;> cases eq
    rfl
  · contradiction

theorem part_body {b : Built} {o : Outer} {ss : List SourceSite} {ps : Points}
    (read : readPointsChecked b o ss = .ok ps) {i : Nat} {name : String} {part : ReadBodies.ReadBody Ty}
    (get : ps.bodies.parts[i]? = some (name,some part)) :
    ps.bodies.prog[i]? = some part.body := by
  unfold readPointsChecked at read
  dsimp only at read
  split at read
  · rename_i inp eq
    split at read
    · cases h : ReadBodies.readBodies inp with
      | error => rw [h] at read; cases read
      | ok => rw [h] at read; cases read; exact part_eq h get
    · cases h : ReadBodies.readLaunched inp ss with
      | error => rw [h] at read; cases read
      | ok =>
        rw [h] at read
        cases read
        unfold ReadBodies.readLaunched at h
        exact part_eq h get
  · cases read

theorem part_lookup (ok : (reader g std).Accepts p) {i : Nat} {body : Body Ty}
    (get : (project g p).calls.points.bodies.prog[i]? = some body) :
    let r := project g p
    let parts := r.calls.points.bodies.parts
    ∃ a, parts[i]? = some (r.mapping.name i,a) ∧ parts.lookup (r.mapping.name i) = some a := by
  let r := project g p
  obtain ⟨keys,length⟩ := point_keys (functions_read (calls_read ok)).2.1
  have unique : (r.calls.points.bodies.parts.map Prod.fst).Nodup := by
    unfold r
    have src := parallelSource (projected ok).1
    rw [keys,src.2.1,src.1]
    exact function_unique g p _
  have lt := (List.getElem?_eq_some_iff.mp get).choose
  rw [length] at lt
  have somePart : ∃ x, r.calls.points.bodies.parts[i]? = some x :=
    ⟨_,List.getElem?_eq_getElem lt⟩
  obtain ⟨⟨name,a⟩,hit⟩ := somePart
  have eq : r.mapping.name i = name := by simp [Parallel.mapping,hit]
  dsimp only
  change ∃ a, r.calls.points.bodies.parts[i]? = some (r.mapping.name i,a) ∧
    r.calls.points.bodies.parts.lookup (r.mapping.name i) = some a
  rw [eq]
  exact ⟨a,hit,parameterLookup (List.pairwise_map.mp unique) (List.mem_of_getElem? hit)⟩

theorem view_bounds (ok : (reader g std).Accepts p)
    {i : Nat} {body : Body Ty} {f : FunctionReading}
    (get : (project g p).calls.points.bodies.prog[i]? = some body)
    (view : (project g p).calls.readings.lookup ((project g p).mapping.name i) = some f) :
    f.view.numbered = true ∧ f.view.nodes.length = body.nodes.length := by
  obtain ⟨numbered,part,lookup,len,_⟩ := viewOrigin (calls_read ok) view
  obtain ⟨a,hit,found⟩ := part_lookup ok get
  rw [found] at lookup
  have same : a = some part := lookup
  rw [same] at hit
  have partAt := part_body (functions_read (calls_read ok)).2.1 hit
  rw [partAt] at get
  cases get
  exact ⟨numbered,len⟩

end Kernel.ReadProgram
