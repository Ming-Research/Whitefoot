module

public import Whitefoot.ReadProgram.Created
public import Whitefoot.DescribeProof.ObjectStates

/-! # The declared signature at a linked shared creation -/

@[expose] public section

namespace Kernel.ReadProgram.Parallel
open Prelude

private theorem byId {a : Application} {s : Specialization}
    {xs : List (Application × Specialization)}
    (unique : (xs.map (·.1.id)).Nodup) (mem : (a, s) ∈ xs) :
    xs.find? (·.1.id == a.id) = some (a, s) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | tail
    · exact List.find?_cons_of_pos (by simp)
    · have ne : x.1.id ≠ a.id := fun eq => unique.1 (List.mem_map.mpr ⟨_, tail, eq.symm⟩)
      rw [List.find?_cons_of_neg (by simpa using ne)]
      exact ih unique.2 tail

variable {r : Parallel} {g : Given} {src : SourceProgram} {a : Application}
  {sel : Specialization} {i : Nat}

/-- The symbolic lookup cannot select a source callable or another
specialization with the same instance identifier. -/
theorem declaredInstance (read : readParallel g src = .ok r)
    (idx : (r.outer.apps.map Prod.fst)[i]? = some a)
    (chosen : specializationOf a.name a.types a.consts r.built.parts.inv = some sel) :
    r.params.declared a.id = sel.declared r.input.chapterSetting some := by
  have outer := (numbered read).2
  have built : r.built = builtOf g src := by
    unfold readParallel at read
    dsimp only at read
    cases result : readCallsChecked (builtOf g src) (outerOf (builtOf g src))
        (programSites (builtOf g src) (outerOf (builtOf g src))) with
    | error e => rw [result] at read; cases read
    | ok calls => rw [result] at read; cases read; rfl
  have original := (originalName chosen).1
  rw [outer, List.getElem?_map] at idx
  obtain ⟨⟨app, s⟩, atIndex, eq⟩ := Option.map_eq_some_iff.mp idx
  change app = a at eq
  subst app
  have mem := List.mem_of_getElem? atIndex
  have lookup : (outerOf r.built).app? a.id = some (a, s) := byId (application_ids _) mem
  have absent : r.built.callable? a.id = none := by
    rw [built] at lookup ⊢
    exact (applicationOrigin lookup).2
  obtain ⟨_, z, spec, same⟩ := application_exact mem
  cases Option.some.inj (spec.symm.trans chosen)
  subst s
  change (match r.built.callable? a.id with
    | some c => declaredOf r.built r.outer r.input.chapterSetting some c
    | none => (r.outer.app? a.id).bind fun (app, spec) =>
        suppliedOf r.input.chapterSetting some app spec) = _
  rw [absent, outer, lookup]
  simp only [Option.bind_some, suppliedOf, ← original] <;> rfl

theorem sharedSignature (read : readParallel g src = .ok r)
    (idx : (r.outer.apps.map Prod.fst)[i]? = some a)
    (chosen : specializationOf a.name a.types a.consts r.built.parts.inv = some sel)
    (name : sel.fn.name = "shared_new") :
    ∃ p : BoundaryParam Ty, ∃ d, sel.fn.boundary.params = [p] ∧ p.name = "value" ∧ p.mode = .owned ∧
      r.params.declared a.id = some d ∧ d.ctx.supplied = true ∧
      (d.sig a.id).params = [(p.name, MT.owned p.type, false)] ∧
      ∀ c ∈ r.input.chapterSetting.carries (.owned p.type),
        (p.name, c, PlaceKind.requirement) ∈ invariantPositions r.input.chapterSetting.toRelSetting
          (d.sig a.id).ctx := by
  have creator := (originalName chosen).1.symm.trans name
  obtain ⟨_, p, params, value, owned, supplied, _, _, result, results⟩ :=
    LinkedSites.shared_boundary chosen creator
  rw [declaredInstance read idx chosen]
  have existsDecl : ∃ d, sel.declared r.input.chapterSetting some = some d := by
    simp only [Specialization.declared, params, results]
    exact ⟨_, rfl⟩
  obtain ⟨d, found⟩ := existsDecl
  refine ⟨p, d, params, value, owned, found, ?_⟩
  simp only [Specialization.declared, params, results, supplied, name] at found
  refine ⟨?_, ?_, DescribeProof.ObjectStates.supplied_requirements (sig := d.sig a.id) ?_ ?_⟩
  all_goals cases Option.some.inj found
  · rfl
  · rw [owned]; rfl
  · rfl
  · rw [owned]; exact List.mem_singleton_self _

#print axioms declaredInstance
#print axioms sharedSignature

end Kernel.ReadProgram.Parallel
