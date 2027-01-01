module

public import Whitefoot.ReadProgram.CallOrigins
public import Whitefoot.ReadProgram.WindowProof

/-! # The declaration installed for a supplied row target -/

@[expose] public section

namespace Kernel.ReadProgram

private theorem first_index {α : Type} {xs : List α} {p : α → Bool} {i : Nat} {x : α}
    (idx : xs.findIdx? p = some i) (hit : xs[i]? = some x) : xs.find? p = some x := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a xs ih =>
    cases ha : p a with
    | true =>
      simp [List.findIdx?_cons, ha] at idx
      subst i
      rw [List.find?_cons, ha]
      exact hit
    | false =>
      simp only [List.findIdx?_cons, List.find?_cons, ha, Bool.false_eq_true, ↓reduceIte] at idx ⊢
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp idx
      exact ih hj hit

/-- The row index is the first application with this identifier. Even
when several calls share it, lookup by identifier recovers the same pair. -/
theorem Outer.linked_application {b : Built} {o : Outer} {key : String × Nat}
    {i : Nat} {a : Prelude.Application} {s : Prelude.Specialization}
    (named : (o.names b).lookup key = some (.supplied i)) (hit : o.apps[i]? = some (a,s)) :
    o.app? a.id = some (a,s) := by
  have mem := ReadRecords.mem_of_lookup named
  unfold names at mem
  obtain ⟨c, _, link⟩ := List.mem_filterMap.mp mem
  unfold Outer.link at link
  split at link
  · rename_i original _
    obtain ⟨j, idx, pair⟩ := Option.map_eq_some_iff.mp link
    cases (Prod.mk.inj pair).2
    unfold Outer.indexOf? at idx
    have found := first_index idx hit
    have test := List.find?_some found
    have eq : a.id = original.1.id := eq_of_beq test
    unfold app?
    rw [eq]
    exact found
  · obtain ⟨_, _, pair⟩ := Option.map_eq_some_iff.mp link
    cases pair

private theorem app_boundary {xs : List (Prelude.Application × Prelude.Specialization)}
    {name : String} {a : Prelude.Application} {s : Prelude.Specialization}
    (ids : ∀ x ∈ xs, x.1.id = x.2.fn.name)
    (found : xs.find? (·.1.id == name) = some (a,s)) :
    boundaryOf (xs.map (·.2.fn)) name = some s.fn.boundary := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.find?_cons] at found
    rw [List.map_cons, boundary_cons, ← ids x List.mem_cons_self]
    cases check : x.1.id == name <;> rw [check] at found
    · exact ih (fun y hy => ids y (List.mem_cons_of_mem _ hy)) found
    · cases found
      rfl

private theorem skip_callables {b : Built} {o : Outer} {name : String}
    (absent : b.callable? name = none) :
    boundaryOf (functionsOf b o (fun _ => none)) name =
      boundaryOf (o.apps.map (·.2.fn)) name := by
  unfold functionsOf
  unfold Built.callable? at absent
  generalize b.callables = cs at absent ⊢
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases check : c.name == name with
    | true => simp [List.find?_cons, check] at absent
    | false =>
      have tail : cs.find? (·.name == name) = none := by simpa [List.find?_cons, check] using absent
      rw [List.filterMap_cons]
      unfold Built.hostFn
      cases c.bodied <;> cases b.boundary? c <;>
        simp [boundary_cons, check, ih tail]

/-- The installed declaration cannot be shadowed by a source or host
function. No acceptance or argument-label judgment is needed. -/
theorem supplied_boundary {g : Given} {src : SourceProgram} {sites : List SourceSite}
    {calls : CallReading} {sel : Selected} {caller : String} {offset i : Nat} {target : CallTarget}
    (read : readCallsChecked (builtOf g src) (outerOf (builtOf g src)) sites = .ok calls)
    (row : (rowInputs (builtOf g src) (outerOf (builtOf g src)) sel).target caller offset = some target)
    (named : ((outerOf (builtOf g src)).names (builtOf g src)).lookup (caller, offset) = some (.supplied i)) :
    let o := outerOf (builtOf g src)
    ∃ a s, o.apps[i]? = some (a,s) ∧ o.app? target.name = some (a,s) ∧
      target.name = a.id ∧ boundaryOf calls.functions target.name = some s.fn.boundary ∧
      target.params = s.fn.boundary.params.map (fun p => (p.name, p.mode)) := by
  obtain ⟨fn, name, params, supplied | host⟩ := row_target_origin row
  · obtain ⟨j, a, s, key, hit, idEq, fnEq, _⟩ := supplied
    rw [named] at key
    cases key
    have found := Outer.linked_application named hit
    have same := name.trans idEq.symm
    refine ⟨a, s, hit, by rw [same]; exact found, same, ?_, by rw [fnEq]; exact params⟩
    rw [reading_boundary read, same, skip_callables (applicationOrigin found).2]
    exact app_boundary (fun x hx => (installed_application hx).2) found
  · obtain ⟨_, key, _⟩ := host
    rw [named] at key
    cases key

end Kernel.ReadProgram
