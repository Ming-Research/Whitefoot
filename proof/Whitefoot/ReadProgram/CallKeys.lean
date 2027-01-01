module

public import Whitefoot.ReadProgram.CallTokens
public import Whitefoot.ReadProgram.CallableLaws

/-! # The source site and the linked row's token key -/

@[expose] public section

namespace Kernel.ReadProgram

/-- The caller name fixes the instance, its definition and its numbered
tree. The original site then fixes the callee token used by the row. -/
theorem outer_offset {g : Given} {src : SourceProgram} {i : Modules.Inst} {c : OuterCall}
    (mem : c ∈ (outerOf (builtOf g src)).calls)
    (caller : c.caller = (builtOf g src).parts.name i) :
    let b := builtOf g src
    ∃ m f d u tree, Modules.definitionOf b.parts.raw i.fn = some (m,f,d) ∧
      (b.units.find? fun x => x.1.inst == some i) = some (u,tree) ∧
      linkedOffset b tree f d c.site = some c.offset := by
  obtain ⟨u, tree, unit, origin⟩ := outer_origin mem
  obtain ⟨j, m, f, d, _, _, _, _, _, _, _, inst, defn, _, _, name, _, _, _, _, _, _, _, _, offset⟩ := origin
  obtain ⟨named, picked⟩ := Declarations.unit_key unit inst
  have same := name_injective (named.symm.trans (name.symm.trans caller))
  subst j
  exact ⟨m, f, d, u, tree, defn, picked, offset⟩

theorem same_site_offset {g : Given} {src : SourceProgram} {i : Modules.Inst} {c e : OuterCall}
    (first : c ∈ (outerOf (builtOf g src)).calls) (second : e ∈ (outerOf (builtOf g src)).calls)
    (caller : c.caller = (builtOf g src).parts.name i) (same : e.caller = c.caller)
    (site : e.site = c.site) : e.offset = c.offset := by
  obtain ⟨m, f, d, u, tree, defn, picked, offset⟩ := outer_offset first caller
  obtain ⟨m', f', d', u', tree', defn', picked', offset'⟩ := outer_offset second (same.trans caller)
  rw [defn] at defn'
  cases defn'
  rw [picked] at picked'
  cases picked'
  rw [site, offset] at offset'
  exact (Option.some.inj offset').symm

private theorem retained_id (xs : List (Prelude.Application × Prelude.Specialization))
    {a} (mem : a ∈ xs) :
    ∃ y ∈ xs.foldr (init := ([] : List (Prelude.Application × Prelude.Specialization))) (fun x ys => if ys.any (·.1.id == x.1.id) then ys else x :: ys),
      y.1.id = a.1.id := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · split
      · rename_i found
        obtain ⟨y, hy, eq⟩ := List.any_eq_true.mp found
        exact ⟨y, hy, eq_of_beq eq⟩
      · exact ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨y, hy, eq⟩ := ih tail
    split
    · exact ⟨y, hy, eq⟩
    · exact ⟨y, List.mem_cons_of_mem _ hy, eq⟩

/-- Deduplicating applications retains a link for every supplied occurrence. -/
theorem supplied_link {b : Built} {e : OuterCall} {a}
    (mem : e ∈ (outerOf b).calls) (called : e.called = .inl a) :
    ∃ k, (outerOf b).link b e = some ((e.caller, e.offset), .supplied k) := by
  have named : a ∈ (outerOf b).calls.filterMap (·.called.getLeft?) :=
    List.mem_filterMap.mpr ⟨e, mem, by rw [called]; rfl⟩
  obtain ⟨y, hy, eq⟩ := retained_id _ named
  change y ∈ (outerOf b).apps at hy
  unfold Outer.link
  simp only [called]
  cases h : (outerOf b).indexOf? a.1.id with
  | some k => exact ⟨k, rfl⟩
  | none =>
    unfold Outer.indexOf? at h
    have miss := List.findIdx?_eq_none_iff.mp h y hy
    simp [eq] at miss

/-- A skipped call at the same source location cannot be a supplied
application, even if it shares an installed instance with a later call. -/
theorem skipped_host {g : Given} {src : SourceProgram} {i : Modules.Inst}
    {pre post : List OuterCall} {c e : OuterCall}
    (calls : (outerOf (builtOf g src)).calls = pre ++ c :: post)
    (absent : (pre.filterMap ((outerOf (builtOf g src)).link (builtOf g src))).lookup
      (c.caller, c.offset) = none)
    (caller : c.caller = (builtOf g src).parts.name i)
    (earlier : e ∈ pre) (same : e.caller = c.caller) (site : e.site = c.site) :
    ∃ h, e.called = .inr h ∧ (builtOf g src).hostFn h = none := by
  have first : c ∈ (outerOf (builtOf g src)).calls := by rw [calls]; simp
  have second : e ∈ (outerOf (builtOf g src)).calls := by rw [calls]; exact List.mem_append_left _ earlier
  have offset := same_site_offset first second caller same site
  have missing : ∀ v, (outerOf (builtOf g src)).link (builtOf g src) e ≠
      some ((e.caller, e.offset), v) := by
    intro v linked
    have off := List.lookup_eq_none_iff.mp absent ((e.caller, e.offset), v)
      (List.mem_filterMap.mpr ⟨e, earlier, linked⟩)
    simp [same, offset] at off
  cases called : e.called with
  | inl a =>
    obtain ⟨k, link⟩ := supplied_link second called
    exact False.elim (missing _ link)
  | inr h =>
    refine ⟨h, rfl, ?_⟩
    cases host : (builtOf g src).hostFn h with
    | none => rfl
    | some fn =>
      apply False.elim
      apply missing (.host fn (endsExecution (builtOf g src).parts.raw h.inst.fn))
      unfold Outer.link
      rw [called]
      simp [host]

end Kernel.ReadProgram
