module

public import Whitefoot.DescribeProof.LedBounds

/-!
# What a named part observes (part L8, #2191)

An entry of the row can go on below the step of interest, even to a measure
or a group of elements. A contract can instead observe every position at a
step. Keep these alternatives separate: only a contract needs the refinement
of an observation at every position to one at the actual subscript.
-/

@[expose] public section


namespace Kernel
namespace LedAlike

open StateProof StateProof.Writes

variable {σ : StateSetting}

/-- A named step in a region at the parameter values of this invocation. -/
def observedStep (eval : Term → Option Int) : NamedStep → ObservationStep
  | .field f => .field f
  | .payload v f => .payload v f
  | .at none => .every
  | .at (some i) => keptStep eval i

/-- Whole parts have no suffix. Only row entries can have a group in the
suffix, and those have no position widened to every offset. -/
def ObservesPart (eval : Term → Option Int) (n : NamedPart) (o : ObservationPath) : Prop :=
  ∃ tail, o = n.steps.map (observedStep eval) ++ tail ∧ (n.whole = true → tail = []) ∧
    (.at none ∉ n.steps ∨ ∀ s ∈ tail, Frozen.Plain s = true)

theorem row_steps (eval : Term → Option Int) (path : SPath) :
    path.named.map (observedStep eval) = path.map (fun s => match s with
      | .field f => ObservationStep.field f
      | .payload v f => .payload v f
      | .index x => ((eval (.name x)).map ObservationStep.index).getD .missing) := by
  unfold SPath.named
  rw [List.map_map]
  apply List.map_congr_left
  intro s _
  cases s with
  | field _ | payload _ _ => rfl
  | index x =>
    simp only [Function.comp_apply, observedStep, keptStep, Term.norm, Term.normAt, Term.direct,
      Bool.false_eq_true, ↓reduceIte]
    cases eval (.name x) <;> rfl

theorem row_part (eval : Term → Option Int) (r : RowRegion) :
    ObservesPart eval r.namedPart (r.region eval) := by
  have fixed : NamedStep.at none ∉ r.path.named := by
    intro listed
    obtain ⟨s, _, eq⟩ := List.mem_map.1 listed
    cases s <;> cases eq
  unfold RowRegion.namedPart RowRegion.region
  cases r.selection with
  | whole =>
    refine ⟨[], ?_, fun _ => rfl, .inr (by simp)⟩
    simp only [row_steps, List.map_append, List.append_nil]
    rfl
  | _ =>
    dsimp only
    rw [List.append_assoc]
    erw [← row_steps eval r.path]
    exact ⟨_, rfl, by simp, .inl fixed⟩

theorem term_steps (eval : Term → Option Int) (kept : Term → Bool) :
    ∀ (t : Term) {steps : List NamedStep}, t.namedSteps kept = some steps →
      t.observation (fun i => if kept i then keptStep eval i else .every) = steps.map (observedStep eval)
  | .deref t, _, h => by
    cases t <;> simp [Term.namedSteps] at h
    subst h
    rfl
  | .field t f, _, h => by
    rw [Term.namedSteps] at h
    obtain ⟨_, before, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.observation, term_steps eval kept t before, List.map_append]
    rfl
  | .payload t v f, _, h => by
    rw [Term.namedSteps] at h
    obtain ⟨_, before, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.observation, term_steps eval kept t before, List.map_append]
    rfl
  | .index t i, _, h => by
    rw [Term.namedSteps] at h
    obtain ⟨_, before, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Term.observation, term_steps eval kept t before, List.map_append]
    cases kept i <;> rfl
  | .lit .., _, h | .flt .., _, h | .name .., _, h | .entry .., _, h | .measure .., _, h
  | .row .., _, h | .add .., _, h | .sub .., _, h | .mul .., _, h => by cases h

theorem term_part (eval : Term → Option Int) (kept : Term → Bool) {t : Term} {n : NamedPart}
    (named : t.namedPart kept = some n) :
    ObservesPart eval n (t.observation fun i => if kept i then keptStep eval i else .every) := by
  unfold Term.namedPart at named
  split at named
  · next base m =>
    obtain ⟨_, steps, rfl⟩ := Option.map_eq_some_iff.1 named
    refine ⟨[.measure m], ?_, by simp, .inr ?_⟩
    · rw [Term.observation, term_steps eval kept base steps]
    · intro s mem
      rw [List.mem_singleton.1 mem]
      rfl
  · obtain ⟨_, steps, rfl⟩ := Option.map_eq_some_iff.1 named
    exact ⟨[], by rw [List.append_nil]; exact term_steps eval kept _ steps, fun _ => rfl, .inr (by simp)⟩

/-- A name in the static premise gives an observation actually compared
in the current version. In particular no entry-only clause can supply it. -/
theorem named_region (eval : Term → Option Int) {d : FormalReads} {n : NamedPart} (named : n ∈ d.namedParts σ) :
    ∃ o ∈ d.regions σ eval false, ObservesPart eval n o := by
  have clause : ∀ req uses, n ∈ List.filterMap (fun u : ReadUse => if u.selection == some false then
      u.term.namedPart (u.keepPosition σ d req) else none) uses →
      ∃ o ∈ (uses.filter fun u => false || u.selection == some false).map (ReadUse.region σ d req eval),
        ObservesPart eval n o := by
    intro req uses mem
    obtain ⟨u, listed, part⟩ := List.mem_filterMap.1 mem
    split at part
    · next current =>
      exact ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨listed, by simp [current]⟩),
        term_part eval (u.keepPosition σ d req) part⟩
    · cases part
  unfold FormalReads.namedParts at named
  unfold FormalReads.regions
  rcases List.mem_append.1 named with first | post
  · rcases List.mem_append.1 first with row | req
    · obtain ⟨r, listed, rfl⟩ := List.mem_map.1 row
      exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem listed)), row_part eval r⟩
    · obtain ⟨o, mem, obs⟩ := clause true d.requirements req
      exact ⟨o, List.mem_append_left _ (List.mem_append_right _ mem), obs⟩
  · obtain ⟨o, mem, obs⟩ := clause false d.postconditions post
    exact ⟨o, List.mem_append_right _ mem, obs⟩

/-! ## The cases of a step -/

/-- At a step below a whole value or an element of a run, use the comparison
of an observed part only when the type and the ordinary bound do not suffice. -/
theorem checked_part (laws : StateLaws σ) {st : State σ} {derives : State σ → Obligation → Bool}
    {root ver : String} {d : FormalReads} {front : SPath} {s : SStep} {base ty : σ.Ty} {x y : Owned}
    {idx : String → Option Int} (formal : st.formal? root = some d) (at_ : st.rootVer root = some ver)
    (typed : st.tyOf ver = some base) (leads : pathTy σ base front = some ty)
    (below : front ≠ [] ∨ st.projectionOf root = none) (listed : st.partListed derives root front s = true)
    (typedX : σ.typed x ty = true) (typedY : σ.typed y ty = true)
    (bounded : ∀ i, s = .index i → ∀ el, σ.element ty = some el → slotIsOffset σ ty = true →
      σ.selectsElement ty = true → ∀ z, idx i = some z → σ.slot ty x z = σ.slot ty y z)
    (observed : ∀ n ∈ d.namedParts σ, n.names (st.isPosition derives d) front s = true →
      PartAlike σ idx ty x y s)
    (alternatives : PositionTest.covered st derives d front s = true → PartAlike σ idx ty x y s) :
    PartAlike σ idx ty x y s := by
  have ordinary : (front.isEmpty && (st.projectionOf root).isSome) = false := by
    rcases below with steps | own
    · have nonempty : front.isEmpty = false := FormsProof.not_empty (a := []) steps
      rw [nonempty, Bool.false_and]
    · simp [own]
  unfold State.partListed at listed
  rw [formal] at listed
  simp only [ordinary, at_, Option.bind_some, typed, leads, Option.any_some, Bool.false_or,
    Bool.or_eq_true, Bool.not_eq_true'] at listed
  rcases listed with free | named | choice
  · cases s with
    | field f => exact PartAlike.field x y f
    | index i =>
      cases element : σ.element ty with
      | none =>
        unfold PartAlike
        rw [part_index, part_index, element]
        rfl
      | some el =>
        simp only [SStep.reads, Bool.not_eq_false', Bool.and_eq_true] at free
        exact PartAlike.index (bounded i rfl el element free.1 free.2)
    | payload v f =>
      cases variants : σ.variants ty with
      | none =>
        show ObservationStep.part σ x ty (.payload v f) = ObservationStep.part σ y ty (.payload v f)
        simp only [ObservationStep.part, variants]
      | some vs =>
        have single : vs.length = 1 := by simpa [SStep.reads, variants] using free
        obtain ⟨_, rfl⟩ := List.length_eq_one_iff.1 single
        exact PartAlike.payload (payload_one laws variants typedX typedY) v f
  · obtain ⟨n, mem, matches_⟩ := List.any_eq_true.1 named
    exact observed n mem matches_
  · exact alternatives choice

end LedAlike
end Kernel
