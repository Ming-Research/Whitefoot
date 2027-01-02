module

public import Whitefoot.DescribeProof.MemberHomes

/-!
# Allocation of every binding named by a stored value

A value may remain in a dropped frame's bindings after that frame has
left the stack. Apply visibility at the step that introduces the value.
For a value already there only the monotonicity of allocation is needed.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open FrameReach MemberInputs

variable {b : Started SiteCode} {env : Env} {m u last : Machine SourcePt} {src : StepSource}

def TargetsAllocated (m : Machine SourcePt) : Prop :=
  ∀ r v, m.store.root? r = some v → Numbered m v

private theorem allocatedVisible (reach : Reaches b env (Machine.start b) m)
    {s : StrandId} {x : Strand SourcePt} {a d : ActId} {ks : List StrandId} {A : List Key}
    (found : m.strand? s = some x) (top : FrameReach.keys x = (a, ks) :: A)
    (vis : Vis b env m s A.length a d) : FrameStep.Allocated m d := by
  have w := struct_reaches reach
  rcases vis with (lent | gone) | rfl | ⟨v, j, always⟩ | ⟨y, look, _, drop⟩
  · exact (lends_reaches reach lent).1
  · exact gone.1
  · exact w.allocated (List.mem_of_find?_eq_some found)
      (List.mem_append_left _ (by rw [top]; exact List.mem_cons_self))
  · obtain ⟨y, _, _, look, suffix, _, _⟩ := always m (.refl _)
    exact w.allocated (List.mem_of_find?_eq_some look)
      (List.mem_append_left _ (List.mem_map.mpr ⟨_, suffix.subset List.mem_cons_self, rfl⟩))
  · exact w.allocated (List.mem_of_find?_eq_some look) (List.mem_append_right _ drop)

theorem supplied (rows : RowsStayLocalIn b env last) (refs : Refs b env m)
    (reach : Reaches b env (Machine.start b) m) (step : stepAt b env m src = some u)
    (rest : Reaches b env u last) (x : Strand SourcePt) (look : m.strand? src.concerns = some x) :
    FrameReach.Given b env m x src := by
  have idx : x.id = src.concerns := Lineage.foundId look
  have mem : x ∈ m.strands := List.mem_of_find?_eq_some look
  cases src with
  | terminate => trivial
  | host s =>
    intro k d w nx mode
    change x.id = s at idx
    subst idx
    exact rows.2.1 m u x k d w nx reach step rest look mode
  | strand s =>
    change x.id = s at idx
    subst idx
    refine ⟨fun f fs t evs ctl frames mode none' run => ?_, refs.plain, refs.result, refs.host x mem⟩
    exact rows.1 m x f fs t evs ctl ⟨reach, u, step, rest⟩ mem mode none' frames run

/-- Even a newly installed reference can only mention earlier activations.
The argument applies equally to the support of an empty range. -/
theorem TargetsAllocated.before (old : TargetsAllocated m) (refs : Refs b env m)
    (reach : Reaches b env (Machine.start b) m) (step : stepAt b env m src = some u)
    (given : ∀ x, m.strand? src.concerns = some x → FrameReach.Given b env m x src)
    {r : Root} {v : Held} (read : u.store.root? r = some v) : Numbered m v := by
  have w := struct_reaches reach
  rcases taken w.inv w.nd w.org step with ⟨_, eq⟩ | ⟨x, X, new, gone, B, look, _, more⟩
  · rw [eq] at read
    exact old r v read
  intro d i hit
  obtain ⟨p, hp, root⟩ := namedPlace hit
  have feeds := (more (given x look)).1
  rcases feeds r v read (fun e => by rw [e] at hp; cases hp) with was |
      ⟨a, ks, A, _, _, top, clear, _, _, named⟩
  · exact old r v was d i hit
  · exact allocatedVisible reach look top
      (refs.named reach look (by rw [clear]; rfl) top named p hp d i root)

theorem allocatedTargets (formed : (Code.entryStart (P := SourcePt) b).Formed)
    (rows : RowsStayLocalIn b env last) (reach : Reaches b env (Machine.start b) last) :
    TargetsAllocated last := by
  suffices ∀ {a z : Machine SourcePt}, Reaches b env a z → Reaches b env (Machine.start b) a →
      z = last → Refs b env a → TargetsAllocated a → TargetsAllocated z from
    this reach (.refl _) rfl .start (fun _ _ read => initial formed read)
  intro a z path
  induction path with
  | refl => exact fun _ _ _ h => h
  | step a u z src step rest ih =>
    intro ra eq refs old
    subst eq
    have given := supplied rows refs ra step rest
    refine ih (ra.tail step) rfl (refs.step ra step given) ?_
    intro r v read
    exact (old.before refs ra step given read).step (struct_reaches ra).inv step

theorem rows_before (rows : RowsStayLocalIn b env u)
    (step : stepAt b env m src = some u) : RowsStayLocalIn b env m := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro t x f fs s es ctl ⟨ra, y, took, rest⟩
    exact rows.1 t x f fs s es ctl ⟨ra, y, took, rest.tail step⟩
  · intro t y x k d w nx ra took rest
    exact rows.2.1 t y x k d w nx ra took (rest.tail step)
  · rintro t x f fs o h seen next p ⟨ra, y, took, rest⟩
    exact rows.2.2.1 t x f fs o h seen next p ⟨ra, y, took, rest.tail step⟩
  · rintro t x f fs o h seen next flag reads ⟨ra, rest⟩
    intro mem mode head len ran
    obtain ⟨handles, loc⟩ := rows.2.2.2 t x f fs o h seen next flag reads ⟨ra, rest.tail step⟩
      mem mode head len ran
    refine ⟨?_, loc⟩
    rintro ⟨start, y, took, later⟩
    exact handles ⟨start, y, took, later.tail step⟩

theorem freshTargets (formed : (Code.entryStart (P := SourcePt) b).Formed)
    (rows : RowsStayLocalIn b env u) (reach : Reaches b env (Machine.start b) m)
    (step : stepAt b env m src = some u) {a : ActId} (live : a ∈ u.store.acts) (new : a ∉ m.store.acts)
    {r : Root} {v : Held} (read : u.store.root? r = some v) (n : String) :
    .binding a n ∉ v.rootsNamed := by
  have prior := rows_before rows step
  have refs := refs_reaches prior reach
  have old := allocatedTargets formed prior reach
  exact (old.before refs reach step (supplied rows refs reach step (.refl _)) read).fresh
    (struct_reaches reach).inv step live new n

/-- Locations include the range base and every selecting key, even when
there are no elements. -/
def Mentions (m : Machine SourcePt) (r : Root) : Prop :=
  ∃ q v, m.store.root? q = some v ∧ ∃ p ∈ v.places, p.root = r

/-- When a target is new to the entire store it came from the running
activation. A forwarded value, including an unused sibling copy, cannot
introduce a new target. -/
theorem newTarget (h : Located b.code m) (rows : RowsStayLocalIn b env last)
    (refs : Refs b env m) (reach : Reaches b env (Machine.start b) m)
    (step : stepAt b env m src = some u) (rest : Reaches b env u last)
    {d : ActId} {n : String} (new : Mentions u (.binding d n)) (old : ¬ Mentions m (.binding d n)) :
    ∃ x f fs, m.strand? src.concerns = some x ∧ x.pending = [] ∧ x.frames = f :: fs ∧ f.act = d ∧
      ∃ v, FrameReach.FromRow b m x v ∧ ∃ p ∈ v.places, p.root = .binding d n := by
  obtain ⟨r, v, read, p, hp, root⟩ := new
  rcases FrameReach.takenWithRows h.inv.inv h.inv.nd h.inv.org step with
    ⟨_, eq⟩ | ⟨x, X, added, gone, B, look, _, more⟩
  · rw [eq] at read
    exact absurd ⟨r, v, read, p, hp, root⟩ old
  have feeds := (more (supplied rows refs reach step rest x look)).1
  rcases feeds r v read (fun e => by rw [e] at hp; cases hp) with was |
      ⟨a, ks, A, _, _, top, clear, _, _, named, row⟩
  · exact absurd ⟨r, v, was, p, hp, root⟩ old
  rcases named with loc | ⟨q, _, _, _, _, held⟩
  · have straight : x.redirect = [] := by
      have eq := h.straight x (List.mem_of_find?_eq_some look)
      unfold Strand.reach at eq
      split at eq <;> exact eq
    rcases loc p hp d n root with same | ⟨_, mem, _⟩ | ⟨t, ht, i, v', got, q, hq, covers⟩
    · cases fr : x.frames with
      | nil => simp [FrameReach.keys, fr] at top
      | cons f fs =>
        simp only [FrameReach.keys, fr, List.map_cons, List.cons.injEq] at top
        exact ⟨x, f, fs, look, clear, fr, (congrArg Prod.fst top.1).trans same.symm, v, row.fromRow, p, hp, root⟩
    · rw [straight] at mem
      cases mem
    · cases List.mem_singleton.mp ht
      simp only [Place.covers, Bool.and_eq_true, beq_iff_eq] at covers
      exact absurd ⟨_, v', got, q, hq, covers.1.symm.trans root⟩ old
  · exact absurd ⟨q.root, v, held, p, hp, root⟩ old

#print axioms newTarget
#print axioms TargetsAllocated.before
#print axioms allocatedTargets
#print axioms freshTargets

end Kernel.DescribeProof.MemberStacks
