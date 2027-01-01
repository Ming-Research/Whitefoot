module

public import Whitefoot.ReadProgram.ReaderProof

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project

private theorem generic_source {g : Given} {p : SourceProgram} {a : Apart}
    (mem : a ∈ (writtenApart g p).1) : a.generic.isSome = true := by
  unfold writtenApart at mem
  obtain ⟨_, listed, found⟩ := List.mem_flatMap.mp mem
  obtain ⟨⟨ref,file,d⟩, _, rfl⟩ := List.mem_map.mp listed
  dsimp only at found
  split at found
  · split at found
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp found
      rfl
    · contradiction
  · contradiction

private theorem expanded_source {g : Given} {p : SourceProgram} {prm : RowParams}
    {a : Apart} {e : CertifiedAt × CertifiedLoop SitePlace}
    (mem : a ∈ allApart g p) (read : a.read prm (builtOf g p).source = some e) :
    a.loop ∈ certifiedOf (builtOf g p).source ∧ (a.loop.alone prm (builtOf g p).source).view prm (builtOf g p).source = some e.2 := by
  unfold Apart.read at read
  obtain ⟨_, good, rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, view, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  refine ⟨?_, view⟩
  rcases List.mem_append.mp mem with inst | uninst
  · obtain ⟨_, listed, rfl⟩ := List.mem_map.mp inst
    exact listed
  · obtain ⟨_, missing⟩ := Option.isSome_iff_exists.mp (generic_source uninst)
    simp [guard, missing] at good

private theorem view_steps {l : CertifiedAt} {prm : RowParams} {src : Source}
    {v : CertifiedLoop SitePlace} (h : l.view prm src = some v) :
    ∃ c, l.certificate = some c ∧ v.steps = c.steps := by
  unfold CertifiedAt.view at h
  obtain ⟨steps,read,eq⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,written,rfl⟩ := Option.map_eq_some_iff.mp read
  split at eq <;> cases eq
  exact ⟨c,written,rfl⟩

set_option maxHeartbeats 800000 in
/-- A certificate retained for judgment has an actual statement in a
source function, including when the checked iteration withholds facts. -/
theorem certified_source {g : Given} {std : Modules.DirId} {p : SourceProgram}
    (ok : (reader g std).Accepts p) {v : CertifiedLoop SitePlace}
    (accepted : v ∈ (reader g std).certified p) :
    ∃ f ∈ ((reader g std).source p).fns, ∃ x ∈ statementsOf f,
      ∃ c, RelRead.separation x.2.stmt = some c ∧ v.steps = c.steps := by
  rw [source_read ok]
  change v ∈ (project g p).loops.entries.map Prod.snd at accepted
  rw [(parallelSource (projected ok).1).2.2.2.2.1] at accepted
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp accepted
  obtain ⟨_, pair, got⟩ := List.mem_filterMap.mp mem
  obtain ⟨a, inside, rfl⟩ := List.mem_map.mp pair
  obtain ⟨listed, view⟩ := expanded_source (prm := (project g p).code.base.params) inside got
  obtain ⟨c,written,same⟩ := view_steps view
  change a.loop.certificate = some c at written
  obtain ⟨s, stands, clause⟩ := Option.bind_eq_some_iff.mp written
  unfold certifiedOf at listed
  obtain ⟨f, member, listed⟩ := List.mem_flatMap.mp listed
  obtain ⟨pos, here, listed⟩ := List.mem_filterMap.mp listed
  try dsimp only at listed
  split at listed
  · rename_i yes
    have id := Option.some.inj listed
    rw [← id] at stands
    exact ⟨f, member, (pos,s), List.mem_filterMap.mpr ⟨pos,here,by rw [stands]; rfl⟩,
      c, clause, same⟩
  · cases listed

/-- Match the same written steps after resolving the measures in scope.
This gives the comparison with the symbolic check even if a field in a
written step becomes a measure. -/
theorem certified_measures {g : Given} {std : Modules.DirId} {p : SourceProgram}
    (ok : (reader g std).Accepts p)
    (sep : SeparationsRead ((reader g std).source p) ((reader g std).params p)
      ((reader g std).stateParams p))
    {v : CertifiedLoop SitePlace} (accepted : v ∈ (reader g std).certified p) :
    let R := reader g std
    ∃ f ∈ (R.source p).fns, ∃ x ∈ statementsOf f, ∃ c,
      RelRead.separation x.2.stmt = some c ∧ v.steps = c.steps ∧
      (R.stateParams p).separation f x.1 = some (c.measures (R.setting p).toRelSetting
        (separationNameTy (R.source p) (R.params p) (R.stateParams p) f x.1 x.2 c)) := by
  obtain ⟨f,hf,x,hx,c,read,steps⟩ := certified_source ok accepted
  refine ⟨f,hf,x,hx,c,read,steps,?_⟩
  have same := sep f hf x hx
  obtain ⟨n,hit,clause⟩ := Option.bind_eq_some_iff.mp read
  rw [hit] at same
  obtain ⟨_,h,eq⟩ := same
  rw [clause] at h
  cases h
  exact eq

end Kernel.ReadProgram
