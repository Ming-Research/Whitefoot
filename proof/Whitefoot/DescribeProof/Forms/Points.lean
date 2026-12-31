module

public import Whitefoot.DescribeProof.Forms.Coded

/-!
# The edges of a point the program reaches (part L8, #2000)

A machine point with a state is its function's first point or one an edge
arrives at (`point_reached`), and the acts of each edge of such a point that
has one listed are on a transfer that starts there (`point_coded`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

section Source

variable {R : Reader} {src : SourceProgram}

/-- The code has a transfer from the edge's point that begins as the edge's
acts do. -/
def Coded (R : Reader) (src : SourceProgram) (e : SymEdge (R.setting src)) : Prop :=
  ∃ acts, Begins e acts ∧ Listed (R.symbolic src).table (R.symbolic src).nexts (SPt.of e.src, acts) ∧
    (SPt.of e.src, R.stateAt src (SPt.of e.src), acts) ∈ (R.symbolic src).transfers (R.derives src)

theorem part_nexts (R : Reader) (src : SourceProgram) (f : SourceFn) : ∃ settled,
    (partOf R src f).table = (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).table ∧
      (partOf R src f).arrivals =
        (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).arrivals ∧
      (partOf R src f).nexts = (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).nexts := by
  unfold partOf settledFn
  dsimp only
  split
  · exact ⟨[], rfl, rfl, rfl⟩
  · split
    · exact ⟨_, rfl, rfl, rfl⟩
    · exact ⟨[], rfl, rfl, rfl⟩

theorem symbolic_nexts (R : Reader) (src : SourceProgram) :
    (R.symbolic src).nexts = (R.source src).fns.flatMap fun f => (partOf R src f).nexts := by
  change ((R.source src).fns.map (partOf R src)).flatMap (·.nexts) = _
  rw [List.flatMap_map]

/-- A point of the code's table belongs to the part of the function it
names. -/
theorem in_part (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns) {x}
    (h : x ∈ (R.symbolic src).table) (named : x.1.fn = f.name) : x ∈ (partOf R src f).table := by
  rw [symbolic_table] at h
  obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 h
  have same : g = f := same_of_nodup_map reads.functionKeys g hg f hf
    ((part_named R src reads hg x hx).symm.trans named)
  exact same ▸ hx

/-- A point with a state is in the code's table. -/
theorem stated_entry (reads : R.Reads src) {p : SPt} {st : State (R.setting src)}
    (state : R.stateAt src p = some st) : ∃ i, (p, i) ∈ (R.symbolic src).table := by
  have mem : p ∈ topo (R.symbolic src).table := (states_fed (R.symbolic src) (R.derives src) p st state).1
  obtain ⟨⟨q, i⟩, hx, rfl⟩ := List.mem_map.1 ((topo_spec _ (table_nodup R src reads)).2.1 p mem)
  exact ⟨i, hx⟩

/-- Every point an edge arrives at is in its function's part of the table. -/
theorem live_into (accepts : R.Accepts src) (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns) :
    ∀ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f,
      ∃ i, (SPt.of e.dst, i) ∈ (partOf R src f).table := by
  intro e he
  obtain ⟨settled, sig, entry, _, arrivals⟩ := part_built R src reads f hf
  obtain ⟨a, ha, eq⟩ := buildFn_arrivals _ _ _ f settled entry e he
  obtain ⟨st, state⟩ := entered_stated R src accepts (m := e.dst) (.inr (List.mem_map.2 ⟨a, by
    rw [symbolic_arrivals]
    exact List.mem_flatMap.2 ⟨f, hf, arrivals ▸ ha⟩, by rw [eq]⟩))
  obtain ⟨i, mem⟩ := stated_entry reads state
  exact ⟨i, in_part reads hf mem (live_arrives _ _ _ f e he).2.1⟩

/-- Each edge a function reaches has its acts in the source's code. -/
theorem edge_coded (accepts : R.Accepts src) (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {e : SymEdge (R.setting src)}
    (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f ∨
      e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f) : Coded R src e := by
  obtain ⟨settled, table, _, nexts⟩ := part_nexts R src f
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  suffices ∃ acts, Begins e acts ∧ Listed (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).table
      (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).nexts (SPt.of e.src, acts) by
    obtain ⟨acts, begins, listed⟩ := this
    suffices found : Listed (R.symbolic src).table (R.symbolic src).nexts (SPt.of e.src, acts) from
      ⟨acts, begins, found, listed_transfer (R.symbolic src) (R.derives src) found⟩
    rw [← table, ← nexts] at listed
    rcases listed with ⟨t, ht, taken⟩ | ⟨n, hn, taken⟩
    · exact .inl ⟨t, by rw [symbolic_table]; exact List.mem_flatMap.2 ⟨f, hf, ht⟩, taken⟩
    · exact .inr ⟨n, by rw [symbolic_nexts]; exact List.mem_flatMap.2 ⟨f, hf, hn⟩, taken⟩
  rcases he with he | he
  · exact live_listed _ _ _ f settled entry (fun e' he' => table ▸ live_into accepts reads hf e' he') he
  · exact ⟨e.acts, begins_own e, exit_listed _ _ _ f settled entry he⟩

/-- A machine point with a state is its function's first, or one an edge
arrives at. -/
theorem point_reached (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none) {st : State (R.setting src)}
    (state : R.stateAt src (SPt.of p) = some st) : ∃ f ∈ (R.source src).fns, p.fn = f.name ∧
      (p = entryOf f ∨ ∃ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f, e.dst = p) := by
  obtain ⟨i, mem⟩ := stated_entry reads state
  rw [symbolic_table] at mem
  obtain ⟨f, hf, mem⟩ := List.mem_flatMap.1 mem
  refine ⟨f, hf, part_named R src reads hf _ mem, ?_⟩
  obtain ⟨settled, sig, entry, table, _⟩ := part_built R src reads f hf
  rw [table] at mem
  rcases machine_entry _ _ _ f settled entry caller mem with h | ⟨_, _, _, _, e, he, dst, _⟩ | ⟨_, _, _, e, he, dst, _⟩
  · exact .inl h
  · exact .inr ⟨e, he, dst⟩
  · exact .inr ⟨e, he, dst⟩

/-- Where the function reaches an edge of a point, it reaches all the point's
edges. -/
theorem point_coded (accepts : R.Accepts src) (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {e0 : SymEdge (R.setting src)}
    (some_ : e0 ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f ∨
      e0 ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f) :
    ∀ e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f e0.src, Coded R src e := by
  have at0 : e0 ∈ (fnPoints f).flatMap (symEdgesOf (R.params src) (R.stateParams src) (R.source src) f) ∧
      (reachable (entryOf f) (fnEdges (R.params src) (R.stateParams src) (R.source src) f).2).contains e0.src := by
    rcases some_ with h | h
    · obtain ⟨mem, live⟩ := List.mem_filter.1 h
      rw [fnEdges_eq] at mem
      exact ⟨(List.mem_filter.1 mem).1, live⟩
    · obtain ⟨mem, live⟩ := List.mem_filter.1 h
      rw [fnEdges_eq] at mem
      exact ⟨(List.mem_filter.1 mem).1, live⟩
  obtain ⟨mem, live⟩ := at0
  obtain ⟨pt, hpt, he0⟩ := List.mem_flatMap.1 mem
  have own : e0.src = pt := ((symEdges_fine _ _ _).2.1 e0 he0).1
  intro e he
  have src' : e.src = e0.src := ((symEdges_fine _ _ _).2.1 e he).1
  have all : e ∈ (fnPoints f).flatMap (symEdgesOf (R.params src) (R.stateParams src) (R.source src) f) :=
    List.mem_flatMap.2 ⟨pt, hpt, own ▸ he⟩
  refine edge_coded accepts reads hf ?_
  cases ex : e.exit.isSome with
  | true =>
    refine .inr (List.mem_filter.2 ⟨?_, by rw [src']; exact live⟩)
    rw [fnEdges_eq]
    exact List.mem_filter.2 ⟨all, ex⟩
  | false =>
    refine .inl (List.mem_filter.2 ⟨?_, by rw [src']; exact live⟩)
    rw [fnEdges_eq]
    exact List.mem_filter.2 ⟨all, by rw [ex]; rfl⟩

end Source

end Kernel.DescribeProof.Formed
