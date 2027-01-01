module

public import Whitefoot.DescribeProof.Forms.Points

/-!
# A point the program reaches has an edge (part L8, #1992, #2025)

Acceptance asks that the code goes on from each point the program reaches, or
that the activation ends there (`incompleteFlow`), so each such point has an
edge (`point_edge`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

section Chain

variable {σ : StateSetting}

theorem passChain_keeps (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String)
    (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt))
    {x : SPt × Into σ SPt} (h : x ∈ pts) : x ∈ (passChain f inv base label start passed j pts).1 := by
  obtain ⟨new, list, _⟩ := passChain_facts f inv base label passed start j pts
  rw [list]
  exact List.mem_append_left _ h

/-- An edge with a call begins its chain at the call's continuation. -/
theorem chainOf_continues (f : SourceFn) (inv : SPos → Option LocalInvariant) {e : SymEdge σ} {c : SymCall σ}
    (called : e.call = some c) :
    ∃ after, (e.callPoint, Into.continuation (SPt.of e.src) e.acts c.info after) ∈ (chainOf f inv e).2.1 := by
  unfold chainOf
  rw [called]
  exact ⟨_, passChain_keeps _ _ _ _ _ _ _ _ List.mem_cons_self⟩

/-- So does one that ends its activation. -/
theorem exitPoints_continues {e : SymEdge σ} {c : SymCall σ} (called : e.call = some c) (ends : e.exit.isSome = true) :
    ∃ y, e.exitPoints = some y ∧
      (e.callPoint, Into.continuation (SPt.of e.src) e.acts c.info []) ∈ y.1 := by
  obtain ⟨x, exit⟩ := Option.isSome_iff_exists.1 ends
  unfold SymEdge.exitPoints
  rw [exit]
  refine ⟨_, rfl, ?_⟩
  simp only [called]
  exact List.mem_cons_self

end Chain

section Built

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {settled : List (SPt × HeaderInfo)}

/-- What a function's code records of arrivals is of the edges it goes on
by. -/
theorem arrivals_live {sig : EntrySig σ} (entry : sp.entry f = some sig) {a}
    (ha : a ∈ (buildFn prm sp src f settled).arrivals) : ∃ e ∈ liveEdges prm sp src f, a.1 = (e.src, e.dst) := by
  unfold buildFn at ha
  rw [entry] at ha
  obtain ⟨key, hkey, rfl⟩ := List.mem_map.1 ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hkey)
  obtain ⟨⟨e, vs, last, hdr⟩, hc, rfl⟩ := List.mem_map.1 hx
  obtain ⟨w, hw, shape⟩ := List.mem_map.mp hc
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hw
  have same : e = e' := (congrArg Prod.fst shape).symm.trans (chainOf_edge f (sp.localInvariant f) e')
  subst same
  exact ⟨e, he', rfl⟩

/-- What it records of its ends is of the edges that end its activation. -/
theorem exits_ending {sig : EntrySig σ} (entry : sp.entry f = some sig) {x}
    (hx : x ∈ (buildFn prm sp src f settled).exits) : ∃ e ∈ exitEdges prm sp src f, x.arrive.src = e.src := by
  have eq : (buildFn prm sp src f settled).exits =
      ((exitEdges prm sp src f).filterMap SymEdge.exitPoints).map (·.2) := by
    unfold buildFn
    rw [entry]
    rfl
  rw [eq] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨e, he, made⟩ := List.mem_filterMap.1 hy
  refine ⟨e, he, ?_⟩
  unfold SymEdge.exitPoints at made
  obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.1 made
  rfl

end Built

/-! ## What a point's form needs -/

private theorem range_some (n : Nat) : List.range (max 1 n) ≠ [] := by
  intro none'
  have len := congrArg List.length none'
  rw [List.length_range, List.length_nil] at len
  omega

/-- A point that needs edges or ends by its statement's form needs one at
least. -/
theorem needed_some {prm : RowParams} {src : Source} {f : SourceFn} {s : Tree} {p : SourcePt} {ks ends : List Nat}
    (h : neededEdges prm src f s p = some (ks, ends)) : ks ≠ [] ∨ ends ≠ [] := by
  unfold neededEdges at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (simp only [Option.bind_eq_some_iff] at h
       obtain ⟨_, _, h⟩ := h)
    | skip
  all_goals repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact .inl (List.cons_ne_nil _ _))
    | (cases h; exact .inr (List.cons_ne_nil _ _))
    | (cases h; exact .inl (range_some _))

section Source

variable {R : Reader} {src : SourceProgram}

theorem part_exits (R : Reader) (src : SourceProgram) (f : SourceFn) : ∃ settled,
    (partOf R src f).exits = (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).exits := by
  unfold partOf settledFn
  dsimp only
  split
  · exact ⟨[], rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨[], rfl⟩

theorem symbolic_exits (R : Reader) (src : SourceProgram) :
    (R.symbolic src).exits = (R.source src).fns.flatMap fun f => (partOf R src f).exits := by
  change ((R.source src).fns.map (partOf R src)).flatMap (·.exits) = _
  rw [List.flatMap_map]

/-- A function of the source is the one its name finds. -/
theorem found_fn (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns) :
    (R.source src).fn? f.name = some f := by
  cases found : (R.source src).fn? f.name with
  | none => exact absurd (beq_self_eq_true f.name) (by simpa using List.find?_eq_none.1 found f hf)
  | some g =>
    have mem := List.mem_of_find?_eq_some found
    have name : g.name = f.name := by simpa using List.find?_some found
    rw [same_of_nodup_map reads.functionKeys g mem f hf name]

/-- A reached edge is one of its own point's. -/
theorem edge_from {f : SourceFn} {e : SymEdge (R.setting src)}
    (h : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f ∨
      e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f) :
    e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f e.src ∧ e.src.fn = f.name ∧
      e.src.caller = none := by
  rcases h with h | h <;>
    · have mem := (List.mem_filter.1 h).1
      rw [fnEdges_eq] at mem
      obtain ⟨here, named, caller, _⟩ := edge_at _ _ _ f (List.mem_filter.1 mem).1
      exact ⟨here, named, caller⟩

/-- A reached edge with a call has the call's continuation in the code. -/
theorem edge_into (accepts : R.Accepts src) (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {e : SymEdge (R.setting src)}
    (h : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f ∨
      e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f) {c : SymCall (R.setting src)}
    (called : e.call = some c) :
    ∃ q after, SymCode.into (R.symbolic src) q = .continuation (SPt.of e.src) e.acts c.info after ∧
      (SPt.of e.src, e.acts, c.info) ∈ (R.symbolic src).continuations := by
  obtain ⟨settled, sig, entry, table, _⟩ := part_built R src reads f hf
  suffices listed : ∃ after, (e.callPoint, Into.continuation (SPt.of e.src) e.acts c.info after) ∈
      (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).table by
    obtain ⟨after, listed⟩ := listed
    have there : (e.callPoint, Into.continuation (SPt.of e.src) e.acts c.info after) ∈ (R.symbolic src).table := by
      rw [symbolic_table]
      exact List.mem_flatMap.2 ⟨f, hf, table ▸ listed⟩
    have into := into_entry (table_nodup R src reads) there
    refine ⟨e.callPoint, after, into, ?_⟩
    unfold SrcCode.continuations
    refine List.mem_filterMap.2 ⟨e.callPoint, ?_, ?_⟩
    · show e.callPoint ∈ topo (R.symbolic src).table
      exact (topo_spec _ (table_nodup R src reads)).2.2.2 _ there fun d hd => table_fed R src accepts reads _ there d hd
    · rw [show SymCode.into (R.symbolic src) e.callPoint = _ from into]
  rw [buildFn_table _ _ _ f settled entry]
  rcases h with h | h
  · obtain ⟨after, mem⟩ := chainOf_continues f ((R.stateParams src).localInvariant f) called
    exact ⟨after, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_filterMap.mpr ⟨_, List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨e, h, rfl⟩, mem⟩, rfl⟩))))⟩
  · have ends : e.exit.isSome = true := by
      have mem := (List.mem_filter.1 h).1
      rw [fnEdges_eq] at mem
      exact (List.mem_filter.1 mem).2
    obtain ⟨y, points, mem⟩ := exitPoints_continues called ends
    exact ⟨[], List.mem_append_right _ (List.mem_flatMap.2 ⟨y, List.mem_filterMap.2 ⟨e, h, points⟩, mem⟩)⟩

/-- The code goes on from each point the program reaches, or ends there. -/
theorem point_edge (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st) :
    ∃ f ∈ (R.source src).fns, p.fn = f.name ∧ ∃ s0, stmtAt f.body p.pos = some s0 ∧
      ∃ e, (e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f ∨
        e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f) ∧ e.src = p := by
  obtain ⟨f, hf, named, reached⟩ := point_reached reads caller state
  refine ⟨f, hf, named, ?_⟩
  have entered : p ∈ (R.source src).fns.map entryOf ++ (R.symbolic src).arrivals.map (·.1.2) := by
    refine List.mem_append.2 ?_
    rcases reached with rfl | ⟨e, he, rfl⟩
    · exact .inl (List.mem_map.2 ⟨f, hf, rfl⟩)
    · obtain ⟨settled, sig, entry, _, arrivals⟩ := part_built R src reads f hf
      obtain ⟨a, ha, eq⟩ := buildFn_arrivals _ _ _ f settled entry e he
      refine .inr (List.mem_map.2 ⟨a, ?_, by rw [eq]⟩)
      rw [symbolic_arrivals]
      exact List.mem_flatMap.2 ⟨f, hf, arrivals ▸ ha⟩
  have flow := List.filter_eq_nil_iff.1 accepts.complete.1 p (List.mem_eraseDups.2 entered)
  have here : (statesOf (R.symbolic src) (R.derives src)).lookup (SPt.of p) = some st := state
  have fn_ : (R.source src).fn? p.fn = some f := by rw [named]; exact found_fn reads hf
  simp only [here, fn_, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.bind_some] at flow
  cases stands : stmtAt f.body p.pos with
  | none =>
    rw [stands] at flow
    exact absurd rfl flow
  | some s0 =>
    refine ⟨s0, rfl, Classical.byContradiction fun none_ => ?_⟩
    have off : ∀ g ∈ (R.source src).fns, ∀ e,
        (e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g ∨
          e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) g) → (e.src == p) = false := by
      intro g hg e he
      refine beq_eq_false_iff_ne.2 fun same => ?_
      have fnName : e.src.fn = g.name := (edge_from he).2.1
      have eq : g = f := same_of_nodup_map reads.functionKeys g hg f hf
        (fnName.symm.trans ((congrArg SourcePt.fn same).trans named))
      subst eq
      exact none_ ⟨e, he, same⟩
    have noEdges : ((R.symbolic src).arrivals.flatMap fun x => if x.1.1 == p then x.2 else []) = [] := by
      refine List.flatMap_eq_nil_iff.2 fun x hx => ?_
      rw [symbolic_arrivals] at hx
      obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨settled, sig, entry, _, arrivals⟩ := part_built R src reads g hg
      obtain ⟨e, he, key⟩ := arrivals_live entry (arrivals ▸ hx)
      rw [key, off g hg e (.inl he)]
      rfl
    have noEnds : ∀ k, ((R.symbolic src).exits.any fun x => x.arrive.src == p && x.arrive.choice == some k &&
        (R.symbolic src).table.any (·.1 == x.point)) = false := by
      intro k
      refine List.any_eq_false.2 fun x hx => ?_
      rw [symbolic_exits] at hx
      obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨settled, exits⟩ := part_exits R src g
      obtain ⟨sig, entry, _⟩ := reads.entry g hg
      obtain ⟨e, he, key⟩ := exits_ending entry (exits ▸ hx)
      rw [key, off g hg e (.inr he)]
      simp
    rw [stands] at flow
    simp only [Option.map_some, noEdges, noEnds, List.any_nil, List.isEmpty_nil] at flow
    have wants : ∀ o : Option (List Nat × List Nat), (o = some ([], []) → False) →
        (match o with
          | some (ks, exits) => !(ks.all fun _ => false) || !(exits.all fun _ => false)
          | none => true) = true := by
      rintro (_ | ⟨_ | ⟨_, _⟩, _ | ⟨_, _⟩⟩) h
      · rfl
      · exact absurd rfl h
      · rfl
      · rfl
      · rfl
    exact flow (wants _ fun eq => (needed_some eq).elim (fun h => h rfl) fun h => h rfl)

end Source

end Kernel.DescribeProof.Formed
