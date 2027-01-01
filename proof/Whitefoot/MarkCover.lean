module

public import Whitefoot.JoinMarked
public import Whitefoot.MarkStatements

/-! # The write of a mark's join is told where a member marked its copy (#2409)

The join of a mark writes the cell only where some member's copy has a value. So a
member of the same launch wrote that copy before (`mark_written`), and that write
stands for the same cell. The reading that covers it for the enclosing member covers
the join's write too: what it tells of the marking statement it tells at the site's
launch, which the joining strand executes (`mark_covered`).

What is taken of the earlier write is its own cover, with the reading at the join's
endpoint (`MarkedWritesCovered`). It is a fact of an earlier step: nothing is taken
of the join, and not that the execution is free of races. #2410 shows it for every
member.
-/

@[expose] public section


namespace Kernel.CallProof

open OutsideHandles (ownBinding)

variable {c : Started SiteCode} {ty : SourceTyping} {env : Env} {ms : Nat → Machine SourcePt} {p t n : Nat}
  {s y : StrandId} {k : MemberKey} {x : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)} {a : Access}

/-- Each write, before step `t`, of a copy that the join of `x` finds marked has its
cover for member `y` in the reading `den`, by the statement its strand executes. -/
def MarkedWritesCovered (c : Started SiteCode) (env : Env) (den : Denotes SitePlace) (ms : Nat → Machine SourcePt)
    (t : Nat) (y : StrandId) (k : MemberKey) (x : Strand SourcePt) : Prop :=
  ∀ ids cells next, x.mode = .joining ids cells next → ∀ z ∈ ids, ∀ (num : Nat) cl v, cells[num]? = some cl →
    cl.family = .mark v → ∀ u i e b now, u < t → AtTurn ms u i e → e.kind = .access b → b.writes = true →
      b.place = copyPlace (z, 0) num → z <+: e.strand →
      ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) (ms u) now →
      StatementAccessCovered c.code den (ms u) y e.strand k (now.next y (ms u) e.strand) b

/-- The write `b` of step `u` by which the member `z` marked the copy that makes the
join at step `t` write `a`: it stands for the same cell, and the statement of member
`y` it is of is told at the launch at `f`. -/
structure MarkedBy (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt) (t : Nat) (y : StrandId)
    (x : Strand SourcePt) (f : Frame SourcePt) (a : Access) (ids : List StrandId) (cells : List Cell) (next : SourcePt)
    (z : StrandId) (num : Nat) (cl : Cell) (v : Owned) (u i : Nat) (e : Event) (b : Access)
    (now : ExecutingStatements) : Prop where
  mode : x.mode = .joining ids cells next
  child : z ∈ ids
  cell : cells[num]? = some cl
  family : cl.family = .mark v
  earlier : u < t
  turn : AtTurn ms u i e
  kind : e.kind = .access b
  writes : b.writes = true
  place : b.place = copyPlace (z, 0) num
  below : z <+: e.strand
  inside : y <+: z
  path : ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) (ms u) now
  stands : (ms u).standsFor b.place = (ms t).standsFor a.place
  mutable : ((ms t).standsFor a.place).root.immutableB = false
  told : ∀ q, now.next y (ms u) e.strand = some q → ∀ ctx, ∀ w ∈ c.code.tells ctx q, w ∈ c.code.tells ctx f.point

/-- A site accumulates a binding in one way. -/
theorem cell_once {prm : RowParams} {src : Source} {σ : SourceSite} {d d' : SiteCell} (one : d ∈ σ.cells prm src)
    (two : d' ∈ σ.cells prm src) (root : d.root = d'.root) : d = d' := by
  unfold SourceSite.cells at one two
  cases fn : src.fn? σ.fn with
  | none =>
    rw [fn] at one
    cases one
  | some g =>
    rw [fn] at one two
    dsimp only at one two
    unfold cellsOf at one two
    dsimp only at one two
    obtain ⟨r, _, made⟩ := List.mem_filterMap.mp one
    obtain ⟨how, way, made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨family, kind, rfl⟩ := Option.map_eq_some_iff.mp made
    obtain ⟨r', _, made'⟩ := List.mem_filterMap.mp two
    obtain ⟨how', way', made'⟩ := Option.bind_eq_some_iff.mp made'
    obtain ⟨family', kind', rfl⟩ := Option.map_eq_some_iff.mp made'
    have root : r = r' := root
    subst root
    cases Option.some.inj (way.symm.trans way')
    cases Option.some.inj (kind.symm.trans kind')
    rfl

/-- The write of a mark's join has an earlier write of a copy by a member of the
launch it joins. -/
theorem mark_written (i : CalleeRows.Inputs c ty) (names : ReaderNames c.code.base.params c.code.base.source)
    (unnamed : CopiesUnnamedIn c env (ms p)) (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p))
    (lt : t < p) (step : stepBy c env (ms t) s = some (ms (t + 1))) (look : (ms t).strand? s = some x)
    (under : y <+: (ms t).originOf s) (here : (stepAccesses (ms t) (ms (t + 1)))[n]? = some (s, a))
    (marked : MarkWrite (ms t) x a) (top : x.frames = f :: fs) (away : ¬ y <+: f.readAct.1)
    (inner : f.point.inside ≠ none) :
    ∃ ids cells next z num cl v u i e b now, MarkedBy c env ms t y x f a ids cells next z num cl v u i e b now := by
  obtain ⟨write, ids, cells, next, cl, v, mode, mem, family, place⟩ := marked
  have le := Nat.le_of_lt lt
  have reach := run.started le
  have idle := joining_idle reach s x look ids cells next mode
  have some_ : cells ≠ [] := by
    intro none_
    subst none_
    simp [joinedParts] at mem
  have ended : (ms t).ended = none := by
    obtain ⟨_, _, raw⟩ := stepBy_next step
    exact (stepStrand_next_shape raw).1
  have state := steps.state ⟨reach, run.reaches le (Nat.le_refl p)⟩
  have origin : (ms t).originOf s = f.origin := by simp [Machine.originOf, look, Strand.origin, top]
  rw [origin] at under
  -- The cells are those the launch lists.
  obtain ⟨_, path⟩ := trackStatements (run.before le) y
  obtain ⟨f', _, _, _, _, _, top', row, _⟩ := launch_held i path s x ids cells next look mode some_
  have head : f' = f := (List.cons.inj (top'.symm.trans top)).1
  rw [head] at row
  obtain ⟨σ, site, _, listed, _⟩ := SiteCode.launch_row (c := c.code) row
  have plain : ∀ cl ∈ cells, cl.cell.outsideCopies = true := by
    rw [listed]
    exact SourceCopies.launchCells_plain names σ _ _
  have source : ∀ cl ∈ cells, ∃ d ∈ σ.cells c.code.base.params c.code.base.source,
      cl = { cell := Place.binding (homeIn f.point.inside f.act d.root) d.root, family := d.family } := by
    intro cl mem
    rw [listed] at mem
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp mem
    exact ⟨d, hd, rfl⟩
  -- No part of the join is a copy of a member it waits for.
  have through : x.reach.redirect = x.redirect := by
    unfold Strand.reach
    split <;> rfl
  have new : ∀ z ∈ ids, ¬ z <+: x.id := by
    intro z hz low
    obtain ⟨j, st, g, _, _, L, _, starter, _⟩ := joined_launch run steps le look mode some_ hz
    obtain ⟨at_, _, _, ⟨callers, first⟩, _⟩ := L.site
    have up := (MemberBeside.ownerOf (run.started (Nat.le_of_lt L.begins.lt)) at_).under
    rw [show (ms j).originOf st.id = g.origin by simp [Machine.originOf, at_, Strand.origin, first], starter,
      ← Lineage.foundId look] at up
    have short := (low.trans up).length_le
    rw [L.id, List.length_append, List.length_singleton] at short
    omega
  have apart : ∀ act ∈ ids.map (fun i => ((i, 0) : ActId)), ∀ i,
      ∀ part ∈ joinedParts (ms t).store (ids.map fun i => (i, 0)) 0 cells,
      (copyPlace act i).root ≠ (part.cell.redirectBy x.reach.redirect).root := by
    intro act child i part hp eq
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp child
    obtain ⟨cell, hc, _, piece⟩ := (joinedParts_in hp).mem
    have outside : part.cell.outsideCopies = true := piece.outside.trans (plain cell hc)
    rw [through] at eq
    unfold Place.redirectBy at eq
    cases hit : x.redirect.find? (fun e => e.1.covers part.cell) with
    | some pair =>
      obtain ⟨_, dest⟩ := pair
      rw [hit] at eq
      exact JoinProtection.notAbove (copy_origins reach x (List.mem_of_find?_eq_some look)).roots (new z hz)
        (List.mem_of_find?_eq_some hit) i eq.symm
    | none =>
      rw [hit] at eq
      exact JoinProtection.differentRoots outside (JoinProtection.reserved z i) eq.symm
  obtain ⟨part, hp, reached, marks⟩ := join_wrote step look idle mode (fun z hz w found => by
    obtain ⟨j, _, _, _, key, L, before, _⟩ := joined_launch run steps le look mode some_ hz
    obtain ⟨w', found', member⟩ := state.taken z key
      ⟨member_stays (run.started L.begins.lt) (run.reaches before le) L.begins.listed, L.begins.taken⟩
    cases Option.some.inj (found.symm.trans found')
    exact StepKeeps.memberUnbound reach found member) apart here write
  -- The part that writes the cell is the mark's.
  obtain ⟨cell, at_, _, fam, piece⟩ := joinedParts_in hp
  obtain ⟨cell', hc', fam', piece'⟩ := (joinedParts_in mem).mem
  have hc := List.mem_of_getElem? at_
  obtain ⟨d, hd, rfl⟩ := source cell hc
  obtain ⟨d', hd', rfl⟩ := source cell' hc'
  have whole : part.cell = Place.binding (homeIn f.point.inside f.act d.root) d.root := piece.1
  have whole' : cl.cell = Place.binding (homeIn f.point.inside f.act d'.root) d'.root := piece'.1
  have standsPart : (ms t).standsFor (x.reached part.cell) = part.cell := by
    refine stands_reached reach look ?_
    rw [whole]
    exact plain _ hc
  have standsCell : (ms t).standsFor (x.reached cl.cell) = cl.cell := by
    refine stands_reached reach look ?_
    rw [whole']
    exact plain _ hc'
  have same : part.cell = cl.cell := by
    rw [← standsPart, ← reached, place]
    exact standsCell
  have root : d.root = d'.root :=
    (Root.binding.inj (congrArg Place.root (whole.symm.trans (same.trans whole')))).2
  have one := cell_once hd hd' root
  have mark : d.family = .mark v := by
    rw [one]
    exact fam'.symm.trans family
  obtain ⟨z, hz, h, value⟩ := marks v (fam.trans mark)
  have whole_ : part.copy (z, 0) = copyPlace (z, 0) part.index := by
    have nil : part.sub = [] := piece.2
    unfold CellPart.copy
    rw [nil]
    rfl
  rw [whole_] at value
  -- The member wrote it, executing a statement in its region.
  obtain ⟨j, st, g, es, key, L, before, starter, frames, _, still⟩ := joined_launch run steps le look mode some_ hz
  obtain ⟨_, _, _, ⟨callers, first⟩, _⟩ := L.site
  have head : g = f := (List.cons.inj (first.symm.trans (frames.trans top))).1
  rw [head] at L
  obtain ⟨u, i', e, b, low, high, turn, kind, writes, marked, below, _⟩ :=
    copy_written run steps le ended unnamed L before mode hz still at_
      (show Family.initialCopy d.family = none by rw [mark]; rfl) value
  obtain ⟨σ', w₀, site', region, based⟩ := inner_entry i run L inner
  have pre : y <+: z := by
    rw [L.id]
    exact under.trans (List.prefix_append _ _)
  have ne : y ≠ z := by
    intro eq
    have short := under.length_le
    have long := congrArg List.length L.id
    rw [← eq, List.length_append, List.length_singleton] at long
    omega
  obtain ⟨now, past, held⟩ := statements_within i run steps le ended L before mode hz still some_ starter frames pre ne
    under away based u low (Nat.le_of_lt high)
  have early := Nat.lt_trans high lt
  have reachU := run.started (Nat.le_of_lt early)
  obtain ⟨_, w, _, present, _⟩ := turn.indexed_cause run early kind
  obtain ⟨r, found, entry⟩ := joining_layers reachU s x (still u low (Nat.le_of_lt high)) ids cells next mode z hz
    part.index _ at_
  have copied : (ms u).standsFor (copyPlace (z, 0) part.index) =
      Place.binding (homeIn f.point.inside f.act d.root) d.root :=
    stands_for_copy reachU (List.mem_of_find?_eq_some found) entry []
  refine ⟨ids, cells, next, z, part.index, _, v, u, i', e, b, now, mode, hz, at_, mark, high, turn, kind, writes, marked,
    below, pre, past, ?_, ?_, fun q runs ctx w told => ?_⟩
  · rw [marked, copied, reached, standsPart, whole]
  · have cellAt : (ms t).standsFor a.place = Place.binding (homeIn f.point.inside f.act d.root) d.root := by
      rw [reached, standsPart, whole]
    exact (congrArg (fun q : Place => q.root.immutableB) cellAt).trans rfl
  · exact (held.executes i reachU pre ne (based u low (Nat.le_of_lt early)) ⟨_, present⟩ below runs).told site' region ctx told

/-- The write of a mark's join is told of member `y`'s launch statement where the
write that marked the copy is covered. -/
theorem mark_covered_by (i : CalleeRows.Inputs c ty) (derived : c.code = siteCodeOf c.code.base)
    (names : ReaderNames c.code.base.params c.code.base.source)
    (un : ∀ f ∈ c.code.base.source.fns, MemberNames.Unkeyed f) {den : Denotes SitePlace}
    {who : StrandId → Prop} {now : ExecutingStatements}
    (unnamed : CopiesUnnamedIn c env (ms p)) (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p))
    (lt : t < p) (path : ExecutingRuns c env y who (Machine.start c) (fun _ => none) (ms t) now)
    (member : (y, k) ∈ (ms t).members) (step : stepBy c env (ms t) s = some (ms (t + 1)))
    (look : (ms t).strand? s = some x) (under : y <+: (ms t).originOf s)
    (here : (stepAccesses (ms t) (ms (t + 1)))[n]? = some (s, a)) (marked : MarkWrite (ms t) x a)
    (covered : ∀ f fs, x.frames = f :: fs → ∀ ids cells next z num cl v u j e b earlier,
      MarkedBy c env ms t y x f a ids cells next z num cl v u j e b earlier →
        StatementAccessCovered c.code den (ms u) y e.strand k (earlier.next y (ms u) e.strand) b) :
    StatementAccessCovered c.code den (ms t) y s k (now.next y (ms t) s) a := by
  have le := Nat.le_of_lt lt
  have reach := run.started le
  have ok := aligned_reached i reach
  have live : x.completed = false := by
    obtain ⟨_, _, raw⟩ := stepBy_next step
    obtain ⟨_, ⟨w, found, live⟩, _⟩ := stepStrand_next_shape raw
    rw [Option.some.inj (look.symm.trans found)]
    exact live
  obtain ⟨write, ids, cells, next, cl, v, mode, mem, family, place⟩ := id marked
  have some_ : cells ≠ [] := by
    intro none_
    subst none_
    simp [joinedParts] at mem
  obtain ⟨f, fs, store, after, evs, entries, top, row, stands⟩ := launch_held i path s x ids cells next look mode some_
  obtain ⟨σ, site, _, listed, _⟩ := SiteCode.launch_row (c := c.code) row
  have plain : ∀ cl ∈ cells, cl.cell.outsideCopies = true := by
    rw [listed]
    exact SourceCopies.launchCells_plain names σ _ _
  obtain ⟨d, _, whole, _⟩ := (CellJoin.reduced mode mem place).stands reach look mode listed plain
  have origin : (ms t).originOf s = f.origin := by simp [Machine.originOf, look, Strand.origin, top]
  have below := under
  rw [origin] at below
  by_cases own : y <+: (homeIn f.point.inside f.act d.root).1
  · refine .inl ?_
    rw [whole]
    exact ownBinding.mpr own
  have away : ¬ y <+: (reaching f.point.inside f.act).1 := fun above =>
    own (above.trans ((ok.reaching_above reach look live _ f (Nat.lt_succ_self _) (head_line look top)).2 d.root))
  have out : ¬ y <+: f.readAct.1 := by
    rw [site_read site]
    exact away
  obtain ⟨τ, g₀, tm, E⟩ := enclosing_at i derived un reach member look live top below away row site
  obtain ⟨_, _, _, z, num, _, _, u, j, e, b, earlier, M⟩ :=
    mark_written i names unnamed run steps lt step look under here marked top out E.inside
  have reachU := run.started (Nat.le_trans (Nat.le_of_lt M.earlier) le)
  have cover := covered f fs top _ _ _ _ _ _ _ _ _ _ _ _ M
  unfold StatementAccessCovered at cover
  rw [M.stands, whole] at cover
  rcases cover with mine | ⟨_, external⟩
  · exact (own (ownBinding.mp mine)).elim
  obtain ⟨ctx, q, old, runs, w, told, _, foreign, wrote, spot⟩ := external.listed rfl
  obtain ⟨_, _, on, act, inside⟩ := E.runs
  have reading := ctx_kept i reachU (run.reaches (Nat.le_of_lt M.earlier) le) on act inside old
  have same := Option.some.inj (reading.symm.trans E.ctx)
  refine .inr ⟨fun y' k' there originSame _ ours => ?_, ?_⟩
  · rw [whole] at ours
    exact (E.apart d.root own).2 y' k' there originSame (ownBinding.mp ours)
  rw [whole]
  show ExternalAccess (.binding _ d.root) a _
  refine (ite_eq_right (show ¬ (Root.binding (homeIn f.point.inside f.act d.root) d.root).immutableB = true from
    Bool.false_ne_true)).mpr ?_
  refine ⟨ctx, f.point, reading, ?_, w, M.told q runs ctx w told, .inr (.inr ⟨?_, ?_⟩), foreign,
    fun _ => wrote M.writes, ?_⟩
  · unfold ExecutingStatements.next
    rw [no_row look mode, stands below out]
    rfl
  · unfold Machine.atStatement
    rw [look]
    simp [mode]
  · rw [same]
    exact SiteCode.touches_launch site E.ready
  · rcases spot with none_ | ⟨r, r', named, reads, covers⟩ | ⟨quiet, _⟩
    · exact .inl none_
    · refine .inr (.inl ⟨r, r', named, reads, ?_⟩)
      show r'.covers ((ms t).standsFor a.place) = true
      rw [← M.stands]
      exact covers
    · cases M.writes.symm.trans quiet

/-- The same from the covers of every write of a marked copy. -/
theorem mark_covered (i : CalleeRows.Inputs c ty) (derived : c.code = siteCodeOf c.code.base)
    (names : ReaderNames c.code.base.params c.code.base.source)
    (un : ∀ f ∈ c.code.base.source.fns, MemberNames.Unkeyed f) {den : Denotes SitePlace}
    {who : StrandId → Prop} {now : ExecutingStatements}
    (unnamed : CopiesUnnamedIn c env (ms p)) (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p))
    (lt : t < p) (path : ExecutingRuns c env y who (Machine.start c) (fun _ => none) (ms t) now)
    (member : (y, k) ∈ (ms t).members) (step : stepBy c env (ms t) s = some (ms (t + 1)))
    (look : (ms t).strand? s = some x) (under : y <+: (ms t).originOf s)
    (here : (stepAccesses (ms t) (ms (t + 1)))[n]? = some (s, a)) (marked : MarkWrite (ms t) x a)
    (covered : MarkedWritesCovered c env den ms t y k x) :
    StatementAccessCovered c.code den (ms t) y s k (now.next y (ms t) s) a :=
  mark_covered_by i derived names un unnamed run steps lt path member step look under here marked
    fun _ _ _ _ _ _ z _ _ _ _ _ _ _ _ M => covered _ _ _ M.mode z M.child _ _ _ M.cell M.family _ _ _ _ _ M.earlier M.turn
      M.kind M.writes M.place M.below M.path

#print axioms mark_written
#print axioms mark_covered

end Kernel.CallProof
