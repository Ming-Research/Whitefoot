module

public import Whitefoot.OwnProofs.RowFormedStep
public import Whitefoot.DescribeProof.Returns.NumberTables
public import Whitefoot.DescribeProof.Returns.Ancestors
public import Whitefoot.DescribeProof.Returns.Reads
public import Whitefoot.DescribeProof.Returns.Selection
public import Whitefoot.DescribeProof.Returns.Written
public import Whitefoot.DescribeProof.Returns.WrittenArguments
public import Whitefoot.DescribeProof.WaysKept.SelectedLength

/-! # Paths read at the return of a body call

A restoration can describe the edits by any set. Use the writes listed
for this valuation to compare with the machine at a vacated destination.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof.CallWrites

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {b : BodyReturn R src m prior} {D : Place → Prop} {a2 : ArrivalAt (R.setting src)}
  {v : SValuation}

/-- Each listed write lies below an actual argument. Keep the type of
that argument even when a different parameter reads the reference. -/
theorem listed_argument {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (passes : RowPassesArguments R src env start b.made b.earlier)
    (hv : b.args v) (cov : CoversUnder (R.setting src) b.state b.a1 v)
    {x : String} {d : Place} (mem : (x, d) ∈ callPlaces (R.setting src) b.state b.info v b.a1.store) :
    ∃ name c t ts, (name, c) ∈ b.passed ∧ c.targets = some ts ∧
      CallWrites.FitsAcross (R.cells src) b.store b.atEnd.store b.dests t c ts ∧
      ∃ p ∈ ts, p.covers d = true := by
  letI := R.bodyTypes src
  obtain ⟨_, _, _, well, _⟩ := continuation_arguments h covered free so passes b.row b.at_ b.given
  have formed := ClauseReads.continuation_formed (acceptedCodeFormed R src h.accepts h.reads) b.at_.into b.at_.state
  obtain ⟨params, args, passed⟩ := b.given.2.2.2.2.2 v hv cov
  obtain ⟨a, ha, target, _, _, among⟩ := mem_callPlaces.mp mem
  cases hp : rowPlaces (R.setting src) b.state v b.a1.store a.1 target a.2 with
  | none => rw [hp] at among; cases among
  | some ps =>
    rw [hp] at among
    obtain ⟨c, _, _, _, _, hc, _, _, _, _, places, _⟩ := rowPlaces_spec hp
    unfold RowRegion.places at places
    dsimp only at places
    obtain ⟨_, _, mapped⟩ := Option.bind_eq_some_iff.mp places
    obtain ⟨_, _, physical⟩ := StateProof.Extend.mapM_mem _ mapped d among
    obtain ⟨p, inHeld, over⟩ := StateProof.FollowsProof.physical_held physical
    obtain ⟨⟨name, region⟩, writes, _, e, he, eq, _, ty, _, _, refers, tp, held⟩ :=
      write_argument formed args ha
    have canon := StateProof.Growing.canon_of_has well (StateProof.has_of_tyOf tp)
    change contentIn (evalAll (R.setting src) v b.state) (b.state.canon a.1) = some c at hc
    unfold BodyReturn.state at hc
    rw [canon, held] at hc
    cases hc
    change e.name = name at eq
    subst name
    have param : (e.name, e.ty) ∈ b.info.ctx.params := args.1 ▸ List.mem_map_of_mem he
    obtain ⟨_, t, ts, _, targets, fit, _⟩ := written_passed h (acceptedCodeFormed R src h.accepts h.reads)
      free so.execution (ClauseReads.direct_before (h.lands free so.execution) covered so)
      b.row b.at_.into b.at_.state b.ends writes param refers (passed e he)
    have same : heldPlaces e.held = ts := by
      cases val : e.held <;> rw [val] at targets <;> cases targets <;> rfl
    exact ⟨_, _, _, _, passed e he, targets, fit, p, same ▸ inHeld, over⟩

/-- A strict ancestor of a listed write keeps its head. At a place
apart from the entire list the caller retains the whole value. -/
theorem BodyReturn.head_outside (restored : b.Restores D a2) (hv : b.args v)
    (cov : CoversUnder (R.setting src) b.state b.a1 v) (d : Place)
    (free : ∀ q, Listed (callPlaces (R.setting src) b.state b.info v b.a1.store) q → q.covers d = false) :
    RowKept.SameHead (b.a1.store.get? d) (a2.store.get? d) := by
  have taken := restored.taken v hv cov
  by_cases hit : ∃ q, Listed (callPlaces (R.setting src) b.state b.info v b.a1.store) q ∧ d.covers q = true
  · obtain ⟨q, ⟨x, hx⟩, over⟩ := hit
    have ne : d ≠ q := by
      rintro rfl
      exact Bool.false_ne_true ((free d ⟨x, hx⟩).symm.trans over)
    rcases ancestors_agg (taken.around (x, q) hx) over ne (fun y hy => free y ⟨x, hy⟩) with
      ⟨_, _, _, _, left, right, len⟩ | ⟨_, _, left, right, numbers⟩
    · rw [StateProof.ownedAt_get left, StateProof.ownedAt_get right]
      exact .agg len
    · rw [StateProof.ownedAt_get left, StateProof.ownedAt_get right]
      exact .keyed numbers
  · rw [taken.outside d]
    · exact .same _
    rintro ⟨x,q⟩ hx overlap
    rcases Bool.or_eq_true_iff.mp overlap with above | below
    · exact Bool.false_ne_true ((free q ⟨x, hx⟩).symm.trans above)
    · exact hit ⟨q, ⟨x, hx⟩, below⟩

/-- Only a covering listed write needs the machine comparison. This
also protects the base and key sets of a range with no elements. -/
theorem restored_heads {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (passes : RowPassesArguments R src env start b.made b.earlier)
    (restored : b.Restores D a2) (hv : b.args v)
    (cov : CoversUnder (R.setting src) b.state b.a1 v)
    {e : RootEntry (R.setting src).toRelSetting} (he : e ∈ b.params) (read : b.info.readsThrough e.name) :
    WaysKept.HeadsKept b.a1.store a2.store e.held ∧
    refValid b.atEnd.trace (.binding b.k.act (entryName e.name)) = true ∧
    ∃ i, lastBind b.atEnd.trace (.binding b.k.act (entryName e.name)) =
      some (i, heldPlaces e.held, e.held.support) := by
  obtain ⟨roots, _, machine, valid, _, _, bound⟩ := read_places h (acceptedCodeFormed R src h.accepts h.reads)
    free so.execution (ClauseReads.direct_before (h.lands free so.execution) covered so)
    b.row b.at_.into b.at_.state b.ends b.running e he read
  refine ⟨heads_after (BodyReturn.head_outside restored hv cov) ?_ ?_
    (restored.kept b.under b.running) roots machine, valid, bound⟩
  · rintro d ⟨x, hx⟩ y hy
    obtain ⟨_, _, _, _, _, _, fit, p, hp, over⟩ := listed_argument h covered free so passes hv cov hx
    change y ∈ b.dests.filter (fun z => (b.store.get? z).isNone) at hy
    obtain ⟨dest, empty⟩ := List.mem_filter.mp hy
    exact ov_apart_of_covers (fit.taken y dest (Option.isNone_iff_eq_none.mp empty) p hp)
      (ov_covers_refl y) over
  · intro d off
    refine b.given.2.2.2.2.1.1 d ?_
    intro x hx gone
    exact off x (List.mem_filter.mpr ⟨hx, by rw [gone]; rfl⟩)


/-- The covering argument has the same field or element type at both
ends. Compare just that place in each arrival with the machine. -/
theorem listed_fit {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (passes : RowPassesArguments R src env start b.made b.earlier)
    (restored : b.Restores D a2) (hv : b.args v) (cov : CoversUnder (R.setting src) b.state b.a1 v)
    {x : String} {d : Place} (mem : (x, d) ∈ callPlaces (R.setting src) b.state b.info v b.a1.store)
    (root : KeptRoot b.s b.under.holding b.k.act d.root) :
    ∃ p : Place, ∃ t a c, p.covers d = true ∧ b.a1.store.get? p = some (.owned a) ∧
      a2.store.get? p = some (.owned c) ∧ fitsTy (R.cells src) t a = true ∧ fitsTy (R.cells src) t c = true := by
  obtain ⟨_, arg, _, ts, _, targets, fit, p, hp, over⟩ := listed_argument h covered free so passes hv cov mem
  have before := fit.atCall
  have after := fit.atEnd
  cases sel : arg.sel? with
  | none => rw [sel] at before; contradiction
  | some choice =>
    rw [sel] at before after
    rw [Option.some.inj (targets.symm.trans (RowFormedStep.held_parts sel).1)] at hp
    obtain ⟨t, ty, left⟩ := RowFormedStep.selFits_iff.mp before
    obtain ⟨u, other, right⟩ := RowFormedStep.selFits_iff.mp after
    obtain rfl := Option.some.inj (ty.symm.trans other)
    have first := left p hp
    have last := right p hp
    obtain ⟨a, ha⟩ := FirstEvent.owned_fit first
    obtain ⟨c, hc⟩ := FirstEvent.owned_fit last
    have away := fun y hy gone => fit.taken y hy gone p (by
      rw [Option.some.inj (targets.symm.trans (RowFormedStep.held_parts sel).1)]
      exact hp)
    rw [(ov_covers_iff.mp over).1] at root
    refine ⟨p, t, a, c, over, (b.given.2.2.2.2.1.1 p away).trans ha,
      (place_of_emptied (restored.kept b.under b.running) root ?_).trans hc, ?_, ?_⟩
    · intro y hy
      change y ∈ b.dests.filter (fun z => (b.store.get? z).isNone) at hy
      obtain ⟨dest, empty⟩ := List.mem_filter.mp hy
      exact away y dest (Option.isNone_iff_eq_none.mp empty)
    · unfold holdsFitExcept at first
      rw [ha] at first
      exact first
    · unfold holdsFitExcept at last
      rw [hc] at last
      exact last

private theorem table_head {s t : Store} {q : Place}
    (old : s.get? q = some (.owned (.keyed (.nil (.map true)))))
    (same : RowKept.SameHead (s.get? q) (t.get? q)) :
    ∃ m : Sparse, t.get? q = some (.owned (.keyed m)) ∧ m.numbers = .map true := by
  rw [old] at same
  generalize t.get? q = y at same ⊢
  cases same with
  | same => exact ⟨_, rfl, rfl⟩
  | keyed eq => exact ⟨_, rfl, eq⟩

/-- A changed child of a number table must be covered by a listed write.
If its argument contains the table, fit fixes the whole table. If the
argument is the child, its primitive type excludes a hole or payload. -/
theorem fixed_table {s t : Store} {q : Place} {Ty : Type} (tc : TypeCells Ty)
    (old : s.get? q = some (.owned (.keyed (.nil (.map true)))))
    (same : RowKept.SameHead (s.get? q) (t.get? q))
    (changed : ∀ i, s.get? (q.below [i]) ≠ t.get? (q.below [i]) →
      ∃ p : Place, ∃ u a c, p.covers (q.below [i]) = true ∧ s.get? p = some (.owned a) ∧
        t.get? p = some (.owned c) ∧ fitsTy tc u a = true ∧ fitsTy tc u c = true) :
    t.get? q = some (.owned (.keyed (.nil (.map true)))) := by
  obtain ⟨m, now, numbers⟩ := table_head old same
  cases m with
  | nil n =>
    change n = .map true at numbers
    exact numbers ▸ now
  | cell i ps tail =>
    have first : s.get? (q.below [i]) = some (.owned (.int 64 false i)) := CallFill.below old [i]
    have last := CallFill.below now [i]
    have bad : t.get? (q.below [i]) = none ∨
        t.get? (q.below [i]) = some (.owned (.agg false 1 ps)) := by
      rw [last]
      simp only [Owned.at?, Sparse.get, numbers, Sparse.find?, Nat.lt_irrefl, ↓reduceIte]
      cases ps <;> simp [Sparse.unpack, Sparse.present]
    have diff : s.get? (q.below [i]) ≠ t.get? (q.below [i]) := by
      rcases bad with h | h <;> rw [first, h] <;> simp
    obtain ⟨p, u, a, c, under, atA, atC, fitsA, fitsC⟩ := changed i diff
    rcases cover_one under with top | rfl
    · obtain ⟨r, eq⟩ := StateProof.covers_split top
      have read := CallFill.below atC r
      change t.get? ⟨p.root, p.path ++ r⟩ = _ at read
      rw [← eq, now] at read
      obtain ⟨_, hit, eq'⟩ := Option.map_eq_some_iff.mp read.symm
      cases eq'
      have impossible := NumberTables.of_fit _ _ _ fitsC r _ hit numbers
      contradiction
    · rw [first] at atA
      cases atA
      rcases bad with gone | stored
      · rw [gone] at atC; contradiction
      rw [stored] at atC
      cases atC
      simp only [fitsTy, fitsF, List.contains_nil, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at fitsA
      simp [fitsTy, fitsF, fitsA.1] at fitsC


theorem restored_tables {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (passes : RowPassesArguments R src env start b.made b.earlier)
    (restored : b.Restores D a2) (hv : b.args v) (cov : CoversUnder (R.setting src) b.state b.a1 v)
    {e : RootEntry (R.setting src).toRelSetting} (he : e ∈ b.params) (read : b.info.readsThrough e.name)
    (heads : WaysKept.HeadsKept b.a1.store a2.store e.held) :
    WaysKept.TablesKept b.a1.store a2.store e.held := by
  intro word held a here inMap
  let q := word.map.below [Layout.lengths]
  have old : b.a1.store.get? q = some (.owned (.keyed (.nil (.map true)))) := by
    rw [CallFill.below (StateProof.ownedAt_get here), WaysKept.MapPaths.inMap_iff.mp inMap]
    rfl
  have mem : q.below [word.count] ∈ heldPlaces e.held := by
    rw [← held, StateProof.PlacesAgree.below_twice]
    exact List.mem_cons_self
  have ne : q ≠ q.below [word.count] := by
    intro eq
    have bad := congrArg (fun p : Place => p.path.length) eq
    simp [Place.below] at bad
  have same := heads _ q (ov_covers_below q [word.count]) (.inl ⟨mem, ne⟩)
  have root : KeptRoot b.s b.under.holding b.k.act q.root :=
    (read_places h (acceptedCodeFormed R src h.accepts h.reads) free so.execution
      (ClauseReads.direct_before (h.lands free so.execution) covered so)
      b.row b.at_.into b.at_.state b.ends b.running e he read).1 (q.below [word.count]) (List.mem_append_left _ mem)
  suffices now : a2.store.get? q = some (.owned (.keyed (.nil (.map true)))) by
    unfold ownedAt
    rw [now]
  apply fixed_table (R.cells src) old same
  intro i diff
  by_cases hit : ∃ d, Listed (callPlaces (R.setting src) b.state b.info v b.a1.store) d ∧
      d.covers (q.below [i]) = true
  · obtain ⟨d, ⟨x, hx⟩, over⟩ := hit
    have kept : KeptRoot b.s b.under.holding b.k.act d.root := (ov_covers_iff.mp over).1 ▸ root
    obtain ⟨p, t, left, right, top, fit⟩ := listed_fit h covered free so passes restored hv cov hx kept
    exact ⟨p, t, left, right, ov_covers_trans top over, fit⟩
  · have head := BodyReturn.head_outside restored hv cov (q.below [i]) fun d hd =>
      Bool.eq_false_iff.mpr fun over => hit ⟨d, hd, over⟩
    have first : b.a1.store.get? (q.below [i]) = some (.owned (.int 64 false i)) := CallFill.below old [i]
    rw [first] at head diff
    generalize a2.store.get? (q.below [i]) = z at head diff
    cases head
    exact absurd rfl diff


/-- With the slot lookups established, one comparison serves both ordinary
references and references to a map selection's length. -/
theorem restored_target {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (passes : RowPassesArguments R src env start b.made b.earlier)
    (restored : b.Restores D a2) (hv : b.args v) (cov : CoversUnder (R.setting src) b.state b.a1 v)
    {e : RootEntry (R.setting src).toRelSetting} (he : e ∈ b.params) (read : b.info.readsThrough e.name)
    (heads : WaysKept.HeadsKept b.a1.store a2.store e.held)
    (present : ∀ p ∈ heldPlaces e.held, (ownedAt a2.store p).isSome = true)
    {tg : RefTarget} {ty : (R.setting src).Ty}
    (slots : ∀ (p : Place) (a c : Owned) (el tp : (R.setting src).Ty) (path : SPath) (r : Path),
      WaysKept.WalkOrigin b.state v tg p el path → ownedAt b.a1.store p = some a → ownedAt a2.store p = some c →
      WaysKept.LiesAlong e.held (p.below r) →
      walkPath (R.setting src) (contentIndex (evalAll (R.setting src) v b.state)) a el path = some (r, tp) →
      WaysKept.SlotsAbove (R.setting src) el a c r)
    (target : targetAt (R.setting src) b.state v b.a1.store tg e.held ty = true) :
    targetAt (R.setting src) b.state v a2.store tg e.held ty = true := by
  have tables := restored_tables h covered free so passes restored hv cov he read heads
  have full := fun p hp (_ : (ownedAt b.a1.store p).isSome = true) => present p hp
  exact WaysKept.target_moves_with_tables h.laws heads tables
    (heads.paths (anchorAt := WaysKept.LiesAlong e.held) (fun _ a => a) full (fun p a c el tp path r origin _ _ => slots p a c el tp path r origin)) (heads.holds full) target

end Kernel.DescribeProof.Returns
