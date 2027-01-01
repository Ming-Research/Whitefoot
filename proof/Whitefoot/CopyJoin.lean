module

public import Whitefoot.CalleeNumbers
public import Whitefoot.MarkCover
public import Whitefoot.CallProof.MemberLayer

/-! # The accesses of an inner join in the induction on copies (#2409)

`CopyLocal` asks, of each access of a copy, for the statement of every member it is
made for, as the reading at that member's launch lists it. Where the strand is at a
join of cells this work gives it (`copy_join`): the copies read and the cell
written by an operation from `join_covered`, and the cell a mark writes from the
earlier write that marked the copy, whose own record the induction already has. Each
function called under the member holds the cell (`Aligned.holds_home`), and a join
evaluates no operand.

One premise is #2410's: at the launch the record is of, the member run alone comes
to the inner site (`JoinArrivesAt`). Nothing is taken of the join's own cover, nor
that its step is free of races.
-/

@[expose] public section


namespace Kernel.CallProof

open OutsideHandles (ownBinding)

variable {c : Started SiteCode} {ty : SourceTyping} {env : Env} {ms : Nat → Machine SourcePt} {p t n j : Nat}
  {s y : StrandId} {k : MemberKey} {x : ActId} {z : Strand SourcePt} {a : Access}
  {st : Strand SourcePt} {g : Frame SourcePt} {entries : List (SourcePt × List (String × Held))} {cells : List Cell}
  {next : SourcePt} {ids : List StrandId} {parts : List Cell} {pc : SourcePt}

/-- A launch of the numbered execution, as the readings name one. -/
theorem MemberLaunch.launched (L : MemberLaunch c env ms p j st g entries cells next y k) (run : RunTo c env ms p)
    (jt : j < t) (le : t ≤ p) (free : ¬ Race (ms j).trace) : Launched c env (ms t) k.origin k.site (ms j) g where
  reached := run.started (Nat.le_of_lt (Nat.lt_of_lt_of_le jt le))
  raceFree := free
  origin := L.origin.symm
  count := by
    rw [L.origin]
    exact L.count.symm
  passed := ⟨st, entries, cells, next, ms (j + 1), L.site, L.begins.begins.step, run.reaches jt le⟩

/-- An access of a strand at a join of cells is one of the join. A member's result
goes nowhere, so the join writes none. -/
theorem join_access (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p)) (lt : t < p)
    (made : MadeAt ms t n s x a) (look : (ms t).strand? s = some z) (mode : z.mode = .joining ids parts pc)
    (some_ : parts ≠ []) : stepBy c env (ms t) s = some (ms (t + 1)) ∧ CellJoin (ms t) z a := by
  have le := Nat.le_of_lt lt
  have reach := run.started le
  have idle := joining_idle reach s z look ids parts pc mode
  obtain ⟨src, step⟩ := run.2 t lt
  obtain ⟨same, live, w, found, why⟩ := cause reach step made.listed
  obtain rfl := Option.some.inj (look.symm.trans found)
  refine ⟨by_strand step same live look (by rw [mode]; exact id), ?_⟩
  cases why with
  | row ran _ | control ran _ _ => cases mode.symm.trans ran.mode
  | late late =>
    cases late with
    | release owes | emptied owes _ | given owes => cases idle.symm.trans owes
    | copied act i l _ joining child source => exact .copied act i l joining child source
    | reduced _ joining mem here _ => exact .reduced joining mem here
    | joined _ joining mem child to _ =>
      cases mode.symm.trans joining
      obtain ⟨_, _, _, _, key, L, before, _⟩ := joined_launch run steps le look mode some_ mem
      have state := steps.state ⟨reach, run.reaches le (Nat.le_refl p)⟩
      obtain ⟨_, found', member⟩ := state.taken _ key
        ⟨member_stays (run.started L.begins.lt) (run.reaches before le) L.begins.listed, L.begins.taken⟩
      cases Option.some.inj (child.symm.trans found')
      cases to.symm.trans (StepKeeps.memberUnbound reach child member)
    | word _ h _ | test _ h _ _ _ | resumed _ h _ | produced h _ _ => cases mode.symm.trans h

/-- What covers an access by the statement executed is the entry an original asks for,
where the member's view at the launch lists all that is told of it. -/
theorem original_of_covered {start now : Machine SourcePt}
    (viewed : ∀ ctx, c.code.ctxOf? now y = some ctx → ∀ pt, ∀ u ∈ c.code.tells ctx pt,
      u ∈ (((siteReading c env).views g.point).member k.index).accesses)
    (mutable : (now.standsFor a.place).root.immutableB = false)
    (one : ∃ current, ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) now current)
    (each : ∀ current, ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) now current →
      StatementAccessCovered c.code (fun _ _ => launchDenotes (siteReading c env) start g) now y s k
        (current.next y now s) a) :
    OriginalAt c env (siteReading c env) start now g y s k a := by
  by_cases own : OwnRoot y (now.standsFor a.place).root
  · exact .inl own
  refine .inr ⟨?_, fun current path => ?_⟩
  · obtain ⟨current, path⟩ := one
    exact ((each current path).resolve_left own).1
  · obtain ⟨ctx, pt, on, next, u, told, cell, covers⟩ := ((each current path).resolve_left own).2.listed mutable
    exact ⟨ctx, pt, on, next, u, told, cell, covers, u, viewed ctx on pt u told, rfl, covers⟩

/-- The other way, in any view: an original outside immutable storage is covered. -/
theorem OriginalAt.covered {Q T : Type} [DecidableEq T] {view : LaunchReading SourcePt Q T} {start now : Machine SourcePt}
    (original : OriginalAt c env view start now g y s k a) (mutable : (now.standsFor a.place).root.immutableB = false)
    {current : ExecutingStatements}
    (path : ExecutingRuns c env y (fun _ => True) (Machine.start c) (fun _ => none) now current) :
    StatementAccessCovered c.code (fun _ _ => launchDenotes (siteReading c env) start g) now y s k
      (current.next y now s) a := by
  rcases original with own | ⟨apart, each⟩
  · exact .inl own
  refine .inr ⟨apart, ?_⟩
  obtain ⟨ctx, pt, on, next, u, told, cell, covers, _⟩ := each current path
  unfold ExternalAccess
  rw [ite_eq_right (by simp [mutable])]
  exact ⟨ctx, pt, on, next, u, told, cell, covers⟩

/-- At the launch `j` of member `y`, an access of a join of cells has the statement
the record of a copy asks for. The write of a mark's join takes the cover of the
earlier write that marked a copy. -/
theorem copy_join_by (i : CalleeRows.Inputs c ty) (derived : c.code = siteCodeOf c.code.base)
    (names : ReaderNames c.code.base.params c.code.base.source)
    (un : ∀ f ∈ c.code.base.source.fns, MemberNames.Unkeyed f) (unnamed : CopiesUnnamedIn c env (ms p))
    (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p)) (lt : t < p) (made : MadeAt ms t n s x a)
    (look : (ms t).strand? s = some z) (mode : z.mode = .joining ids parts pc) (some_ : parts ≠ [])
    (L : MemberLaunch c env ms p j st g entries cells next y k) (jt : j < t) (free : ¬ Race (ms j).trace)
    (ys : y <+: s) (arrives : JoinArrivesAt c env (ms j) (ms t) g y k z)
    (marks : ∀ f fs, z.frames = f :: fs → ∀ ids' cells' next' w num cl v u l e b earlier,
      MarkedBy c env ms t y z f a ids' cells' next' w num cl v u l e b earlier →
        StatementAccessCovered c.code (fun _ _ => launchDenotes (siteReading c env) (ms j) g) (ms u) y e.strand k
          (earlier.next y (ms u) e.strand) b) :
    CopyStatement c env (siteReading c env) (ms j) (ms t) g y s k a := by
  have le := Nat.le_of_lt lt
  have reach := run.started le
  have ok := aligned_reached i reach
  obtain ⟨step, join⟩ := join_access run steps lt made look mode some_
  have live : z.completed = false := by
    obtain ⟨_, _, raw⟩ := stepBy_next step
    obtain ⟨_, ⟨w, found, live⟩, _⟩ := stepStrand_next_shape raw
    rw [Option.some.inj (look.symm.trans found)]
    exact live
  have member : (y, k) ∈ (ms t).members :=
    member_stays (run.started L.begins.lt) (run.reaches jt le) L.begins.listed
  have under : y <+: (ms t).originOf s := ys.trans (MemberBeside.ownerOf reach look).under
  have one := trackStatements (run.before le) y
  obtain ⟨_, tracked⟩ := id one
  obtain ⟨f, fs, _, _, _, _, top, row, _⟩ := launch_held i tracked s z ids parts pc look mode some_
  obtain ⟨σ, site, _, listed, _⟩ := SiteCode.launch_row (c := c.code) row
  have plain : ∀ cl ∈ parts, cl.cell.outsideCopies = true := by
    rw [listed]
    exact SourceCopies.launchCells_plain names σ _ _
  obtain ⟨d, _, place, _⟩ := join.stands reach look mode listed plain
  have origin : (ms t).originOf s = f.origin := by simp [Machine.originOf, look, Strand.origin, top]
  have below := under
  rw [origin] at below
  have mutable : ((ms t).standsFor a.place).root.immutableB = false :=
    (congrArg (fun q : Place => q.root.immutableB) place).trans rfl
  refine ⟨?_, ?_, ?_⟩
  · by_cases own : y <+: (homeIn f.point.inside f.act d.root).1
    · refine .inl ?_
      rw [place]
      exact ownBinding.mpr own
    have away : ¬ y <+: (reaching f.point.inside f.act).1 := fun above =>
      own (above.trans ((ok.reaching_above reach look live _ f (Nat.lt_succ_self _) (head_line look top)).2 d.root))
    have launch := L.launched run jt le free
    refine original_of_covered (fun ctx on pt u told => ?_) mutable one fun current path => ?_
    · obtain ⟨q, position, listed, _⟩ := SiteCode.tells_accesses told
      exact (launch_views i derived launch member L.begins.taken look live top below site on away).1 u
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, position, listed⟩))
    by_cases marked : MarkWrite (ms t) z a
    · exact mark_covered_by i derived names un unnamed run steps lt path member step look under made.listed marked marks
    · refine join_covered i derived names un path member look live under join marked ?_
      intro f' fs' σ' ctx top' site' on d' cell' out
      obtain ⟨v, value⟩ := arrives f' fs' σ' ctx top' site' on d' cell' out
      have origin' : (ms t).originOf s = f'.origin := by simp [Machine.originOf, look, Strand.origin, top']
      exact launch_reads i derived launch member L.begins.taken look live top' (origin' ▸ under) site' on cell' out value
  · intro q ctx t atom st' f' fs' pi s' evs ctl row
    rw [no_row look mode] at row
    cases row
  · intro h called now _
    refine ⟨.inl ?_, ?_⟩
    · rw [place]
      obtain ⟨on, _, role⟩ := called
      have body : h.point.memberOf = none := Classical.byContradiction fun some_ => by
        rw [CalleeRows.role_iff.mpr some_] at role
        cases role
      exact ok.holds_home reach look live top (site_read site) (List.mem_filter.mp on).1 body d.root
    · intro q g' r' t atom st' f' fs' pi s' evs ctl row
      rw [no_row look mode] at row
      cases row

section
variable {K : Type} [TypeSys String] [ContractReads K] {prog : Prog String K} {r : Realization String SourcePt}

/-- The branch of a join of cells in `CopyLocal`, for either kind of member: the
write that marked a copy is an earlier one, whose record the induction has. -/
theorem copy_join (i : CalleeRows.Inputs c ty) (derived : c.code = siteCodeOf c.code.base)
    (names : ReaderNames c.code.base.params c.code.base.source)
    (un : ∀ f ∈ c.code.base.source.fns, MemberNames.Unkeyed f) (unnamed : CopiesUnnamedIn c env (ms p))
    (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p)) (lt : t < p) (made : MadeAt ms t n s x a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env (siteReading c env) ms p))
    (look : (ms t).strand? s = some z) (mode : z.mode = .joining ids parts pc) (some_ : parts ≠ [])
    (L : MemberLaunch c env ms p j st g entries cells next y k) (jt : j < t) (free : ¬ Race (ms j).trace)
    (ys : y <+: s) (arrives : JoinArrivesAt c env (ms j) (ms t) g y k z) :
    CopyStatement c env (siteReading c env) (ms j) (ms t) g y s k a := by
  refine copy_join_by i derived names un unnamed run steps lt made look mode some_ L jt free ys arrives ?_
  intro f' _ _ ids' cells' next' w num cl v u l e b earlier M
  have up := Nat.lt_trans M.earlier lt
  obtain ⟨_, _, wrote, present, _⟩ := M.turn.made_indexed run up M.kind
  have named : ¬ OwnRelease (ms u) e.strand b := by
    rintro ⟨_, ⟨kind, o, whole, _⟩, _⟩
    have root := congrArg Place.root (M.place.symm.trans whole)
    cases kind <;> cases root
  have low := M.inside.trans M.below
  -- The member was launched before the write: its number was not given before.
  have after : j < u := by
    refine Nat.lt_of_not_ge fun no => ?_
    have inv := FrameStep.inv_reaches (run.started (Nat.le_of_lt up)) (FrameStep.inv_start c)
    have given := inv.ids _ (List.mem_of_find?_eq_some present)
    rw [Lineage.foundId present] at given
    have still : Lineage.Reserved (ms j) e.strand :=
      (allocated_along (run.started (Nat.le_of_lt up)) (run.reaches no (Nat.le_of_lt L.begins.lt))
        (a := (e.strand, 0)) ⟨inv.first _, given⟩).2
    have sub := low
    rw [L.id] at sub
    have := still _ _ sub
    omega
  have record := (history u _ (.inl M.earlier) _ _ _ wrote M.writes named).2 j st g entries cells next y k L after
    free low
  have root : CopyRoot b.place.root := ⟨(w, 0), num, by rw [M.place]; rfl⟩
  exact (record.original root).member.covered (by rw [M.stands]; exact M.mutable) M.path

/-- The premise this work leaves to #2410 for the copies, a fact of each launch and
join apart: where a strand under member `y` comes to a join of cells, the member run
alone from its launch comes to the inner site. -/
def JoinsArrive (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt) (p : Nat) : Prop :=
  ∀ t s z ids parts pc, t < p → (ms t).strand? s = some z → z.mode = .joining ids parts pc → parts ≠ [] →
    ∀ j st g entries cells next y k, MemberLaunch c env ms p j st g entries cells next y k → j < t →
      ¬ Race (ms j).trace → y <+: s → JoinArrivesAt c env (ms j) (ms t) g y k z

/-- What remains of `CopyLocal`: the steps that are at no join of cells. -/
def CopyLocalElsewhere (call : Bool) (prog : Prog String K) (c : Started SiteCode) (env : Env)
    (r : Realization String SourcePt) (view : LaunchReading SourcePt SitePlace String)
    (ms : Nat → Machine SourcePt) (p : Nat) : Prop :=
  ∀ t n s x a, t < p → MadeAt ms t n s x a → ¬ OwnRelease (ms t) s a →
    (∀ z ids parts pc, (ms t).strand? s = some z → z.mode = .joining ids parts pc → parts = []) →
    EarlierWrites prog c r env ms p t n (Layers c env view ms p) →
    CopyRoot a.place.root → Reading prog c r env ms p t n s x a →
    ∀ j st g xs cs next y k, ∀ L : MemberLaunch c env ms p j st g xs cs next y k,
      j < t → ¬ Race (ms j).trace → y <+: s → SourceMember c.code g xs k.index L.index call →
      (∀ i z f entries cells pc v l, MemberLaunch c env ms p i z f entries cells pc v l →
        i < t → ¬ Race (ms i).trace → v <+: y → v ≠ y →
        LayerRecord c env view (ms p) (ms i) (ms t) f v s l a) →
      CopyStatement c env view (ms j) (ms t) g y s k a

/-- With the joins of cells given here, `CopyLocal` is left with the other steps, for
call members and for the others alike. -/
theorem copy_local (i : CalleeRows.Inputs c ty) (derived : c.code = siteCodeOf c.code.base)
    (names : ReaderNames c.code.base.params c.code.base.source)
    (un : ∀ f ∈ c.code.base.source.fns, MemberNames.Unkeyed f) (unnamed : CopiesUnnamedIn c env (ms p))
    (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p)) (arrive : JoinsArrive c env ms p) {call : Bool}
    (rest : CopyLocalElsewhere call prog c env r (siteReading c env) ms p) :
    CopyLocal call prog c env r (siteReading c env) ms p := by
  intro t n s x a lt made named history copy reading j st g xs cs next y k L jt free ys form outer
  by_cases at_ : ∃ z ids parts pc, (ms t).strand? s = some z ∧ z.mode = .joining ids parts pc ∧ parts ≠ []
  · obtain ⟨z, ids, parts, pc, look, mode, some_⟩ := at_
    exact copy_join i derived names un unnamed run steps lt made history look mode some_ L jt free ys
      (arrive t s z ids parts pc lt look mode some_ j st g xs cs next y k L jt free ys)
  · refine rest t n s x a lt made named (fun z ids parts pc look mode => ?_) history copy reading j st g xs cs next y k L
      jt free ys form outer
    exact Classical.byContradiction fun some_ => at_ ⟨z, ids, parts, pc, look, mode, some_⟩

/-- The two branches together give the step of the induction on copies. -/
theorem MemberInputs.copy_step_joins {J : Judges SitePlace} (I : MemberInputs c env r J (siteReading c env) ms p)
    (R : RowPremises prog c r env ms p) (end_ : MemberEndpoint c env J (siteReading c env) (ms p))
    (reserved : ReservedCells c env ms p) (i : CalleeRows.Inputs c ty) (derived : c.code = siteCodeOf c.code.base)
    (names : ReaderNames c.code.base.params c.code.base.source)
    (un : ∀ f ∈ c.code.base.source.fns, MemberNames.Unkeyed f) (unnamed : CopiesUnnamedIn c env (ms p))
    (steps : Lineage.Preserves c env (ms p)) (arrive : JoinsArrive c env ms p)
    (calls : CopyLocalElsewhere true prog c env r (siteReading c env) ms p)
    (others : CopyLocalElsewhere false prog c env r (siteReading c env) ms p) :
    CopyStep prog c env r (siteReading c env) ms p :=
  I.copy_step R end_ reserved (copy_local i derived names un unnamed R.run steps arrive calls)
    (copy_local i derived names un unnamed R.run steps arrive others)

end

#print axioms copy_join
#print axioms copy_local
#print axioms MemberInputs.copy_step_joins

end Kernel.CallProof
