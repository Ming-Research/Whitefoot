module

public import Whitefoot.CopyJoin
public import Whitefoot.ConcurrencyProof.StrandOrder
public import Whitefoot.ConcurrencyProof.ReplayKeep

/-! # A join of cells and another strand's access are ordered or apart (#2409)

Two strands make an access of a join and a second access, and one of them writes.
`StrandOrder.ordered` leaves three cases: one event happens before the other, a
started context has one strand and not the other, or the two strands are under
different members of one launch. A join's place is a binding, which one side of a
started context alone reaches. Under two members, the launch permitted what both
records tell, and permitted accesses are apart (`listed_apart`).

The record of the join is this work's (`join_recorded`), and where the other access
is of a join too, so is its record. What is taken from #2410 is, each a fact of one
launch and of steps before `ms p`:

* `JoinsArrive`: run alone, the member comes to the inner site;
* `MarksCovered`: the earlier write that marked a copy is covered;
* `SiblingRecorded`: the record of the other access, where it is of no join.

#2410 shows the last one where every machine before `ms p` has no race and its
handles in order, and each but the first meets `MemberFacts`, with
`MemberPrefixesMatch`. Here too only the machines before `ms p` are without a race,
so the execution may have its first one in the step these accesses are of.
-/

@[expose] public section


namespace Kernel.CallProof

open StrandTrace StrandOrder

variable {c : Started SiteCode} {ty : SourceTyping} {env : Env} {ms : Nat → Machine SourcePt} {p t n j : Nat}
  {s y : StrandId} {k : MemberKey} {x : ActId} {z : Strand SourcePt} {a : Access}
  {st : Strand SourcePt} {g : Frame SourcePt} {entries : List (SourcePt × List (String × Held))} {cells : List Cell}
  {next : SourcePt} {ids : List StrandId} {parts : List Cell} {pc : SourcePt}

/-- Strand `s` is at the join of a site that accumulates a cell. -/
def AtCellJoin (m : Machine SourcePt) (s : StrandId) : Prop :=
  ∃ z ids parts pc, m.strand? s = some z ∧ z.mode = .joining ids parts pc ∧ parts ≠ []

/-- The premise of a mark's join this work leaves to #2410: each earlier write of a
copy the join finds marked has its cover at the launch the record is of. -/
def MarksCovered (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt) (p : Nat) : Prop :=
  ∀ t s z ids parts pc, t < p → (ms t).strand? s = some z → z.mode = .joining ids parts pc → parts ≠ [] →
    ∀ j st g entries cells next y k, MemberLaunch c env ms p j st g entries cells next y k → j < t →
      ¬ Race (ms j).trace → y <+: s →
      MarkedWritesCovered c env (fun _ _ => launchDenotes (siteReading c env) (ms j) g) ms t y k z

/-- The premise of the other access this work leaves to #2410: where strands `s` and
`s'` are under two members of one launch, the access `d` that `s'` makes at step `t`
has its record there. -/
def SiblingRecorded (c : Started SiteCode) (env : Env) (view : LaunchReading SourcePt SitePlace String)
    (ms : Nat → Machine SourcePt) (p t : Nat) (s s' : StrandId) (d : Access) : Prop :=
  ∀ j st g entries cells next y k v l, MemberLaunch c env ms p j st g entries cells next y k →
    MemberLaunch c env ms p j st g entries cells next v l → k.index ≠ l.index → j < t → ¬ Race (ms j).trace →
    y <+: s → v <+: s' → LayerRecord c env view (ms p) (ms j) (ms t) g v s' l d

/-- A join's place is a binding, and one that is no copy's stands for itself. -/
theorem join_place (i : CalleeRows.Inputs c ty) (names : ReaderNames c.code.base.params c.code.base.source)
    (run : RunTo c env ms t) (look : (ms t).strand? s = some z) (mode : z.mode = .joining ids parts pc)
    (some_ : parts ≠ []) (join : CellJoin (ms t) z a) :
    (∃ act name, a.place.root = .binding act name) ∧
      (¬ CopyRoot a.place.root → (ms t).standsFor a.place = a.place) := by
  have reach := run.started (Nat.le_refl t)
  obtain ⟨_, tracked⟩ := trackStatements run s
  obtain ⟨f, _, _, _, _, _, _, row, _⟩ := launch_held i tracked s z ids parts pc look mode some_
  obtain ⟨σ, _, _, listed, _⟩ := SiteCode.launch_row (c := c.code) row
  have plain : ∀ cl ∈ parts, cl.cell.outsideCopies = true := by
    rw [listed]
    exact SourceCopies.launchCells_plain names σ _ _
  obtain ⟨d, _, place, _⟩ := join.stands reach look mode listed plain
  by_cases copy : CopyRoot a.place.root
  · obtain ⟨act, num, root⟩ := id copy
    exact ⟨⟨act, _, root⟩, fun no => (no copy).elim⟩
  have same : (ms t).standsFor a.place = a.place := by
    cases join with
    | copied act num _ _ _ _ => exact (copy ⟨act, num, rfl⟩).elim
    | @reduced _ _ _ cl _ mode' mem here =>
      cases mode.symm.trans mode'
      obtain ⟨cell, hc, _, part⟩ := (joinedParts_in mem).mem
      have through : z.reached cl.cell = cl.cell.redirectBy z.redirect := by
        unfold Strand.reached Strand.reach
        split <;> rfl
      have whole := here.trans through
      unfold Place.redirectBy at whole
      cases hit : z.redirect.find? (fun e => e.1.covers cl.cell) with
      | some e =>
        obtain ⟨from_, dest⟩ := e
        rw [hit] at whole
        obtain ⟨w, num, _, eq⟩ := (copy_origins reach z (List.mem_of_find?_eq_some look)).roots _
          (List.mem_of_find?_eq_some hit)
        have eq : dest = copyPlace (w, 0) num := eq
        have root : a.place.root = dest.root := congrArg Place.root whole
        exact (copy ⟨(w, 0), num, by rw [root, eq]; rfl⟩).elim
      | none =>
        rw [hit] at whole
        have whole : a.place = cl.cell := whole
        rw [whole]
        exact stands_plain reach (part.outside.trans (plain cell hc))
  have root : a.place.root = .binding (homeIn f.point.inside f.act d.root) d.root :=
    congrArg Place.root (same.symm.trans place)
  exact ⟨⟨_, _, root⟩, fun _ => same⟩

section
variable {r : Realization String SourcePt} {J : Judges SitePlace}

/-- An access of a join of cells is, as the machine makes it, one that each enclosing
member's view lists at the member's launch. -/
theorem join_recorded (I : MemberInputs c env r J (siteReading c env) ms p)
    (end_ : MemberEndpoint c env J (siteReading c env) (ms p)) (reserved : ReservedCells c env ms p)
    (i : CalleeRows.Inputs c ty) (derived : c.code = siteCodeOf c.code.base)
    (names : ReaderNames c.code.base.params c.code.base.source)
    (un : ∀ f ∈ c.code.base.source.fns, MemberNames.Unkeyed f) (unnamed : CopiesUnnamedIn c env (ms p))
    (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p)) (arrive : JoinsArrive c env ms p)
    (marks : MarksCovered c env ms p) (lt : t < p) (made : MadeAt ms t n s x a) (at_ : AtCellJoin (ms t) s)
    (L : MemberLaunch c env ms p j st g entries cells next y k) (jt : j < t) (free : ¬ Race (ms j).trace)
    (ys : y <+: s) :
    ListedAt (siteReading c env).views (physical c (siteReading c env).views (launchDenotes (siteReading c env)))
      (ms p) (ms j) g y k a := by
  obtain ⟨z, ids, parts, pc, look, mode, some_⟩ := at_
  have le := Nat.le_of_lt lt
  have source := copy_join_by i derived names un unnamed run steps lt made look mode some_ L jt free ys
    (arrive t s z ids parts pc lt look mode some_ j st g entries cells next y k L jt free ys)
    fun _ _ _ _ _ _ w _ _ _ _ _ _ _ _ M =>
      marks t s z ids parts pc lt look mode some_ j st g entries cells next y k L jt free ys _ _ _ M.mode w M.child
        _ _ _ M.cell M.family _ _ _ _ _ M.earlier M.turn M.kind M.writes M.place M.below M.path
  by_cases copy : CopyRoot a.place.root
  · exact (I.copy_record run end_ reserved lt made copy L jt free ys source).actual
  refine I.unchanged L free copy ?_
  obtain ⟨⟨act, name, root⟩, alone⟩ := join_place i names (run.before le) look mode some_
    (join_access run steps lt made look mode some_).2
  have same := alone copy
  have asIs : (ms t).asCell a = a := congrArg (fun q => ({ a with place := q } : Access)) same
  by_cases own : OwnRoot y a.place.root
  · exact .inl own
  obtain ⟨others, each⟩ := source.member.resolve_left (by rw [same]; exact own)
  obtain ⟨current, tracked⟩ := trackStatements (run.before le) y
  obtain ⟨_, _, _, _, _, _, _, _, u, mem, _, cover⟩ := each current tracked
  rw [asIs] at cover
  refine .inr ⟨fun v l listed origin site => ?_, ?_⟩
  · -- Every member of the launch is there from its start.
    have choice : env.overlap l.origin l.site = true := by
      rw [origin, site, L.origin, L.count]
      exact L.choice
    obtain ⟨j', _, _, _, _, _, R⟩ := member_launched_of_choice run listed (.inr choice)
    have one : j' = j := (launched_together run R L origin site).1
    have before := others v l (member_stays (run.started R.begins.lt) (run.reaches (show j' + 1 ≤ t by omega) le)
      R.begins.listed) origin site
    rw [same] at before
    exact before
  · have mutable : a.place.root.immutableB = false := by
      rw [root]
      rfl
    rw [ite_eq_right (by simp [mutable])]
    exact ⟨u, mem, cover⟩

/-- An access of a join of cells, of an operation or of a mark, and an access another
strand makes are ordered or at places apart, where one of them writes. -/
theorem join_ordered (I : MemberInputs c env r J (siteReading c env) ms p)
    (end_ : MemberEndpoint c env J (siteReading c env) (ms p)) (reserved : ReservedCells c env ms p)
    (i : CalleeRows.Inputs c ty) (derived : c.code = siteCodeOf c.code.base)
    (names : ReaderNames c.code.base.params c.code.base.source)
    (un : ∀ f ∈ c.code.base.source.fns, MemberNames.Unkeyed f) (unnamed : CopiesUnnamedIn c env (ms p))
    (run : RunTo c env ms p) (steps : Lineage.Preserves c env (ms p)) (arrive : JoinsArrive c env ms p)
    (marks : MarksCovered c env ms p) (free : ∀ q, q < p → ¬ Race (ms q).trace)
    {t' i₁ i₂ : Nat} {e e' : Event} {d : Access} (lt : t < p) (lt' : t' < p) (turn : AtTurn ms t i₁ e)
    (turn' : AtTurn ms t' i₂ e') (kind : e.kind = .access a) (kind' : e'.kind = .access d)
    (joins : AtCellJoin (ms t) e.strand)
    (other : ¬ AtCellJoin (ms t') e'.strand → SiblingRecorded c env (siteReading c env) ms p t' e.strand e'.strand d)
    (strands : e.strand ≠ e'.strand) (writes : (a.writes || d.writes) = true) :
    HappensBefore (ms p).trace i₁ i₂ ∨ HappensBefore (ms p).trace i₂ i₁ ∨ a.place.overlaps d.place = false := by
  cases over : a.place.overlaps d.place with
  | false => exact .inr (.inr rfl)
  | true =>
    have reach := run.started (Nat.le_refl p)
    have log := logged reach
    have seen := turn.endpoint run lt
    have seen' := turn'.endpoint run lt'
    have use : e.kind.isUse = true := by rw [kind]; rfl
    have use' : e'.kind.isUse = true := by rw [kind']; rfl
    have mem := List.mem_of_getElem? (Array.getElem?_toList.trans seen)
    have mem' := List.mem_of_getElem? (Array.getElem?_toList.trans seen')
    obtain ⟨_, _, _, made, _, _⟩ := turn.made run lt kind
    obtain ⟨_, _, _, made', _, _⟩ := turn'.made run lt' kind'
    obtain ⟨act, name, root⟩ : ∃ act name, a.place.root = .binding act name := by
      obtain ⟨z, ids, parts, pc, look, mode, some_⟩ := joins
      exact (join_place i names (run.before (Nat.le_of_lt lt)) look mode some_
        (join_access run steps lt made look mode some_).2).1
    have same : d.place.root = a.place.root := Classical.byContradiction fun ne => by
      rw [ov_overlaps_of_root (Ne.symm ne)] at over
      cases over
    -- No started context has one of the strands alone.
    have contexts : ∀ x, x ≠ [] → IsContext (ms p) x → (x <+: e.strand ↔ x <+: e'.strand) := by
      intro x ne context
      have one := startedStrandIsolated _ _ c env (ms p) I.values reach I.rows x e a act.1 act.2 name ne context mem kind root
      have two := startedStrandIsolated _ _ c env (ms p) I.values reach I.rows x e' d act.1 act.2 name ne context mem' kind'
        (same.trans root)
      exact one.trans two.symm
    -- Under two members of one launch, the permission separates them.
    have siblings : ¬ Apart (ms p) e.origin e'.origin := by
      rintro ⟨k, l, ⟨y, ye, my⟩, ⟨v, ve, mv⟩, taken, taken', origin, site, index⟩
      obtain ⟨j, st, g, entries, cells, next, L⟩ := member_launched run my taken
      obtain ⟨j', st', g', entries', cells', next', R⟩ := member_launched run mv taken'
      obtain ⟨sameTime, sameStrand, sameFrame⟩ := launched_together run R L origin.symm site.symm
      subst j' st' g'
      obtain ⟨_, _, _, _, _, _, row⟩ := L.site
      obtain ⟨_, _, _, _, _, _, row'⟩ := R.site
      rw [row] at row'
      cases row'
      obtain ⟨jt, ys⟩ := L.before_access run lt turn kind ye
      obtain ⟨jt', vs⟩ := R.before_access run lt' turn' kind' ve
      have clear := free j L.begins.lt
      have launch : LaunchingAt c env (ms j) g := ⟨run.started (Nat.le_of_lt L.begins.lt), clear, _, _, _, _, L.site⟩
      have left := join_recorded I end_ reserved i derived names un unnamed run steps arrive marks lt made joins L jt
        clear ys
      have right : ListedAt (siteReading c env).views
          (physical c (siteReading c env).views (launchDenotes (siteReading c env))) (ms p) (ms j) g v l d := by
        by_cases too : AtCellJoin (ms t') e'.strand
        · exact join_recorded I end_ reserved i derived names un unnamed run steps arrive marks lt' made' too R jt' clear vs
        · exact (other too j st g _ _ _ y k v l L R index jt' clear ys vs).actual
      cases wrote : d.writes with
      | true =>
        have W := I.redirects.writer run R jt' lt' (free t' lt') turn' kind' vs
        rw [listed_apart run W (I.grounds _ _ launch) (I.spared _ _ launch) L R index left right wrote] at over
        cases over
      | false =>
        have wrote : a.writes = true := by simpa [wrote] using writes
        have W := I.redirects.writer run L jt lt (free t lt) turn kind ys
        have apart := listed_apart run W (I.grounds _ _ launch) (I.spared _ _ launch) R L (Ne.symm index) right left wrote
        rw [ReplayKeep.overlaps_symm apart] at over
        cases over
    rcases Nat.lt_trichotomy i₁ i₂ with less | rfl | more
    · rcases ordered log less seen seen' use use' with before | ⟨x, ne, context, sep⟩ | apart
      · exact .inl before
      · exact (sep (contexts x ne context)).elim
      · exact (siblings apart).elim
    · exact (strands (congrArg Event.strand (Option.some.inj (seen.symm.trans seen')))).elim
    · rcases ordered log more seen' seen use' use with before | ⟨x, ne, context, sep⟩ | ⟨k, l, hk, hl, tk, tl, o, h, ne⟩
      · exact .inr (.inl before)
      · exact (sep (contexts x ne context).symm).elim
      · exact (siblings ⟨l, k, hl, hk, tl, tk, o.symm, h.symm, Ne.symm ne⟩).elim

end

#print axioms join_recorded
#print axioms join_ordered

end Kernel.CallProof
