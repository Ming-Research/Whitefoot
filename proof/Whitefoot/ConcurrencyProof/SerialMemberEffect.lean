import Whitefoot.ConcurrencyProof.SerialMemberOwed
import Whitefoot.ConcurrencyProof.SerialBelow

/-!
# The ordered effects of the running member and of its starter below

The member's step, the step of the run from the launch, the step of the run
`LevelSite.varied` and the starter's take the same ordered effects, compared in
that order. The member and the run from the launch agree at what the step uses,
the two runs make the same events (`SerialEffects.same_effects`), and the
starter runs the row of `varied`, with no word where the member has a copy
(`ofRow_below`), or releases what `varied` releases.
-/

namespace Kernel.SerialMemberEffect

open SerialSites SerialMember SerialMemberStart SerialMemberStep SerialMemberOwed SerialEffects

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : Place → Owned → Prop} {L : Nat}
  {m n n' : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x y st : Strand P} {later : List (Strand P)}
  {k : MemberKey} {e : List Effect}

/-- The run `varied` ends no atomic statement: a member's runs from any copies
do not. -/
theorem ends_none (h : Runner c env J T L n os o x st k) (first : (o.split n).2 = x :: later) :
    EndsNoStatement c o.varied x.id := by
  obtain ⟨_, ⟨k', starts, _⟩, copies, _, legal, _, _, alone, _⟩ := h.site.running x later first
  obtain ⟨_, _, mf⟩ := SerialMemberStart.facts h
  obtain ⟨_, own, pairs⟩ := (mf.sites o.site h.site.launch).2 x.id k' starts.2.2.2.2.2.2 starts.2.2.2.2.2.1
  exact (pairs copies o.site.start.store legal own o.varied alone).1.2

theorem unshared {a : Access} (off : ∀ w, a.place.root ≠ .word w) : a.shared = false := by
  unfold Access.shared
  split
  · rename_i w root
    exact absurd root (off w)
  · rfl

/-- A row's shared accesses are as many with each copy read as its cell: neither
is a word. -/
theorem ofRow_below (h : Runner c env J T L n os o x st k) (mem : o ∈ os) : ∀ (evs : List RowEvent),
    (∀ a ∈ RowEvent.accesses evs, ReplayKeep.OnSite o.site x.id a.place) →
    ofRow (evs.map (RowEvent.onStack o.site x.id)) = ofRow evs
  | [], _ => rfl
  | .refBind _ _ _ :: evs, sites => ofRow_below h mem evs sites
  | .access a v :: evs, sites => by
    have rest := ofRow_below h mem evs fun b hb => sites b (List.mem_cons_of_mem _ hb)
    have one : ({ a with place := o.site.onStack x.id a.place } : Access).shared = a.shared := by
      rcases ReplayKeep.placeCases (sites a List.mem_cons_self) with ⟨i, cl, hi, at', stack⟩ | ⟨_, stack⟩
      · refine (unshared fun w root => ?_).trans (unshared fun w root => ?_).symm
        · have root : (o.site.onStack x.id a.place).root = .word w := root
          have root : (o.site.starter.reached cl.cell).root = .word w := (congrArg Place.root stack).symm.trans root
          rcases cell_counted h mem (List.mem_of_getElem? hi) with ⟨_, _, eq⟩ | ⟨_, _, eq, _⟩ <;>
            rw [eq] at root <;> cases root
        · have root : (copyPlace (x.id, 0) i).root = .word w := (congrArg Place.root at').symm.trans root
          cases root
      · rw [stack]
    show ((({ a with place := o.site.onStack x.id a.place } : Access) ::
        RowEvent.accesses (evs.map (RowEvent.onStack o.site x.id))).filter Access.shared).map (fun _ => Effect.shared) =
      ((a :: RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared
    rw [List.filter_cons, List.filter_cons, one]
    cases a.shared
    · exact rest
    · exact congrArg (Effect.shared :: ·) rest

/-- The effects of a row of the member are those of the starter's below. -/
theorem of_row (faithful : ChoiceFaithful (P := P) c env J T) (run : m.Running c env T L n os o x later y)
    (empty : x.pending = [])
    (raw : stepStrand c (env.below (L + 1)) n x.id = .next n' e) :
    ∃ m', stepStrand c (env.below L) m o.site.starter.id = .next m' e := by
  obtain ⟨st, k, h⟩ := runner faithful run
  have b := running_between faithful run
  obtain ⟨⟨_, _, _, _, layer⟩, framesY, ⟨modeY, pendingY, liveY⟩, _⟩ :=
    memberStands C P Q c env J T L m n os o x later y faithful run
  obtain ⟨hend, _, full⟩ := stepStrand_next_shape raw
  obtain ⟨t, lookA, control, _⟩ := h.position.control
  obtain ⟨_, _, _, _, _, mode, modeT, _⟩ := control
  rw [stepStrand_row hend h.look h.live full empty mode] at raw
  unfold rowStep at raw
  split at raw
  · cases raw
  rename_i f fs frames
  split at raw
  · cases raw
  rename_i above evs ctl row
  have frames : x.frames = f :: fs := frames
  have row : execRow x.reach (Code.rowAt c f.point f.act) n.store [] = .ok above evs ctl := row
  obtain ⟨v, alone, evs', ctl', lookV, emptyV, framesV, _, rowV, _, _, same, ⟨quiet, stays⟩, known, _⟩ :=
    row_known h b run.listed run.first layer empty frames row
  obtain ⟨_, _, below, evs₂, ctl₂, lookV', _, _, _, rowV', rowM, _⟩ :=
    memberRowLowers C P Q c env J T L m n os o x later y f fs above evs ctl faithful run empty mode frames row
  obtain rfl := Option.some.inj (lookV.symm.trans lookV')
  rw [rowV] at rowV'
  injection rowV' with _ eqE eqC
  subst eqE eqC
  have modeV : v.mode = .run := by
    rw [Option.some.inj (lookV.symm.trans (h.twin.strand.trans lookA))]
    exact modeT
  have stays' := ends_none h run.first v f fs _ _ _ lookV modeV emptyV (framesV.trans frames) rowV
  obtain ⟨keeps, goes, effects, _⟩ := same stays'
  have named : (x.id.isEmpty && fs.isEmpty) = false := by
    rw [List.isEmpty_eq_false_iff.mpr (member_nonroot h.starts)]
    rfl
  have up : e = ofRow evs ++ added ctl := effects_added raw stays (by rintro _ _ _ rfl; simp [Control.waits] at quiet)
    (by rintro _ _ _ rfl; simp [Control.waits] at quiet) named
  have live : m.ended = none := run.pair.related.1.ended.1.trans run.unended
  have framesM : y.frames =
      f :: (fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames) := by
    rw [framesY, frames]
    rfl
  have below' : stepStrand c (env.below L) m o.site.starter.id =
      applyControl (env.below L) (ReplaySteps.rowMachine m y.id below (evs'.map (RowEvent.onStack o.site x.id)))
        { y with steps := y.steps + 1 } f
        (fs ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames) ctl'
        (RowEvent.accesses (evs'.map (RowEvent.onStack o.site x.id)))
        (ofRow (evs'.map (RowEvent.onStack o.site x.id))) := by
    rw [stepStrand_row live run.starter liveY (room faithful run.pair.inside.reaches) (by rw [pendingY, empty]; rfl)
      (modeY.trans mode)]
    unfold rowStep
    split
    · rename_i none_
      have none_ : y.frames = [] := none_
      rw [framesM] at none_
      cases none_
    · rename_i g gs frames'
      have frames' : y.frames = g :: gs := frames'
      rw [framesM] at frames'
      obtain ⟨rfl, rfl⟩ := List.cons.inj frames'
      split
      · rename_i why row'
        have row' : execRow y.reach (Code.rowAt c f.point f.act) m.store [] = .stuck why := row'
        rw [rowM] at row'
        cases row'
      · rename_i s es ct row'
        have row' : execRow y.reach (Code.rowAt c f.point f.act) m.store [] = .ok s es ct := row'
        rw [rowM] at row'
        cases row'
        rfl
  obtain ⟨m', e', next⟩ := control_defined fun why stuck =>
    (faithful (env.below L) m (env.below_within L) run.pair.inside.reaches).2 _ why (below'.trans stuck)
  obtain ⟨g, gs, starts⟩ : ∃ g gs, (Strand.goto o.site.starter o.site.next).frames = g :: gs := by
    obtain ⟨gs, eq⟩ := h.site.launch.2.2.2.2.1
    exact ⟨{ o.site.frame with point := o.site.next }, gs, by simp only [Strand.goto, eq]⟩
  have down := effects_added next stays' keeps goes (by rw [starts]; simp)
  rw [ofRow_below h run.listed evs' fun a ha => (known a ha).1, effects, ← up] at down
  exact ⟨m', by rw [below', next, down]⟩

/-- The effects of a step the member owes are those of the starter's below. -/
theorem of_owed (faithful : ChoiceFaithful (P := P) c env J T) (run : m.Running c env T L n os o x later y)
    {q : Pending} {rest : List Pending} (owes : x.pending = q :: rest)
    (raw : stepStrand c (env.below (L + 1)) n x.id = .next n' e) :
    ∃ m', stepStrand c (env.below L) m o.site.starter.id = .next m' e := by
  obtain ⟨st, k, h⟩ := runner faithful run
  have b := running_between faithful run
  obtain ⟨⟨_, _, _, _, layer⟩, _, ⟨_, pendingY, liveY⟩, _⟩ :=
    memberStands C P Q c env J T L m n os o x later y faithful run
  obtain ⟨hend, _, full⟩ := stepStrand_next_shape raw
  rw [stepStrand_pending hend h.look h.live full owes] at raw
  have live : m.ended = none := run.pair.related.1.ended.1.trans run.unended
  have below := stepStrand_pending (c := c) live run.starter liveY (room faithful run.pair.inside.reaches)
    (p := q.onStack o.site x.id) (rest := rest.map (Pending.onStack o.site x.id)) (by rw [pendingY, owes]; rfl)
  obtain ⟨m', e', next⟩ := owed_defined fun why stuck =>
    (faithful (env.below L) m (env.below_within L) run.pair.inside.reaches).2 _ why (below.trans stuck)
  have same : ofOwed m.store (q.onStack o.site x.id) = ofOwed n.store q := by
    cases program : q.programPlace n with
    | true =>
      cases q with
      | endOfLife d r => cases program
      | drop a => rfl
      | release p walk =>
        obtain ⟨_, _, _, _, effects⟩ := release_known h b run.listed run.first layer owes program
        obtain ⟨_, holds, _⟩ := memberPendingLowers C P Q c env J T L m n os o x later y _ rest faithful run owes program
        exact (owed_same (holds p walk rfl).2.1).trans effects
    | false =>
      cases q with
      | drop a => cases program
      | endOfLife d r => rfl
      | release p walk =>
        cases clean : n.cleanupObject? p with
        | none => simp [Pending.programPlace, clean] at program
        | some d =>
          obtain ⟨keeps, _, _, roots⟩ := memberCleanupLowers C P Q c env J T L m n os o x later y _ rest d faithful run
            owes (.inr ⟨p, walk, rfl, clean⟩)
          obtain ⟨ob, _, _, _, at'⟩ := ReplayCleanup.cleanup_some clean
          rw [keeps]
          refine owed_same ?_
          rw [at']
          exact (roots _ (by cases ob.kind <;> simp [ObjKind.root])).2
  exact ⟨m', by rw [below, next, effects_owed next, effects_owed raw, same]⟩

/-- A strand of a site of the level that takes a step and is not late is the
running member of an open site: it has a frame, and its starter takes the step
below. -/
theorem runs_member {z : StrandId} (faithful : ChoiceFaithful (P := P) c env J T) (pair : LevelPair c env T L m n)
    (member : n.levelMember L z = true) (early : ¬ AfterIncomplete n (n.originOf z))
    (raw : stepStrand c (env.below (L + 1)) n z = .next n' e) :
    ∃ os o x later y, m.Running c env T L n os o x later y ∧ x.id = z ∧ x.frames ≠ [] ∧
      (StepSource.under L n (.strand z)).concerns = o.site.starter.id := by
  obtain ⟨_, os, distinct, opens, cover, defined, together⟩ := pair.related
  have sites : n.LevelSites c env T L os := ⟨distinct, fun o ho => ⟨(opens o ho).1, (opens o ho).2⟩, cover⟩
  have holds : m.LevelAt L n os :=
    (relatedByRegion C P Q c env J T L m n os ⟨faithful, pair.outside⟩ sites).mp ⟨defined, together⟩
  obtain ⟨hend, ⟨x, look, live⟩, _⟩ := stepStrand_next_shape raw
  obtain rfl : x.id = z := Lineage.foundId look
  have b : Between c env J T L m n n os :=
    ⟨everywhere faithful _, pair.outside, hend, .refl n, pair.outside.reaches, sites, holds⟩
  obtain ⟨k, taken, level⟩ := level_member.mp member
  have origin : n.originOf x.id = x.origin := by rw [Machine.originOf, look]
  rw [origin] at early
  obtain ⟨o, ho, listed, _, t, look', _, starter⟩ := b.under look live taken level (b.state.get look).owner.under
  obtain rfl : x = t := Option.some.inj (look.symm.trans look')
  obtain ⟨later, first, frames⟩ := b.first ho listed look live early
  obtain ⟨st, w, known⟩ := b.waiter ho
  obtain ⟨y, hy, _⟩ := b.starter ho w known
  have run : m.Running c env T L n os o x later y :=
    ⟨pair, sites, holds, ho, hend, first, by rw [← w.id]; exact hy⟩
  have goes : (StepSource.under L n (.strand x.id)).concerns = o.site.starter.id := by
    simp [StepSource.under, StepSource.concerns, member, look, starter]
  exact ⟨os, o, x, later, y, run, rfl, frames, goes⟩

end Kernel.SerialMemberEffect

namespace Kernel

open SerialSites SerialMemberEffect in
theorem memberEffect : MemberEffect := by
  intro C P Q _ c env J T L m n n' z e faithful pair member early raw
  obtain ⟨os, o, x, later, y, run, rfl, _, goes⟩ := runs_member faithful pair member early raw
  rw [goes]
  cases owes : x.pending with
  | nil => exact of_row faithful run owes raw
  | cons q rest => exact of_owed faithful run owes raw

end Kernel
