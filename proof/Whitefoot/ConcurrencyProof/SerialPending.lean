module

public import Whitefoot.ConcurrencyProof.SerialMemberClose

/-!
# Owed steps between two adjacent levels

`SerialPending`: a release, a drop of a replaced activation or an object's
cleanup that a strand owes above is the one it owes below. Below, a running
member's is its starter's, at the place the member's stands for.

The two steps of the running member and its starter queue the same ends of
life and releases of objects, and no drop (`owed_alike`). The run
`LevelSite.varied` releases or drops beside a program place's step, and stays
where the step cleans up an object (`owed_beside`), whose root is emptied in
both machines (`owed_freed`). None completes a member: a member that has not
completed has a frame, and its first activation is under its bottom frame,
never among those it owes to drop (`not_first`).
-/

@[expose] public section


namespace Kernel

/-- A step a strand owes matches the same step of the level below. -/
def SerialPending : Prop :=
  SerialStepsMatch .owed

end Kernel

namespace Kernel.SerialOwedStep

open SerialSites SerialMember SerialMemberStart SerialMemberClose

/-! ## Two strands that owe the same step -/

section steps
variable {P : Type} {m n u v m₁ n₁ : Machine P} {G : StrandId → Bool} {L : Nat} {S : StrandId}
  {a t : Strand P} {s s' : StrandId} {p p' : Place} {walk : Owned → List ObjId} {ps qs : List Pending}
  {e : List Effect}

/-- Machines that share what `LevelShared` names, no root compared. -/
abbrev Alike (G : StrandId → Bool) (L : Nat) (S : StrandId) (m n : Machine P) : Prop :=
  SerialLike.Like (fun _ => False) (fun _ => False) G L S m n

/-- A release empties its place and ends the handles its walk names, after
events that are not the host's. -/
theorem release_ends {r : Machine P × List Pending} (ok : Kernel.release walk m s p = .ok r) :
    ∃ held store u, m.store.get? p = some held ∧
      (u = ({ m with store } : Machine P).emit s [.access { kind := .consume, place := p }] ∨
        ∃ k, u = (({ m with store } : Machine P).emit s [.access { kind := .consume, place := p }]).emit s
          [.free k]) ∧
      endHandles u s (ReplayOwed.walked walk held) = .ok r := by
  unfold Kernel.release at ok
  split at ok
  · rename_i held store get put
    cases held with
    | ref _ _ => exact ⟨_, store, _, get, .inl rfl, ok⟩
    | range _ _ _ => exact ⟨_, store, _, get, .inl rfl, ok⟩
    | owned v =>
      dsimp only at ok
      split at ok
      · exact ⟨_, store, _, get, .inl rfl, ok⟩
      · exact ⟨_, store, _, get, .inr ⟨_, rfl⟩, ok⟩
  · cases ok

theorem names_of {s : Store} {held : Held} (get : s.get? p = some held) :
    SerialEffects.ofOwed s (.release p walk) = (ReplayOwed.walked walk held).map Effect.handleEnd := by
  simp only [SerialEffects.ofOwed, get]
  cases held <;> rfl

theorem release_strands {r : Machine P × List Pending} (ok : Kernel.release walk m s p = .ok r) :
    r.1.strands = m.strands ∧ ∀ q ∈ r.2, ∃ i, q = .endOfLife i none := by
  obtain ⟨_, _, _, _, _, _, _, strands, _, _, ends, _⟩ := ReplayOwed.released (n := r.1) (pend := r.2) ok
  refine ⟨ends.strands.trans strands, fun q hq => ?_⟩
  obtain ⟨i, _, eq⟩ := ends.queued q hq
  exact ⟨i, eq⟩

/-- Two releases of values whose walks name the same handles, of any places. -/
theorem release_alike (h : Alike G L S m n) (below : Kernel.release walk m s p = .ok (m₁, qs))
    (above : Kernel.release walk n s' p' = .ok (n₁, ps))
    (same : SerialEffects.ofOwed m.store (.release p walk) = SerialEffects.ofOwed n.store (.release p' walk)) :
    qs = ps ∧ Alike G L S m₁ n₁ := by
  obtain ⟨held, store, u, get, mid, ends⟩ := release_ends below
  obtain ⟨held', store', v, get', mid', ends'⟩ := release_ends above
  rw [names_of get, names_of get'] at same
  have names : ReplayOwed.walked walk held = ReplayOwed.walked walk held' :=
    (List.map_inj_right (f := Effect.handleEnd) (fun _ _ eq => Effect.handleEnd.inj eq)).mp same
  have none : ∀ k ∈ ([] : List EvKind), SerialJoins.hostKind k = false := fun _ no => (List.not_mem_nil no).elim
  have first : Alike G L S
      (({ m with store } : Machine P).emit s [.access { kind := .consume, place := p }])
      (({ n with store := store' } : Machine P).emit s' [.access { kind := .consume, place := p' }]) :=
    (h.store (fun _ no => no.elim) fun _ no => no.elim).quietBoth s s' (SerialLike.quiet_one rfl)
      (SerialLike.quiet_one rfl)
  have both : Alike G L S u v := by
    rcases mid with rfl | ⟨k, rfl⟩ <;> rcases mid' with rfl | ⟨k', rfl⟩
    · exact first
    · have more := first.quietBoth s s' none (SerialLike.quiet_one (k := .free k') rfl)
      rwa [FrameReads.emit_nil] at more
    · have more := first.quietBoth s s' (SerialLike.quiet_one (k := .free k) rfl) none
      rwa [FrameReads.emit_nil] at more
    · exact first.quietBoth s s' (SerialLike.quiet_one rfl) (SerialLike.quiet_one rfl)
  rw [← names] at ends'
  rcases (both.endMany (y := s) (y' := s') (ReplayOwed.walked walk held)).out with
    ⟨_, er⟩ | ⟨_, _, _, like, hl, hr⟩
  · rw [ends'] at er
    cases er
  · rw [ends] at hl
    rw [ends'] at hr
    cases hl
    cases hr
    exact ⟨rfl, like⟩

theorem life_next {d : ObjId} (h : pendingStep m t (.endOfLife d none) = .next n e) :
    ∃ u pend, endOfLife m t.id d none = .ok (u, pend) ∧
      n = u.setStrand { t with pending := pend ++ t.pending } := by
  simp only [pendingStep] at h
  cases life : endOfLife m t.id d none with
  | error _ =>
    rw [life] at h
    cases h
  | ok res =>
    rw [life] at h
    injection h with eq _
    exact ⟨res.1, res.2, rfl, eq.symm⟩

theorem drop_next {act : ActId} (frames : t.frames ≠ []) (h : pendingStep m t (.drop act) = .next n e) :
    n = ((m.emit t.id (activationEnd m act)).dropActivation act).setStrand t := by
  have clean := PendingStep.dropClean h
  simp only [pendingStep, clean, Bool.false_eq_true, ↓reduceIte] at h
  injection h with eq _
  have busy : t.frames.isEmpty = false := by
    cases empty : t.frames with
    | nil => exact absurd empty frames
    | cons _ _ => rfl
  exact eq.symm.trans (congrArg (Machine.setStrand _) (ReplaySteps.dropKeeps t busy))

/-- What a step queues stands for itself on the starter's stack, and drops no
activation. -/
def Plain (b : MemberSite P) (z : StrandId) (ps : List Pending) : Prop :=
  ∀ p ∈ ps, p.onStack b z = p ∧ ∀ act, p ≠ .drop act

/-- A step two strands owe, at a place and at the one it stands for, leaves the
machines alike and queues the same steps, where it takes the same effects and
gives no state to a close. -/
theorem owed_alike {b : MemberSite P} {z : StrandId} {q : Pending} (h : Alike G L S m n)
    (calm : ReplayOwed.calm q = true) (framesA : a.frames ≠ []) (framesT : t.frames ≠ [])
    (below : pendingStep m a (q.onStack b z) = .next m₁ e) (above : pendingStep n t q = .next n₁ e) :
    ∃ u v pend, Alike G L S u v ∧ m₁ = u.setStrand { a with pending := pend ++ a.pending } ∧
      n₁ = v.setStrand { t with pending := pend ++ t.pending } ∧ u.strands = m.strands ∧
      v.strands = n.strands ∧ Plain b z pend := by
  have same := (SerialEffects.effects_owed below).symm.trans (SerialEffects.effects_owed above)
  cases q with
  | release p walk =>
    obtain ⟨u, qs, relU, eqU⟩ := ReplayRelease.releaseNext (p := b.onStack z p) (walk := walk) below
    obtain ⟨v, ps, relV, eqV⟩ := ReplayRelease.releaseNext above
    obtain ⟨rfl, like⟩ := release_alike h relU relV same
    obtain ⟨strandsV, ends⟩ := release_strands relV
    refine ⟨u, v, qs, like, eqU, eqV, (release_strands relU).1, strandsV, fun q hq => ?_⟩
    obtain ⟨i, rfl⟩ := ends q hq
    exact ⟨rfl, fun _ no => by cases no⟩
  | endOfLife d r =>
    cases r with
    | some r => simp [ReplayOwed.calm] at calm
    | none =>
      obtain ⟨u, qs, lifeU, eqU⟩ := life_next (d := d) below
      obtain ⟨v, ps, lifeV, eqV⟩ := life_next above
      rcases (h.life (y := a.id) (y' := t.id) (x := d) (r := none) (fun no => by cases no)
        (fun _ no => by cases no)).out with ⟨_, er⟩ | ⟨_, _, _, like, hl, hr⟩
      · rw [lifeV] at er
        cases er
      rw [lifeU] at hl
      rw [lifeV] at hr
      cases hl
      cases hr
      obtain ⟨_, _, _, _, _, _, _, _, strandsU, _⟩ := ReplayOwed.lifeNone lifeU
      obtain ⟨ob, walk, _, _, _, pend, _, _, strandsV, _⟩ := ReplayOwed.lifeNone lifeV
      refine ⟨u, v, _, like, eqU, eqV, strandsU, strandsV, fun q hq => ?_⟩
      rw [pend] at hq
      obtain rfl := List.mem_singleton.mp hq
      refine ⟨congrArg (Pending.release · walk) (ReplayKeep.onStack_off _ _ fun j _ eq => ?_),
        fun _ no => by cases no⟩
      cases kind : ob.kind <;> rw [kind] at eq <;> cases eq
  | drop act =>
    exact ⟨_, _, [], (h.quietBoth a.id t.id (SerialStep.quietOne m act) (SerialStep.quietOne n act)).drop act,
      drop_next (act := act) framesA below, drop_next framesT above, Machine.emit_strands _ _ _,
      Machine.emit_strands _ _ _, fun _ no => (List.not_mem_nil no).elim⟩

/-- The release of a whole root empties it. -/
theorem release_root {r : Root} (h : pendingStep m t (.release ⟨r, []⟩ walk) = .next n e) :
    n.store = m.store.setRoot r none := by
  obtain ⟨_, _, _, put, _⟩ := PendingStep.releasedStep h
  exact (Option.some.inj ((Store.put_root _ _ _).symm.trans put)).symm

theorem step_only {R : EvKind → Prop} (adds : ReplaySides.Adds R m n) : ∀ ev ∈ stepEvents m n, R ev.kind := by
  obtain ⟨es, trace, only⟩ := adds
  intro ev he
  unfold stepEvents at he
  rw [trace, show m.trace.size = m.trace.toList.length by simp, List.drop_left] at he
  exact only ev he

/-- The activations a strand holds are the same once it owes, in place of its
first step, steps that drop none, unless that step is a drop. -/
theorem held_after {q : Pending} {rest pend : List Pending} {k : Nat} (owes : t.pending = q :: rest)
    (plain : ∀ p ∈ pend, ∀ act, p ≠ .drop act) {act : ActId}
    (held : act ∈ ({ t with steps := k, pending := pend ++ rest } : Strand P).activations) :
    act ∈ t.activations := by
  have none : ∀ ps : List Pending, (∀ p ∈ ps, ∀ act, p ≠ .drop act) → StrandOrigins.dropsOf ps = [] := by
    intro ps
    induction ps with
    | nil => exact fun _ => rfl
    | cons p ps ih =>
      intro no
      have tail := ih fun q hq => no q (List.mem_cons_of_mem _ hq)
      cases p with
      | drop act => exact absurd rfl (no _ List.mem_cons_self act)
      | release _ _ => exact tail
      | endOfLife _ _ => exact tail
  rw [activations_held] at held ⊢
  rcases List.mem_append.mp held with frame | drop
  · exact List.mem_append_left _ frame
  · refine List.mem_append_right _ ?_
    have drop : act ∈ StrandOrigins.dropsOf (pend ++ rest) := drop
    rw [StrandOrigins.dropsOf_append, none pend plain] at drop
    rw [owes, show q :: rest = [q] ++ rest from rfl, StrandOrigins.dropsOf_append]
    exact List.mem_append_right _ drop

end steps

/-! ## The running member's -/

section running
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : CellDomain} {L : Nat}
  {m n m₁ n₁ v₁ : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x y st t : Strand P}
  {later : List (Strand P)} {k : MemberKey} {q : Pending} {rest : List Pending} {e : List Effect}

/-- No drop the running member owes is of its first activation, which its
bottom frame runs in. -/
theorem not_first (h : Runner c env J T L n os o x st k) {act : ActId} (owes : x.pending = .drop act :: rest) :
    act ≠ (x.id, 0) := by
  obtain ⟨_, _, mf⟩ := facts h
  have bottom := SerialFirst.bottom_mem
    (SerialFirst.first mf h.stage.live x.id x h.look ((state h).member h.look h.taken) h.live)
  have once : (x.frames.map Frame.act ++ StrandOrigins.dropsOf (.drop act :: rest)).Nodup := by
    rw [← owes]
    exact (StrandOrigins.everyone mf.reached x.id x h.look).nodup
  exact fun eq => (List.nodup_append.mp once).2.2 _ bottom act List.mem_cons_self eq.symm

theorem varied_inv (h : Runner c env J T L n os o x st k) (first : (o.split n).2 = x :: later) :
    FrameStep.Inv o.varied := by
  obtain ⟨_, _, _, _, legal, _, _, alone, _⟩ := h.site.running x later first
  exact inv_along alone (copies_inv h.site.launch h.starts legal)

/-- A member's end of life gives no state to a close. -/
theorem owed_calm (h : Runner c env J T L n os o x st k) (owes : x.pending = q :: rest) :
    ReplayOwed.calm q = true := by
  cases program : q.programPlace n with
  | true =>
    cases q with
    | endOfLife _ _ => cases program
    | _ => rfl
  | false =>
    obtain ⟨_, _, mf⟩ := facts h
    exact (PendingStep.actualCleanup mf (List.mem_of_find?_eq_some h.look) ((state h).member h.look h.taken) owes
      program x).1

/-- The root the step empties to clean up an object is empty in both machines,
and in no site's region. -/
theorem owed_freed (faithful : ChoiceFaithful (P := P) c env J T) (run : m.Running c env T L n os o x later y)
    {a : Strand P} (owes : x.pending = q :: rest)
    (below : pendingStep m a (q.onStack o.site x.id) = .next m₁ e) (above : pendingStep n t q = .next n₁ e)
    {r : Root} (freed : n.Frees x r) :
    m₁.store.root? r = n₁.store.root? r ∧ ∀ q ∈ os, ¬ q.region r := by
  obtain ⟨p, walk, rest', d, pend, clean, rfl⟩ := freed
  obtain ⟨rfl, _⟩ := List.cons.inj (owes.symm.trans pend)
  obtain ⟨keeps, _, _, roots⟩ := memberCleanupLowers C P Q c env J T L m n os o x later y _ rest d faithful run owes
    (.inr ⟨p, walk, rfl, clean⟩)
  rw [keeps] at below
  obtain ⟨ob, _, _, _, rfl⟩ := ReplayCleanup.cleanup_some clean
  refine ⟨?_, (roots (ob.kind.root d) (by cases ob.kind <;> simp [ObjKind.root])).1⟩
  show m₁.store.root? (ob.kind.root d) = n₁.store.root? (ob.kind.root d)
  rw [release_root below, release_root above, Store.root?_setRoot_self, Store.root?_setRoot_self]

/-- After the owed step the starter's store is beside the run `varied`, which
took the same program step, or none beside an object's cleanup. -/
theorem owed_beside (faithful : ChoiceFaithful (P := P) c env J T) (run : m.Running c env T L n os o x later y)
    {a : Strand P} (owes : x.pending = q :: rest)
    (below : pendingStep m a (q.onStack o.site x.id) = .next m₁ e)
    (whole : stepStrand c (env.below (L + 1)) n x.id = .next n₁ e) (held : o.Holds c env n₁.touches)
    (goes : (n.OwesCleanup x.id ∧ v₁ = o.varied) ∨
      (¬ n.OwesCleanup x.id ∧ stepBy c env.solo o.varied x.id = some v₁)) :
    ∃ log, (∀ a, a ∈ log ↔ ∃ ev ∈ stepEvents o.varied v₁, ev.kind = .access a) ∧
      o.site.Beside o.parts x.id m.store (· ∈ x.activations) log (n.Frees x) m₁.store v₁.store := by
  obtain ⟨st, k, h⟩ := runner faithful run
  have start := beside_start h (running_between faithful run) run.listed run.first
  have calm := owed_calm h owes
  cases program : q.programPlace n with
  | true =>
    have quiet : ¬ n.OwesCleanup x.id := by
      rintro ⟨w, q', rest', look, pend, no⟩
      obtain rfl := Option.some.inj (h.look.symm.trans look)
      obtain ⟨rfl, _⟩ := List.cons.inj (owes.symm.trans pend)
      rw [program] at no
      cases no
    obtain ⟨_, step⟩ := goes.resolve_left fun h => quiet h.1
    obtain ⟨⟨v, tail, lookV, owesV⟩, releases, _⟩ :=
      memberPendingLowers C P Q c env J T L m n n₁ os o x later y q rest e faithful run owes program whole held
    obtain ⟨w, eV, raw, rfl⟩ := ReplayControl.soloStepBy step
    obtain ⟨hend, ⟨v', lookV', liveV⟩, room⟩ := stepStrand_next_shape raw
    obtain rfl := Option.some.inj (lookV.symm.trans lookV')
    rw [stepStrand_pending hend lookV liveV room owesV] at raw
    have none : n.Frees x = fun _ => False := by
      funext r
      refine propext ⟨?_, False.elim⟩
      rintro ⟨p, walk, rest', d, pend, clean, _⟩
      obtain ⟨rfl, _⟩ := List.cons.inj (owes.symm.trans pend)
      simp [Pending.programPlace, clean] at program
    rw [none]
    cases q with
    | endOfLife d r => cases program
    | release p walk =>
      obtain ⟨_, _, alone, store, put, putM, beside⟩ := releases p walk rfl
      obtain ⟨_, _, get, putV, _, _, adds⟩ := PendingStep.releasedStep raw
      obtain ⟨_, _, _, putB, _⟩ := PendingStep.releasedStep (p := o.site.onStack x.id p) (walk := walk) below
      obtain rfl := Option.some.inj (put.symm.trans putV)
      obtain rfl := Option.some.inj (putM.symm.trans putB)
      obtain ⟨ev, inStep, a', kind, _⟩ :=
        PendingStep.consumed (src := .strand x.id) (varied_inv h run.first) step get putV adds
      refine ⟨_, fun a => ⟨fun mem => ?_, ?_⟩, beside⟩
      · rw [List.mem_singleton.mp mem]
        exact ⟨ev, inStep, by rw [kind, step_only adds ev inStep a' kind]⟩
      · rintro ⟨ev', inStep', kind'⟩
        exact List.mem_singleton.mpr (step_only adds ev' inStep' a kind')
    | drop act =>
      have own : act ∈ x.activations := by
        rw [activations_held, owes]
        simp [StrandOrigins.heldOf, StrandOrigins.dropsOf]
      obtain ⟨storeV, _, _, adds⟩ := ReplayCleanup.dropFacts raw
      obtain ⟨storeM, _⟩ := ReplayCleanup.dropFacts (a := act) below
      refine ⟨[], fun a => ⟨fun no => (List.not_mem_nil no).elim, ?_⟩, ?_⟩
      · rintro ⟨ev, inStep, kind⟩
        exact absurd kind (step_only adds ev inStep a)
      · rw [storeM, show (commit w eV).store = _ from storeV]
        exact start.drop (near h) (fun _ no => (List.not_mem_nil no).elim) own (.inl (not_first h owes))
  | false =>
    obtain ⟨_, rfl⟩ := goes.resolve_right fun g => g.1 ⟨x, q, rest, h.look, owes, program⟩
    refine ⟨[], fun a => ⟨fun no => (List.not_mem_nil no).elim, ?_⟩, ?_⟩
    · rintro ⟨ev, inStep, _⟩
      rw [stepEvents, List.drop_eq_nil_of_le (by simp)] at inStep
      cases inStep
    cases q with
    | drop _ => cases program
    | endOfLife d r =>
      cases r with
      | some r => simp [ReplayOwed.calm] at calm
      | none =>
        obtain ⟨_, _, _, _, _, _, storeM, _⟩ := ReplayCleanup.lifeStep (o := d) below
        have none : n.Frees x = fun _ => False := by
          funext r
          refine propext ⟨?_, False.elim⟩
          rintro ⟨p, walk, rest', d, pend, _⟩
          obtain ⟨eq, _⟩ := List.cons.inj (owes.symm.trans pend)
          cases eq
        rw [none, storeM]
        exact start
    | release p walk =>
      cases clean : n.cleanupObject? p with
      | none => simp [Pending.programPlace, clean] at program
      | some d =>
        obtain ⟨keeps, _⟩ := memberCleanupLowers C P Q c env J T L m n os o x later y _ rest d faithful run owes
          (.inr ⟨p, walk, rfl, clean⟩)
        rw [keeps] at below
        have freed : n.Frees x p.root := ⟨p, walk, rest, d, owes, clean, rfl⟩
        have roots : n.Frees x = fun r => False ∨ r = p.root := by
          funext r
          refine propext ⟨?_, fun eq => by rw [eq.resolve_left id]; exact freed⟩
          rintro ⟨p', walk', rest', d', pend, _, eq⟩
          obtain ⟨same, _⟩ := List.cons.inj (owes.symm.trans pend)
          injection same with same _
          exact .inr (by rw [eq, same])
        obtain ⟨object, apart⟩ := SerialMemberRuns.freed_apart h freed
        rw [roots]
        obtain ⟨ob, _, _, _, rfl⟩ := ReplayCleanup.cleanup_some clean
        rw [release_root below]
        exact start.free object (apart o run.listed) (fun _ no => (List.not_mem_nil no).elim)

/-- A step the running member owes is its starter's below. -/
theorem member_owed (faithful : ChoiceFaithful (P := P) c env J T) (run : m.Running c env T L n os o x later y)
    (frames : x.frames ≠ []) (early : ¬ AfterIncomplete n (n.originOf x.id)) (owes : x.pending = q :: rest)
    (step : stepBy c (env.below (L + 1)) n x.id = some (commit n₁ e))
    (raw : stepStrand c (env.below (L + 1)) n x.id = .next n₁ e) {ps : List Place}
    (held : ∀ q ∈ os, q.Holds c env ps) (sub : ∀ p ∈ n₁.touches, p ∈ ps) :
    ¬ AfterIncomplete m (m.originOf (StepSource.under L n (.strand x.id)).concerns) ∧
      ∃ m', stepAt c (env.below L) m (StepSource.under L n (.strand x.id)) = some m' ∧
        LevelRelatedAt c env T L ps m' (commit n₁ e) := by
  have listed : o.Holds c env n₁.touches := (held o run.listed).mono sub
  obtain ⟨m₁, low⟩ := SerialMemberEffect.of_owed faithful run owes raw listed
  obtain ⟨st, k, h⟩ := runner faithful run
  obtain ⟨_, framesY, ⟨_, pendingY, liveY⟩, _⟩ := memberStands C P Q c env J T L m n os o x later y faithful run
  obtain ⟨hend, _, full⟩ := stepStrand_next_shape raw
  have above := raw
  rw [stepStrand_pending hend h.look h.live full owes] at above
  have below := low
  rw [stepStrand_pending (run.pair.related.shared.ended.1.trans run.unended) run.starter liveY
    (SerialMemberStep.room faithful run.pair.inside.reaches) (p := q.onStack o.site x.id)
    (rest := rest.map (Pending.onStack o.site x.id)) (by rw [pendingY, owes]; rfl)] at below
  have framesM : y.frames ≠ [] := by
    rw [framesY]
    simp [frames]
  obtain ⟨u, v, pend, both, eqU, eqV, strandsU, strandsV, plain⟩ :=
    owed_alike (a := { y with steps := y.steps + 1, pending := rest.map (Pending.onStack o.site x.id) })
      (t := { x with steps := x.steps + 1, pending := rest }) (like_running faithful run) (owed_calm h owes)
      framesM frames below above
  have idY : y.id = o.site.starter.id := Lineage.foundId run.starter
  have acts : (fun act => act ∈ x.activations ∨
      act ∈ ({ x with steps := x.steps + 1, pending := pend ++ rest } : Strand P).activations) =
        (· ∈ x.activations) :=
    funext fun act => propext ⟨fun held => held.elim id (held_after owes fun p hp => (plain p hp).2), .inl⟩
  have stack : (pend ++ rest).map (Pending.onStack o.site x.id) =
      pend ++ rest.map (Pending.onStack o.site x.id) := by
    rw [List.map_append, List.map_congr_left (g := id) fun p hp => (plain p hp).1, List.map_id]
  refine member_lowers (x' := { x with steps := x.steps + 1, pending := pend ++ rest })
    (y' := { y with steps := y.steps + 1, pending := pend ++ rest.map (Pending.onStack o.site x.id) })
    faithful run early step raw held sub low (by rw [eqU, eqV]; exact like_shared both _ _ e)
    (by rw [eqU, eqV]; exact both.members) ?_ h.live (fun v₁ goes => ?_)
    (fun r freed => owed_freed faithful run owes below above freed) ?_ ?_ fun s ne => ?_
  · rw [eqV]
    exact FrameStep.strand?_setStrand_self v rfl ((StrandOrigins.strand?_same strandsV _).trans h.look)
  · rw [acts]
    exact owed_beside faithful run owes below raw listed goes
  · rw [eqU]
    exact FrameStep.strand?_setStrand_self u idY ((StrandOrigins.strand?_same strandsU _).trans run.starter)
  · refine ⟨?_, fun _ prior => prior⟩
    show _ = ({ y with
        steps := 0
        frames := x.frames ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames
        pending := (pend ++ rest).map (Pending.onStack o.site x.id) } : Strand P)
    rw [stack, ← framesY]
    rfl
  · rw [eqU]
    refine (FrameStep.strand?_setStrand_other u ?_).trans (StrandOrigins.strand?_same strandsU s)
    exact fun eq => ne (eq.trans idY)

end running

section kinds
variable {C P : Type} [Code C P] {c : C} {n : Machine P} {s : StrandId} {y : Strand P}

/-- A strand whose next step is of kind `owed` owes one. -/
theorem kind_owes (look : n.strand? s = some y) (kind : serialKind c n (.strand s) = .owed) :
    ∃ q rest, y.pending = q :: rest := by
  cases owes : y.pending with
  | cons q rest => exact ⟨q, rest, rfl⟩
  | nil =>
    exfalso
    simp only [serialKind, look, owes, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at kind
    cases mode : y.mode with
    | run =>
      cases frames : y.frames with
      | nil => simp [mode, frames] at kind
      | cons f fs =>
        rw [mode, frames] at kind
        dsimp only at kind
        split at kind
        · rename_i store evs ctl row
          cases ctl <;> simp [Control.serialKind] at kind
        · cases kind
    | _ => simp [mode] at kind

end kinds

end Kernel.SerialOwedStep

namespace Kernel

open SerialSites SerialMemberClose SerialOwedStep in
theorem serialPending : SerialPending := by
  intro C P Q _ c env J T L m n faithful pair
  refine ⟨fun s n' early kind step => ?_, fun z n' e member early _ raw =>
    memberEffect C P Q c env J T L m n n' z e faithful pair member early raw⟩
  cases s with
  | host _ => cases kind
  | terminate => cases kind
  | strand z =>
    cases level : n.levelMember L z with
    | false =>
      refine outside_lowers faithful pair early level (fun launch => by rw [kind] at launch; cases launch)
        (fun o ho eq => ?_) step
      obtain ⟨st, look, idle, _⟩ := ho.isOpen.waiting
      rw [eq] at look
      obtain ⟨_, _, owes⟩ := kind_owes look kind
      rw [idle] at owes
      cases owes
    | true =>
      obtain ⟨n₁, e, raw⟩ := stepBy_next (show stepBy c (env.below (L + 1)) n z = some n' from step)
      obtain rfl := ReplaySteps.commitOf step raw
      refine LevelRelated.of_each_over n₁.touches fun ps sub => ?_
      obtain ⟨os, o, x, later, y, run, rfl, frames, _, held⟩ :=
        SerialMemberEffect.runs_member faithful pair level early raw ps
      obtain ⟨_, _, h⟩ := SerialMember.runner faithful run
      obtain ⟨_, _, owes⟩ := kind_owes h.look kind
      exact member_owed faithful run frames early owes step raw held sub

end Kernel
