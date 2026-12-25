import Whitefoot.ConcurrencyProof.SerialMemberEffect
import Whitefoot.ConcurrencyProof.SerialMemberRebuilt
import Whitefoot.ConcurrencyProof.SerialAbove
import Whitefoot.ConcurrencyProof.SerialOthers

/-!
# A whole step of a strand, matched a level down

What the parts of `SerialStepsMatch` that step a strand have in common,
whatever the step is. A strand that is no member of a site of the level and
starts none that is open takes its step below as above (`outside_lowers`). The
running member's step is its starter's below (`member_lowers`), where the step
leaves the member not completed and is given as `MemberLevelRebuilt` takes it.
`like_running` and `like_shared` carry what the machines share from before the
step to after it.
-/

namespace Kernel.SerialMemberClose

open SerialSites SerialMember SerialMemberStart

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : Place → Owned → Prop} {L : Nat}
  {m n n' m₁ n₁ : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x x' y y' : Strand P}
  {later : List (Strand P)} {e : List Effect}

/-- A step of a strand that is no member of a site of the level, starts none
that is open and launches none is its step below. -/
theorem outside_lowers {s : StrandId} (faithful : ChoiceFaithful (P := P) c env J T)
    (pair : LevelPair c env T L m n) (early : ¬ AfterIncomplete n (n.originOf s))
    (free : n.levelMember L s = false) (kind : serialKind c n (.strand s) ≠ .launch)
    (starts : ∀ o : LevelSite P, o.OpenAt c env T L n → o.site.starter.id ≠ s)
    (step : stepAt c (env.below (L + 1)) n (.strand s) = some n') :
    ¬ AfterIncomplete m (m.originOf (StepSource.under L n (.strand s)).concerns) ∧
      ∃ m', stepAt c (env.below L) m (StepSource.under L n (.strand s)) = some m' ∧
        LevelRelated c env T L m' n' := by
  have all : Everywhere (P := P) c (env.below (L + 1)) J T := everywhere faithful _
  have reach := pair.outside.reaches
  have live := ReadyArrivalsProof.running_of_stepAt step
  obtain ⟨y, look, active, idle⟩ := stepping all reach step (fun h => by cases h)
  obtain rfl : y.id = s := Lineage.foundId look
  obtain ⟨os, sites, holds⟩ := sites_of ⟨faithful, pair.outside⟩ pair.related
  have b : Between c env J T L m n n os := ⟨all, pair.outside, live, .refl n, reach, sites, holds⟩
  have out : ∀ o ∈ os, o.Outside (.strand y.id) := fun o ho =>
    ⟨fun eq => starts o (sites.sites o ho) eq.symm, fun z hz => SerialAbove.not_under b look free ho hz⟩
  have stays : StepSource.under L n (.strand y.id) = .strand y.id := by simp [StepSource.under, free]
  have kept := (serialTurnKept C P Q c env J T L m n (.strand y.id) faithful pair (fun z eq => by cases eq)
    ⟨y, look, active, fun ids cells next mode pending =>
      SerialLower.waiting_of_clear (idle ids cells next mode pending)⟩ early).2.1
  rw [stays] at kept ⊢
  obtain ⟨m', below, shared, sites', holds'⟩ := outsideStepLowers C P Q c env J T L m n n' os (.strand y.id)
    faithful pair sites holds (fun h => by cases h) out early (fun launch => absurd launch kind) step
  exact ⟨kept, m', below,
    related_of ⟨faithful, serial_tail (src := .strand y.id) pair.outside early step⟩ shared sites' holds'⟩

/-! ## The running member -/

theorem under_running (faithful : ChoiceFaithful (P := P) c env J T) (run : m.Running c env T L n os o x later y) :
    StepSource.under L n (.strand x.id) = .strand o.site.starter.id := by
  obtain ⟨_, _, h⟩ := runner faithful run
  obtain ⟨⟨member, starter, _⟩, _⟩ := memberStands C P Q c env J T L m n os o x later y faithful run
  simp [StepSource.under, member, h.look, starter]

/-- The two machines share what `LevelShared` names and have the members of the
level's sites as executed in order. No root and no record is compared. -/
theorem like_running (faithful : ChoiceFaithful (P := P) c env J T)
    (run : m.Running c env T L n os o x later y) :
    SerialLike.Like (fun _ => False) (fun _ => False) (n.levelMember L) L x.id m n := by
  obtain ⟨_, _, h⟩ := runner faithful run
  exact {
    recordL := (FrameStep.inv_reaches run.pair.inside.reaches (FrameStep.inv_start c)).record
    recordR := (FrameStep.inv_reaches run.pair.outside.reaches (FrameStep.inv_start c)).record
    ended := run.pair.related.1.ended
    taken := run.pair.related.1.taken
    objects := run.pair.related.1.objects
    walks := run.pair.related.1.walks
    counts := run.pair.related.1.counts
    history := run.pair.related.1.history
    roots := fun _ no => no.elim
    live := fun _ no => no.elim
    strands := fun _ no => no.elim
    gone := run.holds.gone
    members := run.holds.members
    level := fun _ => rfl
    here := by rw [h.look]; rfl }

omit [Code C P] in
/-- So do the machines once each strand's record is set and the same effects
are counted. -/
theorem like_shared {Z : Root → Prop} {K : StrandId → Prop} {G : StrandId → Bool} {S : StrandId}
    {u v : Machine P} (h : SerialLike.Like Z K G L S u v) (a b : Strand P) (e : List Effect) :
    (commit (u.setStrand a) e).LevelShared (commit (v.setStrand b) e) := by
  refine ⟨h.objects, h.walks, h.counts, h.history, h.ended, ⟨?_, ?_, ?_⟩, h.recordL.trans h.recordR.symm⟩
  · show u.shared + _ = v.shared + _
    rw [h.taken.1]
  · show u.hostDone + _ = v.hostDone + _
    rw [h.taken.2.1]
  · show u.ends + _ = v.ends + _
    rw [h.taken.2.2]

/-- The running member's starter has its turn below where the member has it, and
its step is committed with the same effects. -/
theorem member_turn (faithful : ChoiceFaithful (P := P) c env J T) (run : m.Running c env T L n os o x later y)
    (early : ¬ AfterIncomplete n (n.originOf x.id))
    (step : stepBy c (env.below (L + 1)) n x.id = some (commit n₁ e))
    (raw : stepStrand c (env.below (L + 1)) n x.id = .next n₁ e)
    (below : stepStrand c (env.below L) m o.site.starter.id = .next m₁ e) :
    ¬ AfterIncomplete m (m.originOf (StepSource.under L n (.strand x.id)).concerns) ∧
      stepAt c (env.below L) m (StepSource.under L n (.strand x.id)) = some (commit m₁ e) := by
  obtain ⟨st, k, h⟩ := runner faithful run
  obtain ⟨_, _, control, _⟩ := h.position.control
  obtain ⟨_, _, _, _, _, mode, _⟩ := control
  have kept := serialTurnKept C P Q c env J T L m n (.strand x.id) faithful run.pair (fun z eq => by cases eq)
    ⟨x, h.look, h.live, fun ids cells next joins _ => by rw [mode] at joins; cases joins⟩ early
  rw [under_running faithful run] at kept ⊢
  obtain ⟨_, kept, _, turn⟩ := kept
  have mine : stepInTurn (env.below (L + 1)) n x.id e = true := by
    simp only [stepBy, raw] at step
    split at step
    · assumption
    · cases step
  have low : stepBy c (env.below L) m o.site.starter.id = some (commit m₁ e) := by
    simp only [stepBy, below]
    exact ite_eq_left ((turn e).trans mine)
  exact ⟨kept, low⟩

/-- A step of the running member that leaves it not completed is its starter's
step below, given that step and what `MemberLevelRebuilt` asks of the machines
after the two. The stores are compared at whatever machine the run
`LevelSite.varied` goes on to beside the step. -/
theorem member_lowers (faithful : ChoiceFaithful (P := P) c env J T) (run : m.Running c env T L n os o x later y)
    (early : ¬ AfterIncomplete n (n.originOf x.id))
    (step : stepBy c (env.below (L + 1)) n x.id = some (commit n₁ e))
    (raw : stepStrand c (env.below (L + 1)) n x.id = .next n₁ e)
    (below : stepStrand c (env.below L) m o.site.starter.id = .next m₁ e)
    (shared : (commit m₁ e).LevelShared (commit n₁ e))
    (members : ∀ z, z ∈ m₁.members ↔
      z ∈ n₁.members.map fun (w, k) => (w, { k with taken := k.taken && k.origin.length != L }))
    (now : n₁.strand? x.id = some x') (active : x'.completed = false)
    (beside : ∀ varied₁, (n.OwesCleanup x.id ∧ varied₁ = o.varied) ∨
        (¬ n.OwesCleanup x.id ∧ stepBy c env.solo o.varied x.id = some varied₁) →
      ∃ log, (∀ a, a ∈ log ↔ ∃ ev ∈ stepEvents o.varied varied₁, ev.kind = .access a) ∧
        o.site.Beside x.id m.store (fun a => a ∈ x.activations ∨ a ∈ x'.activations) log (n.Frees x)
          m₁.store varied₁.store)
    (freed : ∀ r, n.Frees x r → m₁.store.root? r = n₁.store.root? r ∧ ∀ q ∈ os, ¬ q.region r)
    (starter : m₁.strand? o.site.starter.id = some y')
    (bare : y'.bare = ({ y with
      frames := x'.frames ++ later.flatMap (·.frames) ++ (Strand.goto o.site.starter o.site.next).frames
      pending := x'.pending.map (Pending.onStack o.site x.id) } : Strand P).bare)
    (others : ∀ s, s ≠ o.site.starter.id → m₁.strand? s = m.strand? s) :
    ¬ AfterIncomplete m (m.originOf (StepSource.under L n (.strand x.id)).concerns) ∧
      ∃ m', stepAt c (env.below L) m (StepSource.under L n (.strand x.id)) = some m' ∧
        LevelRelated c env T L m' (commit n₁ e) := by
  obtain ⟨kept, low⟩ := member_turn faithful run early step raw below
  obtain ⟨_, a₁, v₁, a, v, _, goes, _, _⟩ :=
    memberRunsExtend C P Q c env J T L m n _ os o x later y faithful run step
  obtain ⟨log, logs, beside⟩ := beside v₁ (goes.matched.imp (fun h => ⟨h.1, h.2.2⟩) fun h => ⟨h.1, h.2.2⟩)
  obtain ⟨sites, holds⟩ := memberLevelRebuilt C P Q c env J T L m n (commit m₁ e) (commit n₁ e) os o x x' later y y'
    a₁ v₁ a v log faithful run step now active goes logs beside freed starter bare others members
  exact ⟨kept, _, low,
    related_of ⟨faithful, serial_tail (src := .strand x.id) run.pair.outside early step⟩ shared sites holds⟩

end Kernel.SerialMemberClose
