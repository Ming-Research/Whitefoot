module

public import Whitefoot.ConcurrencyProof.MemberLineage.History
public import Whitefoot.ConcurrencyProof.MemberLineage.Schedule
public import Whitefoot.ConcurrencyProof.MemberLineage.Controls

/-! # Taken launches, joining ancestors and the lifetime of frame bindings (#1119)

Recover the actual launch and its suspended ancestors at the birth
step. Transport this history along each interval in the statement.
-/

@[expose] public section


namespace Kernel

namespace Lineage

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {last m u v : Machine P}
  {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : CellDomain}
  {s y : StrandId} {k : MemberKey} {st : Strand P} {src : StepSource}

/-- Recover the moving strand without requiring the step to retain
completed members or to increase the private counters. -/
private theorem moving (facts : MemberFacts c env J V den T last) (running : last.ended = none)
    (h : State c env last u) (before : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some v) (after : Reaches c env v last) :
    ∃ r, u.strand? src.concerns = some r ∧ r.completed = false ∧
      ∀ js cells next, r.mode = .joining js cells next → r.pending = [] → Clear u js := by
  cases src with
  | strand s =>
    obtain ⟨r, id, turn⟩ := turnOfStep (s := s) h before step after
    subst s
    exact ⟨r, turn.get, turn.live, turn.clear⟩
  | host s => exact (production (s := s) facts.faithful.stayLocal h before step after).stepping
  | terminate =>
    have openEnd := openOfReaches after running
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    cases openEnd

/-- Climb at the birth cut, transporting only the suspended parents.
At the first different child both keys come from the same waiting batch. -/
private theorem currentFork (facts : MemberFacts c env J V den T last) (running : last.ended = none)
    (h : State c env last m) (hu : State c env last u)
    (before : Reaches c env (Machine.start c) m) (path : Reaches c env m u)
    (after : Reaches c env u last) {r : Strand P} (hr : u.strand? s = some r)
    (runs : r.completed = false)
    (clear : ∀ js cells next, r.mode = .joining js cells next → r.pending = [] → Clear u js)
    (get : m.strand? st.id = some st) (live : st.completed = false)
    (marked : st.member = true)
    (active : ∀ w, Reaches c env m w → Reaches c env w u → Active w st.id)
    (same : SameContext u st.id s) (outside : ¬ st.id <+: s) :
    Fork c env last m st.id (u.originOf s) := by
  have rid := foundId hr
  have origin : s <+: u.originOf s := by
    unfold Machine.originOf
    rw [hr]
    have pre := (hu.get hr).owner.under
    rw [rid] at pre
    exact pre
  refine h.climb (fun t => (t.member = false → u.strand? t.id = some t) →
    (∀ w, Reaches c env m w → Reaches c env w u → Active w t.id) →
    SameContext u t.id s → ¬ t.id <+: s → Fork c env last m t.id (u.originOf s))
    ?_ ?_ st get live (by simp [marked]) active same outside
  · intro t _ _ ctx still _ eq away
    exact False.elim (away ((eq t.id ⟨_, still ctx, ctx⟩).mp (self _)))
  · intro t ht _ member b p js occ reached wait ih _ alive eq away
    have suspended : ∀ w, Reaches c env m w → Reaches c env w u →
        w.strand? p.id = some p := by
      intro w pre post
      obtain ⟨_, _, held, _⟩ := wait.through facts running before pre (append post after)
        ht member (fun z first rest => alive z first (append rest post))
      exact held.atParent
    have hp := suspended u path (.refl _)
    have sub := (wait.above (h.get wait.lookup)).1
    have above : SameContext u p.id s := by
      intro z hz
      rw [← eq z hz]
      refine ⟨fun hz => chain hz sub, ?_⟩
      intro hz'
      obtain ⟨ctx, found, context⟩ := hz
      have ok := hu.get hp
      have child := (ok.joining _ _ _ wait.mode).1 _ wait.listed
      rcases child.parent ok.owner ⟨_, found⟩ hz' with pre | sameId
      · exact pre
      · rw [sameId] at found
        obtain ⟨d, hd, held, _⟩ := wait.through facts running before path after ht member alive
        cases Option.some.inj (hd.symm.trans found)
        obtain ⟨key, starts⟩ := wait.siblings t.id wait.listed
        have keep := held.batch _ wait.listed key starts
        exact False.elim (Bool.false_ne_true (context.symm.trans
          (hu.member hd (k := key) ⟨keep, starts.2.2.1⟩)))
    by_cases pre : p.id <+: s
    · have diff : p.id ≠ s := by
        intro name
        rw [name] at hp
        cases Option.some.inj (hp.symm.trans hr)
        exact clear _ _ _ wait.mode wait.pending _ wait.listed (alive u path (.refl _))
      obtain ⟨w, hw, branch⟩ := hu.below hp wait.mode (lookupSelf hr) runs
        (by rw [rid]; exact pre) (by rw [rid]; exact diff)
        (fun z hz sub => (above _ hz).mpr (by rw [rid] at sub; exact sub))
      rw [rid] at branch
      obtain ⟨k, left⟩ := wait.siblings t.id wait.listed
      obtain ⟨l, right⟩ := wait.siblings w hw
      have ne : t.id ≠ w := fun e => away (e.symm ▸ branch)
      exact ⟨b, t.id, w, k, l, occ, reached, left, right, siblings left right ne,
        wait.batch _ wait.listed _ left, wait.batch _ hw _ right, self _, chain branch origin⟩
    · exact (ih (fun _ => hp) (fun w a d => ⟨_, suspended w a d, wait.active⟩) above pre).extend sub

/-- Follow one installation, even when a disjoint guard retires its
own members during the interval. -/
theorem SameInstallation.history (same : SameInstallation m last y)
    (facts : MemberFacts c env J V den T last) (tests : WaitReads c env last)
    (running : last.ended = none) (get : last.strand? y = some st)
    (live : st.completed = false) (birth : MemberStart c env last y k m) :
    MemberHistory c env m last y k st := by
  have original := birth
  obtain ⟨_, issuer, reached, launch, path, _, present, taken⟩ := birth
  have before := reached.tail (s := .strand issuer) launch
  have key : Taken m y k := ⟨present, taken⟩
  have active : Active last y := ⟨_, get, live⟩
  refine ⟨original, get, live, running, launchAtBirth facts running original,
    same.ancestors facts running before path get live key,
    fun _ p q => same.liveAt facts running before get live key p q, ?_⟩
  intro u v src early step late outside
  refine ⟨?_, same.protectedAt facts running tests before active early step late outside⟩
  by_cases sep : ∃ z, z ≠ [] ∧ IsContext u z ∧ ¬ (z <+: y ↔ z <+: src.concerns)
  · exact .inl sep
  have contexts : SameContext u y src.concerns := by
    intro z hz
    by_cases root : z = []
    · subst z
      exact ⟨fun _ => ⟨src.concerns, rfl⟩, fun _ => ⟨y, rfl⟩⟩
    · exact Classical.byContradiction (fun bad => sep ⟨z, root, hz, bad⟩)
  have rest := Reaches.step u v last src step late
  have states := fun n => trackedPrefix (n := n) facts.faithful.stayLocal
    facts.faithful.sites facts.permitted running
  have h := (states m ⟨before, path⟩).state
  have hu := (states u ⟨append before early, rest⟩).state
  obtain ⟨r, hr, runs, clear⟩ := moving facts running hu (append before early) step late
  have origin : src.concerns <+: u.originOf src.concerns := by
    unfold Machine.originOf
    rw [hr]
    have pre := (hu.get hr).owner.under
    rw [foundId hr] at pre
    exact pre
  have diff : ¬ y <+: src.concerns := fun pre => outside (chain pre origin)
  obtain ⟨child, hc, member⟩ := h.taken _ _ key
  have inv := FrameStep.inv_reaches before (FrameStep.inv_start c)
  have alive : ∀ w, Reaches c env m w → Reaches c env w u → Active w y :=
    fun _ pre post => (same.split inv pre (append post rest)).2.active
      (FrameStep.inv_reaches pre inv) (append post rest) active
  obtain ⟨_, hc', ready⟩ := alive m (.refl _) early
  cases Option.some.inj (hc'.symm.trans hc)
  right
  rw [← foundId hc] at alive contexts diff ⊢
  exact currentFork facts running h hu before early rest hr runs clear
    (lookupSelf hc) ready member alive contexts diff

/-- On prefixes without a deciding return the original preservation
argument still applies, including for arbitrary code. -/
theorem ofPrefix (rows : RowsStayLocalIn c env last) (sites : SitesFaithfulIn c J V den env last)
    (choice : PermittedChoice J V env) (live : last.ended = none)
    (ordinary : ∀ m n t, Turn c env last m n t → t.mode = .run → t.pending = [] →
      Decides c env last m n t → Advance c env last m n t.id) :
    Preserves c env last := by
  rcases prefixCases rows sites choice live with steps | ⟨m, n, t, turn, mode, pending, decision, bad⟩
  · exact steps
  · exact False.elim (bad (ordinary m n t turn mode pending decision))

end Lineage

/-- At a historical birth the launch is recoverable even if the number
has since been reused. In that case exhibit the later start event. -/
theorem memberLineage_or_restart {C P Q : Type} [Code C P] {c : C} {env : Env} {last m : Machine P}
    {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : CellDomain}
    {y : StrandId} {k : MemberKey} {st : Strand P}
    (facts : MemberFacts c env J V den T last) (tests : Lineage.WaitReads c env last)
    (running : last.ended = none) (get : last.strand? y = some st)
    (live : st.completed = false) (birth : MemberStart c env last y k m) :
    MemberHistory c env m last y k st ∨
      ((∃ b : MemberSite P, b.Occurs c env last ∧ b.start = m ∧ b.Starts y k) ∧
        ∃ e ∈ stepEvents m last, e.kind = .start y) := by
  rcases Lineage.installation_history birth ⟨_, get, live⟩ with restart | ⟨same, _⟩
  · exact .inr ⟨Lineage.launchAtBirth facts running birth, restart⟩
  · exact .inl (same.history facts tests running get live birth)

end Kernel
