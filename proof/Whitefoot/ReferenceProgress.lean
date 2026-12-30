import Whitefoot.ReferenceHistory
import Whitefoot.ConcurrencyProof.WaitOrigins

/-! # Reference records between launches

The executing frame may leave the stack when it owes no delivery.
A writer instead stays on its strand or hands back its results.
-/

namespace Kernel.RefersAsListed

open ReferenceDelivery

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {ctl : Control SourcePt}

/-- Without a debt this row cannot discharge any pending name, even
if its control pops the frame. -/
theorem freeStep (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (free : L.owed f.act = none)
    (moves : StandingFrames.LeadsAt (ListedFrame c env n (L.step c.code m (.strand t.id) n)) f
      (m.counts f.origin) m.store.acts (n.members.drop m.members.length) ctl) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  have frame : rowFrame? m (.strand t.id) = some f := by
    simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
  refine listed.rowStep past (src := .strand t.id) step live ?_ ?_
  · intro active atRow y hy g hg alive other
    cases Option.some.inj (frame.symm.trans atRow)
    refine (listed y hy g hg).standing (src := .strand t.id) step live ?_ ?_ ?_
    · intro name apart
      exact keepsBeside (c := c) alive (by
        intro z eq
        cases Option.some.inj (frame.symm.trans eq)
        exact other) apart
    · rintro _ _ _ _ _ _ ⟨z, _, _, eq, _, _, _, _, due, _⟩
      cases Option.some.inj (frame.symm.trans eq)
      rw [free] at due
      cases due
    · intro name writer d u input pending _ _ z eq same
      cases Option.some.inj (frame.symm.trans eq)
      have due := pending.facts.2.2.1
      rw [← same, free] at due
      cases due
  · intro st g rest out events control which actual _
    have id : t.id = st.id := by injection which
    have lookup := actual.lookup
    rw [← id] at lookup
    have eq := Option.some.inj (run.lookup.symm.trans lookup)
    subst st
    obtain ⟨rfl, rfl⟩ := List.cons.inj (run.frames.symm.trans actual.frames)
    cases run.row.symm.trans actual.row
    exact moves

/-- No restriction on the control of an ordinary outer row is needed. -/
theorem outerStep (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (outer : f.point.inside = none)
    (free : L.owed f.act = none) (rows : c.code.hasRunRows = true)
    (texts : OwedRows.TargetEntries c.code.base.params c.code.base.source) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  refine listed.freeStep past run step live free
    (listed.ordinaryMoves past run live away ?_ (SiteCode.hasRunRows.rows rows) texts ?_)
  · intro v role
    simp [SourcePt.inside, role] at outer
  · intro _ _ _ _ unused
    obtain ⟨_, _, _, _, inside, _⟩ := unused
    rw [outer] at inside
    cases inside

/-- A member with no outstanding output can finish without any
assumption on the values in its store. -/
theorem freeReturn {v : MemberAt} (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (member : c.code.hasMember v = true) (last : f.point.phase = memberReturnPhase)
    (free : L.owed f.act = none) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  simp only [SiteCode.rowAt, away, role, member, last, beq_self_eq_true, ↓reduceIte] at row
  have ret := own_execRow_finishes t.reach
    (v.handBack_finishes f.act (Q := fun k => k = .ret []) rfl) row
  apply listed.freeStep past run step live free
  rw [ret]
  trivial

/-- Local member steps, including the leave phase of a nested run,
use the actual row to supply the unmodified destination. -/
theorem localMember {v : MemberAt} {fn : SourceFn}
    (listed : RefersAsListed c env m L) (past : Followed c env m L)
    (run : Launch.Running c env m t f fs store evs ctl)
    (step : stepBy c env m t.id = some n) (live : n.ended = none)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (member : c.code.hasMember v = true) (ordinary : f.point.phase ≠ memberReturnPhase)
    (rows : c.code.hasRunRows = true)
    (texts : OwedRows.TargetEntries c.code.base.params c.code.base.source)
    (known : c.code.base.source.fn? f.point.fn = some fn)
    (goes : (∃ p, ctl = .goto p) ∨ ∃ ends rel p, ctl = .scopeExit ends rel p) :
    RefersAsListed c env n (L.step c.code m (.strand t.id) n) := by
  obtain ⟨q, transfer, plain, edge⟩ :=
    memberRowEdge rows texts known run away role member ordinary goes
  exact listed.memberNext past run step live away role ordinary transfer plain edge

#print axioms freeStep
#print axioms outerStep
#print axioms freeReturn
#print axioms localMember

end Kernel.RefersAsListed

namespace Kernel

/-- Every member origin has at least one component, including when its
frame shares the launching strand. -/
theorem Followed.noRootMember {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
    (past : Followed c env m L) (k : MemberKey) : ([], k) ∉ m.members := by
  induction past with
  | start => intro mem; cases mem
  | step _ step ih =>
    intro mem
    obtain ⟨_, _, _, _, _, _, _, _, _, origin, _⟩ := WaitOrigins.fresh step mem ih
    simp at origin

private theorem noRootLookup : ∀ {born : List (StrandId × MemberKey)},
    (∀ k, ([], k) ∉ born) → born.lookup [] = none
  | [], _ => rfl
  | (a, k) :: rest, absent => by
    rw [List.lookup_cons]
    split
    · rename_i eq
      have same : [] = a := eq_of_beq eq
      subst a
      exact (absent k List.mem_cons_self).elim
    · exact noRootLookup (fun key mem => absent key (List.mem_cons_of_mem _ mem))

/-- Only a first activation of a non-root origin can owe an output.
This follows from allocation, independently of the return point. -/
theorem Followed.freeActivation {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
    (past : Followed c env m L) {a : ActId} (other : a.1 = [] ∨ a.2 ≠ 0) : L.owed a = none := by
  induction past with
  | start => rfl
  | @step m n L src before step ih =>
    have free : ∀ f, c.code.delivery f (n.members.drop m.members.length) a = none := by
      intro f
      have absent := Followed.noRootMember (Followed.step before step)
      rcases other with root | later
      · have missing : (n.members.drop m.members.length).lookup [] = none :=
          noRootLookup (fun k mem => absent k (List.mem_of_mem_drop mem))
        simp [SiteCode.delivery, root, missing]
      · simp [SiteCode.delivery, later]
    unfold Ledger.step Ledger.stepIn
    split
    · split
      · exact ih
      · split
        · simp [ih]
        · dsimp only
          rw [free]
          split
          · unfold Ledger.row
            split
            · split <;> exact ih
            · split
              · split
                · split
                  · simp [Ledger.deliver, ih]
                  · exact ih
                · exact ih
              · exact ih
          · rfl
    · exact ih

#print axioms Followed.freeActivation

end Kernel
