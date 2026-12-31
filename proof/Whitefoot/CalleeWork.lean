module

public import Whitefoot.CalleeTrail

/-! # Which row queued a release or entered a wait -/

@[expose] public section


namespace Kernel.CalleeRows

open FrameStep CallProof

variable {c : Started SiteCode} {E : Env → Prop} {s y : StrandId} {a : ActId}
  {x X : Strand SourcePt} {v : Option Kernel.Begun}

theorem Issued.headAt (i : Issued c E y a s v X) :
    rowFrame? i.before (.strand s) = some i.head := by
  simp [rowFrame?, i.look, i.ran.owes, i.ran.mode, i.ran.frames]

theorem Issued.recorded (i : Issued c E y a s v X)
    (own : i.before.rowOf y s a i.head = true) :
    v = some ⟨i.head.point, i.before, s⟩ := by
  have hit : i.before.beginning? y a s = some ⟨i.head.point, i.before, s⟩ :=
    beginning_iff.mpr ⟨_, i.headAt, own, rfl⟩
  refine i.updated.trans ?_
  rw [hit]
  rfl

theorem Issued.self (i : Issued c E y a s v X)
    (owner : i.head.act = a) (inside : y <+: i.head.origin) :
    v = some ⟨i.head.point, i.before, s⟩ := by
  apply i.recorded
  have pre := List.isPrefixOf_iff_prefix.mpr inside
  simp [Machine.rowOf, Machine.memberLine, Machine.frameLine, i.look, i.ran.frames,
    pre, owner]

theorem Issued.fresh (i : Issued c E y a s v X) (new : ¬ Allocated i.before a) : v = none :=
  Classical.byContradiction fun h => new (i.numbered h)

/-- Each intervening local turn is an actual step on the same strand.
There is no row turn between the issue and the outstanding operation. -/
inductive Outstanding (c : Started SiteCode) (E : Env → Prop) (s : StrandId)
    (first : Strand SourcePt) : Strand SourcePt → Prop where
  | issued : Busy first → Outstanding c E s first first
  | later {x X : Strand SourcePt} (prev : Outstanding c E s first x)
      (turn : LateTurn x X) (continues : Continuing x X) (busy : Busy X)
      (queued : x.pending ≠ [] → ∀ o hd seen q, X.mode = .atomic o hd seen q → X.mode = x.mode)
      (link : ∃ env m n src, E env ∧ stepAt c env m src = some n ∧
        m.strand? s = some x ∧ n.strand? s = some X) : Outstanding c E s first X

theorem Trail.busy (history : Trail c E y a s x v) (busy : Busy x) :
    ∃ X, Nonempty (Issued c E y a s v X) ∧ Outstanding c E s X x := by
  induction history with
  | seed mode empty _ => exact (busy.elim (· empty) (· mode)).elim
  | row _ i _ _ _ => exact ⟨_, ⟨i⟩, .issued busy⟩
  | late _ turn cont queued link ih =>
    obtain ⟨_, issued, prev⟩ := ih (cont.imp_right And.left)
    exact ⟨_, issued, .later prev turn cont busy queued link⟩
  | unchanged _ idle _ _ => exact (idle busy).elim

theorem Outstanding.joining (path : Outstanding c E s X x) {ids cells q}
    (wait : x.mode = .joining ids cells q) :
    X.mode = .joining ids cells q ∧ x.frames = X.frames := by
  induction path with
  | issued _ => exact ⟨wait, rfl⟩
  | later _ turn _ _ _ _ ih =>
    obtain ⟨old, frames⟩ := turn.joins _ _ _ wait
    obtain ⟨mode, eq⟩ := ih old
    exact ⟨mode, frames.trans eq⟩

theorem Outstanding.host (path : Outstanding c E s X x) {k d ws q r}
    (wait : x.mode = .host k d ws q r) :
    (∃ r', X.mode = .host k d ws q r') ∧ x.frames = X.frames := by
  induction path generalizing r with
  | issued _ => exact ⟨⟨_, wait⟩, rfl⟩
  | later _ turn _ _ _ _ ih =>
    obtain ⟨⟨_, old⟩, frames⟩ := turn.hosts _ _ _ _ _ wait
    obtain ⟨mode, eq⟩ := ih old
    exact ⟨mode, frames.trans eq⟩

theorem Outstanding.atomic (path : Outstanding c E s X x) {o hd seen q}
    (wait : x.mode = .atomic o hd seen q) : ∃ prior, X.mode = .atomic o hd prior q := by
  induction path generalizing seen with
  | issued _ => exact ⟨_, wait⟩
  | later _ _ cont _ queued _ ih =>
    rcases cont with pending | ⟨_, _, atomic⟩
    · exact ih ((queued pending _ _ _ _ wait).symm.trans wait)
    · obtain ⟨_, old⟩ := atomic _ _ _ _ wait
      exact ih old

/-- While draining a queue the actor need not be the new head. Retain
the drop ordering so each next turn preserves the retiring actor. -/
theorem Outstanding.pending (path : Outstanding c E s X x)
    (i : Issued c E y a s v X) (owed : x.pending ≠ []) :
    X.pending ≠ [] ∧ x.actor = some i.head.act ∧
    x.frames.map (·.act) = X.frames.map (·.act) ∧
    ∀ pre d post, x.pending = pre ++ .drop d :: post → post = [] := by
  induction path with
  | issued _ => exact ⟨owed, i.turn.actor owed, rfl, i.turn.drops⟩
  | later _ turn cont _ _ _ ih =>
    obtain ⟨start, actor, frames, drops⟩ := ih (cont.resolve_right fun h => owed h.2.1)
    refine ⟨start, ((turn.actor drops).resolve_left owed).trans actor, ?_, turn.drops drops⟩
    refine Eq.trans ?_ frames
    rcases turn.frames with eq | ⟨_, _, _, before, after⟩
    · rw [eq]
    · rw [before, after]; rfl

#print axioms Trail.busy
#print axioms Outstanding.pending
#print axioms Outstanding.joining
#print axioms Outstanding.host
#print axioms Outstanding.atomic

end Kernel.CalleeRows
