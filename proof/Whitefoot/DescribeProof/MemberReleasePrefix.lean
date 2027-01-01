module

public import Whitefoot.DescribeProof.MemberReleaseRows
public import Whitefoot.OwnProofs.ExitHoldPend

/-!
# From a row's releases to execution of its pending queue

Keep the owning frame or the later drop through each intervening step.
An atomic completion can add ends of life, whose own releases are on
objects. A strand born during a step starts with no pending work.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open FrameReach ReadyArrivalsProof SourceJoins RowReasons RowsAlong StepWalk

variable {b : Started SiteCode} {env : Env} {ty : SourceTyping}
  {m u : Machine SourcePt} {x y : Strand SourcePt} {f : Frame SourcePt}
  {fs : Frames} {ctl : Control SourcePt} {e eff : List Effect} {accs : List Access}

theorem Owes.nil : Owes fs [] := by
  intro p w rest sub
  cases sub.subset List.mem_cons_self

private theorem emittedEnd (m : Machine SourcePt) (id : StrandId) (ks : List EvKind) :
    (m.emit id ks).ended = m.ended := by unfold Machine.emit; split <;> rfl

private theorem controlQueue (h : applyControl env m x f fs ctl accs eff = .next u e)
    (empty : x.pending = []) (plain : x.reach.redirect = []) (slots : ReleaseSlots f.act ctl)
    (noClose : ∀ p q r, ctl ≠ .close p q r)
    (live : u.ended = none) (found : u.strand? x.id = some y) : Owes y.frames y.pending := by
  cases ctl with
  | close => exact absurd rfl (noClose _ _ _)
  | scopeExit ends rel q =>
    simp only [applyControl] at h
    split at h
    · cases h
      rw [ChildEvents.strand?_setStrand rfl found]
      simp only [empty, List.nil_append]
      exact Owes.scope (x := x) (f := {f with point := q}) (rel := rel) plain slots
    · cases h
  | tail entry args rel =>
    simp only [applyControl] at h
    split at h
    · cases h
    split at h
    · cases h
    cases h
    rw [ChildEvents.strand?_setStrand rfl found]
    simp only [empty, List.nil_append]
    exact Owes.retiring (x := x) (a := f.act) (rel := rel) plain slots
  | atomicEnd =>
    simp only [applyControl] at h
    split at h
    · rename_i done_
      cases h
      rw [ChildEvents.strand?_setStrand rfl found]
      apply Owes.prepend
      · rw [empty]
        exact Owes.nil
      intro p w mem
      obtain ⟨_, _, eq⟩ := Hold.completeStatement_pend _ _ _ _ done_ _ mem
      cases eq
    · cases h
  | endExecution =>
    simp only [applyControl] at h
    split at h
    · cases h
    cases h
    unfold Machine.setCounts at live
    simp only [emittedEnd] at live
    cases live
  | ret =>
    cases fs <;> simp only [applyControl] at h
    all_goals repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; rw [emittedEnd] at live; cases live)
      | (cases h; rw [ChildEvents.strand?_setStrand rfl found]; exact Owes.discard _)
      | (cases h; rw [ChildEvents.strand?_setStrand rfl found]; change Owes _ x.pending; rw [empty]; exact Owes.nil)
  | _ =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; rw [ChildEvents.strand?_setStrand rfl found]; change Owes _ x.pending; rw [empty]; exact Owes.nil)

def Queued (m : Machine SourcePt) := ∀ x ∈ m.strands, Owes x.frames x.pending

private theorem strandQueue {s : StrandId}
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (rd : ReaderFollows b.code.base.params) (settle : RowsSettle b b.code.Good)
    (reach : Reaches b env (Machine.start b) m) (here : Located b.code m)
    (old : Queued m) (h : stepStrand b env m s = .next u e)
    (live : u.ended = none) (found : u.strand? s = some y) : Owes y.frames y.pending := by
  obtain ⟨hend, ⟨st, look, active⟩, room⟩ := stepStrand_next_shape h
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some look
  rw [← found_id look] at found
  simp only [stepStrand, hend, look, active, room, Bool.false_eq_true, ↓reduceIte] at h
  cases hp : st.pending with
  | cons p ps =>
    rw [hp] at h
    dsimp only at h
    refine Owes.pending ?_ h found
    have owe := old st mem
    rw [hp] at owe
    exact owe
  | nil =>
    rw [hp] at h
    cases hm : st.mode with
    | run =>
      rw [hm] at h
      dsimp only at h
      unfold rowStep at h
      split at h
      · cases h
      · rename_i g gs frames
        have fr : st.frames = g :: gs := frames
        have good := (SourceStops.settled settle reach st mem).1 g
          (by rw [fr]; exact List.mem_cons_self)
        split at h
        · cases h
        · rename_i t evs control row
          obtain ⟨_, _, h⟩ := Machine.stamped h
          refine controlQueue h rfl (here.straight st mem)
            (releaseSlots (b := b) accepts texts once rd good row) ?_ live found
          rintro p q r rfl
          rcases saves (b := b) accepts texts once good (here.straight st mem) row with bad | ⟨_, eq, _⟩
          · exact bad
          · cases eq
    | joining | host | atomic =>
      simp only [hm, atomicStep] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; rw [ChildEvents.strand?_setStrand (goto_id _ _) found, goto_pending]; exact Owes.nil)
        | (cases h; rw [ChildEvents.strand?_setStrand rfl found]; exact Owes.nil)

theorem Queued.step {src : StepSource} (old : Queued m)
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (rd : ReaderFollows b.code.base.params) (settle : RowsSettle b b.code.Good)
    (reach : Reaches b env (Machine.start b) m) (here : Located b.code m)
    (step : stepAt b env m src = some u) (live : u.ended = none) : Queued u := by
  intro y hy
  rcases taken here.inv.inv here.inv.nd here.inv.org step with ⟨eq, _⟩ | ⟨x, X, new, gone, B, get, moved, _⟩
  · exact old y (eq ▸ hy)
  rcases moved.strands y hy with eq | ⟨mem, _⟩ | born
  · subst X
    have found := strand?_of_nodup (struct_reaches (reach.tail step)).nd hy
    rw [moved.id, Lineage.foundId get] at found
    cases src with
    | terminate =>
      have ended := terminate_ended step
      rw [live] at ended
      cases ended
    | strand s =>
      have turn : stepBy b env m s = some u := step
      obtain ⟨z, eff, raw⟩ := stepBy_next turn
      rw [ReplaySteps.commitOf turn raw] at live found
      exact strandQueue accepts texts once rd settle reach here old raw live found
    | host s =>
      obtain ⟨st, k, dest, writes, next, z, _, seen, _, mode, made, rfl⟩ := Strands.stepAt_host step
      change (z.setStrand {st with mode := .host k dest writes next (some (env.inputs.hostOutcome st.origin k))}).strand? s = some y at found
      rw [ChildEvents.strand?_setStrand
        (st := {st with mode := .host k dest writes next (some (env.inputs.hostOutcome st.origin k))})
        (show st.id = s from found_id seen) found]
      exact old st (List.mem_of_find?_eq_some seen)
  · exact old y mem
  · rw [(Struct.moved_born moved y born).pending]
    exact Owes.nil

theorem queued (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (rd : ReaderFollows b.code.base.params)
    (reach : Reaches b env (Machine.start b) m) (none_ : NoneTaken m) (live : m.ended = none) :
    Queued m := by
  have settle := siteCode_rowsSettle (c := b) accepts formed (sitesFollow_of_formed formed) texts once
  suffices ∀ {a z : Machine SourcePt}, Reaches b env a z → Reaches b env (Machine.start b) a →
      NoneTaken z → z.ended = none → Queued a → Queued z by
    apply this reach (.refl _) none_ live
    intro st mem
    cases List.mem_singleton.mp mem
    exact Owes.nil
  intro a z path
  induction path with
  | refl => exact fun _ _ _ old => old
  | step a t z src step rest ih =>
    intro ra ordered alive old
    have here := located accepts formed texts once ra (ordered.before ra (.step _ _ _ src step rest))
    refine ih (ra.tail step) ordered alive (old.step accepts texts once rd settle ra here step ?_)
    cases rest with
    | refl => exact alive
    | step _ _ _ _ took _ => exact running_of_stepAt took

theorem releaseAt (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (formed : SitesFormed b.code) (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (rd : ReaderFollows b.code.base.params)
    (reach : Reaches b env (Machine.start b) m) (none_ : NoneTaken m) (live : m.ended = none)
    (mem : x ∈ m.strands) {p : Place} {walk : Owned → List ObjId} {ps : List Pending}
    (head : x.pending = .release p walk :: ps) :
    Kernel.release walk m.asSource x.id (p.renamed (viewNames m.running)) =
      (Kernel.release walk m x.id p).map fun z =>
        (z.1.named (viewNames m.running) (m.readEvent m.historyMembers), z.2) :=
  (located accepts formed texts once reach none_).queuedRelease mem
    (queued accepts formed texts once rd reach none_ live x mem) head

#print axioms releaseAt

end Kernel.DescribeProof.MemberStacks
