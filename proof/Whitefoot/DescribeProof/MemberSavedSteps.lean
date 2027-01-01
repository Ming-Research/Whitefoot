module

public import Whitefoot.DescribeProof.MemberSavedControl

/-!
# Saved references after a machine step

A pending step cannot follow preparation. A strand resuming after a wait
uses the saved continuation, whose reference list is empty. Only records
already present in the previous machine need a separate preservation proof.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks.Copies

open FrameStep Lineage StrandOrigins EndOf StepWalk ReadyArrivalsProof MemberInputs

variable {b : Started SiteCode} {ty : SourceTyping} {env : Env}
  {m n : Machine SourcePt} {s : StrandId} {x : Strand SourcePt} {e : List Effect}

theorem Carries.rest {t : Store} (h : Carries t x) : Clear x.frames.tail := by
  rcases h with c | ⟨_, _, _, _, fr, tail, _⟩
  · exact c.rest
  · rw [fr]
    exact tail

theorem Carries.waits {t : Store} (h : Carries t x) : x.mode.Settled EmptyRefs := by
  rcases h with c | ⟨mode, _⟩
  · exact c.waits
  · rw [mode]
    trivial

theorem Carries.raw {t : Store} {g : Frame SourcePt} {gs : List (Frame SourcePt)}
    (h : Carries t x) (run : x.mode = .run) (fr : x.frames = g :: gs) :
    SavedRefs t (homeIn g.point.inside g.act) ((bundle g.point).getD []) := by
  rcases h with c | ⟨_, _, _, _, head, _, values⟩
  · have nil := c.running run g (by rw [fr]; exact List.mem_cons_self)
    unfold EmptyRefs at nil
    rw [nil]
    exact fun _ mem => by cases mem
  · cases (List.cons.inj (fr.symm.trans head)).1
    exact values

theorem Carries.saved {t : Store} {g : Frame SourcePt} {gs : List (Frame SourcePt)}
    (h : Carries t x) (run : x.mode = .run) (fr : x.frames = g :: gs) :
    SavedRefs t (homeIn g.point.inside g.act) g.point.refs :=
  fun z hz => h.raw run fr z (bundle_filtered g.point hz)

private theorem pending {p : Pending} (good : Clean x) (h : pendingStep m x p = .next n e) :
    Leaves m.strands n := by
  cases p <;> simp only [pendingStep] at h <;> split at h
  all_goals first
    | (cases h; done)
    | (cases h; refine put ?_ ⟨good.waits, good.rest, good.running⟩)
  all_goals first
    | exact release_strands (by assumption)
    | exact endOfLife_strands (by assumption)
    | exact Machine.emit_strands _ _ _

private theorem resume {q : SourcePt} (mode : x.mode = .run) (tail : Clear x.frames.tail)
    (next : EmptyRefs q) : Clean (x.goto q) := by
  unfold Strand.goto
  split
  · rename_i fr
    rw [fr] at tail
    exact running mode (above next tail)
  · rename_i fr
    apply running mode
    rw [fr]
    exact empty

def All (m : Machine SourcePt) := ∀ x ∈ m.strands, Carries m.store x

private theorem strand (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (settle : RowsSettle b b.code.Good) (reach : Reaches b env (Machine.start b) m)
    (here : Located b.code m) (old : All m) (none_ : NoneTaken n)
    (h : stepStrand b env m s = .next n e) : Leaves m.strands n := by
  obtain ⟨hend, ⟨st, look, live⟩, room⟩ := stepStrand_next_shape h
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some look
  have px := old st mem
  simp only [stepStrand, hend, look, live, room, Bool.false_eq_true, ↓reduceIte] at h
  cases hp : st.pending with
  | cons p ps =>
    rw [hp] at h
    dsimp only at h
    rcases px with good | ⟨_, nil, _⟩
    · refine pending ?_ h
      exact ⟨good.waits, good.rest, good.running⟩
    · rw [nil] at hp
      cases hp
  | nil =>
    rw [hp] at h
    have mode := px.waits
    have tail := px.rest
    cases hm : st.mode with
    | run =>
      rw [hm] at h
      dsimp only at h
      unfold rowStep at h
      split at h
      · cases h
      · rename_i f fs frames
        have fr : st.frames = f :: fs := frames
        rw [fr] at tail
        have good := (SourceStops.settled settle reach st mem).1 f
          (by rw [fr]; exact List.mem_cons_self)
        split at h
        · cases h
        · rename_i t evs ctl row
          have values := saves (b := b) accepts texts once good (here.straight st mem) row
          obtain ⟨_, _, h⟩ := Machine.stamped h
          have left := control (code := b.code) h rfl fr rfl tail (by
            rw [ReplaySteps.stamped_store]
            exact values) none_
          rw [ReplaySteps.stamped_strands] at left
          exact left
    | joining ids cells next =>
      rw [hm] at h mode
      dsimp only at h
      split at h
      · cases h
      · split at h
        · rename_i reduced
          split at h
          · rename_i joined
            cases h
            refine put ?_ (resume rfl tail mode)
            exact (Machine.emit_strands _ _ _).trans ((OwnStep.joinResults_strands _ joined).trans
              ((OwnStep.reduceCells_strands _ reduced).trans (Machine.emit_strands _ _ _)))
          · cases h
        · cases h
    | host k dest writes next produced =>
      rw [hm] at h mode
      dsimp only at h
      split at h
      · cases h
      · split at h
        · rename_i wrote
          cases h
          exact put ((lifecycleWrite_strands wrote).trans (Machine.emit_strands _ _ _)) (resume rfl tail mode)
        · cases h
    | atomic o a seen next =>
      rw [hm] at h mode
      dsimp only at h
      simp only [atomicStep] at h
      split at h
      · split at h
        · cases h
          exact put (Machine.emit_strands _ _ _) ⟨mode, tail, by intro bad; cases bad⟩
        · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
            exact put (Machine.emit_strands _ _ _) (resume rfl tail mode.2)
          · split at h
            · cases h
              exact put rfl ⟨mode, tail, by intro bad; cases bad⟩
            · cases h

theorem changed {src : StepSource} (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (settle : RowsSettle b b.code.Good) (reach : Reaches b env (Machine.start b) m)
    (here : Located b.code m) (old : All m) (none_ : NoneTaken n) (live : n.ended = none)
    (step : stepAt b env m src = some n) : Leaves m.strands n := by
  cases src with
  | strand s =>
    have taken : stepBy b env m s = some n := step
    obtain ⟨u, eff, raw⟩ := stepBy_next taken
    rw [ReplaySteps.commitOf taken raw] at none_ ⊢
    exact strand (n := u) accepts texts once settle reach here old none_ raw
  | host s =>
    obtain ⟨st, k, dest, writes, next, u, _, seen, _, mode, made, rfl⟩ := Strands.stepAt_host step
    have px := old st (List.mem_of_find?_eq_some seen)
    have wait := px.waits
    rw [mode] at wait
    exact put (m := u) (x := {st with mode := .host k dest writes next (some (env.inputs.hostOutcome st.origin k))})
      (Strands.produce_strands made) ⟨wait, px.rest, by intro bad; cases bad⟩
  | terminate =>
    have ended := terminate_ended step
    rw [live] at ended
    cases ended

#print axioms changed

end Kernel.DescribeProof.MemberStacks.Copies
