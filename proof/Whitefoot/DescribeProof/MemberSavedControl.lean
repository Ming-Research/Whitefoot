module

public import Whitefoot.DescribeProof.MemberSavedRows

/-!
# Saved references after a control

Below the current frame every return address has empty references.
For a waiting strand the continuation replaces the top point on resumption.
Only a running strand with no pending work can need the store comparison.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks.Copies

open FrameStep Lineage StrandOrigins EndOf StepWalk ReadyArrivalsProof MemberInputs

def Clear (fs : List (Frame SourcePt)) := ∀ f ∈ fs, EmptyRefs f.point

structure Clean (x : Strand SourcePt) : Prop where
  waits : x.mode.Settled EmptyRefs
  rest : Clear x.frames.tail
  running : x.mode = .run → Clear x.frames

def Carries (t : Store) (x : Strand SourcePt) : Prop :=
  Clean x ∨ x.mode = .run ∧ x.pending = [] ∧ ∃ f fs, x.frames = f :: fs ∧ Clear fs ∧
    SavedRefs t (homeIn f.point.inside f.act) ((bundle f.point).getD [])

def Leaves (xs : List (Strand SourcePt)) (n : Machine SourcePt) : Prop :=
  ∀ y ∈ n.strands, y ∈ xs ∨ Carries n.store y

variable {m n : Machine SourcePt} {x : Strand SourcePt} {f : Frame SourcePt}
  {fs : List (Frame SourcePt)} {xs : List (Strand SourcePt)}
  {env : Env} {accs : List Access} {eff e : List Effect} {ctl : Control SourcePt}

theorem empty : Clear [] := fun _ h => by cases h

theorem above (h : EmptyRefs f.point) (rest : Clear fs) : Clear (f :: fs) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | mem
  · exact h
  · exact rest g mem

theorem running (run : x.mode = .run) (clear : Clear x.frames) : Clean x :=
  ⟨by rw [run]; trivial, fun g hg => clear g (List.mem_of_mem_tail hg), fun _ => clear⟩

theorem put (same : m.strands = xs) (h : Clean x) : Leaves xs (m.setStrand x) := by
  intro y hy
  rcases FrameStep.setStrand_mem hy with rfl | old
  · exact .inr (.inl h)
  · exact .inl (same ▸ old)

theorem unchanged (same : n.strands = xs) : Leaves xs n :=
  fun _ mem => .inl (same ▸ mem)

private theorem orderedClear (o : StrandId) (site : Nat) :
    ∀ (ms : List (SourcePt × List (String × Held))) (a : Machine SourcePt) (i : Nat),
      (∀ z ∈ ms, EmptyRefs z.1) → Clear (inOrderMembers a o site i ms).2
  | [], _, _, _ => empty
  | (_, _) :: ms, a, i, good => by
    rw [inOrderMembers_cons]
    exact above (good _ List.mem_cons_self)
      (orderedClear o site ms _ (i+1) (fun z hz => good z (List.mem_cons_of_mem _ hz)))

private theorem launched {ms : List (SourcePt × List (String × Held))} {cells : List Cell} {q : SourcePt}
    (step : applyControl env m x f fs (.overlap ms cells q) accs eff = .next n e)
    (run : x.mode = .run) (head : x.frames = f :: fs) (rest : Clear fs)
    (good : ∀ z ∈ ms, EmptyRefs z.1) (next : EmptyRefs q) (none_ : NoneTaken n) :
    Leaves m.strands n := by
  simp only [applyControl] at step
  split at step
  · cases ms with
    | nil =>
      cases step
      refine put rfl ⟨next, ?_, by intro h; cases h⟩
      change Clear x.frames.tail
      rw [head]
      exact rest
    | cons z zs =>
      cases step
      obtain ⟨w, hw, taken⟩ := startMembers_taken x.id f.origin (m.counts f.origin).sites cells x.reach
        (es := z :: zs) (List.cons_ne_nil _ _)
        (m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) 0
      have no := none_ w hw
      rw [taken] at no
      cases no
  · cases step
    refine put ?_ (running run ?_)
    · rw [Machine.noteLaunch_strands, Machine.emit_strands, OwnStep.inOrderMembers_strands]
      rfl
    intro g hg
    rcases List.mem_append.mp hg with mem | mem
    · exact orderedClear _ _ ms _ _ good g mem
    · exact above (f := {f with point := q}) next rest g mem

private theorem dropStrands (m : Machine SourcePt) (s : StrandId) (ks : List EvKind) (act : ActId) :
    ((m.emit s ks).dropActivation act).strands = m.strands := Machine.emit_strands m s ks

theorem control {code : SiteCode} (step : applyControl env m x f fs ctl accs eff = .next n e)
    (run : x.mode = .run) (head : x.frames = f :: fs) (pend : x.pending = []) (rest : Clear fs)
    (saved : Saves code m.store f.act ctl) (none_ : NoneTaken n) : Leaves m.strands n := by
  rcases saved with good | ⟨q, rfl, _, values⟩
  case inr =>
    simp only [applyControl] at step
    cases step
    intro y hy
    rcases FrameStep.setStrand_mem hy with rfl | old
    · exact .inr (.inr ⟨run, pend, _, _, rfl, rest, values⟩)
    · exact .inl old
  cases ctl with
  | overlap => exact launched step run head rest good.1 good.2 none_
  | close | input => exact good.elim
  | start =>
    simp only [applyControl] at step
    cases step
    intro y hy
    rcases FrameStep.setStrand_mem hy with rfl | mem
    · exact .inr (.inl (running run (above good.2 rest)))
    rw [Machine.emit_strands] at mem
    rcases List.mem_append.mp (show y ∈ m.strands ++ [_] from mem) with old | new
    · exact .inl old
    obtain rfl := List.mem_singleton.mp new
    exact .inr (.inl (running rfl (above good.1 empty)))
  | ret =>
    cases fs <;> simp only [applyControl] at step
    all_goals repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step; exact unchanged (Machine.emit_strands _ _ _))
      | (cases step; exact put (lifecycleWrite_strands (by assumption)) (running run empty))
      | (cases step; exact put ((writePairs_strands (by assumption)).trans (dropStrands _ _ _ _)) (running run rest))
      | (cases step; exact put (Machine.lastReturn_strands _ _ _) (running run empty))
  | call =>
    simp only [applyControl] at step
    cases step
    exact put ((OwnStep.setCounts_strands _ _ _).trans (Machine.emit_strands _ _ _))
      (running run (above good.1 (above good.2 rest)))
  | tail =>
    simp only [applyControl] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step; exact put ((OwnStep.setCounts_strands _ _ _).trans (Machine.emit_strands _ _ _))
          (running run (above good rest)))
  | join | joinOne =>
    simp only [applyControl] at step
    repeat' split at step
    all_goals first | (cases step; done) | (cases step; exact put rfl ⟨good, rest, by intro h; cases h⟩)
  | atomicBegin =>
    simp only [applyControl] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step
         refine put (OwnStep.begins_strands (by assumption)) ⟨good, ?_, by intro h; cases h⟩
         change Clear x.frames.tail
         rw [head]
         exact rest)
  | host =>
    simp only [applyControl] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step; exact put ((Machine.emit_strands _ _ _).trans rfl) ⟨good, rest, by intro h; cases h⟩)
      | (rename_i _ _ wrote _ _ stored; cases step; exact put ((lifecycleWrite_strands stored).trans
          ((writePairs_strands wrote).trans ((Machine.emit_strands _ _ _).trans rfl)))
          (running run (above good rest)))
  | endExecution =>
    simp only [applyControl] at step
    split at step
    · cases step
    · cases step
      exact unchanged ((OwnStep.setCounts_strands _ _ _).trans (Machine.emit_strands _ _ _))
  | goto | create | share | scopeExit | atomicEnd =>
    simp only [applyControl] at step
    repeat' split at step
    all_goals first
      | (cases step; done)
      | (cases step; refine put ?_ (running run (above good rest)))
    all_goals first
      | rfl
      | exact (OwnStep.setCounts_strands _ _ _).trans (create_strands (by assumption))
      | exact OwnStep.share_strands (by assumption)
      | exact OwnStep.complete_strands _ (by assumption)
      | exact Machine.emit_strands _ _ _

#print axioms control

end Kernel.DescribeProof.MemberStacks.Copies
