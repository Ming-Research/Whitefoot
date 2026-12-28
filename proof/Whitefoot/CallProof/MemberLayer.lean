import Whitefoot.CallProof.MemberRoots

/-! # Reading one call layer of a mixed launch [PAR-1, EFF-2] -/

namespace Kernel.CallProof

open Joins RowComparison StrandLocal

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {ms : Nat → Machine SourcePt} {p t n j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y s : StrandId} {k : MemberKey} {a : Access} {x : ActId}

/-- Local data for the initial call and its descendants. A launch may
also have assignment members. No condition here is imposed on them. -/
structure CallFrameFacts (prog : Prog T K) (c : Started SiteCode) (env : Env)
    (r : Realization T SourcePt) (view : LaunchReading SourcePt Q T)
    (ms : Nat → Machine SourcePt) (p j t n : Nat) (g : Frame SourcePt) (y : StrandId)
    (index : Nat) (s : StrandId) (x : ActId) (a : Access) : Prop where
  calls : CallNodes prog c env r ms p y
  frames : FrameContributions prog c env r view ms p j g y index
  keeps : ∀ u, u ≤ t → ∀ act, BegunFrom c env ms p (y, 0) act → InUse c env ms u act →
    ActivationKeepsArguments c env prog r ms u act
  readings : ∀ q u s' z fr fn i f b, j < q → q ≤ u → u ≤ t → RunningFrame c env (ms q) s' z fr →
    fr.act = (y, 0) → AtNode prog r fr.point fn i f b →
    NodeReadings prog r view ms j q u g fr index fn i b (if q = u then a.writes else false) a.place
  join : JoinReduces (ms t) s a.place → x ≠ (y, 0)
  summary : ∀ z fr fn i f b, RunningFrame c env (ms t) s z fr → fr.act = (y, 0) →
    AtNode prog r fr.point fn i f b → SummaryOperand prog c r (ms t) z fr fn i b n a

/-- Intermediate obligations for an external mutable access at one
call layer. The same access can be private to an enclosing iteration. -/
def CallLocal (prog : Prog T K) (c : Started SiteCode) (env : Env)
    (r : Realization T SourcePt) (view : LaunchReading SourcePt Q T)
    (ms : Nat → Machine SourcePt) (p : Nat) : Prop :=
  ∀ t n s x a, t < p → MadeAt ms t n s x a → ¬ OwnRelease (ms t) s a →
    EarlierWrites prog c r env ms p t n (Layers c env view ms p) →
    a.place.root.immutableB = false →
    ∀ j st g members cells next y k, ∀ L : MemberLaunch c env ms p j st g members cells next y k,
      j < t → ¬ Race (ms j).trace → y <+: s → SourceMember c.code g members k.index L.index true →
      FreshIn ms j t n y a → OuterReads c env view ms p t y a → ¬ OwnRoot y a.place.root →
      ¬ CopyRoot a.place.root ∧
      (∀ o, a.place.root = .state o → ¬ OpenedUnder c env r ms p (y, 0) t o) ∧
      CallFrameFacts prog c env r view ms p j t n g y k.index s x a

/-- A mutable holder read can be reconstructed without tracing any
frozen handle. A reference to a state that the starter opened must
still be passed, as distinct from a state opened below this member. -/
theorem MemberInputs.mutable_step (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberEndpoint c env J view (ms p))
    (tails : FirstFrameTailsIn c (viewsAt c view.views (ms p)) env (ms p))
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (mutable : a.place.root.immutableB = false)
    (inputs : CallLocal prog c env r view ms p) :
    CallStepAt prog c env r view ms p t n s x a := by
  intro j st g members cells next y k L jt free ys form fresh outer
  by_cases own : OwnRoot y a.place.root
  · exact ⟨⟨a, ov_covers_refl _, .inl own⟩, fun _ => .inl own⟩
  obtain ⟨plain, closed, frame⟩ := inputs t n s x a lt made named history mutable
    _ _ _ _ _ _ _ _ L jt free ys form fresh outer own
  rcases end_.classify R L jt lt made named ys with listed | passed | copy | ⟨o, root, opened⟩ |
      ⟨o, root, _⟩
  · exact ⟨⟨a, ov_covers_refl _, listed⟩, fun _ => listed⟩
  · exact I.passed_step R cut end_ tails lt made named history L jt ys fresh outer passed free
      frame.calls frame.frames frame.keeps frame.readings frame.join
      (fun z o h seen pc look mode => (end_.no_guard R.run L jt (Nat.le_of_lt lt) ys
        z o h seen pc look mode).elim) frame.summary
  · exact absurd copy plain
  · exact absurd opened (closed o root)
  · rw [root] at mutable
    cases mutable

#print axioms MemberInputs.read_before
#print axioms MemberInputs.mutable_step

end Kernel.CallProof
