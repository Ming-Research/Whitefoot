import Whitefoot.DescribeProof.MemberSavedSteps
import Whitefoot.DescribeProof.MemberHeld

/-!
# The copies and held targets of a single execution prefix

The ownership evidence concerns edges strictly before the observation.
At a launch use the copies already obtained for its predecessor. The new
targets at that launch are then known before taking another step.
-/

namespace Kernel.DescribeProof.MemberStacks

open MemberInputs SourceJoins RowReasons ReadyArrivalsProof

variable {Ty : Type} [DecidableEq Ty] {R : SeqRun (Started SiteCode) SourcePt Ty}
  {ms : Nat → Machine SourcePt} {j : Nat} {ty : SourceTyping}

theorem Copies.start (b : Started SiteCode) : Copies.All (Machine.start b) := by
  intro x hx
  cases List.mem_singleton.mp hx
  refine .inl (Copies.running rfl ?_)
  intro g hg
  cases List.mem_singleton.mp hg
  change EmptyRefs (Code.entry b.code)
  simp only [EmptyRefs, SourcePt.refs, b.code.entry_caller]

theorem Copies.keep {m u : Machine SourcePt} {src : StepSource}
    (here : Located R.code.code m) (old : Copies.All m) (changed : Copies.Leaves m.strands u)
    (reach : R.Reached m) (agree : R.AgreedRun m) (edge : R.Edge m src u) (goes : R.Goes m src u)
    (step : stepAt R.code R.env m src = some u) (live : u.ended = none)
    (nd : (u.strands.map Strand.id).Nodup) : Copies.All u := by
  intro y hy
  rcases changed y hy with same | new
  · rcases old y same with clean | ⟨mode, pend, g, gs, head, tail, saved⟩
    · exact .inl clean
    exact .inr ⟨mode, pend, g, gs, head, tail, savedStep here reach agree edge goes step live
      (strand?_of_nodup here.inv.nd same) (strand?_of_nodup nd hy) head saved⟩
  · exact new

def EarlierEdges (R : SeqRun (Started SiteCode) SourcePt Ty) (ms : Nat → Machine SourcePt) (j : Nat) :=
  ∀ i, i < j → R.Reached (ms i) ∧ R.AgreedRun (ms i) ∧
    ∃ src, stepAt R.code R.env (ms i) src = some (ms (i+1)) ∧
      R.Edge (ms i) src (ms (i+1)) ∧ R.Goes (ms i) src (ms (i+1))

theorem copiesAndTargets (accepts : sourceRejections R.code.code.base.params R.code.code.base.source ty = [])
    (formed : SitesFormed R.code.code) (texts : ReaderTexts R.code.code.base.params R.code.code.base.source)
    (once : ty.SettlesAsRows R.code.code.base.params R.code.code.base.source)
    (entry : (Code.entryStart (P := SourcePt) R.code).Formed)
    (rows : RowsStayLocalIn R.code R.env (ms j)) (run : RunTo R.code R.env ms j)
    (none_ : NoneTaken (ms j)) (live : (ms j).ended = none) (edges : EarlierEdges R ms j) :
    Copies.All (ms j) ∧ Targets R.code R.env (ms j) := by
  have settle := siteCode_rowsSettle (c := R.code) accepts formed (sitesFollow_of_formed formed) texts once
  suffices ∀ i, i ≤ j → Copies.All (ms i) ∧ Targets R.code R.env (ms i) from this j (Nat.le_refl _)
  intro i
  induction i with
  | zero =>
    intro _
    rw [run.1]
    exact ⟨Copies.start _, .start entry⟩
  | succ i ih =>
    intro le
    have prior := Nat.le_of_lt (show i < j from le)
    obtain ⟨copies, targets⟩ := ih prior
    obtain ⟨reach, agree, src, step, edge, goes⟩ := edges i le
    have ra := run.started prior
    have rest := run.reaches le (Nat.le_refl j)
    have here := located accepts formed texts once ra (none_.before ra (run.reaches prior (Nat.le_refl j)))
    have running : (ms (i+1)).ended = none := by
      rcases Nat.eq_or_lt_of_le le with eq | lt
      · rw [eq]
        exact live
      · obtain ⟨_, next⟩ := run.2 _ lt
        exact running_of_stepAt next
    have changed := Copies.changed accepts texts once settle ra here copies
      (none_.before (ra.tail step) rest) running step
    exact ⟨Copies.keep here copies changed reach agree edge goes step running
      (FrameReach.struct_reaches (ra.tail step)).nd,
      targets.next here settle ⟨ty, accepts, texts, once⟩ rows ra step rest running
        (fun x hx _ _ fr mode _ _ => (copies x hx).saved mode fr)⟩

open MemberSelections in
/-- The ordinary member branch on the same prefix that established the
saved copies. Only the reader law and dispatch tests remain at the row. -/
theorem memberRowAt (accepts : sourceRejections R.code.code.base.params R.code.code.base.source ty = [])
    (formed : SitesFormed R.code.code) (texts : ReaderTexts R.code.code.base.params R.code.code.base.source)
    (once : ty.SettlesAsRows R.code.code.base.params R.code.code.base.source)
    (entry : (Code.entryStart (P := SourcePt) R.code).Formed)
    (rows : RowsStayLocalIn R.code R.env (ms j)) (run : RunTo R.code R.env ms j)
    (none_ : NoneTaken (ms j))
    (edges : EarlierEdges R ms j) (rd : RowsAlong.ReaderFollows R.code.code.base.params)
    {s : Strand SourcePt} (hs : s ∈ (ms j).strands) (mode : s.mode = .run)
    {f : Frame SourcePt} {fs : Frames} (head : s.frames = f :: fs) {w : MemberAt}
    (site : R.code.code.siteAt f.point = none) (caller : f.point.caller = some (.member w))
    (phase : f.point.phase ≠ memberReturnPhase)
    (ord : Ordinary R.code.code.marking {f.point with caller := none}) (live : (ms j).ended = none) :
    let m := ms j
    let c := R.code.code
    ∃ xs ys, m.running = xs ++ (f.act, w) :: ys ∧ (∀ y ∈ xs ++ ys, w.ApartFrom f.act y) ∧
      let u := sourceRowOf c.marking.base.params c.base.source posInfo {f.point with caller := none} w.base
      let g := viewNames m.running
      let d := viewNames (xs ++ ys) ∘ w.inBase f.act
      let C := RowsAlong.ControlAlong d
      NamedRows g (MemberAt.Sound g d) (MemberAt.Refused C) (w.Ends f.act C)
        s.reach m.store m.asSource.store (c.rowAt f.point f.act) u ∧
      ResultAlong g (MemberAt.Sound g d) (MemberAt.Refused C) (w.Ends f.act C)
        (execRow s.reach (c.rowAt f.point f.act) m.store []) (execRow s.reach u m.asSource.store []) := by
  have reach := run.started (Nat.le_refl j)
  have h := located accepts formed texts once reach none_
  have settle := siteCode_rowsSettle (c := R.code) accepts formed (sitesFollow_of_formed formed) texts once
  have top : f ∈ s.frames := by rw [head]; exact List.mem_cons_self
  have valid := (SourceStops.settled settle reach s hs).1 f top
  simp only [SiteCode.Good, caller] at valid
  have targets := (copiesAndTargets accepts formed texts once entry rows run none_ live edges).2
  have held := targets.fixed.held hs mode top (w := w) (by simp [SourcePt.inside, caller])
  exact h.memberRow hs head held rd site caller valid.1 phase ord

#print axioms memberRowAt
#print axioms copiesAndTargets

end Kernel.DescribeProof.MemberStacks
