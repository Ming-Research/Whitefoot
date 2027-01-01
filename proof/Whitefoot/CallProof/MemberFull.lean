module

public import Whitefoot.CallProof.MemberContributions

/-! # A contributing node at the first activation of a member -/

@[expose] public section


namespace Kernel.CallProof

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {ms : Nat → Machine SourcePt} {p t n j q : Nat} {st : Strand SourcePt} {g fr : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y s : StrandId} {k : MemberKey} {a : Access} {x : ActId}

/-- Only the contribution and route used at this node need grounds.
The event need not be a write, and a word has a separate route from
the selection that it locates. -/
def NodeReadings (prog : Prog T K) (r : Realization T SourcePt)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (j q t : Nat)
    (g fr : Frame SourcePt) (index : Nat) (fn : String) (i : Nat) (b : BodyView T)
    (write : Bool) (d : Place) : Prop :=
  ∀ X ∈ nodeContributes prog b i, ∀ arg, X.path.root = .refParam arg → (write = true → X.write = true) →
    ∀ whole l, (r.states fn i).resolve X.path = some whole →
    (l = whole ∨ write = false ∧ l ∈ whole.positionReads (r.states fn i).tc) →
    Hit (r.states fn i).tc (r.val (ms q) fr) ((ms q).store.recall (ms t).store fr.act)
      fr.act (r.targets (ms q) fr) write d l.duringCall →
    ContributionAt prog r view ms j q g fr index fn i b X arg whole ∧
      RouteAtStart prog r view ms j q g fr index fn i b arg whole l

theorem MemberInputs.listed_full (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k) (ys : y <+: s)
    (fresh : FreshIn ms j t n y a) (outer : OuterReads c env view ms p t y a)
    (from_ : BegunFrom c env ms p (y, 0) x) (passed : PassedTo c env r ms p (y, 0) t a.place)
    (free : ¬ Race (ms j).trace)
    {s' : StrandId} {z : Strand SourcePt} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    {u : Nat} (qu : q ≤ u) (ut : u ≤ t) (run : RunningFrame c env (ms q) s' z fr) (live : (ms u).hasFrame fr.act)
    (first : fr.act = (y, 0)) (at_ : AtNode prog r fr.point fn i f b)
    {d : Access} (same : d.place = a.place)
    (full : FullNode prog r (ms q) fr ((ms q).store.recall (ms u).store fr.act) fn i b d.writes a.place)
    (readings : NodeReadings prog r view ms j q u g fr k.index fn i b d.writes a.place) :
    ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k d := by
  have entry := R.current_entry qu run at_ (full.anchor.less (w := false) (fun h => nomatch h) (ov_covers_refl _))
  rw [first] at entry
  have refers := R.current_refers L (Nat.le_trans ut (Nat.le_of_lt lt)) passed.unfrozen entry
  obtain ⟨X, mem, ⟨arg, root⟩, mode, whole, l, res, route, hit⟩ := full.route
  obtain ⟨C, start⟩ := readings X mem arg root mode whole l res route hit
  exact I.listed_contribution R cut lt made named history L ys fresh outer from_ passed refers free
    qu ut run live first at_ C start same mode route hit

end Kernel.CallProof
