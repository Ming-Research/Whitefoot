module

public import Whitefoot.CallStatements
public import Whitefoot.CallProof.Beginnings
public import Whitefoot.LaunchRows
public import Whitefoot.LaunchAnswers
public import Whitefoot.ConcurrencyProof.MemberRestrict

/-! # Launch judgments up to the first taken permission [SAFE-2, PAR-1]

The frame that owns a parameter may be suspended while a member runs in
order. Its field-only row paths select from the original entry bindings.
The rest of each path is evaluated in the launch store. -/

@[expose] public section


namespace Kernel.LaunchFrame

variable {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {f : Frame SourcePt}
    {prog : Prog T K} {r : Realization T SourcePt}
    {ms : Nat → Machine SourcePt} {n : Nat}

/-- The source reading of a listed pair identifies the activation owning
its entries at a running node on this prefix. For the launching activation
itself use j = n. -/
def AtRow (c : Started SiteCode) (env : Env) (prog : Prog T K) (r : Realization T SourcePt)
    (ms : Nat → Machine SourcePt) (n : Nat) (f : Frame SourcePt) (p q : SitePlace) : Prop :=
  ∃ j ≤ n, ∃ s st g fn i b, RunningFrame c env (ms j) s st g ∧
    r.site g.point = some (fn, i) ∧ prog.fn? fn = some b ∧
    Names c.code.base.source (ms j).store (ms n) f g.readAct b.boundary (r.states fn i) p ∧
    Names c.code.base.source (ms j).store (ms n) f g.readAct b.boundary (r.states fn i) q

/-- The descriptions at the two actual accesses and the source correspondence
needed when the two paths use the enclosing row. -/
structure Reading (c : Started SiteCode) (env : Env) (prog : Prog T K) (r : Realization T SourcePt)
    (ms : Nat → Machine SourcePt) (n : Nat) (f : Frame SourcePt)
    (history : Machine SourcePt → Ledger := ledgerAt c env) : Prop where
  owners : Owners (ms n) f
  members : ∀ st, RunningFrame c env (ms n) st.id st f → ∀ k k' p q ask l l' v w,
    (siteReading c env history).Pair c.code.judges f.point k k' p q ask l l' →
    SiteValue c env (ms n) f k p v history → SiteValue c env (ms n) f k' q w history →
    Numbered (reads c) p q v w ∧ Described (reads c) ask p q (joinSides v w)
  entries : ∀ st, RunningFrame c env (ms n) st.id st f → ∀ k k' p q ask l l',
    (siteReading c env history).Pair c.code.judges f.point k k' p q ask l l' →
    rowSeparates c.code.base.source p q = true → AtRow c env prog r ms n f p q

variable {history : Machine SourcePt → Ledger}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem answers (launch : LaunchingAt c env (ms n) f)
    (laws : StateLaws (siteStateSetting c.code.base.source)) (read : Reading c env prog r ms n f history) :
    SiteAnswersHoldAt c env (ms n) f history := by
  rintro p q ask l l' v w ⟨k, k', pair, first, second⟩
  obtain ⟨st, run⟩ := running launch first
  obtain ⟨nums, desc⟩ := read.members st run k k' p q ask l l' v w pair first second
  exact ⟨answeredAt laws desc (siteLaunchStore c env (ms n) f history) f.act, shared first second nums, made laws desc⟩

theorem parameters (launch : LaunchingAt c env (ms n) f)
    (read : Reading c env prog r ms n f history)
    (rows : ∀ j ≤ n, RowApartHoldsAt c env prog r (ms j)) :
    SiteParametersApartAt c env (ms n) f history := by
  rintro p q ask l l' v w ⟨k, k', pair, first, second⟩ says _ _
  obtain ⟨st, run⟩ := running launch first
  obtain ⟨j, le, s, t, g, fn, i, b, active, site, found, left, right⟩ :=
    read.entries st run k k' p q ask l l' pair says
  have nums := (read.members st run k k' p q ask l l' v w pair first second).1
  have el : some p.loc = some l := pair.firstLoc
  have er : some q.loc = some l' := pair.secondLoc
  cases el
  cases er
  have row := rows j le s t g fn i b active site found
  unfold rowSeparates at says
  obtain ⟨original, widened⟩ := Bool.and_eq_true_iff.mp says
  intro wide
  cases wide with
  | false => exact joined (src₀ := c.code.base.source) (L := launchLedger c env (ms n) f history) row left right original (shared first second nums)
  | true =>
    obtain ⟨hp, hq⟩ := rowCoversApart_paths original
    have both := joined (src₀ := c.code.base.source) (L := launchLedger c env (ms n) f history) (v := v) (w := w) (p := p.widened) (q := q.widened) (same := c.code.same p q)
      row left right widened (shared first second nums)
    rw [SitePlace.widened_loc hp.1, SitePlace.widened_loc hq.1] at both
    exact both

/-- Pull the boundary back along an actual prefix. A join does not erase a
taken member record. -/
theorem earlier {u : Machine SourcePt} (start : Reaches c env (Machine.start c) u)
    (path : Reaches c env u m) (order : NoneTaken m) : NoneTaken u :=
  fun x hx => order x (members_of_reaches start path hx)

/-- Inputs available to the joint induction at a site. Each row judgment
is for a machine already reached, including the current one. -/
structure Inputs (c : Started SiteCode) (env : Env) (prog : Prog T K) (r : Realization T SourcePt)
    (ms : Nat → Machine SourcePt) (n : Nat) (f : Frame SourcePt)
    (history : Machine SourcePt → Ledger := ledgerAt c env) : Prop where
  laws : StateLaws (siteStateSetting c.code.base.source)
  frames : FramesHoldReferencesAt (ms n)
  reading : Reading c env prog r ms n f history
  run : RunTo c env ms n
  rows : ∀ j ≤ n, NoneTaken (ms j) → KeptRowApartAt c env prog r (ms j)

theorem Inputs.parametersAt (inputs : Inputs c env prog r ms n f history)
    (order : NoneTaken (ms n)) (launch : LaunchingAt c env (ms n) f) :
    SiteParametersApartAt c env (ms n) f history :=
  parameters launch inputs.reading fun j le => by
    have before := earlier (inputs.run.started le) (inputs.run.reaches le (Nat.le_refl n)) order
    exact (inputs.rows j le before).all before

theorem facts (order : NoneTaken (ms n)) (launch : LaunchingAt c env (ms n) f) (inputs : Inputs c env prog r ms n f history) :
    LaunchFactsHoldAt c.code.judges (siteReading c env history) (ms n) f :=
  siteCode_launchFactsAt (answers launch inputs.laws inputs.reading)
    (inputs.parametersAt order launch)
    (references launch inputs.frames inputs.reading.owners)

/-- Even with no next step, the site still needs the reference invariant. -/
theorem ended (launch : LaunchingAt c env m f) (done : m.ended ≠ none)
    (frames : FramesHoldReferencesAt m) (own : Owners m f)
    (history : Machine SourcePt → Ledger := ledgerAt c env) :
    LaunchFactsHoldAt c.code.judges (siteReading c env history) m f := by
  have impossible : ∀ p q ask l l' v w,
      (siteReading c env history).Compared c.code.judges m f p q ask l l' v w → False := by
    rintro _ _ _ _ _ _ _ ⟨_, _, _, value, _⟩
    obtain ⟨_, run⟩ := running launch value
    exact done run.2.1
  exact siteCode_launchFactsAt (history := history) (fun _ _ _ _ _ _ _ h => (impossible _ _ _ _ _ _ _ h).elim)
    (fun _ _ _ _ _ _ _ h => (impossible _ _ _ _ _ _ _ h).elim) (references launch frames own)

theorem combine (before : ∀ m f, LaunchingAt c env m f → NoneTaken m →
      LaunchFactsHoldAt c.code.judges (siteReading c env) m f)
    (later : ∀ m f, LaunchingAt c env m f → ¬ NoneTaken m →
      LaunchFactsHoldAt c.code.judges (siteReading c env) m f) :
    LaunchFactsHold c env c.code.judges (siteReading c env) := by
  intro m f launch
  by_cases order : NoneTaken m
  · exact before m f launch order
  · exact later m f launch order

end Kernel.LaunchFrame

#print axioms Kernel.LaunchFrame.facts
#print axioms Kernel.LaunchFrame.parameters
#print axioms Kernel.launchesJudgedTruly
