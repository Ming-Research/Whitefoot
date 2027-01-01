module

public import Whitefoot.CallProof.MemberResults

/-! # A supplied implementation in a call member [PRE-1, EFF-2] -/

@[expose] public section


namespace Kernel.CallProof

attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

open Joins RowComparison StrandLocal

variable {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {ms : Nat → Machine SourcePt} {p t n j q : Nat} {st z : Strand SourcePt} {g fr : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y s s' : StrandId} {k : MemberKey} {a : Access} {x : ActId}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- Every access of the calling turn is strictly earlier. A write
covering the target would already discharge the member obligation. -/
theorem FreshIn.call_turn (fresh : FreshIn ms j t n y a) (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (above : BegunFrom c env ms p (y, 0) fr.act)
    (begins : BeginsAt c env (ms q) s' z fr (ms (q + 1)) x) (qp : q < p) (qt : q < t) :
    ¬ Touched ms q (q + 1) 0 a.place := by
  have le := Nat.le_of_lt qp
  have jq : j < q := begun_later run L.begins.begins L.begins.lt above le
    (running_allocated begins.running)
  have look := begins.running.2.2.1
  have ran := ran_actor run le (List.mem_of_find?_eq_some look) (running_actor begins.running)
  rw [Lineage.foundId look] at ran
  have owner := ran.owner (run.before le) ⟨z, look⟩
  have here := (StrandTrace.growth (run.started L.begins.lt) (run.reaches jq le)).present y L.child
  have ys := owner.longest y here (begun_prefix above)
  rintro ⟨u, m, v, act, d, since, pre, made, wr, cov⟩
  have eq : u = q := by unfold Precedes at pre; omega
  subst u
  have earlier : FreshIn ms j q (m + 1) y a := by
    rintro ⟨i, l, w, A, b, ji, before, event, write, named, below, over⟩
    exact fresh ⟨i, l, w, A, b, ji, .inl (by unfold Precedes at before; omega),
      event, write, named, below, over⟩
  exact earlier.same_turn jq ys begins.running begins.step
    ⟨q, m, v, act, d, Nat.le_refl _, .inr ⟨rfl, Nat.lt_succ_self _⟩, made, wr, cov⟩

/-- A supplied operation has no body to inspect. Its row is read in
the store just after the call. Move it back one turn before following
the ordinary caller chain. Results use the caller's named destination. -/
theorem RowPremises.supplied_source (R : RowPremises prog c r env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (fresh : FreshIn ms j t n y a) (above : BegunFrom c env ms p (y, 0) x)
    (passed : PassedTo c env r ms p (y, 0) t a.place) (supplied : SuppliedRun r ms p x) :
    MemberSource prog c env r ms p t y x a := by
  have other : x ≠ (y, 0) := fun eq => R.member_body L (eq ▸ supplied)
  obtain ⟨q, s', z, fr, begins, qp, result⟩ := R.result_start (a := a) L passed above
  have parent := (begun_pred R.run above begins qp).resolve_left other
  obtain ⟨_, look, act⟩ := made.actor
  have tp := Nat.le_of_lt lt
  have qt : q < t := begun_later R.run begins qp .self tp
    (actor_allocated (R.run.started tp) (List.mem_of_find?_eq_some look) act)
  obtain ⟨fn, i, f, b, at_, _⟩ := beginner R.run R.laid R.paths begins qp
  obtain ⟨site, node⟩ := supplied_call R.run R.laid R.paths begins qp supplied at_
  rcases R.supplied q s' z fr x fn i f b t n s a begins qp at_ supplied lt made
      (passed.under above) named with res | ⟨X, mem, mode, arg, cov⟩
  · exact result (Nat.le_of_lt qt) res
  obtain ⟨u, root⟩ := arg (passed.under parent)
  have back := R.node_covers (e := q) (t := q + 1) (n := 0) (d := a.place)
    (N := X.path.steps.length) (Nat.le_succ q) (Nat.le_of_lt qp) (Nat.lt_of_le_of_lt qt lt)
    (running_has begins.running) (.inl ⟨rfl, rfl⟩) begins.running at_ mem root passed.unfrozen (w := a.writes)
    true (fun m lem => cov m lem) (fresh.call_turn R.run L parent begins qp qt)
  rw [show X.path.upTo X.path.steps.length = X.path by simp [CodePath.upTo]] at back
  have full : FullNode prog r (ms q) fr (ms q).store fn i b a.writes a.place :=
    FullNode.of_covers (call_bound node) mem ⟨u, root⟩ mode back
  by_cases first : fr.act = (y, 0)
  · exact .inl ⟨q, s', z, fr, fn, i, f, b, Nat.le_of_lt qt, begins.running, first, at_, full.recalled⟩
  obtain ⟨hz, hf⟩ := running_mem begins.running
  exact .inr ⟨other, q, fr.act, Nat.le_of_lt qt, parent, ⟨z, hz, fr, hf, .self⟩, first,
    R.current_entry (Nat.le_refl q) begins.running at_
      (full.recalled.anchor.less (w := false) (fun h => nomatch h) (ov_covers_refl _))⟩

variable {Q : Type} {J : Judges Q} {view : LaunchReading SourcePt Q T}

/-- Local correspondence for a binding crossing a call member's boundary.
The name occurs in the source region and
the launch view contains the write at the same member index. -/
def ReceiverListing (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (p j t n : Nat)
    (g : Frame SourcePt) (y : StrandId) (index : Nat) (s : StrandId) (x : ActId) (a : Access) : Prop :=
  PassedHandBack c r env ms t n s x a →
  ∀ d name, a.place = Place.binding d name → ¬ BegunFrom c env ms p (y, 0) d →
    ∃ z fr w f outside, RunningFrame c env (ms t) s z fr ∧ fr.act = x ∧
      fr.point.caller = some (.member w) ∧ fr.point.phase = memberReturnPhase ∧
      c.code.hasMember w = true ∧ c.code.base.source.fn? w.fn = some f ∧
      w.bound = boundRefs f w.region outside ∧ name ∈ w.bound ∧ w.owner x name = d ∧
      ∃ u ∈ ((view.views g.point).member index).accesses, u.own = false ∧ u.use.writes = true ∧
        (u.place = none ∨ ∃ q dest, u.place = some q ∧ launchDenotes view (ms j) g index q dest ∧
          dest.covers (Place.binding (w.owner x name) name) = true)

/-- A member that is a whole call statement hands back no binding of an
activation outside it. A call ends no row of the member that could, and
the statement itself binds no reference. -/
def CallReturnsInside (prog : Prog T K) (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (ms : Nat → Machine SourcePt) (p : Nat) : Prop :=
  ∀ j st g members cells next y k, ∀ L : MemberLaunch c env ms p j st g members cells next y k,
    SourceMember c.code g members k.index L.index true → CallNodes prog c env r ms p y →
    ∀ t n s x a, t < p → BegunFrom c env ms p (y, 0) x → PassedHandBack c r env ms t n s x a →
      ∀ d name, a.place = Place.binding d name → BegunFrom c env ms p (y, 0) d

/-- The call induction step for a place passed to the member. Neither
the ordinary body nor the supplied definition assumes the row claim
of the current access in order to establish its read witness. -/
theorem MemberInputs.passed_step (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberEndpoint c env J view (ms p))
    (tails : FirstFrameTailsIn c (viewsAt c view.views (ms p)) env (ms p))
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k) (jt : j < t) (ys : y <+: s)
    (fresh : FreshIn ms j t n y a) (outer : OuterReads c env view ms p t y a)
    (passed : PassedTo c env r ms p (y, 0) t a.place) (free : ¬ Race (ms j).trace)
    (calls : CallNodes prog c env r ms p y)
    (frames : FrameContributions prog c env r view ms p j g y k.index t x a)
    (keeps : ∀ u, u ≤ t → ∀ act, BegunFrom c env ms p (y, 0) act → InUse c env ms u act →
      ActivationKeepsArguments c env prog r ms u act)
    (readings : ∀ q u s' z fr fn i f b, j < q → q ≤ u → u ≤ t → RunningFrame c env (ms q) s' z fr →
      fr.act = (y, 0) → AtNode prog r fr.point fn i f b →
      NodeReadings prog r view ms j q u g fr k.index fn i b (if q = u then a.writes else false) a.place)
    (functionRow : ¬ InstalledLayer c r env ms j st g (y, 0) t n s x a)
    (returns : ReceiverListing c env r view ms p j t n g y k.index s x a)
    (join : JoinReduces (ms t) s a.place → x ≠ (y, 0))
    (guarded : ∀ z o h seen next, (ms t).strand? s = some z → z.mode = .atomic o h seen next → x ≠ (y, 0))
    (summary : ∀ z fr fn i f b, RunningFrame c env (ms t) s z fr → fr.act = (y, 0) →
      AtNode prog r fr.point fn i f b → SummaryOperand prog c r (ms t) z fr fn i b n a) :
    ReadLayer view (ms p) (ms j) g y k a ∧
      (Reading prog c r env ms p t n s x a → ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a) := by
  have above := end_.actor R.run L jt lt ys made
  by_cases transfer : PassedHandBack c r env ms t n s x a
  · have crossing := transfer
    obtain ⟨_, _, _, _, _, _, _, _, _, _, name, _, _, path, _, place⟩ := crossing
    have outside := (path.receiver R.run lt above passed place).2
    have old := (path.atLaunch R.run lt above outside L.begins.begins L.begins.lt).1
    obtain ⟨_, _, w, _, _, _, _, _, _, _, _, _, _, owner, u, mem, external, writes, target⟩ :=
      returns transfer _ name place outside
    rw [← owner] at place old
    have listed : ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k a := by
      refine .inr ⟨?_, ?_⟩
      · intro v l member origin site
        rw [place]
        exact (L.group R.run member origin site).not_old old name
      · rw [ite_eq_right (show a.place.root.immutableB ≠ true by rw [place]; exact Bool.false_ne_true)]
        refine ⟨u, mem, external, fun _ => writes, ?_⟩
        rcases target with unresolved | ⟨q, dest, resolved, selected, covers⟩
        · exact .inl unresolved
        · exact .inr (.inl ⟨q, dest, resolved, selected, by rw [place]; exact covers⟩)
    exact ⟨⟨a, ov_covers_refl _, listed⟩, fun _ => listed⟩

  apply I.source_step R cut end_ tails lt made named history L jt ys fresh outer passed free
    calls frames keeps readings ⟨transfer, functionRow⟩
  by_cases supplied : SuppliedRun r ms p x
  · exact R.supplied_source L lt made named fresh above passed supplied
  by_cases function : FunctionAt c env ms p x
  · exact (R.ordinary_source L lt made named jt ys fresh above passed supplied function join guarded summary).resolve_right transfer
  have other : x ≠ (y, 0) := by
    intro same
    subst x
    exact functionRow (R.wrappers t n s (y, 0) a j st.id st g (y, 0) lt made named transfer
      L.begins.begins L.begins.lt above passed function).1
  obtain ⟨u, B, ut, below, _, _, used, proper, entry⟩ :=
    R.nested_entry lt made named above calls passed transfer supplied other function
  exact .inr ⟨other, u, B, ut, below, used, proper, entry⟩

#print axioms RowPremises.supplied_source
#print axioms MemberInputs.passed_step

end Kernel.CallProof
