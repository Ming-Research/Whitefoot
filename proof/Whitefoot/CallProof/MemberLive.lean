module

public import Whitefoot.CallProof.MemberChildren
public import Whitefoot.ConcurrencyProof.SerialFirst
public import Whitefoot.CallProof.MemberFull

/-! # The first frame during a member access [WAIT-2] -/

@[expose] public section


namespace Kernel.CallProof

variable {Q T : Type} [DecidableEq T]
  {c : Started SiteCode} {env : Env}
  {J : Judges Q} {view : LaunchReading SourcePt Q T} {ms : Nat → Machine SourcePt}
  {p t n : Nat} {s : StrandId} {x : ActId} {a : Access}
  {j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y : StrandId} {k : MemberKey}

/-- Follow just this member, without assuming faithful access covers or
that execution continues past the endpoint. -/
theorem MemberEndpoint.bottom (end_ : MemberEndpoint c env J view (ms p))
    (run : RunTo c env ms p) (L : MemberLaunch c env ms p j st g members cells next y k)
    (tails : FirstFrameTailsIn c (viewsAt c view.views (ms p)) env (ms p))
    (early : j < t) (le : t ≤ p) :
    ∀ u, (ms t).strand? y = some u → u.completed = false →
      SerialFirst.bottom u.frames = some (y, 0) := by
  induction t with
  | zero => omega
  | succ t ih =>
    intro u look live
    by_cases eq : j = t
    · subst t
      obtain ⟨_, _, _, ready⟩ := L.running
      have ok := Launch.reachedValid L.begins.begins.running.1
      have left := Launch.takenExact ready L.choice L.begins.begins.step
      have child := left.childAt ok (ok.strands _ (List.mem_of_find?_eq_some ready.lookup)).1
        (List.getElem?_eq_getElem L.index)
      rw [L.id] at look ⊢
      cases Option.some.inj (look.symm.trans child)
      rfl
    have jt : j < t := by omega
    have tp : t ≤ p := by omega
    have old := ih jt tp
    obtain ⟨src, step⟩ := run.2 t le
    have reach := run.started tp
    have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
    rcases StrandOrigins.moved inv (StrandOrigins.everyone reach) step with term | ⟨z, _, was, moves⟩
    · subst src
      exact old u ((StrandOrigins.strand?_same (HeldLive.terminateStrands step) y).symm.trans look) live
    by_cases same : y = src.concerns
    · subst y
      cases src with
      | terminate =>
        exact old u ((StrandOrigins.strand?_same (HeldLive.terminateStrands step) _).symm.trans look) live
      | host s =>
        obtain ⟨⟨frames, _⟩, _⟩ := SerialJoins.produced step was look
        rw [frames]
        exact old z was (StrandOrigins.steps_active (src := .host s) (fun h => nomatch h) step was)
      | strand s =>
        have prior := old z was (StrandOrigins.steps_active (src := .strand s) (fun h => nomatch h) step was)
        obtain ⟨b, occurs, starts, first, _⟩ := L.occurs run L.begins.lt (Nat.le_refl _)
        have path : Reaches c env b.start (ms t) := by rw [first]; exact run.reaches jt tp
        have rest := run.reaches tp (Nat.le_refl _)
        have kept := LaunchAccesses.keptThrough end_.1 end_.2.2 end_.2.1 occurs starts path rest
        have member := (kept.records s z was (List.prefix_refl _)).good.member
        rcases SerialFirst.own step was member look with over | stayed |
          ⟨f, store, evs, ctl, frames, mode, pending, row, tail⟩
        · rw [live] at over
          cases over
        · exact stayed.trans prior
        · rw [frames] at prior
          have act : f.act = (s, 0) := Option.some.inj prior
          have leaves := tails (ms t) z f [] store evs ctl s k ⟨reach, rest⟩
            (List.mem_of_find?_eq_some was) mode pending frames row tail kept.member act
          obtain ⟨origin, site, _, index, _⟩ := starts
          have free := MemberSite.unbarred occurs end_.1 end_.2.2 index
          rw [← origin, ← site] at free
          simp [Member.barred, leaves] at free
    · rcases moves.others y u same look with prior | ⟨begun, _⟩
      · exact old u prior live
      · obtain ⟨_, frames⟩ := begun.frames
        rw [frames]
        rfl

theorem MemberEndpoint.live (end_ : MemberEndpoint c env J view (ms p))
    (run : RunTo c env ms p) (L : MemberLaunch c env ms p j st g members cells next y k)
    (tails : FirstFrameTailsIn c (viewsAt c view.views (ms p)) env (ms p))
    (early : j < t) (lt : t < p) (below : y <+: s) (made : MadeAt ms t n s x a) :
    (ms t).hasFrame (y, 0) := by
  obtain ⟨u, look, active⟩ := (end_.actor_active run L early lt below made).2
  exact ⟨u, List.mem_of_find?_eq_some look, List.mem_map.mp (SerialFirst.bottom_mem
    (end_.bottom run L tails early (Nat.le_of_lt lt) u look active))⟩

variable {K : Type} [TypeSys T] [ContractReads K] {prog : Prog T K} {r : Realization T SourcePt}

/-- Climb from an entry in use at u, possibly before the turn of a
queued access. The synthetic read needs no outside-write exclusion.
Only after this comparison can the row proof recover the actual mode. -/
theorem MemberInputs.read_entry (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberEndpoint c env J view (ms p))
    (tails : FirstFrameTailsIn c (viewsAt c view.views (ms p)) env (ms p))
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k) (jt : j < t) (ys : y <+: s)
    (fresh : FreshIn ms j t n y a) (outer : OuterReads c env view ms p t y a)
    (passed : PassedTo c env r ms p (y, 0) t a.place) (free : ¬ Race (ms j).trace)
    (calls : CallNodes prog c env r ms p y)
    {u : Nat} (ut : u ≤ t)
    (keeps : ∀ act, BegunFrom c env ms p (y, 0) act → InUse c env ms u act →
      ActivationKeepsArguments c env prog r ms u act)
    (readings : ∀ q s' z fr fn i f b, j < q → q < u → RunningFrame c env (ms q) s' z fr →
      fr.act = (y, 0) → AtNode prog r fr.point fn i f b →
      NodeReadings prog r view ms j q u g fr k.index fn i b false a.place)
    {B : ActId} (above : BegunFrom c env ms p (y, 0) B) (used : InUse c env ms u B)
    (other : B ≠ (y, 0)) (entry : CurrentEntry prog c env r ms u B a.place) :
    ReadLayer view (ms p) (ms j) g y k a := by
  have tp := Nat.le_of_lt lt
  have up := Nat.le_trans ut tp
  obtain ⟨q, s', z, fr, fn, i, f, b, qu, run, first, at_, full⟩ :=
    R.current_node up (passed.less ut) keeps
      (fun h s z g child fn i f b hu =>
        calls h s z g child fn i f b (Nat.lt_of_lt_of_le hu up)) above used other entry
  have jq : j < q := begun_later R.run L.begins.begins L.begins.lt .self
    (Nat.le_trans (Nat.le_of_lt qu) up) (first ▸ running_allocated run)
  have start : (ms q).hasFrame fr.act := by
    obtain ⟨_, _, look, _, _, _, frames⟩ := id run
    exact ⟨z, List.mem_of_find?_eq_some look, fr, by rw [frames]; exact List.mem_cons_self, rfl⟩
  have live := end_.live R.run L tails jt lt ys made
  rw [← first] at live
  have present := frame_between R.run (Nat.le_of_lt qu) ut tp start live
  let d : Access := { kind := .read, place := a.place }
  refine ⟨d, ov_covers_refl _, ?_⟩
  exact I.listed_full R cut lt made named history L ys fresh outer
    (end_.actor R.run L jt lt ys made) passed free (Nat.le_of_lt qu) ut run present first at_
    (d := d) rfl full (readings q s' z fr fn i f b jq qu run first at_)

#print axioms MemberEndpoint.live
#print axioms MemberInputs.read_entry

end Kernel.CallProof
