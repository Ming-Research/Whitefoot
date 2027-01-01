module

public import Whitefoot.CallProof.MemberBases
public import Whitefoot.CallProof.MemberStart
public import Whitefoot.CallProof.MemberHistory

/-! # Locating a write that can change a call member's selection [PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

variable {Q T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T} {ms : Nat → Machine SourcePt}
  {p t n : Nat} {s : StrandId} {x : ActId} {a : Access}
  {j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y : StrandId} {k : MemberKey}

/-- An earlier program write covering the disputed place is either
already counted in the current member or separated at a common launch.
Here the first alternative has been discharged by the induction, and
a strict outer launch has a read witness by induction on depth. -/
theorem MemberInputs.sibling_write (I : MemberInputs c env r J view ms p)
    (run : RunTo c env ms p) {before last} (cut : TraceCut (ms p) before last)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (fresh : FreshIn ms j t n y a) (outer : OuterReads c env view ms p t y a)
    (from_ : BegunFrom c env ms p (y, 0) x) (passed : PassedTo c env r ms p (y, 0) t a.place)
    (refers : RefersTo (ms (j + 1)).store (y, 0) a.place.root)
    {u m z w d} (after : j < u) (less : u < t) (prior : MadeAt ms u m z w d)
    (writes : d.writes = true) (cov : d.place.covers a.place = true) :
    ¬ OwnRelease (ms u) z d ∧ ∃ v l, MemberLaunch c env ms p j st g members cells next v l ∧
      k.index ≠ l.index ∧ v <+: z ∧ ListedAt view.views (launchDenotes view) (ms p) (ms j) g v l d ∧
      WriterFacts J view (ms j) g members.length cells v l d := by
  have first := L.first run (Nat.lt_of_le_of_lt after (Nat.lt_trans less lt))
  obtain ⟨program, source⟩ := touch_source run I.values I.rows I.states I.counted L.begins.begins first
    lt made from_ passed refers named after (.inl less) prior writes cov
  refine ⟨program, ?_⟩
  rcases source with mine | ⟨_, v, b, diff, siblings, vz, bs, _, parent⟩
  · have bound := Nat.le_of_lt (Nat.lt_trans less lt)
    obtain ⟨writer, lookup, actor⟩ := prior.actor
    have ran := ran_actor run bound (List.mem_of_find?_eq_some lookup) actor
    rw [Lineage.foundId lookup] at ran
    have owner := ran.owner (run.before bound) ⟨writer, lookup⟩
    have here := (StrandTrace.growth (run.started L.begins.lt) (run.reaches after bound)).present y L.child
    exact (fresh ⟨u, m, z, w, d, after, .inl less, prior, writes, program,
      owner.longest y here (begun_prefix mine), cov⟩).elim
  obtain ⟨i, starter, frame, entries, copies, pc, key, l, B, V, ne, early, free, listed, W, excluded⟩ :=
    I.common_write run cut lt made history passed.1 less prior writes program cov diff siblings vz bs
  have above : b <+: y := by
    have h := begun_prefix parent
    rw [firstAct_fst] at h
    exact h
  by_cases same : b = y
  · subst b
    obtain ⟨time, strand, frameEq, entriesEq, copiesEq, pcEq, keyEq⟩ := L.same run B
    subst i starter frame entries copies pc key
    exact ⟨v, l, V, ne, vz, listed, W⟩
  · exact (excluded (outer _ _ _ _ _ _ _ _ B (Nat.lt_trans early less) free above same)).elim

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- A touch between adjacent stores has an actual writing access at
that turn. In particular, it cannot be the first access of the next turn. -/
theorem single_touch {u : Nat} {q : Place} (h : Touched ms u (u + 1) 0 q) :
    ∃ m z w d, MadeAt ms u m z w d ∧ d.writes = true ∧ d.place.covers q = true := by
  obtain ⟨u', m, z, w, d, after, pre, prior, writes, covers⟩ := h
  have same : u' = u := by rcases pre with lt | ⟨_, lt⟩ <;> omega
  subst u'
  exact ⟨m, z, w, d, prior, writes, covers⟩

/-- A replacement of an ancestor also covers the disputed place.
Localize that write using the history, then use the launch selection's
base to rule it out, even if the selection is empty. -/
theorem MemberInputs.base_untouched (I : MemberInputs c env r J view ms p)
    (run : RunTo c env ms p) {before last} (cut : TraceCut (ms p) before last)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (fresh : FreshIn ms j t n y a) (outer : OuterReads c env view ms p t y a)
    (from_ : BegunFrom c env ms p (y, 0) x) (passed : PassedTo c env r ms p (y, 0) t a.place)
    (refers : RefersTo (ms (j + 1)).store (y, 0) a.place.root)
    (free : ¬ Race (ms j).trace) (external : ∀ v l,
      MemberLaunch c env ms p j st g members cells next v l → k.index ≠ l.index → ¬ OwnRoot v a.place.root)
    {u : Nat} {w : Place} (after : j < u) (less : u < t)
    (covers : w.covers a.place = true) (base : ListedBase view (ms j) g k.index w) :
    ¬ Touched ms u (u + 1) 0 w := by
  intro touched
  obtain ⟨m, z, act, d, prior, writes, over⟩ := single_touch touched
  have cov := ov_covers_trans over covers
  obtain ⟨_, v, l, V, ne, _, listed, W⟩ := I.sibling_write run cut lt made named history L fresh outer
    from_ passed refers after less prior writes cov
  have launch : LaunchingAt c env (ms j) g := ⟨L.begins.begins.running.1, free, _, _, _, _, L.site⟩
  have outside := external v l V ne
  rw [(ov_covers_iff.mp cov).1] at outside
  exact Bool.eq_false_iff.mp (base_spared W (I.grounds _ _ launch) (I.spared _ _ launch)
    L V ne base listed outside writes ((ov_frozen_covers cov).symm.trans passed.unfrozen)) over

end Kernel.CallProof
