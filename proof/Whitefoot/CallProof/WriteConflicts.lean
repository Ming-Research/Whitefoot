module

public import Whitefoot.CallProof.MemberBesideCall
public import Whitefoot.CallProof.MemberLayer
public import Whitefoot.CallProof.MemberWrites

/-! # Earlier writes to an inherited copy [PAR-1, WAIT-2] -/

@[expose] public section


namespace Kernel.CallProof

variable {Q T : Type} [DecidableEq T] {c : Started SiteCode} {env : Env}
  {r : Realization T SourcePt} {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {ms : Nat → Machine SourcePt} {p j t n u h : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y s z : StrandId} {k : MemberKey} {a d : Access} {x w : ActId}

/-- Both listings are physical, including at a common launch strictly
outside the member whose write is being checked. -/
theorem MemberInputs.writes_apart (I : MemberInputs c env r J view ms p)
    (run : RunTo c env ms p) {before last} (cut : TraceCut (ms p) before last)
    (lt : t < p) (made : MadeAt ms t n s x a) (ut : u < t)
    (prior : MadeAt ms u h z w d) (writes : d.writes = true)
    (later : Layers c env view ms p t n s x a) (earlier : Layers c env view ms p u h z w d)
    {v b : StrandId} (pair : HeldLive.Siblings (ms u) v b) (vs : v <+: s) (bz : b <+: z)
    (different : z ≠ s) : a.place.overlaps d.place = false := by
  obtain ⟨k, l, mv, mb, tk, tl, origin, site, ne⟩ := pair
  have bound := Nat.lt_trans ut lt
  have path := run.before (Nat.le_of_lt bound)
  obtain ⟨j, st, g, xs, cs, pc, L⟩ := member_launched path mv tk
  obtain ⟨j', st', g', xs', cs', pc', R⟩ := member_launched path mb tl
  obtain ⟨sameTime, sameStrand, sameFrame⟩ := launched_together path L R origin site
  subst j' st' g'
  obtain ⟨_, _, _, _, _, _, row⟩ := L.site
  obtain ⟨_, _, _, _, _, _, row'⟩ := R.site
  rw [row] at row'
  cases row'
  have free := cut.before_other run lt ut made prior different (Nat.le_of_lt L.begins.lt)
  have clear := cut.before_other run lt ut made prior different (Nat.le_refl u)
  have left := L.within (Nat.lt_trans L.begins.lt bound)
  have right := R.within (Nat.lt_trans R.begins.lt bound)
  have launch : LaunchingAt c env (ms j) g :=
    ⟨run.started (Nat.le_of_lt left.begins.lt), free, _, _, _, _, L.site⟩
  obtain ⟨_, _, event, kind, strand⟩ := turn_of_made prior
  have W := I.redirects.writer run right R.begins.lt bound clear event kind (by rw [strand]; exact bz)
  exact listed_apart run W (I.grounds _ _ launch) (I.spared _ _ launch) left right ne
    (later _ _ _ _ _ _ _ _ left (Nat.lt_trans L.begins.lt ut) free vs).actual
    (earlier _ _ _ _ _ _ _ _ right R.begins.lt free bz).actual writes

theorem MemberInputs.copy_writer (I : MemberInputs c env r J view ms p)
    (run : RunTo c env ms p) {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberRows c env J view (ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k) (free : ¬ Race (ms j).trace)
    (lt : t < p) (made : MadeAt ms t n s x a) (ys : y <+: s)
    (out : ¬ OwnRoot y a.place.root) (copy : CopyRoot a.place.root)
    (later : Layers c env view ms p t n s x a)
    (ju : j < u) (ut : u < t) (prior : MadeAt ms u h z w d) (writes : d.writes = true)
    (cover : d.place.covers a.place = true)
    (earlier : ¬ OwnRelease (ms u) z d → Layers c env view ms p u h z w d) :
    ¬ OwnRelease (ms u) z d ∧ y <+: z := by
  have jt := Nat.lt_trans ju ut
  obtain ⟨actor, look, redirected | joined⟩ := (later _ _ _ _ _ _ _ _ L jt free ys).origin copy
  · obtain ⟨q, cl, dest, _, _, found, target, _⟩ := redirected
    obtain ⟨act, i, root⟩ := copy
    have same := (ov_covers_iff.mp cover).1.symm.trans root
    have program : ¬ OwnRelease (ms u) z d := by
      rintro ⟨_, ⟨kind, o, eq, _⟩, _⟩
      rw [eq] at same
      cases kind <;> cases same
    refine ⟨program, ?_⟩
    apply Classical.byContradiction
    intro outside
    have different : z ≠ s := fun eq => outside (eq.symm ▸ ys)
    obtain ⟨src, step⟩ := run.2 u (Nat.lt_trans ut lt)
    have who := (cause (run.started (Nat.le_of_lt (Nat.lt_trans ut lt))) step prior.listed).1
    have busy := (end_.actor_active run L jt lt ys made).2
    have sep := L.beside_call L run ju ut lt busy step (by rw [who]; exact outside)
    rw [who] at sep
    rcases sep with ⟨b, _, ctx, apart⟩ | ⟨v, b, pair, vy, bz⟩
    · have le := Nat.le_of_lt lt
      have reach := run.started le
      have rows := MemberRestriction.localRows (run.reaches le (Nat.le_refl _)) I.rows
      obtain ⟨_, turn⟩ := run.2 t lt
      have going := LateSteps.goingBefore turn
      have here := context_on run (Nat.le_of_lt ut) le ctx
      have localZ := made_local (run.before le) I.values rows ut going prior same here
      have state := Ordinary.stateAlong (Ordinary.advancesLocal I.values rows going) ⟨reach, .refl _⟩
      have copies := (state.strands actor (List.mem_of_find?_eq_some look)).copies
      have mem : (cl, dest) ∈ actor.reach.redirect := by
        rw [ReplayPlaces.redirectOf]
        exact List.mem_of_find?_eq_some found
      have localS := (copies _ mem).1 act (copyName i) (target.symm.trans root) b here
      rw [Lineage.foundId look] at localS
      apply apart
      refine Iff.trans ?_ (localS.trans localZ.symm)
      refine ⟨fun by_ => ov_prefix_trans by_ ys, fun bs => ?_⟩
      rcases List.prefix_or_prefix_of_prefix bs ys with by_ | yb
      · exact by_
      obtain ⟨site, occurs, starts, first, _⟩ := L.occurs run L.begins.lt (Nat.le_refl _)
      have path : Reaches c env site.start (ms t) := by rw [first]; exact run.reaches jt le
      have kept := LaunchAccesses.keptThroughRows end_.1 end_.2.2 end_.2.1 occurs starts path
        (run.reaches le (Nat.le_refl _))
      obtain ⟨other, get, no⟩ := here
      cases (kept.records b other get yb).good.member.symm.trans no
    · have apart := I.writes_apart run cut lt made ut prior writes later (earlier program)
        pair (ov_prefix_trans vy ys) bz different
      exact Bool.eq_false_iff.mp apart (Bool.or_eq_true_iff.mpr (.inr cover))
  · exact (out joined.1).elim

#print axioms MemberInputs.copy_writer

end Kernel.CallProof
