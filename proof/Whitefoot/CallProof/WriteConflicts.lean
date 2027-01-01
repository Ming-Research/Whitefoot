module

public import Whitefoot.CallProof.MemberBesideCall
public import Whitefoot.CallProof.MemberLayer
public import Whitefoot.CallProof.MemberWrites

/-! # Writes of two members of one launch lie apart [PAR-1, WAIT-2] -/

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
  have free := cut.before_other run lt ut (acts_of_made made) prior different (Nat.le_of_lt L.begins.lt)
  have clear := cut.before_other run lt ut (acts_of_made made) prior different (Nat.le_refl u)
  have left := L.within (Nat.lt_trans L.begins.lt bound)
  have right := R.within (Nat.lt_trans R.begins.lt bound)
  have launch : LaunchingAt c env (ms j) g :=
    ⟨run.started (Nat.le_of_lt left.begins.lt), free, _, _, _, _, L.site⟩
  obtain ⟨_, _, event, kind, strand⟩ := turn_of_made prior
  have W := I.redirects.writer run right R.begins.lt bound clear event kind (by rw [strand]; exact bz)
  exact listed_apart run W (I.grounds _ _ launch) (I.spared _ _ launch) left right ne
    (later _ _ _ _ _ _ _ _ left (Nat.lt_trans L.begins.lt ut) free vs).actual
    (earlier _ _ _ _ _ _ _ _ right R.begins.lt free bz).actual writes

#print axioms MemberInputs.writes_apart

end Kernel.CallProof
