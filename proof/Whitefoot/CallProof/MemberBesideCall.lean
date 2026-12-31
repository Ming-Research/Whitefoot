module

public import Whitefoot.CallProof.MemberHandleJoins
public import Whitefoot.CallProof.MemberExternal

/-! # Comparing a step with a sibling that may have returned [WAIT-2] -/

@[expose] public section


namespace Kernel.CallProof

variable {c : Started SiteCode} {env : Env}
  {ms : Nat → Machine SourcePt} {p t j u : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {v y w : StrandId} {k l : MemberKey} {src : StepSource}

theorem MemberLaunch.record_at (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (ju : j < u) (up : u < p) :
    ∃ z, (ms u).strand? y = some z ∧ z.member = true := by
  obtain ⟨_, _, _, ready⟩ := L.running
  have ok := Launch.reachedValid L.begins.begins.running.1
  have left := Launch.takenExact ready L.choice L.begins.begins.step
  have child := left.childAt ok (ok.strands _ (List.mem_of_find?_eq_some ready.lookup)).1
    (List.getElem?_eq_getElem L.index)
  rw [← L.id] at child
  obtain ⟨z, look, same, _⟩ := (keeps_to_turn run ju up).records _ _ child
  exact ⟨z, look, same.member⟩

theorem MemberLaunch.context_at (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (ju : j < u) (up : u < p)
    (ctx : IsContext (ms u) w) : w <+: y ↔ w <+: g.origin := by
  obtain ⟨z, look, member⟩ := L.record_at run ju up
  rw [L.id]
  refine ⟨fun pre => ?_, fun pre => ov_prefix_trans pre ⟨[_], rfl⟩⟩
  rcases Lineage.lastChild pre with earlier | eq
  · exact earlier
  obtain ⟨other, here, no⟩ := ctx
  rw [eq, ← L.id] at here
  cases Option.some.inj (look.symm.trans here)
  cases member.symm.trans no

/-- Replace the active member by another member at the same launch.
If the separating site was already this launch, recover the third
member's actual index. At an outer site the prefix is unchanged. -/
theorem MemberLaunch.beside_sibling (L : MemberLaunch c env ms p j st g members cells next y k)
    (V : MemberLaunch c env ms p j st g members cells next v l)
    (run : RunTo c env ms p) (ju : j < u) (up : u < p) (out : ¬ v <+: w)
    (sep : MemberBeside.Separated (ms u) y w) : MemberBeside.Separated (ms u) v w := by
  rcases sep with ⟨d, ne, ctx, apart⟩ | ⟨a, b, pair, ay, bw⟩
  · left
    refine ⟨d, ne, ctx, fun iff => apart ?_⟩
    exact ((L.context_at run ju up ctx).trans (V.context_at run ju up ctx).symm).trans iff
  right
  rw [L.id] at ay
  rcases Lineage.lastChild ay with above | eq
  · exact ⟨a, b, pair, ov_prefix_trans above (by rw [V.id]; exact ⟨[_], rfl⟩), bw⟩
  rw [← L.id] at eq
  subst a
  obtain ⟨ka, kb, ma, mb, ta, tb, origin, site, _⟩ := pair
  have path := run.before (Nat.le_of_lt up)
  obtain ⟨_, _, _, _, _, _, A⟩ := member_launched path ma ta
  have keys := ((L.within ju).same path A).2.2.2.2.2.2
  subst ka
  have B := (L.within ju).group path mb origin.symm site.symm
  have ne : l.index ≠ kb.index := by
    intro same
    apply out
    have equal : v = b := by rw [V.id, B.id, same]
    exact equal.symm ▸ bw
  have mv := members_of_reaches (run.started V.begins.lt)
    (run.reaches ju (Nat.le_of_lt up)) V.begins.listed
  exact ⟨v, b, ⟨l, kb, mv, mb, V.begins.taken, tb, V.origin.trans B.origin.symm,
    V.count.trans B.count.symm, ne⟩, List.prefix_refl _, bw⟩

/-- While one member still has a turn ahead, any step outside a
sibling is separated from it, even after the sibling has returned. -/
theorem MemberLaunch.beside_call (L : MemberLaunch c env ms p j st g members cells next y k)
    (V : MemberLaunch c env ms p j st g members cells next v l)
    (run : RunTo c env ms p) (ju : j < u) (ut : u < t) (lt : t < p)
    (busy : ∃ z, (ms t).strand? y = some z ∧ z.completed = false)
    (step : stepAt c env (ms u) src = some (ms (u + 1))) (out : ¬ v <+: src.concerns) :
    MemberBeside.Separated (ms u) v src.concerns := by
  have up := Nat.lt_trans ut lt
  by_cases under : y <+: src.concerns
  · have ne : l.index ≠ k.index := by
      intro same
      have eq : v = y := by rw [V.id, L.id, same]
      exact out (eq.symm ▸ under)
    have more := members_of_reaches (run.started L.begins.lt) (run.reaches ju (Nat.le_of_lt up))
    exact .inr ⟨v, y, ⟨l, k, more V.begins.listed, more L.begins.listed, V.begins.taken,
      L.begins.taken, V.origin.trans L.origin.symm, V.count.trans L.count.symm, ne⟩,
      List.prefix_refl _, under⟩
  have reach := run.started (Nat.le_of_lt up)
  have log := StrandTrace.logged reach
  obtain ⟨_, after⟩ := run.2 (u + 1) (by omega)
  have live := MemberSharedHandles.not_terminate reach step (LateSteps.goingBefore after)
  obtain ⟨_, _, move⟩ := StrandTrace.moves reach step live
  obtain ⟨z, look, _⟩ := L.record_at run ju up
  obtain ⟨_, later, _, back⟩ := (keeps_to_turn run (Nat.le_of_lt ut) lt).records _ _ look
  obtain ⟨_, here, active⟩ := busy
  cases Option.some.inj (later.symm.trans here)
  have sides := MemberBeside.sides log look (back active) move.before
    (move.adds.active _ _ rfl move.before) (fun h => under (h.pre log)) (fun h => by
      have eq := MemberBeside.noneBelow reach step live h look (back active)
      exact under (by rw [eq]; exact List.prefix_refl _))
  exact L.beside_sibling V run ju up out sides.apart

#print axioms MemberLaunch.beside_call

end Kernel.CallProof
