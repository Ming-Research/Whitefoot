import Whitefoot.DescribeProof.MemberRunPhysical

/-!
# References received by a newly allocated frame

The binding did not exist before this step. Its row source is in the
predecessor, as are the allocations of every target and support place.
-/

namespace Kernel.DescribeProof.MemberStacks

open FrameReach

variable {c : Started SiteCode} {env : Env} {m u : Machine SourcePt} {src : StepSource}
  {b a : ActId} {x n : String}

theorem placeNamed {v : Held} {p : Place} (mem : p ∈ v.places) : p.root ∈ v.rootsNamed := by
  cases v with
  | owned => cases mem
  | ref q ks =>
    change p ∈ q :: ks at mem
    rcases List.mem_cons.mp mem with rfl | key
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem key)
  | range base es ks =>
    change p ∈ es ++ base.toPlace :: ks at mem
    rcases List.mem_append.mp mem with element | rest
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem element))
    rcases List.mem_cons.mp rest with rfl | key
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem key))

theorem freshSelection {p : Place}
    (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some u)
    (rows : RowsStayLocalIn c env u) (fresh : ¬ FrameStep.Allocated m b)
    (points : Parameters.PointsTo u.store b x p) (root : p.root = .binding a n) :
    FrameStep.Allocated m a ∧ a ≠ b ∧
      ∃ v, u.store.root? (.binding b x) = some v ∧ p ∈ v.places ∧ SuppliedBy c m src b v := by
  obtain ⟨v, ts, get, targets, selected⟩ := points
  have mem : p ∈ v.places := by
    rw [Held.places, targets, Option.getD_some]
    exact List.mem_append.mpr (Parameters.points_place selected)
  have prior := MemberRestriction.localRows (.step _ _ _ src step (.refl _)) rows
  have refs := refs_reaches prior reach
  have old := allocatedTargets (Code.entryStart_formed (P := SourcePt) c) prior reach
  have named := placeNamed mem
  rw [root] at named
  have bound := old.before refs reach step (supplied rows refs reach step (.refl _)) get a n named
  refine ⟨bound, fun eq => fresh (eq ▸ bound), v, get, mem, ?_⟩
  apply (suppliedBy reach step rows get (fun e => by rw [e] at mem; cases mem)).resolve_left
  intro same
  have inv := (struct_reaches reach).inv
  exact fresh (inv.acts _ (inv.bound b x (by rw [same]; rfl)))

#print axioms freshSelection

end Kernel.DescribeProof.MemberStacks
