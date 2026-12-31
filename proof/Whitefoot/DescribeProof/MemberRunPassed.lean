module

public import Whitefoot.DescribeProof.MemberRunPhysical

/-!
# References received by a newly allocated frame

The binding did not exist before this step. Its row source is in the
predecessor, as are the allocations of every target and support place.
-/

@[expose] public section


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

/-- A newly entered ordinary frame reads its parameter at the physical
slot. Undo the target's exchange separately, since it can name a member
of the waiting caller. Use the same step for the value and its origin. -/
theorem entrySelection {p : Place} {s : StrandId} {g : Frame SourcePt}
    (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some u)
    (rows : RowsStayLocalIn c env u) (h : Located c.code u) (ready : Kernel.Ready u s g)
    (plain : g.point.inside = none) (act : g.readAct = g.act)
    (fresh : ¬ FrameStep.Allocated m g.act)
    (selected : PhysicalSelection u g.readAct x p) (root : p.root = .binding a n) :
    a ≠ g.act ∧ ∃ (d : ActId) (q : Place) (v : Held), viewNames u.running (.binding d n) = .binding a n ∧
      FrameStep.Allocated m d ∧ q.root = Root.binding d n ∧ q ∈ Held.places v ∧
      u.store.root? (.binding g.act x) = some v ∧ SuppliedBy c m src g.act v := by
  obtain ⟨_, st, lookup, _, _, _, fs, head⟩ := ready
  have mem := List.mem_of_find?_eq_some lookup
  obtain ⟨holder, q, slot, points, rfl⟩ := selected
  rw [act] at slot
  have eq := (Root.binding.inj (viewNames_injective u.running _ _
    (slot.trans (h.fixed mem head plain x).symm))).1
  subst holder
  change viewNames u.running q.root = .binding a n at root
  obtain ⟨d, target⟩ := preimageBinding _ root
  rw [target] at root
  obtain ⟨old, ne, v, get, place, made⟩ := freshSelection reach step rows fresh points target
  refine ⟨?_, d, q, v, root, old, target, place, get, made⟩
  intro same
  rw [same] at root
  exact ne (Root.binding.inj (viewNames_injective u.running _ _
    (root.trans (h.fixed mem head plain n).symm))).1

#print axioms entrySelection
#print axioms freshSelection

end Kernel.DescribeProof.MemberStacks
