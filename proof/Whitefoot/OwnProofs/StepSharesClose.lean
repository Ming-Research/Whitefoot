module

public import Whitefoot.OwnProofs.CloseStep
public import Whitefoot.OwnProofs.StepSharesBinds
public import Whitefoot.OwnProofs.StepSharesOwed

/-!
# The shared targets across the row that closes a handle (#1899)

After its row a close consumes the binding of its handle, which holds no
reference. The analysis holds that binding dead after the node, so no reference
it holds valid selects it or depends on a key set in it
(`RowControl.dead_away`). No frame that waits and no other strand reads a
binding of the closing frame. The strand goes on along the node's edge
(`SharesKept.moved_lands`).
-/

@[expose] public section


namespace Kernel
namespace StepShares

open RowShares SharesKept

/-- `CloseStepShares`, for every program. -/
theorem _root_.Kernel.closeStepShares : CloseStepShares := by
  intro C P Ty _ _ R m m' s st f callers store evs handle dest n hfrom hp hm hfr hres
  have reach := hfrom.1
  have live := live_of hfrom
  have hs := hfrom.2.2.1
  have run := running_of hfrom hp hm hfr
  have sid : st.id = s := ExitOthers.strand_id hs
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have fid : R.order.home f.act.1 = s :=
    (ExitHistory.frame_ids reach live mem f (by rw [hfr]; exact List.mem_cons_self)).trans sid
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of reach run hres
  obtain ⟨x, y, _, rfl, rfl, dead, _⟩ := RowControl.close_names reach hfrom.2.2.2.2.2.1 run hfr hres at'
  have other : ∀ o hd k, Control.close (P := P) (Place.binding f.act y) (Place.binding f.act x) n ≠
      .atomicBegin o hd k := fun _ _ _ eq => by cases eq
  have after := after_row reach hfrom.2.2.2.2.2.1 run hfr hres at' (at'.unbegun other)
  let d : RowDone C P Ty := contextOf reach hfrom.2.2.2.2.2.1 run hfr hres at'
  obtain ⟨o, mc, pend, e, get, put, unchanged, _, eq, _⟩ :=
    RowControl.close_step d (m' := m') hfrom hfr (y := y) (dest := Place.binding f.act x) (n := n) rfl
  have get : store.root? (.binding f.act y) = some (.owned (.handle o)) := get
  have release : ConsumeKeeps.Released (.binding f.act y) store m'.store := ConsumeKeeps.Released.of_put put
  have plain : ConsumeKeeps.NoRef (.binding f.act y) store := by
    intro v hv
    rw [get] at hv
    cases hv
    rfl
  have strands : m'.strands = Strands.setL m.strands
      { st with steps := st.steps + 1, frames := { f with point := n } :: callers, pending := pend } := by
    rw [eq]
    show (mc.setStrand _).strands = _
    rw [Strands.setStrand_strands, unchanged]
    rfl
  have own := own_strand hfrom strands sid
  have wf : rangesWellFormed m'.store = true := released_ranges release after.ranges
  have types : R.rootTy st.frames m'.store = R.rootTy st.frames store :=
    StrandLocal.stackRootTy_congr release.sameOn st.frames fun g _ => release.bindRead plain g.act
  have order := StackOrder.activationOrder reach mem
  rw [hfr] at order
  have older : ∀ g ∈ callers, R.order.rank g.act < R.order.rank f.act := fun g hg => ((List.pairwise_cons.mp order).1 g hg).2
  obtain ⟨k, next, edge⟩ : Strands.EdgeTo R.nodeOf fn node n := (RowControl.control_edge d).2
  obtain ⟨G, shared⟩ := after.frame (at'.no_begin other)
  have stays : ∀ g ∈ st.frames, FrozenBindings.FrozenKept store m'.store g.act := fun g hg =>
    FrozenFrames.control_kept hfrom run hfr hres hg
  refine allShare_step hfrom strands sid wf (fun t o' ne ho _ r reads => ?_)
    (fun t o _ before => FrozenFrames.step_kept hfrom t o before)
    (moved_lands (G := G) hfrom hfr own rfl rfl at'.point at'.body at'.atNode at'.left next
      (RowControl.edge_cases edge) wf (fun z hz valid _ => ?_)
      (apart_kept (release.refs plain f.act) shared.2.2) fun g hg => ?_)
  · refine (release.root r ?_).trans ((row_unread reach hfrom.2.1 run hfr hres ne ho).root r reads)
    rintro rfl
    have mine : R.order.home f.act.1 = t := reads
    exact ne (mine.symm.trans fid)
  · refine (holder_of_frame shared hz valid).kept (fun _ => rfl) (output_paths d at'.output z hz) after.ranges
      (release.refs plain f.act) (stays f (by rw [hfr]; exact List.mem_cons_self)) ?_ fun r _ _ => congrFun types r
    rintro r _ ⟨held, ts, root, targets, sel⟩
    refine release.root r fun same => ?_
    obtain ⟨one, base⟩ := ConsumeKeeps.heldAvoids_roots (RowControl.dead_away d dead z hz valid held root) targets
    exact of_points (Z := fun r => r ≠ .binding f.act y) ⟨one, base⟩ sel same
  · have sub : g ∈ st.frames := by rw [hfr]; exact List.mem_cons_of_mem _ hg
    refine Keeps.kept reach after.ranges (release.refs plain g.act) (stays g sub) (fun r _ named => ?_)
      (fun r _ _ => congrFun types r) (after.keeps g hg)
    obtain ⟨acc, _⟩ := named_at reach live hs sub (named_back live hfrom.2.2.2.2.1 hs hfr after hg named)
    refine release.root r ?_
    rintro rfl
    exact Nat.not_le_of_lt (older g hg) (ExitFacts.accessible.le acc)

end StepShares
end Kernel
