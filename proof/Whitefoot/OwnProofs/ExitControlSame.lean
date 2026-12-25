import Whitefoot.OwnProofs.ExitStoreSame
import Whitefoot.OwnProofs.StackOrder

/-!
# What the control a row ends with leaves of a root (#1584)

Each control writes the places it names and begins or ends the activations it
names: a call or a start begins a fresh activation, a return ends the
running one and writes the saved destinations, a creation or a further handle
writes its binding, and the other controls write no store. A root that is none of
these activations' keeps what it holds if each written place spares it
(`Spares`).
-/

namespace Kernel
namespace ControlSame

open RootKept StoreSame

variable {P : Type} {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P}
  {callers : List (Frame P)} {accs : List Access} {eff e : List Effect}

theorem goto_store {n : P} (h : applyControl env m1 st f callers (.goto n) accs eff = .next m₂ e) :
    m₂.store = m1.store := by
  simp only [applyControl] at h
  cases h
  rfl

theorem scopeExit_store {es : List Root} {rs : List (Place × (Owned → List ObjId))} {n : P}
    (h : applyControl env m1 st f callers (.scopeExit es rs n) accs eff = .next m₂ e) :
    m₂.store = m1.store := by
  simp only [applyControl] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; first | rfl | simp only [Machine.setStrand_store, Machine.emit_store])

theorem join_store {n : P} (h : applyControl env m1 st f callers (.join n) accs eff = .next m₂ e) :
    m₂.store = m1.store := by
  simp only [applyControl] at h
  cases h
  rfl

theorem joinOne_store {dest : Place} {n : P}
    (h : applyControl env m1 st f callers (.joinOne dest n) accs eff = .next m₂ e) :
    m₂.store = m1.store := by
  simp only [applyControl] at h
  split at h
  · cases h
    rfl
  · cases h

theorem atomicBegin_store {o : ObjId} {hd : Atomic} {n : P}
    (h : applyControl env m1 st f callers (.atomicBegin o hd n) accs eff = .next m₂ e) :
    m₂.store = m1.store := by
  simp only [applyControl] at h
  split at h
  · cases h
  · split at h
    · rename_i m' hb
      cases h
      simp only [Machine.setStrand_store]
      exact ReleaseOwners.begin_store hb
    · cases h

theorem atomicEnd_store {n : P}
    (h : applyControl env m1 st f callers (.atomicEnd n) accs eff = .next m₂ e) :
    m₂.store = m1.store := by
  simp only [applyControl] at h
  split at h
  · rename_i m' pend hc
    cases h
    simp only [Machine.setStrand_store]
    exact StackOrder.complete_store _ hc
  · cases h

/-- A call begins a fresh activation. -/
theorem call_same {entry resume : P} {args : List (String × Held)} {dests : List Place} {r : Root}
    (h : applyControl env m1 st f callers (.call entry args dests resume) accs eff = .next m₂ e)
    (hr : ∀ y, r ≠ Root.binding (f.origin, (m1.counts f.origin).acts) y) :
    Same r m1.store m₂.store := by
  simp only [applyControl] at h
  cases h
  simp only [Machine.setStrand_store, Machine.setCounts_store, Machine.emit_store]
  exact bindArgs_same _ _ _ hr

/-- A start begins the started strand's first activation. -/
theorem start_same {entry n : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} {r : Root}
    (h : applyControl env m1 st f callers (.start entry args dest n walk) accs eff = .next m₂ e)
    (hr : ∀ y, r ≠ Root.binding (f.origin ++ [(m1.counts f.origin).started], 0) y) :
    Same r m1.store m₂.store := by
  simp only [applyControl] at h
  cases h
  simp only [Machine.setStrand_store, Machine.setCounts_store, Machine.emit_store]
  exact bindArgs_same _ _ _ hr

theorem create_ctl_same {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned} {dest : Place}
    {n : P} {r : Root}
    (h : applyControl env m1 st f callers (.create kind walk value dest n) accs eff = .next m₂ e)
    (new : r ≠ kind.root (f.origin, (m1.counts f.origin).creations))
    (hred : st.redirect = []) (hp : Spares m1.store r dest) : Same r m1.store m₂.store := by
  simp only [applyControl] at h
  split at h
  · rename_i m' hc
    cases h
    simp only [Machine.setStrand_store, Machine.setCounts_store]
    exact create_same hc new (by rw [Strand.reached_nil hred]; exact hp)
  · cases h

theorem share_ctl_same {o : ObjId} {dest : Place} {n : P} {r : Root}
    (h : applyControl env m1 st f callers (.share o dest n) accs eff = .next m₂ e)
    (hred : st.redirect = []) (hp : Spares m1.store r dest) : Same r m1.store m₂.store := by
  simp only [applyControl] at h
  split at h
  · rename_i m' hc
    cases h
    simp only [Machine.setStrand_store]
    exact share_same hc (by rw [Strand.reached_nil hred]; exact hp)
  · cases h

/-- The pairs a return writes are at the destinations. -/
theorem pairs_ok {dests : List Place} {rs : List Owned} {received : Bool} {st : Strand P} {r : Root}
    {s : Store} (hred : st.redirect = []) (hd : ∀ p ∈ dests, Spares s r p) :
    ∀ pv ∈ (if received = true then (dests.map st.reached).zip (rs.map Held.owned) else []),
      Spares s r pv.1 := by
  intro pv hpv
  split at hpv
  · obtain ⟨h1, _⟩ := List.of_mem_zip hpv
    obtain ⟨d, hdm, hdeq⟩ := List.mem_map.mp h1
    rw [← hdeq, Strand.reached_nil hred]
    exact hd d hdm
  · simp at hpv

theorem drop_pairs_same {m u : Machine P} {act : ActId} {s : StrandId} {holding : List ObjId}
    {ks : List EvKind} {pairs : List (Place × Held)} {r : Root}
    (hw : writePairs ((m.emit s ks).dropActivation act) s holding pairs = .ok u)
    (hact : ∀ y, r ≠ Root.binding act y) (hp : ∀ pv ∈ pairs, Spares m.store r pv.1) : Same r m.store u.store := by
  have s0 : Same r m.store ((m.emit s ks).dropActivation act).store := by
    rw [Machine.dropActivation_store, Machine.emit_store]
    exact dropActivation_same _ _ hact
  exact s0.trans (writePairs_same pairs _ u hw fun pv hpv => (hp pv hpv).keep s0)

/-- A return ends its activation and writes the saved destinations. -/
theorem ret_same {rs : List Owned} {r : Root}
    (h : applyControl env m1 st f callers (.ret rs) accs eff = .next m₂ e)
    (hred : st.redirect = []) (hact : ∀ y, r ≠ Root.binding f.act y)
    (hd : ∀ p ∈ f.dests, Spares m1.store r p) : Same r m1.store m₂.store := by
  simp only [applyControl] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       refine Same.of_eq ?_
       first | rfl | (simp only [Machine.setStrand_store, Machine.emit_store]; done))
    | (rename_i hw
       cases h
       simp only [Machine.setStrand_store]
       exact lifecycleWrite_same hw (.other fun eq => hact _ eq.symm))
    | (cases h
       simp only [Machine.setStrand_store]
       exact drop_pairs_same ‹writePairs _ _ _ _ = .ok _› hact (pairs_ok hred hd))
    | (cases h
       simp only [Machine.setStrand_store, Machine.lastReturn_store]
       split
       · exact Same.refl _ _
       · exact dropActivation_same _ _ hact)
    | (exfalso; simp_all)

end ControlSame
end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

namespace Kernel.ControlSame
export Kernel.Machine (setCounts_store setStrand_store)
end Kernel.ControlSame
