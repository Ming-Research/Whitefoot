import Whitefoot.OwnProofs.ExitStoreSame
import Whitefoot.OwnProofs.StackOrder

/-!
# What the control a row ends with leaves of a reference-valued root (#1584)

Each control writes the places it names and begins or ends the activations it
names: a call or a start begins a fresh activation, a return ends the
running one and writes the saved destinations, a creation or a further handle
writes its binding, and the other controls write no store. A root that holds a
reference and is none of these keeps what it holds.
-/

namespace Kernel
namespace ControlSame

open RootKept StoreSame

variable {P : Type} {env : Env} {m1 m₂ : Machine P} {st : Strand P} {f : Frame P}
  {callers : List (Frame P)} {accs : List Access} {eff e : List Effect}

theorem setStrand_store (m : Machine P) (st : Strand P) : (m.setStrand st).store = m.store := rfl

theorem setCounts_store (m : Machine P) (o : StrandId) (k : Counts) :
    (m.setCounts o k).store = m.store := rfl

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
    | (cases h; first | rfl | simp only [setStrand_store, Machine.emit_store])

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
      simp only [setStrand_store]
      exact StackOrder.begin_store hb
    · cases h

theorem atomicEnd_store {n : P}
    (h : applyControl env m1 st f callers (.atomicEnd n) accs eff = .next m₂ e) :
    m₂.store = m1.store := by
  simp only [applyControl] at h
  split at h
  · rename_i m' pend hc
    cases h
    simp only [setStrand_store]
    exact StackOrder.complete_store _ hc
  · cases h

/-- A call begins a fresh activation. -/
theorem call_same {entry resume : P} {args : List (String × Held)} {dests : List Place} {r : Root}
    (h : applyControl env m1 st f callers (.call entry args dests resume) accs eff = .next m₂ e)
    (hr : ∀ y, r ≠ Root.binding (f.origin, (m1.counts f.origin).acts) y) :
    Same r m1.store m₂.store := by
  simp only [applyControl] at h
  cases h
  simp only [setStrand_store, setCounts_store, Machine.emit_store]
  exact bindArgs_same _ _ _ hr

/-- A start begins the started strand's first activation. -/
theorem start_same {entry n : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} {r : Root}
    (h : applyControl env m1 st f callers (.start entry args dest n walk) accs eff = .next m₂ e)
    (hr : ∀ y, r ≠ Root.binding (f.origin ++ [(m1.counts f.origin).started], 0) y) :
    Same r m1.store m₂.store := by
  simp only [applyControl] at h
  cases h
  simp only [setStrand_store, setCounts_store, Machine.emit_store]
  exact bindArgs_same _ _ _ hr

theorem create_ctl_same {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned} {dest : Place}
    {n : P} {r : Root} {q : Place}
    (h : applyControl env m1 st f callers (.create kind walk value dest n) accs eff = .next m₂ e)
    (hr : m1.store.root? r = some (.ref q)) (hb : ∃ a x, r = Root.binding a x)
    (hred : st.redirect = []) (hne : dest.path = [] → dest.root ≠ r) : Same r m1.store m₂.store := by
  simp only [applyControl] at h
  split at h
  · rename_i m' hc
    cases h
    simp only [setStrand_store, setCounts_store]
    exact create_same hc hr hb (by rw [Strand.reached_nil hred]; exact hne)
  · cases h

theorem share_ctl_same {o : ObjId} {dest : Place} {n : P} {r : Root} {q : Place}
    (h : applyControl env m1 st f callers (.share o dest n) accs eff = .next m₂ e)
    (hr : m1.store.root? r = some (.ref q)) (hred : st.redirect = [])
    (hne : dest.path = [] → dest.root ≠ r) : Same r m1.store m₂.store := by
  simp only [applyControl] at h
  split at h
  · rename_i m' hc
    cases h
    simp only [setStrand_store]
    exact share_same hc hr (by rw [Strand.reached_nil hred]; exact hne)
  · cases h

/-- The pairs a return writes are at the destinations. -/
theorem pairs_ok {dests : List Place} {rs : List Owned} {received : Bool} {st : Strand P} {r : Root}
    (hred : st.redirect = []) (hd : ∀ p ∈ dests, p.path = [] → p.root ≠ r) :
    ∀ pv ∈ (if received = true then (dests.map st.reached).zip (rs.map Held.owned) else []),
      pv.1.path = [] → pv.1.root ≠ r := by
  intro pv hpv
  split at hpv
  · obtain ⟨h1, _⟩ := List.of_mem_zip hpv
    obtain ⟨d, hdm, hdeq⟩ := List.mem_map.mp h1
    rw [← hdeq, Strand.reached_nil hred]
    exact hd d hdm
  · simp at hpv

theorem drop_pairs_same {m u : Machine P} {act : ActId} {s : StrandId} {holding : List ObjId}
    {ks : List EvKind} {pairs : List (Place × Held)} {r : Root} {q : Place}
    (hw : writePairs ((m.emit s ks).dropActivation act) s holding pairs = .ok u)
    (hr : m.store.root? r = some (.ref q)) (hact : ∀ y, r ≠ Root.binding act y)
    (hp : ∀ pv ∈ pairs, pv.1.path = [] → pv.1.root ≠ r) : Same r m.store u.store := by
  have s0 : Same r m.store ((m.emit s ks).dropActivation act).store := by
    rw [Machine.dropActivation_store, Machine.emit_store]
    exact dropActivation_same _ _ hact
  have hr0 : ((m.emit s ks).dropActivation act).store.root? r = some (.ref q) :=
    Eq.trans (show ((m.emit s ks).dropActivation act).store.root? r = m.store.root? r from s0) hr
  exact s0.trans (writePairs_same pairs _ u hw hr0 hp)

/-- A return ends its activation and writes the saved destinations. -/
theorem ret_same {rs : List Owned} {r : Root} {q : Place}
    (h : applyControl env m1 st f callers (.ret rs) accs eff = .next m₂ e)
    (hr : m1.store.root? r = some (.ref q)) (hred : st.redirect = [])
    (hact : ∀ y, r ≠ Root.binding f.act y)
    (hd : ∀ p ∈ f.dests, p.path = [] → p.root ≠ r) : Same r m1.store m₂.store := by
  simp only [applyControl] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       refine Same.of_eq ?_
       first | rfl | (simp only [setStrand_store, Machine.emit_store]; done))
    | (rename_i hw
       cases h
       simp only [setStrand_store]
       exact lifecycleWrite_same hw hr (fun _ eq => hact _ eq.symm))
    | (cases h
       simp only [setStrand_store]
       exact drop_pairs_same ‹writePairs _ _ _ _ = .ok _› hr hact (pairs_ok hred hd))
    | (obtain ⟨h1, -⟩ := h
       subst h1
       simp only [setStrand_store, Machine.lastReturn_store]
       split
       · exact Same.refl _ _
       · exact dropActivation_same _ _ hact)
    | (exfalso; simp_all)

end ControlSame
end Kernel
