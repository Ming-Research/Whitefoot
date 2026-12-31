module

public import Whitefoot.OwnProofs.ExitStoreSame
public import Whitefoot.OwnProofs.StackOrder

/-!
# What the control a row ends with leaves of a root (#1584)

Each control writes the places it names and begins or ends the activations it
names: a call, a self-tail transfer or a start begins a fresh activation, a return ends the
running one and writes the saved destinations, a creation or a further handle
writes its binding, and the other controls write no store. A root that is none of
these activations' keeps what it holds if each written place spares it
(`Spares`).
-/

@[expose] public section


namespace Kernel
namespace ControlSame

open RootKept StoreSame Strands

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

theorem scopeExit_store {es : List String} {rs : List (Place × (Owned → List ObjId))} {n : P}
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
      exact StackOrder.begins_store hb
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

/-- A self-tail transfer begins a fresh activation. -/
theorem tail_same {entry : P} {args : List (String × Held)} {rel : List (Place × (Owned → List ObjId))} {r : Root}
    (h : applyControl env m1 st f callers (.tail entry args rel) accs eff = .next m₂ e)
    (hr : ∀ y, r ≠ Root.binding (f.origin, (m1.counts f.origin).acts) y) :
    Same r m1.store m₂.store := by
  rw [tail_store h]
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
    {n : P} {r : Root}
    (h : applyControl env m1 st f callers (.create kind walk value dest n) accs eff = .next m₂ e)
    (new : r ≠ kind.root (f.origin, (m1.counts f.origin).creations))
    (hred : st.redirect = []) (hp : Spares m1.store r dest) : Same r m1.store m₂.store := by
  simp only [applyControl] at h
  split at h
  · rename_i m' hc
    cases h
    simp only [setStrand_store, setCounts_store]
    exact create_same hc new (by rw [Strand.reached_nil hred]; exact hp)
  · cases h

theorem share_ctl_same {o : ObjId} {dest : Place} {n : P} {r : Root}
    (h : applyControl env m1 st f callers (.share o dest n) accs eff = .next m₂ e)
    (hred : st.redirect = []) (hp : Spares m1.store r dest) : Same r m1.store m₂.store := by
  simp only [applyControl] at h
  split at h
  · rename_i m' hc
    cases h
    simp only [setStrand_store]
    exact share_same hc (by rw [Strand.reached_nil hred]; exact hp)
  · cases h

/-- A close writes the place of its handle alone. -/
theorem close_ctl_same {handle dest : Place} {n : P} {r : Root}
    (h : applyControl env m1 st f callers (.close handle dest n) accs eff = .next m₂ e)
    (hred : st.redirect = []) (hp : Spares m1.store r handle) : Same r m1.store m₂.store := by
  obtain ⟨m', _, closed, same, _⟩ := Strands.ctlClose_strands h
  rw [same]
  exact close_same closed (by rw [Strand.reached_nil hred]; exact hp)

/-- A close leaves only values that hold no reference. -/
theorem close_ctl_plain {handle dest : Place} {n : P}
    (h : applyControl env m1 st f callers (.close handle dest n) accs eff = .next m₂ e) :
    StackOrder.Plain m1.store m₂.store := by
  obtain ⟨m', _, closed, same, _⟩ := Strands.ctlClose_strands h
  rw [same]
  exact .close .refl closed

/-- An input writes its value at its destination. -/
theorem input_ctl_same {dest : Place} {n : P} {r : Root}
    (h : applyControl env m1 st f callers (.input dest n) accs eff = .next m₂ e)
    (hred : st.redirect = []) (hp : Spares m1.store r dest) : Same r m1.store m₂.store := by
  simp only [applyControl] at h
  split at h
  · rename_i m' hw
    cases h
    simp only [setStrand_store, setCounts_store]
    exact lifecycleWrite_same hw (by rw [Strand.reached_nil hred]; exact hp)
  · cases h

/-- What the host writes goes to the places its call names. -/
theorem given_ok {writes : List Place} {vs : List Held} {r : Root} {s : Store} (hred : st.redirect = [])
    (hw : ∀ q ∈ writes, Spares s r q) : ∀ pv ∈ (writes.map st.reached).zip vs, Spares s r pv.1 := by
  intro pv hpv
  obtain ⟨d, hd, eq⟩ := List.mem_map.mp (List.of_mem_zip hpv).1
  rw [← eq, Strand.reached_nil hred]
  exact hw d hd

/-- A call to the host that waits writes nothing in its own step; one that
does not writes what the host gives, at the places it names. -/
theorem host_ctl_same {name : String} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place}
    {n : P} {r : Root}
    (h : applyControl env m1 st f callers (.host name args waits dest writes n) accs eff = .next m₂ e)
    (hred : st.redirect = []) (hp : ∀ q ∈ dest :: writes, Spares m1.store r q) : Same r m1.store m₂.store := by
  simp only [applyControl] at h
  cases waits with
  | true =>
    simp only [↓reduceIte] at h
    split at h
    · cases h
    · cases h
      exact Same.of_eq (by simp only [setStrand_store, Machine.emit_store, setCounts_store])
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i m3 h1
      split at h
      · rename_i m4 h2
        cases h
        have s1 : Same r m1.store m3.store := by
          have s := writePairs_same (r := r) _ _ _ h1 (by
            simp only [Machine.emit_store, setCounts_store]
            exact given_ok hred fun q hq => hp q (List.mem_cons_of_mem _ hq))
          simpa only [Machine.emit_store, setCounts_store] using s
        simp only [setStrand_store]
        exact s1.trans (lifecycleWrite_same h2
          (by rw [Strand.reached_nil hred]; exact (hp dest List.mem_cons_self).keep s1))
      · cases h

/-- A strand that takes the outcome of its host call writes it at the place
the call names. -/
theorem resume_same {C : Type} [Code C P] {c : C} {m m' : Machine P} {s : StrandId} {k : Nat} {dest : Place}
    {writes : List Place} {next : P} {produced : Option Held} {r : Root} (hend : m.ended = none)
    (hs : m.strand? s = some st) (hc : st.completed = false) (hx : m.exhausted env = false)
    (hp : st.pending = []) (hm : st.mode = .host k dest writes next produced) (hred : st.redirect = [])
    (h : stepStrand c env m s = .next m' e) (hd : Spares m.store r dest) : Same r m.store m'.store := by
  obtain ⟨v, m₁, _, hw, rfl⟩ := HostCalls.resume_step hend hs hc hx hp hm h
  have s := lifecycleWrite_same (r := r) hw (by
    rw [Machine.emit_store, Strand.reached_nil hred]
    exact hd)
  rw [Machine.emit_store] at s
  exact s

/-- The host's production of an outcome writes at the places the call lets
the host write. -/
theorem production_same {C : Type} [Code C P] {c : C} {m m' : Machine P} {s : StrandId} {k : Nat} {dest : Place}
    {writes : List Place} {next : P} {r : Root} (step : stepAt c env m (.host s) = some m')
    (hs : m.strand? s = some st) (hm : st.mode = .host k dest writes next none) (hred : st.redirect = [])
    (hw : ∀ q ∈ writes, Spares m.store r q) : Same r m.store m'.store := by
  obtain ⟨st', k', dest', writes', next', n, _, hs', _, hm', hn, rfl⟩ := Strands.stepAt_host step
  obtain rfl := Option.some.inj (hs.symm.trans hs')
  rw [hm] at hm'
  cases hm'
  obtain ⟨w, hp, rfl⟩ := HostCalls.produce_step hn
  have s := writePairs_same (r := r) _ _ _ hp (by
    rw [Machine.emit_store]
    exact given_ok hred hw)
  rw [Machine.emit_store] at s
  exact s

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
       first | rfl | (simp only [setStrand_store, Machine.emit_store]; done))
    | (rename_i hw
       cases h
       simp only [setStrand_store]
       exact lifecycleWrite_same hw (.other fun eq => hact _ eq.symm))
    | (cases h
       simp only [setStrand_store]
       exact drop_pairs_same ‹writePairs _ _ _ _ = .ok _› hact (pairs_ok hred hd))
    | (cases h
       simp only [setStrand_store, Machine.lastReturn_store]
       split
       · exact Same.refl _ _
       · exact dropActivation_same _ _ hact)
    | (exfalso; simp_all)

end ControlSame
end Kernel
