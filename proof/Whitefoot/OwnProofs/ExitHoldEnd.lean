module

public import Whitefoot.OwnProofs.ExitHoldPend
public import Whitefoot.OwnProofs.ExitHoldRow

/-!
# The end of an atomic statement keeps the invariant of holding (#1584)

The end of a statement leaves the strand holding nothing and its frame at a node that is
open at no statement, so the object the strand held is no longer named by the stack. The
releases the end owes are the end of life of the objects the statement held.
-/

@[expose] public section


namespace Kernel
namespace Hold

open ExitFacts BinderSet Pr Strands ControlSame

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

omit [DecidableEq Ty] in
/-- A node whose last event ends a statement is in a body with atomic events. -/
theorem hasAtomic_of_end {b : Body Ty} {j : Nat} {node : Node Ty} {x : String}
    (hn : b.nodes[j]? = some node) (hl : node.evs.getLast? = some (Ev.atomicEnd x)) :
    b.hasAtomic = true := by
  unfold Body.hasAtomic
  exact List.any_eq_true.mpr ⟨node, List.mem_of_getElem? hn,
    List.any_eq_true.mpr ⟨_, Ev.mem_of_getLast? hl, rfl⟩⟩

section Controls

variable {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store} {M1 m₂ : Machine P}
  {fn j : Nat} {b : Body Ty} {node : Node Ty} {env : Env} {accs : List Access} {eff e : List Effect}

/-- An end leaves the strand holding nothing, at the end's successor, owing the ends of
life of the objects it held before what it owed. -/
theorem atomicEnd_out {n : P}
    (h : applyControl env M1 st f callers (.atomicEnd n) accs eff = .next m₂ e) :
    ∃ pend, (∀ it ∈ pend, ∃ o' r, it = Pending.endOfLife o' r) ∧
      m₂.strands = setL M1.strands
        { st with holding := [], readOnly := false, frames := { f with point := n } :: callers,
                  pending := pend ++ st.pending } := by
  simp only [applyControl] at h
  split at h
  · rename_i m' pend hc
    cases h
    exact ⟨pend, completeStatement_pend _ _ _ _ hc,
      by rw [setStrand_strands, OwnStep.complete_strands _ hc]⟩
  · cases h

omit [Code C P] [DecidableEq Ty] in
theorem atomicEnd_inv {n : P} (hinv : HoldInv R m)
    (S : RowStep R m st f callers u (.atomicEnd n) M1 fn j b node)
    {pendingWindows : List (ActId × List WindowExtent)}
    (hss : applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1, windows := pendingWindows } f callers
      (.atomicEnd n) accs eff = .next m₂ e) : HoldInv R m₂ := by
  obtain ⟨pend, hpend, h2⟩ := atomicEnd_out hss
  rw [S.hM1s] at h2
  obtain ⟨st', hs, hid, hfr', hh', hmode', hpe⟩ : ∃ st' : Strand P, m₂.strands = setL m.strands st' ∧
      st'.id = st.id ∧ st'.frames = { f with point := n } :: callers ∧ st'.holding = [] ∧
      st'.mode = .run ∧ st'.pending = pend ++ st.pending :=
    ⟨_, h2, rfl, rfl, rfl, S.hmode, rfl⟩
  have hst : m₂.store = u := (atomicEnd_store hss).trans S.hM1
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store := fun a x hp =>
    (S.roots a x hp).1.trans (RootKept.Same.of_eq hst)
  obtain ⟨hedge, xe, hlast⟩ := S.rf.edge
  obtain ⟨k, hk, hedge⟩ := hedge
  have sh0 := hinv.sh st S.hmem
  rw [S.hfr] at sh0
  have ha : b.hasAtomic = true := hasAtomic_of_end S.rf.hn hlast
  obtain ⟨l, hl⟩ := label_of_sh sh0 S.rf.point S.rf.body ha
  have hel := end_labels S.rf.closed S.rf.edges ha S.rf.hn hl S.rf.steps hlast hedge
  rw [hel.1] at hl
  obtain ⟨_, hrest⟩ := (sh_cons_open S.rf.point S.rf.body ha hl).mp sh0
  have sh1 : stackHolding R m.store ({ f with point := n } :: callers) [] :=
    (sh_cons_closed (f := { f with point := n }) hk S.rf.body ha hel.2).mpr hrest
  have sh' : stackHolding R m₂.store st'.frames st'.holding := by
    rw [hfr', hh']
    refine sh_congr (store := m.store) _ _ ?_ sh1
    intro g hg x ho
    rcases List.mem_cons.mp hg with e1 | hc
    · rw [e1] at ho
      exact (not_open_of_closed (g := { f with point := n }) hk S.rf.body hel.2 ho).elim
    · exact same g.act x ⟨st, S.hmem, g, by rw [S.hfr]; exact List.mem_cons_of_mem _ hc, rfl,
        Or.inl ho⟩
  have pn' : PNs R st' := by
    intro g rest hfr2 p w hit
    rw [hpe, S.hpend0, List.append_nil] at hit
    obtain ⟨o', r, hr⟩ := hpend _ hit
    cases hr
  have hprS : ∀ a x, PrS R st' a x → Pr R m a x := by
    intro a x hp
    obtain ⟨g, hg, hact, hop⟩ := hp
    rw [hfr'] at hg
    rcases hop with ho | ⟨⟨o', hd', seen', next', hm'⟩, _⟩
    · rcases List.mem_cons.mp hg with e1 | hc
      · rw [e1] at ho
        exact (not_open_of_closed (g := { f with point := n }) hk S.rf.body hel.2 ho).elim
      · exact ⟨st, S.hmem, g, by rw [S.hfr]; exact List.mem_cons_of_mem _ hc, hact, Or.inl ho⟩
    · rw [hmode'] at hm'
      cases hm'
  exact set_inv hinv S.hmem hs hid same hprS (da_head S.hfr hfr' rfl) sh' (wr_run hmode')
    (wl_run hmode') pn'

end Controls

end Hold
end Kernel
