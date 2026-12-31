module

public import Whitefoot.OwnProofs.ExitHoldBase

/-!
# A row step whose strand's head frame moves keeps the invariant of holding (#1584)

The control of most rows leaves the strand's frames as they were but for the head
frame, which goes on at another node of its function, and perhaps the strand's mode
or queue. `head_inv` states what the invariant needs of such a step: the strand's stack
is read at the same label (so the strand holds what it held), the roots of open and
awaited statements keep what they hold, and the strand's mode awaits no statement or
awaits a join whose node has the label of its next node.
-/

@[expose] public section


namespace Kernel
namespace Hold

open ExitFacts BinderSet Pr Strands

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-! ## The labels a node's events give its successors -/

omit [Code C P] [DecidableEq Ty] in
/-- A head frame of a stack that holds what the invariant says is at a labelled node. -/
theorem label_of_sh {store : Store} {f : Frame P} {rest : List (Frame P)} {objs : List ObjId}
    {fn j : Nat} {b : Body Ty} (h : stackHolding R store (f :: rest) objs)
    (h1 : R.nodeOf f.point = some (fn, j)) (h2 : R.prog[fn]? = some b) (ha : b.hasAtomic = true) :
    ∃ l, (b.opensOnEntry[j]?).bind id = some l := by
  cases hl : (b.opensOnEntry[j]?).bind id with
  | none => exact absurd h (sh_cons_unlabelled h1 h2 ha hl)
  | some l => exact ⟨l, rfl⟩

omit [DecidableEq Ty] in
/-- An edge out of a labelled node leads to a node labelled with what the node's last
event leaves open. -/
theorem label_out {b : Body Ty} {j k : Nat} {node : Node Ty} {o : Option String} {e : Ev Ty}
    (closed : b.atomicsClosed = true) (formed : b.edgesFormed = true) (atomic : b.hasAtomic = true)
    (hn : b.nodes[j]? = some node) (hl : (b.opensOnEntry[j]?).bind id = some o)
    (steps : ∀ e ∈ node.evs.dropLast, e.endsStep = false) (hlast : node.evs.getLast? = some e)
    (edge : (node.succ.contains k || node.back == some k) = true) :
    ∃ out, Ev.openAfter o e = some out ∧ (b.opensOnEntry[k]?).bind id = some out := by
  simp only [Bool.or_eq_true, beq_iff_eq] at edge
  rcases edge with hs | hback
  · obtain ⟨out, hout, hk⟩ := Body.label_forward closed formed hn hl hs
    exact ⟨out, Guards.openAfter_last steps hlast hout, hk⟩
  · obtain ⟨out, hout, hk⟩ := Body.openAfter_backedge closed atomic hn hl hback
    exact ⟨out, Guards.openAfter_last steps hlast hout, hk⟩

omit [DecidableEq Ty] in
/-- A node that begins a statement is closed on entry and its successors are open at it. -/
theorem begin_labels {b : Body Ty} {j k : Nat} {node : Node Ty} {o : Option String} {x : String}
    {h : RPlace Ty} {gd : AtomicHead Ty}
    (closed : b.atomicsClosed = true) (formed : b.edgesFormed = true) (atomic : b.hasAtomic = true)
    (hn : b.nodes[j]? = some node) (hl : (b.opensOnEntry[j]?).bind id = some o)
    (steps : ∀ e ∈ node.evs.dropLast, e.endsStep = false)
    (hlast : node.evs.getLast? = some (Ev.atomicBegin x h gd))
    (edge : (node.succ.contains k || node.back == some k) = true) :
    o = none ∧ (b.opensOnEntry[k]?).bind id = some (some x) := by
  obtain ⟨out, hout, hk⟩ := label_out closed formed atomic hn hl steps hlast edge
  simp only [Ev.openAfter] at hout
  by_cases hno : o.isNone = true
  · rw [ite_eq_left hno] at hout
    refine ⟨?_, ?_⟩
    · cases o with
      | none => rfl
      | some _ => simp at hno
    · rw [hk, ← Option.some.inj hout]
  · rw [ite_eq_right hno] at hout
    cases hout

omit [DecidableEq Ty] in
/-- A node that ends a statement is open at the statement on entry and its successors
are closed. -/
theorem end_labels {b : Body Ty} {j k : Nat} {node : Node Ty} {o : Option String} {x : String}
    (closed : b.atomicsClosed = true) (formed : b.edgesFormed = true) (atomic : b.hasAtomic = true)
    (hn : b.nodes[j]? = some node) (hl : (b.opensOnEntry[j]?).bind id = some o)
    (steps : ∀ e ∈ node.evs.dropLast, e.endsStep = false)
    (hlast : node.evs.getLast? = some (Ev.atomicEnd x))
    (edge : (node.succ.contains k || node.back == some k) = true) :
    o = some x ∧ (b.opensOnEntry[k]?).bind id = some none := by
  obtain ⟨out, hout, hk⟩ := label_out closed formed atomic hn hl steps hlast edge
  simp only [Ev.openAfter] at hout
  by_cases hno : (o == some x) = true
  · rw [ite_eq_left hno] at hout
    exact ⟨beq_iff_eq.mp hno, by rw [hk, ← Option.some.inj hout]⟩
  · rw [ite_eq_right hno] at hout
    cases hout

/-! ## A step that moves the head frame -/

omit [Code C P] [DecidableEq Ty] in
/-- A step that replaces a strand by one whose head frame is at another node of the same
function with the same label, with the same activation and saved destinations, whose mode
awaits no statement and awaits a join only at a node with its next node's label, and whose
queue adds no release of a statement's binding, keeps the invariant where the roots of
open and awaited bindings keep what they hold. -/
theorem head_inv {m₂ : Machine P} {st st' : Strand P} {f f' : Frame P} {callers : List (Frame P)}
    {fn j k : Nat} {b : Body Ty} (hinv : HoldInv R m) (hmem : st ∈ m.strands)
    (hs : m₂.strands = setL m.strands st') (hid : st'.id = st.id)
    (hfr : st.frames = f :: callers) (hfr' : st'.frames = f' :: callers)
    (hact : f'.act = f.act) (hdests : f'.dests = f.dests) (hh : st'.holding = st.holding)
    (h1 : R.nodeOf f.point = some (fn, j)) (h1' : R.nodeOf f'.point = some (fn, k))
    (hb : R.prog[fn]? = some b)
    (hlab : b.hasAtomic = true → (b.opensOnEntry[k]?).bind id = (b.opensOnEntry[j]?).bind id)
    (hna : ∀ o hd seen next, st'.mode ≠ .atomic o hd seen next)
    (hwl : ∀ ids next g rest, st'.mode = .joining ids [] next → st'.frames = g :: rest →
      ∀ fn j k b, R.nodeOf g.point = some (fn, j) → R.nodeOf next = some (fn, k) →
        R.prog[fn]? = some b → b.hasAtomic = true →
          (b.opensOnEntry[k]?).bind id = (b.opensOnEntry[j]?).bind id)
    (hpend : ∀ it ∈ st'.pending, it ∈ st.pending ∨
      ∀ q w, it = Pending.release q w → ∀ x, q.root = .binding f.act x → x ∉ b.atomicBinders)
    (same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m₂.store) :
    HoldInv R m₂ := by
  have hfm : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
  have hprS : ∀ a x, PrS R st' a x → Pr R m a x := by
    intro a x hp
    obtain ⟨g, hg, hact', hop⟩ := hp
    rcases hop with ho | ⟨⟨o, hd, seen, next, hm'⟩, _⟩
    · rw [hfr'] at hg
      rcases List.mem_cons.mp hg with he | hr
      · rw [he] at ho hact'
        obtain ⟨fn', j', b', hn', hb', ha', t, hl', bound⟩ := ho
        have e1 : (fn, k) = (fn', j') := Option.some.inj (h1'.symm.trans hn')
        have efn : fn = fn' := (Prod.mk.inj e1).1
        have ek : k = j' := (Prod.mk.inj e1).2
        rw [← efn] at hb'
        have eb : b = b' := Option.some.inj (hb.symm.trans hb')
        rw [← eb] at ha' bound
        rw [← ek, ← eb] at hl'
        exact ⟨st, hmem, f, hfm, hact.symm.trans hact',
          Or.inl ⟨fn, j, b, h1, hb, ha', t, (hlab ha').symm.trans hl', bound⟩⟩
      · exact ⟨st, hmem, g, by rw [hfr]; exact List.mem_cons_of_mem _ hr, hact', Or.inl ho⟩
    · exact absurd hm' (hna o hd seen next)
  have sh' : stackHolding R m₂.store st'.frames st'.holding := by
    have sh0 := hinv.sh st hmem
    rw [hfr] at sh0
    rw [hfr', hh]
    have sh1 : stackHolding R m.store (f' :: callers) st.holding :=
      sh_repoint h1 h1' hb hlab hact sh0
    refine sh_congr (store := m.store) _ _ ?_ sh1
    intro g hg x ho
    have hg2 : g ∈ st'.frames := by rw [hfr']; exact hg
    exact same g.act x (hprS g.act x ⟨g, hg2, rfl, Or.inl ho⟩)
  have wr' : WRs R m₂.store st' := by
    intro o hd seen next g rest hm'
    exact absurd hm' (hna o hd seen next)
  have wl' : WLs R st' := by
    refine ⟨hwl, ?_⟩
    intro o hd seen next g rest hm'
    exact absurd hm' (hna o hd seen next)
  have pn' : PNs R st' := by
    intro g' rest' hfr2 p w hit x hroot fn' j' b' hn' hb'
    obtain ⟨e1, _⟩ := List.cons.inj (hfr'.symm.trans hfr2)
    rw [← e1] at hn' hroot
    have e3 : (fn, k) = (fn', j') := Option.some.inj (h1'.symm.trans hn')
    have efn : fn = fn' := (Prod.mk.inj e3).1
    rw [← efn] at hb'
    have eb : b = b' := Option.some.inj (hb.symm.trans hb')
    rw [← eb]
    rcases hpend _ hit with hold | hnew
    · exact hinv.pn st hmem f callers hfr p w hold x (by rw [← hact]; exact hroot) fn j b h1 hb
    · exact hnew p w rfl x (by rw [← hact]; exact hroot)
  exact set_inv hinv hmem hs hid same hprS (da_head hfr hfr' hdests) sh' wr' wl' pn'

end Hold
end Kernel
