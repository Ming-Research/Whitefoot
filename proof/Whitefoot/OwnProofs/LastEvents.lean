module

public import Whitefoot.OwnProofs.LiveTargets
public import Whitefoot.OwnProofs.RowCreate
public import Whitefoot.OwnProofs.StructuralRow

/-!
# The last event of a node

The state before and after the last event of an accepted node, along the edges that
leave it.
-/

@[expose] public section

namespace Kernel

open StructuralRow (split_last)

variable {C P Ty : Type}

theorem accepted_last_event [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {c : Ctx Ty} {a : AState Ty}
    {node : Node Ty} {e : Ev Ty} (ha : accepted tc pr prog = true)
    (hn : nodeAt? tc prog pr fn j = some (c, a, node)) (he : node.evs.getLast? = some e) :
    (evStep c (stateBeforeLast c a node.evs) e).2 = [] :=
  event_not_rejected ha hn node.evs.dropLast e [] (split_last he)

theorem edge_lt [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {pr : Nat → Nat → Query Ty → Bool} {fn j k : Nat} {b : Body Ty} {node : Node Ty}
    (hf : programFormed tc pr prog = true) (hb : prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (hedge : k ∈ node.succ ∨ node.back = some k) :
    k < b.nodes.length := by
  simp only [programFormed, Bool.and_eq_true] at hf
  have he := List.all_eq_true.mp hf.1.1.1.2 b (List.mem_of_getElem? hb)
  have hj := (List.getElem?_eq_some_iff.mp hn).1
  unfold Body.edgesFormed at he
  have h := List.all_eq_true.mp he j (List.mem_range.mpr hj)
  simp only [hn, Bool.and_eq_true] at h
  replace h := h.1
  rcases hedge with hs | hs
  · have hh := List.all_eq_true.mp h.1 k hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.2
  · have hh := h.2
    rw [hs] at hh
    exact Nat.lt_of_le_of_lt (of_decide_eq_true hh) hj

section

variable [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P} {evs : List RowEvent}

theorem pass_last {c : Ctx Ty} {a : AState Ty} {es : List (Ev Ty)} {e : Ev Ty}
    (he : es.getLast? = some e) :
    (passEvents c a es).1 = (evStep c (stateBeforeLast c a es) e).1 := by
  conv =>
    lhs
    rw [Joins.passEvents_fst, split_last he, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem SeqRun.ReachedOver.edgeStates {now : Prop} {fn j k : Nat} {b : Body Ty} {node : Node Ty}
    {a : AState Ty} {e : Ev Ty}
    {K : Machine P → Prop} (h : R.ReachedOver now K m) (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (ha : R.stateAt fn j = some a) (he : node.evs.getLast? = some e)
    (hed : k ∈ node.succ ∨ node.back = some k) :
    let c := ctxAt R.tc (R.pr fn) b j
    let o := (evStep c (stateBeforeLast c a node.evs) e).1
    ∃ u, R.outAt fn j = some o ∧ R.stateAt fn k = some u ∧
      Joins.Transfer k (o.atHeader k (reboundAt b k)) u := by
  obtain ⟨_, pass⟩ := Joins.final_pass h.1.1 h.1.2.1 hb
  have hj := (List.getElem?_eq_some_iff.mp hn).1
  have hk := edge_lt h.1.2.1 hb hn hed
  have eq := Option.some.inj (Option.some.inj
    ((pass.atNode hj).before.symm.trans (Realized.ins_of_stateAt hb ha)))
  have ho := (pass.atNode hj).after
  simp only [Joins.output, eq, hn, Option.getD_some, pass_last he] at ho
  have hu := (pass.atNode hk).before
  exact ⟨_, SeqRun.outAt_of (R := R) hb ho, Realized.stateAt_of (R := R) hb hu,
    Joins.edge_transfer pass h.1.2.1 hb hn hed (by rw [ho]; rfl) hu⟩

/-- In the state before a node's last event, every location of a valid
holder rooted at a local binding names a binding the state holds live: the
settled pass gives it on entry to the node (`LiveTargets.pass_live`, #1013),
and every event before the last keeps it (`LiveTargets.TargetsLive.events`). -/
theorem SeqRun.ReachedOver.targetsBeforeLast {now : Prop} {K : Machine P → Prop} (h : R.ReachedOver now K m) {fn j : Nat} {b : Body Ty}
    {node : Node Ty} {a : AState Ty} (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (ha : R.stateAt fn j = some a) :
    LiveTargets.TargetsLive (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) := by
  obtain ⟨hacc, hform, _, htyped, _⟩ := h.1
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp hn
  obtain ⟨ex, hp⟩ := Joins.final_pass hacc hform hb
  have ins := Realized.ins_of_stateAt hb ha
  have eqi := Option.some.inj (Option.some.inj ((hp.atNode hj).before.symm.trans ins))
  have hNF : LiveTargets.NodesFormed R.tc (R.pr fn) R.prog fn b := by
    intro k hk e he
    obtain ⟨nd, hnd⟩ : ∃ nd, b.nodes[k]? = some nd := ⟨_, List.getElem?_eq_getElem hk⟩
    rw [hnd, Option.getD_some] at he
    have hfk := Creation.formed_at hform hb (hp.atNode hk).before hnd
    have hty := callsTyped_at htyped hb (List.mem_of_getElem? hnd) he
    simp only [nodeFormed, Bool.and_eq_true, List.all_eq_true] at hfk
    exact ⟨hfk.1.2 e he, hfk.1.1.1.1.1.2 e he, hty.1⟩
  have htl := (LiveTargets.pass_live hp hform hb hNF j hj).1
  rw [eqi] at htl
  have hev : ∀ e ∈ node.evs.dropLast, LiveTargets.EvFormed (ctxAt R.tc (R.pr fn) b j) R.prog fn e := by
    intro e he
    have hall := hNF j hj e
    rw [hn, Option.getD_some] at hall
    exact hall (List.dropLast_subset _ he)
  exact htl.events (ctxAt R.tc (R.pr fn) b j) node.evs.dropLast hev

end

end Kernel
