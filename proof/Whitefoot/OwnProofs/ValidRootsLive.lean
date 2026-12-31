module

public import Whitefoot.OwnProofs.LiveTargets

/-! # Live roots of valid references within a node [REF-1, REF-2, OWN-17] -/

@[expose] public section


namespace Kernel

open Joins LiveTargets

/-- A call can use a reference formed earlier in the same node. At every
split of the node's events, each own-mode root of a valid reference is
live in the state left by the prefix, including the empty and full prefixes. -/
def ValidRootsLiveAfterPrefix : Prop :=
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (fn j : Nat) (b : Body Ty)
    (node : Node Ty) (a : AState Ty) (pre post : List (Ev Ty)),
    accepted R.tc R.pr R.prog = true → programFormed R.tc R.pr R.prog = true → R.prog[fn]? = some b →
    b.nodes[j]? = some node → R.stateAt fn j = some a → node.evs = pre ++ post →
    let st := pre.foldl (fun s e => (evStep (ctxAt R.tc (R.pr fn) b j) s e).1) a
    ∀ h ∈ st.holders, h.invalid = none → ∀ l ∈ h.targets, ∀ x, l.root = .binding x →
      b.isOwn x = true → x ∈ st.live

private theorem liveAtEndpoint {C P Ty : Type} [Code C P] [DecidableEq Ty]
    {R : SeqRun C P Ty} {fn j : Nat} {b : Body Ty} {a : AState Ty}
    (hc : accepted R.tc R.pr R.prog = true) (hf : programFormed R.tc R.pr R.prog = true)
    (hb : R.prog[fn]? = some b) (hs : R.stateAt fn j = some a ∨ R.outAt fn j = some a) :
    TrackedLive (fun x => b.isOwn x = true) a := by
  obtain ⟨extra, hp⟩ := final_pass hc hf hb
  simp only [Realized.stateAt, Realized.outAt, Realized.analysis, hb, Option.map_some,
    Option.bind_some] at hs
  have hj : j < b.nodes.length := by
    apply Nat.lt_of_not_ge
    intro h
    have sizes := recorded_first R.tc (R.pr fn) b extra _ (Nat.le_refl _)
    have hi : (runPass R.tc (R.pr fn) b extra).ins.length ≤ j :=
      Nat.le_trans (Nat.le_of_eq sizes.1) h
    have ho : (runPass R.tc (R.pr fn) b extra).outs.length ≤ j :=
      Nat.le_trans (Nat.le_of_eq sizes.2.1) h
    rw [hp.run, List.getElem?_eq_none hi, List.getElem?_eq_none ho] at hs
    simp at hs
  obtain ⟨hi, ho⟩ := pass_live_for (track := fun x => b.isOwn x = true) hp hf hb
    (fun k hk e he => formedFor_own (hp.formed.2 k hk e he).1) j hj
  rw [(hp.atNode hj).before, (hp.atNode hj).after] at hs
  simp only [Option.bind_some, id, Option.some.injEq] at hs
  rcases hs with rfl | rfl
  · exact hi
  · exact ho

theorem validRootsLiveAfterPrefix : ValidRootsLiveAfterPrefix := by
  intro C P Ty code dec R fn j b node a pre post hc hf hb hn ha split
  have start := liveAtEndpoint (R := R) (j := j) hc hf hb (.inl ha)
  obtain ⟨_, hp⟩ := final_pass hc hf hb
  have hj := (List.getElem?_eq_some_iff.mp hn).1
  have formed := hp.formed.2 j hj
  rw [hn, Option.getD_some, split] at formed
  exact start.events (ctxAt R.tc (R.pr fn) b j) pre fun e he =>
    formedFor_own (formed e (List.mem_append_left post he)).1

theorem validRootsLive : ValidRootsLive := by
  intro C P Ty code dec R fn j b a hc hf hb hs
  rcases hs with hi | ho | ⟨node, input, pre, hn, ha, ⟨post, split⟩, rfl⟩
  · exact liveAtEndpoint (R := R) (j := j) hc hf hb (.inl hi)
  · exact liveAtEndpoint (R := R) (j := j) hc hf hb (.inr ho)
  · exact validRootsLiveAfterPrefix C P Ty R fn j b node input pre post hc hf hb hn ha split.symm

end Kernel
