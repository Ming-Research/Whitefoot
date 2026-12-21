import Whitefoot.StateProof.Basics

/-!
# Piece 9 of part L8's proofs: a call's return (#902)

This file will hold the proof of `CallContinuationCovered`. It reads the lemmas of
`StateProof/Basics.lean` directly, and may take `ReadMapMeans` and `TransfersExtend` as the premise of an
implication. `research/investigations/spec-redesign/LEAN-L8.md`, "The pieces
of the proofs", says what it proves and what it may take.

## The facts a continuation adds

The continuation's last two folds add facts only: each written
postcondition and each type invariant REL-3 gives as a postcondition, read
over the state's values (`State.addMapped`). A fact changes neither the
nodes, the roots nor the joins of a state, so the frame of the state's
values is the same before and after it (`evalAll_of_nodes`), and a state
that covers an arrival still covers it where the new fact holds in that
frame whenever its condition and route hold (`coversUnder_addMapped`).
-/

namespace Kernel
namespace StateProof

variable {σ : StateSetting}

/-! ## States with the same nodes -/

/-- Two states with the same nodes have the same contents under a
valuation: a node's content reads only the nodes and their types. -/
theorem evalAll_of_nodes (v : SValuation) {st st' : State σ} (h : st.nodes = st'.nodes) :
    evalAll σ v st = evalAll σ v st' := by
  have ht : st.tyOf = st'.tyOf := by
    funext x
    unfold State.tyOf State.node?
    rw [h]
  unfold evalAll
  rw [h, ht]

/-- Two states with the same nodes have the same frame of values. -/
theorem frameOf_of_nodes (v : SValuation) {st st' : State σ} (h : st.nodes = st'.nodes)
    (entry now : Store) (history : σ.History) :
    frameOf σ st (evalAll σ v st) entry now history = frameOf σ st' (evalAll σ v st') entry now history := by
  unfold frameOf
  rw [evalAll_of_nodes v h, h]

/-! ## Adding a fact -/

theorem addFact_nodes_eq (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) : (st.addFact id c s src route).nodes = st.nodes := by
  unfold State.addFact
  split <;> rfl

theorem addRead_nodes_eq (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) : (st.addRead id c s src route).nodes = st.nodes := by
  unfold State.addRead
  split
  · exact addFact_nodes_eq st id c s src route
  · rfl

theorem addMapped_nodes_eq (st : State σ) (id : String) (s : Stated) (m : ReadMap) (src : FactSource)
    (route : Option (String × String)) : (st.addMapped id s m src route).nodes = st.nodes := by
  unfold State.addMapped
  cases s.checkedValues σ m (route.toList.map Prod.fst) with
  | none => rfl
  | some body => exact addRead_nodes_eq st id [] body src route

/-- What a new fact must give a covering valuation: where its condition
holds, its clause holds in the frame of the state's values wherever its
route test does, and a fact of a value's type names values with contents. -/
def NewFactHolds (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (v : SValuation)
    (id : String) (c : Cond) (s : Stated) (src : FactSource) (route : Option (String × String)) : Prop :=
  v.holds c = true →
    (({ id, cond := c, stated := s, source := src, route } : Fact).Selected
        (frameOf σ st (evalAll σ v st) a.entry a.store a.history) →
      Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) a.entry a.store a.history) s) ∧
    (src = .type → ∀ x ∈ s.names, st.isVal x = true → (contentIn (evalAll σ v st) x).isSome = true)

theorem coversUnder_addFact {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {id : String} {c : Cond} {s : Stated} {src : FactSource} {route : Option (String × String)}
    (hc : CoversUnder σ st a v) (hnew : NewFactHolds σ st a v id c s src route) :
    CoversUnder σ (st.addFact id c s src route) a v := by
  unfold State.addFact
  split
  · exact hc
  · obtain ⟨ht, hp, hch, hr, hf⟩ := hc
    refine ⟨ht, hp, hch, hr, ?_⟩
    intro fact hm ha
    rcases List.mem_append.1 hm with hm | hm
    · exact hf fact hm ha
    · rw [List.mem_singleton] at hm
      subst hm
      exact hnew ha

theorem coversUnder_addRead {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {id : String} {c : Cond} {s : Stated} {src : FactSource} {route : Option (String × String)}
    (hc : CoversUnder σ st a v) (hnew : NewFactHolds σ st a v id c s src route) :
    CoversUnder σ (st.addRead id c s src route) a v := by
  unfold State.addRead
  split
  · exact coversUnder_addFact hc hnew
  · exact hc

/-- A mapped clause added as a fact keeps a covered arrival covered where
the clause over the state's values holds whenever its route test does. -/
theorem coversUnder_addMapped {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    {id : String} {s : Stated} {m : ReadMap} {src : FactSource} {route : Option (String × String)}
    (hc : CoversUnder σ st a v)
    (hnew : ∀ body, s.checkedValues σ m (route.toList.map Prod.fst) = some body →
      NewFactHolds σ st a v id [] body src route) :
    CoversUnder σ (st.addMapped id s m src route) a v := by
  unfold State.addMapped
  cases hb : s.checkedValues σ m (route.toList.map Prod.fst) with
  | none => exact hc
  | some body => exact coversUnder_addRead hc (hnew body hb)

/-- A fold that keeps a state's nodes and keeps a covered arrival covered,
at each step from a state with the first state's nodes, keeps it covered. -/
theorem coversUnder_foldl {α : Type} {a : ArrivalAt σ} {v : SValuation} (st0 : State σ)
    (g : State σ → α → State σ)
    (hg : ∀ s x, s.nodes = st0.nodes → CoversUnder σ s a v →
      (g s x).nodes = s.nodes ∧ CoversUnder σ (g s x) a v) :
    ∀ (l : List α) (s : State σ), s.nodes = st0.nodes → CoversUnder σ s a v →
      (l.foldl g s).nodes = st0.nodes ∧ CoversUnder σ (l.foldl g s) a v
  | [], _, hn, hc => ⟨hn, hc⟩
  | x :: l, s, hn, hc => by
    rw [List.foldl_cons]
    obtain ⟨hn', hc'⟩ := hg s x hn hc
    exact coversUnder_foldl st0 g hg l (g s x) (hn'.trans hn) hc'

end StateProof
end Kernel
