module

public import Whitefoot.DescribeProof.Forms.Owned
public import Whitefoot.StateProof.Edges

/-!
# The version and whole read at atomic entry (part L8, #2123)

The machine supplies the object's current state once, as the new base
version. The value used by the guard reads that version at the empty path.
-/

@[expose] public section


namespace Kernel.FormsProof

open StateProof Growing

variable {σ : StateSetting} {st : State σ} {root ver site : String} {ty : σ.Ty}

theorem atomic_fresh (formed : (Act.atomic root ver ty site : Act σ).formedIn st = true) :
    st.has ver = false ∧ ver ≠ versionReadName ver [] := by
  have checks : (st.fresh ver && st.placementFresh root && !st.has (versionReadName ver []) &&
      (st.aliases.lookup (versionReadName ver [])).isNone &&
      (σ.carries ty).all fun c => (State.atomicInvariant? σ ty (versionReadName ver []) c).isSome) = true := formed
  simp only [Bool.and_eq_true] at checks
  obtain ⟨new, _, outside, _⟩ := fresh_parts checks.1.1.1.1
  refine ⟨new, fun eq => ?_⟩
  have made := read_madeByTransfer ver []
  rw [← eq, outside] at made
  cases made

/-- The same owned content supplies both new nodes. -/
theorem atomic_contents {t : State σ} (shape : AtomicShape st t root ver ty)
    (ne : ver ≠ versionReadName ver []) (v : SValuation) {w : Owned}
    (typed : typedHeld σ (.owned w) ty = true) :
    let memo := evalAll σ (v.supply [(ver, some (.owned w))]) t
    contentIn memo ver = some (.owned w) ∧ contentIn memo (versionReadName ver []) = some (.owned w) := by
  have range : inTypeRange σ (.owned w) ty = true := (Bool.and_eq_true_iff.1 typed).1
  have base : (v.supply [(ver, some (.owned w))]).base ver = some w := supply_base v (by simp)
  dsimp only
  rw [evalAll_eq, shape.nodes, foldMemo_cons, foldMemo_cons]
  constructor
  · rw [contentIn_cons_ne _ _ ne, contentIn_cons_self]
    simp only [evalNode, nodeContent, base, Option.map_some]
  · rw [contentIn_cons_self]
    simp [evalNode, nodeContent, readContent, contentIn_cons_self, base, Option.filter, range]

theorem atomic_nodes (well : st.WellFormed = true)
    (formed : (Act.atomic root ver ty site : Act σ).formedIn st = true)
    (v : SValuation) {w : Owned} (typed : typedHeld σ (.owned w) ty = true) :
    let batch := [(ver, some (Held.owned w))]
    (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧
      contentIn (evalAll σ (v.supply batch) (st.perform (.atomic root ver ty site))) ver = some (.owned w) ∧
      NewNodesTaken σ st (v.supply batch) (.atomic root ver ty site) := by
  obtain ⟨new, ne⟩ := atomic_fresh formed
  have shape := atomic_shape well formed
  obtain ⟨base, whole⟩ := atomic_contents shape ne v typed
  refine ⟨supply_unmade new _, base, fun n mem fresh => ?_⟩
  rw [shape.nodes] at mem
  rcases List.mem_cons.1 mem with rfl | later
  · refine ⟨congrArg Option.isSome whole, fun h eq => ?_⟩
    obtain rfl := Option.some.inj (whole.symm.trans eq)
    exact typed
  · rcases List.mem_cons.1 later with rfl | old
    · refine ⟨congrArg Option.isSome base, fun h eq => ?_⟩
      obtain rfl := Option.some.inj (base.symm.trans eq)
      exact typed
    · rw [has_of_mem old] at fresh
      cases fresh

end Kernel.FormsProof
