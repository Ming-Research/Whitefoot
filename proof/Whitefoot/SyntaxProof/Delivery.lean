module

public import Whitefoot.SyntaxProof.DeliveryTrees

/-!
# The proof that GIVE-1's recursion is its path judgment

Proves `DeliveryRecursionExact`: on a derived source over shaped tokens whose
statements are reachable, the structural recursion rejects exactly what the
path judgment rejects. It takes no other statement as a premise.
`SyntaxProof/DeliveryTrees.lean` gives each node of the derivation the
children `W` states and bounds its size by its tokens, and
`SyntaxProof/DeliveryCore.lean` proves the two judgments agree on `W`; this
module joins the two over the walks of `SyntaxProof/DeliveryWalk.lean`.
`research/investigations/spec-redesign/LEAN-L2.md`, "The pieces of the
proofs", names every piece's statements and premises.
-/

@[expose] public section


namespace Kernel

namespace DeliveryProof

/-- A value form a binding holds is a child of it. -/
theorem letVal_kid {m v : Tree} (h : LetVal m v) : Desc v m ∧ size v < size m := by
  obtain ⟨_, hk, _⟩ := h
  cases m with
  | leaf t => simp [Tree.kids] at hk
  | node p kids =>
    have hk' : v ∈ kids := hk
    have := size_le_sizeL hk'
    rw [size_node]
    exact ⟨Desc.kid hk' (Desc.refl v), by omega⟩

/-- A binding of a derivation binds the value form it holds. -/
theorem valueForm_of_letVal {m v : Tree} (hok : OK m) (h : LetVal m v) : valueForm? m = some v := by
  obtain ⟨hp, hk, hv⟩ := h
  cases m with
  | leaf t => simp [Tree.kids] at hk
  | node q ks =>
    have hq : q = "let_stmt" := hp
    subst hq
    exact (ok_node hok).2.2.2.2.1 rfl v hk hv

/-- On a value form a binding of a derivation holds, where every node below
it is reachable, places its deliveries and has a delivering path of each
value form it binds, `judgeInitializer` finds no failure exactly when the
path judgment passes. -/
theorem judge_bound {F : Nat} {t m v : Tree} (hok : ∀ m, Desc m t → OK m) (hm : Desc m t) (hv : LetVal m v)
    (hF : 2 * size t + 1 ≤ F) (hyp : Hyp F v) {g : Nat} (hg : size v ≤ g) :
    judgeInitializer g v = [] ↔ pathsDeliver F v = true := by
  have hvt : Desc v t := Desc.trans (letVal_kid hv).1 hm
  have hsv := Desc.size_le hvt
  have hW : W .value v := value_w (hok v hvt) hv.2.2
  have qv : QV v := w_mot (F := F) hW hyp (by omega)
  exact judge_iff qv (by omega) hg

end DeliveryProof

open DeliveryProof in
/-- `DeliveryRecursionExact`: on a derivation from `program` over shaped
tokens whose statements are reachable, the structural recursion finds no
failure exactly when every value initializer passes the path judgment and
every delivery is placed. -/
theorem deliveryRecursionExact : DeliveryRecursionExact := by
  intro t ht hsh hr
  have hsz := size_bound ht
  have hF : 2 * size t + 1 ≤ (t.tokens.length + 1) * 128 := by omega
  have hs : size t ≤ (t.tokens.length + 1) * 128 := by omega
  have hok : ∀ m, Desc m t → OK m := fun m hm =>
    shapes_ok ht (fun tok htok => hsh tok (by
      rw [show Tree.tokensList [t] = t.tokens ++ [] from rfl, List.append_nil] at htok
      exact htok)) t (List.mem_singleton.mpr rfl) m hm
  have hR := (reach_iff t hs).mp hr
  show giveWalk ((t.tokens.length + 1) * 128) false t = [] ↔ _
  rw [inits_iff t ((t.tokens.length + 1) * 128) hs]
  constructor
  · intro hG
    have hD := gw_place _ false t hG
    have hJ := gw_inits _ false t hG hs
    have hP : ∀ n, ∀ m v, Desc m t → LetVal m v → size v < n →
        pathsDeliver ((t.tokens.length + 1) * 128) v = true := by
      intro n
      induction n with
      | zero => intro m v _ _ h; omega
      | succ n ih =>
        intro m v hm hv hn
        have hvt : Desc v t := Desc.trans (letVal_kid hv).1 hm
        have hyp : Hyp ((t.tokens.length + 1) * 128) v := by
          intro m' hm'
          have hm't : Desc m' t := Desc.trans hm' hvt
          refine ⟨hR m' hm't, dp_pl _ false t hs hD m' hm't, fun v' hv' => hl_of_pd ?_⟩
          have hv'm := letVal_kid (letVal_of_valueForm hv')
          have := Desc.size_le hm'
          exact ih m' v' hm't (letVal_of_valueForm hv') (by omega)
        obtain ⟨g, hg, hj⟩ := hJ m v hm hv
        exact (judge_bound hok hm hv hF hyp hg).mp hj
    exact ⟨fun m hm v hv => hP (size v + 1) m v hm (letVal_of_valueForm hv) (Nat.lt_succ_self _), hD⟩
  · rintro ⟨hP, hD⟩
    have hyp : ∀ x, Desc x t → Hyp ((t.tokens.length + 1) * 128) x := fun x hx m hm =>
      ⟨hR m (Desc.trans hm hx), dp_pl _ false t hs hD m (Desc.trans hm hx),
        fun v hv => hl_of_pd (hP m (Desc.trans hm hx) v hv)⟩
    refine gw_of _ false t hs hD (fun m v hm hv g hg => ?_)
    exact (judge_bound hok hm hv hF (hyp v (Desc.trans (letVal_kid hv).1 hm)) hg).mpr
      (hP m hm v (valueForm_of_letVal (hok m hm) hv))

end Kernel
