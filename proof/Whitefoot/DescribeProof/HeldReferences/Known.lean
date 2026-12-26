import Whitefoot.DescribeProof.ClauseReads.Selected

/-!
# A reference whose place every path gives, in two states that share it

`State.placesKnown` follows the edges `State.targetsOf` does, so a reference of a state
has a known place in each state that has the state's nodes exactly where it has one there
(`known_in`). A version that a value gives has the targets of that value (`passes_on`).
-/

namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing StateProof.Extend ClauseReads

variable {σ : StateSetting}

theorem all_alike {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.all f = l.all g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.all_cons, List.all_cons, h x List.mem_cons_self, all_alike fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- `targets_same` for whether each path gives a node a known place. -/
theorem known_same {t s : State σ} (hnode : ∀ y, t.has y = true → s.node? y = t.node? y)
    (hcanon : ∀ y, t.has y = true → t.canon y = y ∧ s.canon y = y)
    (hdis : noRepeat (t.nodes.map (·.name)) = true) (hold : readsOlder t.nodes = true) :
    ∀ (d : Nat) (pre : List (SNode σ)) (node : SNode σ) (older : List (SNode σ)),
      t.nodes = pre ++ node :: older → older.length < d → ∀ n n', older.length < n → older.length < n' →
        t.targetsKnown n node.name = s.targetsKnown n' node.name
  | 0, _, _, _, _, hd, _, _, _, _ => absurd hd (Nat.not_lt_zero _)
  | d + 1, pre, node, older, hns, hd, n, n', hn, hn' => by
    have hm : node ∈ t.nodes := by rw [hns]; exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    have hh := has_of_mem hm
    obtain ⟨c1, c2⟩ := hcanon node.name hh
    have hsuf : ∀ (a b : List (SNode σ)), readsOlder (a ++ b) = true → readsOlder b = true := by
      intro a
      induction a with
      | nil => exact fun _ h => h
      | cons x a ih => exact fun b h => ih b (readsOlder_cons h).2
    have hreads : ∀ y ∈ node.reads, ∃ m ∈ older, m.name = y := by
      rw [hns] at hold
      exact (readsOlder_cons (hsuf pre _ hold)).1
    have reach : ∀ y ∈ node.reads, t.targetsKnown n y = s.targetsKnown n' y := by
      intro y hy
      obtain ⟨m, hmo, rfl⟩ := hreads y hy
      obtain ⟨p2, o2, ho⟩ := List.append_of_mem hmo
      have hlen : o2.length < older.length := by
        rw [ho, List.length_append, List.length_cons]
        omega
      exact known_same hnode hcanon hdis hold d (pre ++ node :: p2) m o2
        (by simp [hns, ho]) (by omega) n n' (by omega) (by omega)
    unfold State.targetsKnown
    rw [c1, c2, hnode _ hh, node?_of_mem hdis hm]
    dsimp only
    obtain ⟨nm, kind, ty⟩ := node
    dsimp only
    split
    · rfl
    · rfl
    · exact reach _ List.mem_cons_self
    · exact reach _ List.mem_cons_self
    · exact reach _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
    · congr 1
      exact all_alike fun y hy => reach y hy
    · rfl

theorem known_canon (st : State σ) (n : Nat) {y : String} (h : st.canon (st.canon y) = st.canon y) :
    st.targetsKnown n (st.canon y) = st.targetsKnown n y := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold State.targetsKnown
    rw [h]

/-- A name of a state has a known place in each state with the state's nodes where it has
one there. -/
theorem known_in {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) {x : String} (hx : S.has x = true) : T.placesKnown x = S.placesKnown x := by
  have canonS : ∀ y, S.has y = true → S.canon y = y := fun y hy => canon_of_has wS hy
  have canonT : ∀ y, S.has y = true → T.canon y = y := fun y hy => canon_of_has wT (has_of_sub sub hy)
  obtain ⟨node, hm, hname⟩ := node_of_has hx
  obtain ⟨pre, older, hns⟩ := List.append_of_mem hm
  have small : older.length < S.nodes.length := by rw [hns]; simp; omega
  have more : S.nodes.length ≤ T.nodes.length := by
    have h := length_le_of_nodup (l := S.nodes.map (·.name)) (m := T.nodes.map (·.name))
      (noRepeat_iff.1 (wellFormed_iff.1 wS).nodup) fun y hy => by
        obtain ⟨n, hn, e⟩ := List.mem_map.1 hy
        exact List.mem_map.2 ⟨n, sub n hn, e⟩
    simpa only [List.length_map] using h
  unfold State.placesKnown
  rw [← hname]
  exact (known_same (fun y hy => node?_cases wS wT sub (Or.inl hy)) (fun y hy => ⟨canonS y hy, canonT y hy⟩)
    (wellFormed_iff.1 wS).nodup (wellFormed_iff.1 wS).older (older.length + 1) pre node older hns
    (Nat.lt_succ_self _) S.nodes.length T.nodes.length small (by omega)).symm

/-- What the older node `y` is read by has the targets and the known places of `y`, where
its kind passes one on. -/
theorem passes_on {T : State σ} (wT : T.WellFormed = true) {x y : String} {kind : NodeKind} {ty : σ.Ty}
    (node : (⟨x, kind, ty⟩ : SNode σ) ∈ T.nodes)
    (is : kind = .val (.read y []) ∨ kind = .ver (.value y) ∨ ∃ old, kind = .ver (.write old [] (.value y))) :
    T.targetsOf T.nodes.length x = T.targetsOf T.nodes.length y ∧ T.placesKnown x = T.placesKnown y := by
  have w := wellFormed_iff.1 wT
  have hx : T.has x = true := has_of_mem node
  have reads : y ∈ (⟨x, kind, ty⟩ : SNode σ).reads := by
    rcases is with rfl | rfl | ⟨old, rfl⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have hy : T.has y = true := w.reads node y reads
  have canon : ∀ z, T.has z = true → T.canon z = z ∧ T.canon z = z := fun z hz =>
    ⟨canon_of_has wT hz, canon_of_has wT hz⟩
  obtain ⟨pre, older, hns⟩ := List.append_of_mem node
  have hsuf : ∀ (a b : List (SNode σ)), readsOlder (a ++ b) = true → readsOlder b = true := by
    intro a
    induction a with
    | nil => exact fun _ h => h
    | cons x a ih => exact fun b h => ih b (readsOlder_cons h).2
  obtain ⟨m, hmo, rfl⟩ : ∃ m ∈ older, m.name = y := by
    have hold := w.older
    rw [hns] at hold
    exact (readsOlder_cons (hsuf pre _ hold)).1 y reads
  obtain ⟨p2, o2, ho⟩ := List.append_of_mem hmo
  have parts : T.nodes = (pre ++ (⟨x, kind, ty⟩ : SNode σ) :: p2) ++ m :: o2 := by simp [hns, ho]
  obtain ⟨k, size⟩ : ∃ k, T.nodes.length = k + 1 := ⟨T.nodes.length - 1, by
    have : 0 < T.nodes.length := List.length_pos_of_mem node
    omega⟩
  have less : o2.length < k := by
    rw [parts] at size
    simp only [List.length_append, List.length_cons] at size
    omega
  have node_ := node?_of_mem w.nodup node
  constructor
  · have deep := targets_same (holds := fun _ => true) (fun _ _ => rfl) canon w.nodup w.older (o2.length + 1) _ m o2 parts
      (Nat.lt_succ_self _) k (k + 1) less (by omega)
    unfold State.targetsOf
    rw [size, ← deep]
    conv => lhs; unfold State.targetsVia
    rw [(canon x hx).1, node_]
    rcases is with rfl | rfl | ⟨old, rfl⟩ <;> rfl
  · have deep := known_same (fun _ _ => rfl) canon w.nodup w.older (o2.length + 1) _ m o2 parts
      (Nat.lt_succ_self _) k (k + 1) less (by omega)
    unfold State.placesKnown
    rw [size, ← deep]
    conv => lhs; unfold State.targetsKnown
    rw [(canon x hx).1, node_]
    rcases is with rfl | rfl | ⟨old, rfl⟩ <;> rfl

end HeldReferences
end DescribeProof
end Kernel
