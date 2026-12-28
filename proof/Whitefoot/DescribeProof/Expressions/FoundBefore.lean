import Whitefoot.DescribeProof.Expressions.AfterTaken

/-!
# What a later cut says of an earlier one (part L8, #2200)

Acceptance judges a place's bounds and payload steps in the state the row's later operands
leave. A reference the place goes through is known at the cut before them. These carry what
the judgment found back to that cut:

- the state knows the reference's places there already (`placesKnown_before`);
- a place selected in the store left was selected before the store lost any root
  (`selected_filled`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs DescribeProof.Formed

variable {σ : StateSetting}

theorem all_same {α : Type} {f g : α → Bool} : ∀ l : List α, (∀ a ∈ l, f a = g a) → l.all f = l.all g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.all_cons, List.all_cons, h a List.mem_cons_self, all_same l fun b mem => h b (List.mem_cons_of_mem _ mem)]

/-- Whether a node's places are known depends on it and older nodes alone. -/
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
    · rw [all_same _ fun y mem => reach y mem]
    · rfl

/-- What a later state knows of a reference's places, the state before knew. -/
theorem placesKnown_before {S T : State σ} {v w : SValuation} (h : Carried S T v w) {ref : String}
    (known : Known S ref) (has_ : S.has (S.canon ref) = true) (later : T.placesKnown ref = true) :
    S.placesKnown ref = true := by
  obtain ⟨node, mem, name⟩ := node_of_has has_
  obtain ⟨pre, older, nodes⟩ := List.append_of_mem mem
  have own : ∀ y, S.has y = true → S.canon y = y ∧ T.canon y = y :=
    fun y has_ => ⟨canon_of_has h.before has_, h.self has_⟩
  have shorter : S.nodes.length ≤ T.nodes.length := by
    have long := ClauseReads.length_le_of_nodup (l := S.nodes.map (·.name)) (m := T.nodes.map (·.name))
      (noRepeat_iff.1 (wellFormed_iff.1 h.before).nodup) fun y listed => by
        obtain ⟨n, mem, name⟩ := List.mem_map.1 listed
        exact List.mem_map.2 ⟨n, h.adds.nodes n mem, name⟩
    simpa only [List.length_map] using long
  have below : older.length < S.nodes.length := by
    rw [nodes, List.length_append, List.length_cons]
    omega
  have same := known_same (fun y has_ => h.node has_) own (wf_parts h.before).1 (wf_parts h.before).2.1
    (older.length + 1) pre node older nodes (Nat.lt_succ_self _) S.nodes.length T.nodes.length below (by omega)
  have via : ∀ (u : State σ) (n : Nat) (y : String), u.canon (u.canon y) = u.canon y →
      u.targetsKnown n (u.canon y) = u.targetsKnown n y := by
    intro u n y hu
    cases n with
    | zero => rfl
    | succ n =>
      unfold State.targetsKnown
      rw [hu]
  unfold State.placesKnown at later ⊢
  rw [← via S _ ref (own _ has_).1, ← name, same, name, ← h.names ref known,
    via T _ ref (by rw [h.names ref known]; exact (own _ has_).2)]
  exact later

/-- A place selected after some roots have been taken was selected before. -/
theorem selected_filled {s u : Store} (h : Emptied s u) {idx : String → Option Int} {ty : σ.Ty} {g : Held}
    {path : SPath} {q : Place} (place : selectedPlace σ u idx ty g path = some q) :
    selectedPlace σ s idx ty g path = some q := by
  have under : ∀ {p : Place} {el : σ.Ty} {tail : SPath}, (if tail.isEmpty then some p else
      (ownedAt u p).bind fun w => (walkPath σ idx w el tail).bind fun r => some (⟨p.root, p.path ++ r.1⟩ : Place)) =
        some q → (if tail.isEmpty then some p else
      (ownedAt s p).bind fun w => (walkPath σ idx w el tail).bind fun r => some (⟨p.root, p.path ++ r.1⟩ : Place)) =
        some q := by
    intro p el tail place
    by_cases bare : tail.isEmpty = true
    · rw [ite_eq_left bare] at place ⊢
      exact place
    · rw [ite_eq_right bare] at place ⊢
      obtain ⟨w, here, place⟩ := Option.bind_eq_some_iff.1 place
      refine Option.bind_eq_some_iff.2 ⟨w, ?_, place⟩
      rw [← owned_emptied h (owned_root here)]
      exact here
  cases g with
  | owned _ => simp [selectedPlace] at place
  | ref p ks =>
    unfold selectedPlace at place ⊢
    exact under place
  | range b es ks =>
    cases path with
    | nil => simp [selectedPlace] at place
    | cons step rest =>
      cases step with
      | field _ => simp [selectedPlace] at place
      | payload _ _ => simp [selectedPlace] at place
      | index x =>
        unfold selectedPlace at place ⊢
        obtain ⟨z, index, place⟩ := Option.bind_eq_some_iff.1 place
        obtain ⟨low, guarded, place⟩ := Option.bind_eq_some_iff.1 place
        obtain ⟨el, element, place⟩ := Option.bind_eq_some_iff.1 place
        refine Option.bind_eq_some_iff.2 ⟨z, index, Option.bind_eq_some_iff.2 ⟨low, guarded,
          Option.bind_eq_some_iff.2 ⟨el, element, ?_⟩⟩⟩
        split at place
        · simp only
          exact under place
        · cases place

/-- A value found after some roots have been taken was there before. -/
theorem owned_filled {s u : Store} (h : Emptied s u) {p : Place} {w : Owned} (here : ownedAt u p = some w) :
    ownedAt s p = some w := by
  rw [← owned_emptied h (owned_root here)]
  exact here

/-- The names an act's base and first steps read. -/
theorem names_upto (base : PathBase) (a b : SPath) :
    (⟨base, a ++ b⟩ : ActPath).namesTo a.length =
      (match base with | .root _ => [] | .through ref => [ref]) ++ SPath.subscripts a := by
  unfold ActPath.namesTo
  dsimp only
  rw [List.take_left]

end FormsProof

end Kernel
