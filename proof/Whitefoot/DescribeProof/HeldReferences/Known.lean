module

public import Whitefoot.DescribeProof.ClauseReads.Selected

/-!
# A reference whose place every path gives, in two states that share it

`State.placesKnown` follows the edges `State.targetsOf` does, so a reference of a state
has a known place in each state that has the state's nodes exactly where it has one there
(`known_in`). A version that a value gives has the targets of that value (`passes_on`).
-/

@[expose] public section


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

/-- Following a read consumes one step of the bound on the traversal.
The node read is strictly older, so both traversals still finish. -/
private theorem depth_read {T : State σ} (wT : T.WellFormed = true) {x y : String} {kind : NodeKind} {ty : σ.Ty}
    (node : (⟨x, kind, ty⟩ : SNode σ) ∈ T.nodes) (reads : y ∈ (⟨x, kind, ty⟩ : SNode σ).reads) :
    ∃ k, T.nodes.length = k + 1 ∧ T.targetsOf k y = T.targetsOf (k + 1) y ∧
      T.targetsKnown k y = T.targetsKnown (k + 1) y := by
  have w := wellFormed_iff.1 wT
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
  exact ⟨k, size,
    targets_same (holds := fun _ => true) (fun _ _ => rfl) canon w.nodup w.older (o2.length + 1) _ m o2 parts
      (Nat.lt_succ_self _) k (k + 1) less (by omega),
    known_same (fun _ _ => rfl) canon w.nodup w.older (o2.length + 1) _ m o2 parts
      (Nat.lt_succ_self _) k (k + 1) less (by omega)⟩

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
  obtain ⟨k, size, targets, known⟩ := depth_read wT node reads
  have node_ := node?_of_mem w.nodup node
  constructor
  · rw [size, ← targets]
    conv => lhs; unfold State.targetsOf State.targetsVia
    rw [canon_of_has wT hx, node_]
    rcases is with rfl | rfl | ⟨old, rfl⟩ <;> rfl
  · unfold State.placesKnown
    rw [size, ← known]
    conv => lhs; unfold State.targetsKnown
    rw [canon_of_has wT hx, node_]
    rcases is with rfl | rfl | ⟨old, rfl⟩ <;> rfl

/-! ## The targets a join takes from its inputs -/

/-- Even two inputs that pass the same name have distinct input numbers. -/
private theorem only_input {α : Type} {i : Nat} (f : String × Nat → List α)
    (skip : ∀ x n, i ≠ n → f (x, n) = []) {ins : List String} {y : String} (input : ins[i]? = some y) :
    ins.zipIdx.flatMap f = f (y, i) := by
  have later : ∀ (xs : List String) (k : Nat), i < k → (xs.zipIdx k).flatMap f = [] := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons x xs ih =>
      intro k lt
      rw [List.zipIdx_cons, List.flatMap_cons, skip x k (Nat.ne_of_lt lt), ih (k + 1) (by omega), List.nil_append]
  suffices ∀ (xs : List String) (k n : Nat), i = k + n → xs[n]? = some y →
      (xs.zipIdx k).flatMap f = f (y, i) from this ins 0 i (Nat.zero_add i).symm input
  intro xs
  induction xs with
  | nil => intro k n _ h; simp at h
  | cons x xs ih =>
    intro k n eq at_
    rw [List.zipIdx_cons, List.flatMap_cons]
    cases n with
    | zero =>
      have same : x = y := by simpa using at_
      rw [later xs (k + 1) (by omega), List.append_nil, same, show k = i by omega]
    | succ n =>
      rw [skip x k (by omega), List.nil_append]
      exact ih (k + 1) n (by omega) (by simpa only [List.getElem?_cons_succ] using at_)

/-- At a joined version the active targets are precisely those of the
input taken, with its condition prepended. Knowing all paths of the
version supplies the corresponding premise for that input. -/
theorem joined_selected {T : State σ} (wT : T.WellFormed = true) {x y j : String} {ins : List String} {ty : σ.Ty}
    (node : (⟨x, .ver (.joined j ins), ty⟩ : SNode σ) ∈ T.nodes) {i : Nat} (input : ins[i]? = some y)
    {v : SValuation} (took : v.took j = some i) (memo : List (String × Option Held)) (known : T.placesKnown x = true) :
    T.placesKnown y = true ∧
      (T.targetsOf T.nodes.length x).filter (RefTarget.selected v memo) =
      ((T.targetsOf T.nodes.length y).filter (RefTarget.selected v memo)).map
        (fun t => { t with cond := ⟨j, i⟩ :: t.cond }) := by
  have mem := List.mem_of_getElem? input
  obtain ⟨k, size, targets, depth⟩ := depth_read (y := y) wT node mem
  have self : T.canon x = x := canon_of_has wT (has_of_mem node)
  have found := node?_of_mem (wellFormed_iff.1 wT).nodup node
  constructor
  · unfold State.placesKnown at known ⊢
    rw [size, State.targetsKnown, self, found] at known
    rw [size, ← depth]
    change (!ins.isEmpty && ins.all (T.targetsKnown k)) = true at known
    rw [Bool.and_eq_true] at known
    exact List.all_eq_true.1 known.2 y mem
  · rw [size, ← targets]
    conv => lhs; unfold State.targetsOf State.targetsVia
    rw [self, found]
    let arm := fun (p : String × Nat) => (T.targetsOf k p.1).map fun t => { t with cond := ⟨j, p.2⟩ :: t.cond }
    change (ins.zipIdx.flatMap arm).filter (RefTarget.selected v memo) = _
    rw [List.filter_flatMap]
    have skip : ∀ z n, i ≠ n → (arm (z, n)).filter (RefTarget.selected v memo) = [] := by
      intro z n ne
      refine List.filter_eq_nil_iff.2 fun t ht => ?_
      obtain ⟨u, _, rfl⟩ := List.mem_map.1 ht
      intro hit
      change (v.holds (⟨j, n⟩ :: u.cond) && choiceHolds memo u.choice) = true at hit
      simp only [SValuation.holds, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hit
      have wrong : v.took j = some n := hit.1.1
      exact ne (Option.some.inj (took.symm.trans wrong))
    rw [only_input (fun p => (arm p).filter (RefTarget.selected v memo)) skip input]
    have active : (RefTarget.selected v memo ∘ fun t : RefTarget => { t with cond := ⟨j, i⟩ :: t.cond }) =
        RefTarget.selected v memo := by
      funext t
      simp [RefTarget.selected, SValuation.holds, took]
    change ((T.targetsOf k y).map fun t => { t with cond := ⟨j, i⟩ :: t.cond }).filter (RefTarget.selected v memo) = _
    rw [List.filter_map, active]

end HeldReferences
end DescribeProof
end Kernel
