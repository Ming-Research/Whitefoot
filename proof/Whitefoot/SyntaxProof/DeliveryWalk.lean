module

public import Whitefoot.SyntaxProof.DeliveryBasics

/-!
# The walks of GIVE-1's two judgments

Each judgment walks the whole tree with fuel. With fuel at least the tree's
size, `Tree.all` lists exactly its descendants; the recursion's walk finds no
failure exactly when no delivery is misplaced and every value form a binding
holds passes `judgeInitializer`; and reachability and the initializers read
each descendant. Nothing here reads the grammar.
-/

@[expose] public section


namespace Kernel

namespace DeliveryProof

theorem app_nil {α : Type} {a b : List α} : a ++ b = [] ↔ a = [] ∧ b = [] := by
  cases a <;> simp

theorem flatMap_nil {α β : Type} {g : α → List β} : ∀ {l : List α}, l.flatMap g = [] ↔ ∀ x ∈ l, g x = []
  | [] => by simp
  | x :: l => by
    rw [List.flatMap_cons, app_nil, flatMap_nil]
    simp

theorem filterMap_nil {α β : Type} {g : α → Option β} : ∀ {l : List α}, l.filterMap g = [] ↔ ∀ x ∈ l, g x = none
  | [] => by simp
  | x :: l => by
    rw [List.filterMap_cons]
    cases h : g x with
    | none => rw [filterMap_nil]; simp [h]
    | some y => simp [h]

/-- With fuel at least its size, `Tree.all` lists a tree's descendants. -/
theorem all_mem : ∀ (f : Nat) (n m : Tree), size n ≤ f → (m ∈ Tree.all f n ↔ Desc m n)
  | 0, n, _, h => absurd h (by have := size_pos n; omega)
  | f + 1, .leaf t, m, _ => by
    rw [show Tree.all (f + 1) (.leaf t) = [.leaf t] from rfl]
    constructor
    · intro hm
      rw [List.mem_singleton.mp hm]
      exact Desc.refl _
    · intro hd
      rw [Desc.leaf_inv hd]
      exact List.mem_singleton.mpr rfl
  | f + 1, .node p kids, m, h => by
    rw [show Tree.all (f + 1) (.node p kids) = .node p kids :: kids.flatMap (Tree.all f) from rfl]
    rw [size_node] at h
    constructor
    · intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact Desc.refl _
      · obtain ⟨k, hk, hmk⟩ := List.mem_flatMap.mp hm
        exact Desc.kid hk ((all_mem f k m (by have := size_le_sizeL hk; omega)).mp hmk)
    · intro hd
      rcases Desc.node_inv hd with rfl | ⟨k, hk, hmk⟩
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr
          ⟨k, hk, (all_mem f k m (by have := size_le_sizeL hk; omega)).mpr hmk⟩))

/-- FN-11's reachability at one node, as `reachableAfterLeaving` reads it. -/
def Rl (F : Nat) (m : Tree) : Bool :=
  (bracedBlocks m.kids).all fun b => b.dropLast.all fun s =>
    s.stmt.prod == "give_stmt" || (stmtPaths F [] s).any (·.2 == .through)

/-- No statement follows a delivery in a block of one node, as
`deliveriesPlaced` reads it. -/
def Pl (m : Tree) : Bool :=
  (bracedBlocks m.kids).all fun b => !b.dropLast.any (·.stmt.prod == "give_stmt")

/-- A value form that a binding holds. -/
def LetVal (m v : Tree) : Prop :=
  m.prod = "let_stmt" ∧ v ∈ m.kids ∧ (v.prod == "value_match" || v.prod == "value_if") = true

theorem giveWalk_node (f : Nat) (b : Bool) (p : String) (kids : List Tree) :
    giveWalk (f + 1) b (.node p kids) =
      (if p == "give_stmt" && !b then ["a delivery outside a value initializer"] else []) ++
      (if p == "let_stmt" then
          (kids.filter fun k => k.prod == "value_match" || k.prod == "value_if").flatMap (judgeInitializer f)
        else []) ++
      ((bracedBlocks kids).filterMap fun bl =>
        if bl.dropLast.any (fun s => s.stmt.prod == "give_stmt") then some "a statement follows a delivery"
        else none) ++
      kids.flatMap (giveWalk f (b || p == "value_match" || p == "value_if")) := by
  first | rfl | simp [giveWalk]

theorem deliveriesPlaced_node (f : Nat) (b : Bool) (p : String) (kids : List Tree) :
    deliveriesPlaced (f + 1) b (.node p kids) =
      (!(p == "give_stmt" && !b) && Pl (.node p kids) &&
        kids.all (deliveriesPlaced f (b || p == "value_match" || p == "value_if"))) := by
  first | rfl | simp [deliveriesPlaced, Pl, Tree.kids]

theorem filterMap_after_nil {p : String} {kids : List Tree} :
    ((bracedBlocks kids).filterMap fun bl =>
        if bl.dropLast.any (fun s => s.stmt.prod == "give_stmt") then some "a statement follows a delivery"
        else none) = [] ↔ Pl (.node p kids) = true := by
  rw [filterMap_nil]
  show (∀ bl ∈ bracedBlocks kids, (if bl.dropLast.any (fun s => s.stmt.prod == "give_stmt") then
      some "a statement follows a delivery" else none) = none) ↔
    (bracedBlocks kids).all (fun bl => !bl.dropLast.any (fun s => s.stmt.prod == "give_stmt")) = true
  rw [List.all_eq_true]
  constructor
  · intro h bl hbl
    have h1 := h bl hbl
    revert h1
    cases bl.dropLast.any (fun s => s.stmt.prod == "give_stmt") <;> simp
  · intro h bl hbl
    have h1 := h bl hbl
    revert h1
    cases bl.dropLast.any (fun s => s.stmt.prod == "give_stmt") <;> simp

/-- The recursion's walk finds no failure only where no delivery is
misplaced. -/
theorem gw_place : ∀ (f : Nat) (b : Bool) (n : Tree), giveWalk f b n = [] → deliveriesPlaced f b n = true
  | 0, _, _, _ => by simp [deliveriesPlaced]
  | _ + 1, _, .leaf _, _ => by simp [deliveriesPlaced]
  | f + 1, b, .node p kids, h => by
    rw [giveWalk_node, app_nil, app_nil, app_nil] at h
    obtain ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ := h
    rw [deliveriesPlaced_node]
    have hc : (p == "give_stmt" && !b) = false := by
      cases hc : (p == "give_stmt" && !b)
      · rfl
      · rw [hc] at h1; simp at h1
    have hpl : Pl (.node p kids) = true := filterMap_after_nil.mp h3
    have hk : kids.all (deliveriesPlaced f (b || p == "value_match" || p == "value_if")) = true :=
      List.all_eq_true.mpr fun k hk => gw_place f _ k (flatMap_nil.mp h4 k hk)
    rw [hc, hpl, hk]
    rfl

/-- The recursion's walk finds no failure only where `judgeInitializer`
finds none in each value form a binding holds. -/
theorem gw_inits : ∀ (f : Nat) (b : Bool) (n : Tree), giveWalk f b n = [] → size n ≤ f →
    ∀ m v, Desc m n → LetVal m v → ∃ g, size v ≤ g ∧ judgeInitializer g v = []
  | 0, _, n, _, hs => absurd hs (by have := size_pos n; omega)
  | _ + 1, _, .leaf t, _, _ => by
    intro m v hm hv
    rw [Desc.leaf_inv hm] at hv
    obtain ⟨_, hvk, _⟩ := hv
    simp [Tree.kids] at hvk
  | f + 1, b, .node p kids, h, hs => by
    intro m v hm hv
    rw [size_node] at hs
    rw [giveWalk_node, app_nil, app_nil, app_nil] at h
    obtain ⟨⟨⟨_, h2⟩, _⟩, h4⟩ := h
    rcases Desc.node_inv hm with rfl | ⟨k, hk, hmk⟩
    · obtain ⟨hp, hvk, hvp⟩ := hv
      have hp' : p = "let_stmt" := hp
      subst hp'
      have hvk' : v ∈ kids := hvk
      refine ⟨f, by have := size_le_sizeL hvk'; omega, ?_⟩
      rw [ite_eq_left (show ("let_stmt" == "let_stmt") = true from rfl)] at h2
      exact flatMap_nil.mp h2 v (List.mem_filter.mpr ⟨hvk', hvp⟩)
    · exact gw_inits f _ k (flatMap_nil.mp h4 k hk) (by have := size_le_sizeL hk; omega) m v hmk hv

/-- The recursion's walk finds no failure where no delivery is misplaced and
`judgeInitializer` finds none in each value form a binding holds. -/
theorem gw_of : ∀ (f : Nat) (b : Bool) (n : Tree), size n ≤ f → deliveriesPlaced f b n = true →
    (∀ m v, Desc m n → LetVal m v → ∀ g, size v ≤ g → judgeInitializer g v = []) → giveWalk f b n = []
  | 0, _, _, _, _, _ => by simp [giveWalk]
  | _ + 1, _, .leaf _, _, _, _ => by simp [giveWalk]
  | f + 1, b, .node p kids, hs, hd, hj => by
    rw [size_node] at hs
    rw [deliveriesPlaced_node, Bool.and_eq_true, Bool.and_eq_true] at hd
    obtain ⟨⟨h1, hpl⟩, hk⟩ := hd
    rw [giveWalk_node, app_nil, app_nil, app_nil]
    refine ⟨⟨⟨?_, ?_⟩, filterMap_after_nil.mpr hpl⟩, ?_⟩
    · have hc : (p == "give_stmt" && !b) = false := by
        cases hc : (p == "give_stmt" && !b)
        · rfl
        · rw [hc] at h1; simp at h1
      rw [hc]
      rfl
    · cases hp : (p == "let_stmt")
      · rfl
      · have hp' : p = "let_stmt" := by simpa using hp
        subst hp'
        rw [ite_eq_left (rfl : true = true)]
        refine flatMap_nil.mpr fun v hv => ?_
        obtain ⟨hvk, hvp⟩ := List.mem_filter.mp hv
        exact hj _ v (Desc.refl _) ⟨rfl, hvk, hvp⟩ f (by have := size_le_sizeL hvk; omega)
    · refine flatMap_nil.mpr fun k hkk => ?_
      exact gw_of f _ k (by have := size_le_sizeL hkk; omega) (List.all_eq_true.mp hk k hkk)
        (fun m v hm hv => hj m v (Desc.kid hkk hm) hv)

/-- Where no delivery is misplaced, no node has a statement after a
delivery. -/
theorem dp_pl : ∀ (f : Nat) (b : Bool) (n : Tree), size n ≤ f → deliveriesPlaced f b n = true →
    ∀ m, Desc m n → Pl m = true
  | 0, _, n, hs, _ => absurd hs (by have := size_pos n; omega)
  | _ + 1, _, .leaf t, _, _ => by
    intro m hm
    rw [Desc.leaf_inv hm]
    rfl
  | f + 1, b, .node p kids, hs, hd => by
    intro m hm
    rw [size_node] at hs
    rw [deliveriesPlaced_node, Bool.and_eq_true, Bool.and_eq_true] at hd
    obtain ⟨⟨_, hpl⟩, hk⟩ := hd
    rcases Desc.node_inv hm with rfl | ⟨k, hkk, hmk⟩
    · exact hpl
    · exact dp_pl f _ k (by have := size_le_sizeL hkk; omega) (List.all_eq_true.mp hk k hkk) m hmk

/-- A value form `valueForm?` gives is one a binding holds. -/
theorem letVal_of_valueForm {m v : Tree} (h : valueForm? m = some v) : LetVal m v := by
  unfold valueForm? at h
  split at h
  · rename_i hp
    refine ⟨by simpa using hp, List.mem_of_find?_eq_some h, ?_⟩
    have h2 := List.find?_some h
    rw [Bool.or_comm]
    exact h2
  · cases h

/-- Reachability reads every descendant. -/
theorem reach_iff (t : Tree) (hs : size t ≤ (t.tokens.length + 1) * 128) :
    reachableAfterLeaving t = true ↔ ∀ m, Desc m t → Rl ((t.tokens.length + 1) * 128) m = true := by
  rw [show reachableAfterLeaving t = (t.all ((t.tokens.length + 1) * 128)).all (Rl ((t.tokens.length + 1) * 128))
    from rfl, List.all_eq_true]
  constructor
  · intro h m hm
    exact h m ((all_mem _ t m hs).mpr hm)
  · intro h m hm
    exact h m ((all_mem _ t m hs).mp hm)

/-- The path judgment of the initializers reads every descendant. -/
theorem inits_iff (t : Tree) (F : Nat) (hs : size t ≤ (t.tokens.length + 1) * 128) :
    (initializers t).all (pathsDeliver F) = true ↔
      ∀ m, Desc m t → ∀ v, valueForm? m = some v → pathsDeliver F v = true := by
  rw [show initializers t = (t.all ((t.tokens.length + 1) * 128)).filterMap valueForm? from rfl,
    List.all_eq_true]
  constructor
  · intro h m hm v hv
    exact h v (List.mem_filterMap.mpr ⟨m, (all_mem _ t m hs).mpr hm, hv⟩)
  · intro h v hv
    obtain ⟨m, hm, hmv⟩ := List.mem_filterMap.mp hv
    exact h m ((all_mem _ t m hs).mp hm) v hmv

end DeliveryProof

end Kernel
