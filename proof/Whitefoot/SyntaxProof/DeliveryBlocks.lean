import Whitefoot.SyntaxProof.DeliveryShape
import Whitefoot.SyntaxProof.DeliveryWalk

/-!
# What the two judgments agree on, statement by statement and block by block

For a statement, the path judgment finds a path that reaches its end exactly
when the recursion says it neither delivers nor diverges, a delivering path
exactly when a delivery lies in it, and a path that breaks out to a loop
exactly when `breaksTo` finds a break to it (`QS`); a block, the same of its
statements' last and their sum (`QB`). Every path also ends in one delivery
or in none and inside the loops it names (`PInv`). A block agrees where each
statement before its last reaches its end, which FN-11's reachability and the
place of deliveries give.
-/

namespace Kernel

namespace DeliveryProof

/-- A path delivers once, or not at all and ends inside the loops `L` names. -/
def PInv (L : List (Option String)) (p : Nat × PathEnd) : Prop :=
  (p.2 = .delivers ∧ p.1 = 1) ∨
    (p.2 ≠ .delivers ∧ p.1 = 0 ∧ (∀ d, p.2 = .breakTo d → d < L.length) ∧
      (∀ d, p.2 = .continueTo d → d < L.length))

/-- The two judgments agree on a statement. -/
def QS (y : Tree) : Prop :=
  y.stmt = y ∧
  (∀ L f g, 2 * size y ≤ f → size y ≤ g →
    ((∃ p ∈ stmtPaths f L y, p.2 = .through) ↔ completes g y = false) ∧
    ((∃ p ∈ stmtPaths f L y, p.2 = .delivers) ↔ 0 < deliveries g y) ∧
    (∀ p ∈ stmtPaths f L y, PInv L p)) ∧
  (∀ N lbl L₀ f g, 2 * size y ≤ f → size y ≤ g →
    ((∃ p ∈ stmtPaths f (N ++ lbl :: L₀) y, p.2 = .breakTo N.length) ↔ breaksTo lbl g N y = true))

/-- The two judgments agree on a block. -/
def QB (S : List Tree) : Prop :=
  (∀ L f g, 2 * sizeL S + 1 ≤ f → sizeL S ≤ g →
    ((∃ p ∈ blockPaths f L S, p.2 = .through) ↔ blk g S = false) ∧
    ((∃ p ∈ blockPaths f L S, p.2 = .delivers) ↔ ∃ x ∈ S, 0 < deliveries g x) ∧
    (∀ p ∈ blockPaths f L S, PInv L p)) ∧
  (∀ N lbl L₀ f g, 2 * sizeL S + 1 ≤ f → sizeL S ≤ g →
    ((∃ p ∈ blockPaths f (N ++ lbl :: L₀) S, p.2 = .breakTo N.length) ↔
      ∃ x ∈ S, breaksTo lbl g N x = true))

/-! ## Paths of lists -/

theorem exists_append {α : Type} {l1 l2 : List α} {P : α → Prop} :
    (∃ p ∈ l1 ++ l2, P p) ↔ (∃ p ∈ l1, P p) ∨ (∃ p ∈ l2, P p) := by
  constructor
  · rintro ⟨p, hp, hP⟩
    rcases List.mem_append.mp hp with h | h
    · exact Or.inl ⟨p, h, hP⟩
    · exact Or.inr ⟨p, h, hP⟩
  · rintro (⟨p, hp, hP⟩ | ⟨p, hp, hP⟩)
    · exact ⟨p, List.mem_append.mpr (Or.inl hp), hP⟩
    · exact ⟨p, List.mem_append.mpr (Or.inr hp), hP⟩

theorem exists_flatMap {α β : Type} {bs : List α} {g : α → List β} {P : β → Prop} :
    (∃ p ∈ bs.flatMap g, P p) ↔ ∃ b ∈ bs, ∃ p ∈ g b, P p := by
  constructor
  · rintro ⟨p, hp, hP⟩
    obtain ⟨b, hb, hpb⟩ := List.mem_flatMap.mp hp
    exact ⟨b, hb, p, hpb, hP⟩
  · rintro ⟨b, hb, p, hpb, hP⟩
    exact ⟨p, List.mem_flatMap.mpr ⟨b, hb, hpb⟩, hP⟩

theorem exists_filterMap {α β : Type} {l : List α} {g : α → Option β} {P : β → Prop} :
    (∃ p ∈ l.filterMap g, P p) ↔ ∃ q ∈ l, ∃ p, g q = some p ∧ P p := by
  constructor
  · rintro ⟨p, hp, hP⟩
    obtain ⟨q, hq, hg⟩ := List.mem_filterMap.mp hp
    exact ⟨q, hq, p, hg, hP⟩
  · rintro ⟨q, hq, p, hg, hP⟩
    exact ⟨p, List.mem_filterMap.mpr ⟨q, hq, hg⟩, hP⟩

theorem pinv_through {L : List (Option String)} {q : Nat × PathEnd} (hq : PInv L q) (ht : q.2 = .through) :
    q.1 = 0 := by
  rcases hq with ⟨h1, _⟩ | ⟨_, h0, _⟩
  · rw [h1] at ht
    cases ht
  · exact h0

theorem pinv_shift {L : List (Option String)} {q r : Nat × PathEnd} (hq0 : q.1 = 0) (hr : PInv L r) :
    PInv L (q.1 + r.1, r.2) := by
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, by show q.1 + r.1 = 1; omega⟩
  · exact Or.inr ⟨h1, by show q.1 + r.1 = 0; omega, h3, h4⟩

theorem pinv_through_end (L : List (Option String)) (k : Nat) (hk : k = 0) : PInv L (k, .through) :=
  Or.inr ⟨by simp, hk, by simp, by simp⟩

/-! ## What a loop and a binding make of a path -/

theorem loopOut_spec : ∀ (q p : Nat × PathEnd), loopOut q = some p →
    p.1 = q.1 ∧ (p.2 = .through ↔ q.2 = .breakTo 0) ∧ (p.2 = .delivers ↔ q.2 = .delivers) ∧
      (∀ d, p.2 = .breakTo d ↔ q.2 = .breakTo (d + 1))
  | (k, .delivers), p, h => by cases h; simp
  | (k, .leaves), p, h => by cases h; simp
  | (k, .breakTo 0), p, h => by cases h; simp
  | (k, .breakTo (d + 1)), p, h => by cases h; simp
  | (k, .continueTo 0), p, h => by cases h
  | (k, .continueTo (d + 1)), p, h => by cases h; simp
  | (k, .through), p, h => by cases h

theorem loopOut_inv {L : List (Option String)} {lbl : Option String} :
    ∀ (q p : Nat × PathEnd), PInv (lbl :: L) q → loopOut q = some p → PInv L p
  | (k, .delivers), p, hq, h => by
    cases h
    rcases hq with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact Or.inl ⟨rfl, h1⟩
    · exact absurd rfl h1
  | (k, .leaves), p, hq, h => by
    cases h
    rcases hq with ⟨h1, _⟩ | ⟨_, h0, _, _⟩
    · cases h1
    · exact Or.inr ⟨by simp, h0, by simp, by simp⟩
  | (k, .breakTo 0), p, hq, h => by
    cases h
    rcases hq with ⟨h1, _⟩ | ⟨_, h0, _, _⟩
    · cases h1
    · exact Or.inr ⟨by simp, h0, by simp, by simp⟩
  | (k, .breakTo (d + 1)), p, hq, h => by
    cases h
    rcases hq with ⟨h1, _⟩ | ⟨_, h0, hb, _⟩
    · cases h1
    · refine Or.inr ⟨by simp, h0, ?_, by simp⟩
      intro d' hd'
      have e : d' = d := by simp at hd'; omega
      rw [e]
      have := hb (d + 1) rfl
      simp at this
      omega
  | (k, .continueTo 0), p, _, h => by cases h
  | (k, .continueTo (d + 1)), p, hq, h => by
    cases h
    rcases hq with ⟨h1, _⟩ | ⟨_, h0, _, hc⟩
    · cases h1
    · refine Or.inr ⟨by simp, h0, by simp, ?_⟩
      intro d' hd'
      have e : d' = d := by simp at hd'; omega
      rw [e]
      have := hc (d + 1) rfl
      simp at this
      omega
  | (k, .through), p, _, h => by cases h

theorem letOut_spec : ∀ (q p : Nat × PathEnd), letOut q = some p →
    p.2 ≠ .delivers ∧ (p.2 = .through ↔ q.2 = .delivers) ∧ (∀ d, p.2 = .breakTo d ↔ q.2 = .breakTo d)
  | (k, .delivers), p, h => by cases h; simp
  | (k, .leaves), p, h => by cases h; simp
  | (k, .breakTo d), p, h => by cases h; simp
  | (k, .continueTo d), p, h => by cases h; simp
  | (k, .through), p, h => by cases h

theorem letOut_inv {L : List (Option String)} :
    ∀ (q p : Nat × PathEnd), PInv L q → letOut q = some p → PInv L p
  | (k, .delivers), p, _, h => by
    cases h
    exact Or.inr ⟨by simp, rfl, by simp, by simp⟩
  | (k, .leaves), p, _, h => by
    cases h
    exact Or.inr ⟨by simp, rfl, by simp, by simp⟩
  | (k, .breakTo d), p, hq, h => by
    cases h
    rcases hq with ⟨h1, _⟩ | ⟨_, _, hb, _⟩
    · cases h1
    · refine Or.inr ⟨by simp, rfl, ?_, by simp⟩
      intro d' hd'
      have e : d' = d := by simp at hd'; omega
      rw [e]
      exact hb d rfl
  | (k, .continueTo d), p, hq, h => by
    cases h
    rcases hq with ⟨h1, _⟩ | ⟨_, _, _, hc⟩
    · cases h1
    · refine Or.inr ⟨by simp, rfl, by simp, ?_⟩
      intro d' hd'
      have e : d' = d := by simp at hd'; omega
      rw [e]
      exact hc d rfl
  | (k, .through), p, _, h => by cases h

/-! ## Paths of a block -/

theorem bp_nil_through {L : List (Option String)} {f : Nat} (hf : 1 ≤ f) :
    ∃ r ∈ blockPaths f L [], r.2 = .through := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  rw [blockPaths_nil]
  exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩

theorem bp_nil_end {L : List (Option String)} {f : Nat} {e : PathEnd} (he : e ≠ .through) (hf : 1 ≤ f) :
    ¬ ∃ r ∈ blockPaths f L [], r.2 = e := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  rw [blockPaths_nil]
  rintro ⟨r, hr, hre⟩
  rw [List.mem_singleton.mp hr] at hre
  exact he hre.symm

theorem bp_cons_through {f : Nat} {L : List (Option String)} {s : Tree} {rest : List Tree} :
    (∃ p ∈ blockPaths (f + 1) L (s :: rest), p.2 = .through) ↔
      (∃ q ∈ stmtPaths f L s, q.2 = .through) ∧ ∃ r ∈ blockPaths f L rest, r.2 = .through := by
  constructor
  · rintro ⟨p, hp, hpt⟩
    obtain ⟨q, hq, h⟩ := mem_blockPaths_cons.mp hp
    rcases h with ⟨hqt, r, hr, rfl⟩ | ⟨hqt, rfl⟩
    · exact ⟨⟨q, hq, hqt⟩, r, hr, hpt⟩
    · exact absurd hpt hqt
  · rintro ⟨⟨q, hq, hqt⟩, r, hr, hrt⟩
    exact ⟨(q.1 + r.1, r.2), mem_blockPaths_cons.mpr ⟨q, hq, Or.inl ⟨hqt, r, hr, rfl⟩⟩, hrt⟩

theorem bp_cons_end {f : Nat} {L : List (Option String)} {s : Tree} {rest : List Tree} {e : PathEnd}
    (he : e ≠ .through) :
    (∃ p ∈ blockPaths (f + 1) L (s :: rest), p.2 = e) ↔
      (∃ q ∈ stmtPaths f L s, q.2 = e) ∨
        ((∃ q ∈ stmtPaths f L s, q.2 = .through) ∧ ∃ r ∈ blockPaths f L rest, r.2 = e) := by
  constructor
  · rintro ⟨p, hp, hpe⟩
    obtain ⟨q, hq, h⟩ := mem_blockPaths_cons.mp hp
    rcases h with ⟨hqt, r, hr, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inr ⟨⟨q, hq, hqt⟩, r, hr, hpe⟩
    · exact Or.inl ⟨_, hq, hpe⟩
  · rintro (⟨q, hq, hqe⟩ | ⟨⟨q, hq, hqt⟩, r, hr, hre⟩)
    · refine ⟨q, mem_blockPaths_cons.mpr ⟨q, hq, Or.inr ⟨?_, rfl⟩⟩, hqe⟩
      rw [hqe]
      exact he
    · exact ⟨(q.1 + r.1, r.2), mem_blockPaths_cons.mpr ⟨q, hq, Or.inl ⟨hqt, r, hr, rfl⟩⟩, hre⟩

theorem mem_dropLast_cons {x s : Tree} {rest : List Tree} (h : s ∈ rest.dropLast) : s ∈ (x :: rest).dropLast := by
  cases rest with
  | nil => simp at h
  | cons z zs =>
    show s ∈ x :: (z :: zs).dropLast
    exact List.mem_cons.mpr (Or.inr h)

theorem head_mem_dropLast {x : Tree} {rest : List Tree} (h : rest ≠ []) : x ∈ (x :: rest).dropLast := by
  cases rest with
  | nil => exact absurd rfl h
  | cons z zs =>
    show x ∈ x :: (z :: zs).dropLast
    exact List.mem_cons.mpr (Or.inl rfl)

/-- The size of a block that starts with a statement node. -/
theorem sizeL_wrap (y : Tree) (rest : List Tree) :
    sizeL (.node "stmt" [y] :: rest) = size y + 1 + sizeL rest := by
  have h1 := sizeL_cons (Tree.node "stmt" [y]) rest
  have h2 := size_node "stmt" [y]
  have h3 := sizeL_cons y []
  have h4 := sizeL_nil
  omega

theorem qb_nil : QB [] := by
  refine ⟨fun L f g hf _ => ?_, fun N lbl L₀ f g hf _ => ?_⟩
  · have hf' : 1 ≤ f := by omega
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun _ => rfl, fun _ => bp_nil_through hf'⟩
    · constructor
      · intro h
        exact absurd h (bp_nil_end (by simp) hf')
      · rintro ⟨x, hx, _⟩
        cases hx
    · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [blockPaths_nil]
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact pinv_through_end L 0 rfl
  · have hf' : 1 ≤ f := by omega
    constructor
    · intro h
      exact absurd h (bp_nil_end (by simp) hf')
    · rintro ⟨x, hx, _⟩
      cases hx

/-- A block agrees when its first statement agrees, reaches its end where
statements follow it, and the rest agrees. -/
theorem qb_cons {F : Nat} {y : Tree} {rest : List Tree} (hy : QS y) (hr : QB rest)
    (hhead : rest ≠ [] → ∃ p ∈ stmtPaths F [] (.node "stmt" [y]), p.2 = .through) (hF : 2 * size y ≤ F) :
    QB (.node "stmt" [y] :: rest) := by
  obtain ⟨hst, hE, hB⟩ := hy
  obtain ⟨hrE, hrB⟩ := hr
  have hsp : ∀ f L, stmtPaths f L (.node "stmt" [y]) = stmtPaths f L y :=
    fun f L => stmtPaths_stmt_eq (by rw [stmt_wrap, hst])
  have hcp : ∀ g, completes g (.node "stmt" [y]) = completes g y :=
    fun g => completes_stmt_eq (by rw [stmt_wrap, hst])
  have hsz : sizeL (.node "stmt" [y] :: rest) = size y + 1 + sizeL rest := sizeL_wrap y rest
  have hthru : rest ≠ [] → ∀ L f', 2 * size y ≤ f' → ∃ q ∈ stmtPaths f' L y, q.2 = .through := by
    intro hne L f' hf'
    obtain ⟨p, hp, hpt⟩ := hhead hne
    rw [hsp] at hp
    have h1 := ((hE [] F (size y) hF (Nat.le_refl _)).1).mp ⟨p, hp, hpt⟩
    exact ((hE L f' (size y) hf' (Nat.le_refl _)).1).mpr h1
  refine ⟨fun L f g hf hg => ?_, fun N lbl L₀ f g hf hg => ?_⟩
  · rw [hsz] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hdl : deliveries (g' + 1) (.node "stmt" [y]) = deliveries g' y := deliveries_wrap g' y
    refine ⟨?_, ?_, ?_⟩
    · rw [bp_cons_through, hsp]
      rcases rest with _ | ⟨z, zs⟩
      · have h2 := bp_nil_through (L := L) (f := f') (by omega)
        rw [show blk (g' + 1) [Tree.node "stmt" [y]] = completes (g' + 1) (.node "stmt" [y]) from rfl, hcp,
          ← (hE L f' (g' + 1) (by omega) (by omega)).1]
        exact ⟨fun h => h.1, fun h => ⟨h, h2⟩⟩
      · have h1 := hthru (by simp) L f' (by omega)
        rw [show blk (g' + 1) (Tree.node "stmt" [y] :: z :: zs) = blk (g' + 1) (z :: zs) from by
            first | rfl | simp [blk, List.getLast?_cons_cons],
          ← (hrE L f' (g' + 1) (by omega) (by omega)).1]
        exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
    · rw [bp_cons_end (e := .delivers) (by simp), hsp, (hE L f' g' (by omega) (by omega)).2.1]
      rcases rest with _ | ⟨z, zs⟩
      · have h2 := bp_nil_end (L := L) (f := f') (e := .delivers) (by simp) (by omega)
        constructor
        · rintro (h | ⟨_, h⟩)
          · exact ⟨.node "stmt" [y], List.mem_singleton.mpr rfl, by rw [hdl]; exact h⟩
          · exact absurd h h2
        · rintro ⟨x, hx, hpos⟩
          rw [List.mem_singleton.mp hx, hdl] at hpos
          exact Or.inl hpos
      · have h1 := hthru (by simp) L f' (by omega)
        rw [(hrE L f' (g' + 1) (by omega) (by omega)).2.1]
        constructor
        · rintro (h | ⟨_, x, hx, hpos⟩)
          · exact ⟨.node "stmt" [y], List.mem_cons.mpr (Or.inl rfl), by rw [hdl]; exact h⟩
          · exact ⟨x, List.mem_cons.mpr (Or.inr hx), hpos⟩
        · rintro ⟨x, hx, hpos⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · rw [hdl] at hpos
            exact Or.inl hpos
          · exact Or.inr ⟨h1, x, hx, hpos⟩
    · intro p hp
      obtain ⟨q, hq, h⟩ := mem_blockPaths_cons.mp hp
      rw [hsp] at hq
      have hqi := (hE L f' g' (by omega) (by omega)).2.2 q hq
      rcases h with ⟨hqt, r, hr, rfl⟩ | ⟨_, rfl⟩
      · exact pinv_shift (pinv_through hqi hqt) ((hrE L f' g' (by omega) (by omega)).2.2 r hr)
      · exact hqi
  · rw [hsz] at hf hg
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hbr : breaksTo lbl (g' + 1) N (.node "stmt" [y]) = breaksTo lbl g' N y := breaksTo_wrap lbl g' N y
    rw [bp_cons_end (e := .breakTo N.length) (by simp), hsp, hB N lbl L₀ f' g' (by omega) (by omega)]
    rcases rest with _ | ⟨z, zs⟩
    · have h2 := bp_nil_end (L := N ++ lbl :: L₀) (f := f') (e := .breakTo N.length) (by simp) (by omega)
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact ⟨.node "stmt" [y], List.mem_singleton.mpr rfl, by rw [hbr]; exact h⟩
        · exact absurd h h2
      · rintro ⟨x, hx, hb⟩
        rw [List.mem_singleton.mp hx, hbr] at hb
        exact Or.inl hb
    · have h1 := hthru (by simp) (N ++ lbl :: L₀) f' (by omega)
      rw [hrB N lbl L₀ f' (g' + 1) (by omega) (by omega)]
      constructor
      · rintro (h | ⟨_, x, hx, hb⟩)
        · exact ⟨.node "stmt" [y], List.mem_cons.mpr (Or.inl rfl), by rw [hbr]; exact h⟩
        · exact ⟨x, List.mem_cons.mpr (Or.inr hx), hb⟩
      · rintro ⟨x, hx, hb⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [hbr] at hb
          exact Or.inl hb
        · exact Or.inr ⟨h1, x, hx, hb⟩

/-- A block agrees when each statement agrees and each but the last reaches
its end. -/
theorem qb_of {F : Nat} : ∀ (S : List Tree), Wrapped S → (∀ y, Tree.node "stmt" [y] ∈ S → QS y) →
    (∀ s ∈ S.dropLast, ∃ p ∈ stmtPaths F [] s, p.2 = .through) → 2 * sizeL S ≤ F → QB S
  | [], _, _, _, _ => qb_nil
  | x :: rest, hw, hq, hr, hF => by
    obtain ⟨y, rfl⟩ := hw x (List.mem_cons.mpr (Or.inl rfl))
    have hsz : sizeL (Tree.node "stmt" [y] :: rest) = size y + 1 + sizeL rest := sizeL_wrap y rest
    refine qb_cons (F := F) (hq y (List.mem_cons.mpr (Or.inl rfl))) ?_ ?_ (by omega)
    · exact qb_of rest (fun z hz => hw z (List.mem_cons.mpr (Or.inr hz)))
        (fun y' hy' => hq y' (List.mem_cons.mpr (Or.inr hy'))) (fun s hs => hr s (mem_dropLast_cons hs))
        (by omega)
    · intro hne
      exact hr _ (head_mem_dropLast hne)

/-! ## The hypotheses at each node -/

/-- Every value form a node binds has a delivering path. -/
def Hl (F : Nat) (m : Tree) : Prop :=
  ∀ v, valueForm? m = some v → ((initBranches F v).flatMap (blockPaths F [])).any (·.2 == .delivers) = true

/-- Reachability, the place of deliveries and a delivering path of each
bound value form, at every descendant. -/
def Hyp (F : Nat) (x : Tree) : Prop := ∀ m, Desc m x → Rl F m = true ∧ Pl m = true ∧ Hl F m

theorem hyp_kid {F : Nat} {p : String} {kids : List Tree} {k : Tree} (hyp : Hyp F (.node p kids))
    (hk : k ∈ kids) : Hyp F k :=
  fun m hm => hyp m (Desc.kid hk hm)

theorem hyp_wrap {F : Nat} {y : Tree} (hyp : Hyp F (.node "stmt" [y])) : Hyp F y :=
  hyp_kid hyp (List.mem_singleton.mpr rfl)

/-- Where a node is reachable and no statement follows a delivery in it,
each statement but the last of its blocks reaches its end. -/
theorem reach_block {F : Nat} {m : Tree} {S : List Tree} (hr : Rl F m = true) (hp : Pl m = true)
    (hS : S ∈ bracedBlocks m.kids) : ∀ s ∈ S.dropLast, ∃ q ∈ stmtPaths F [] s, q.2 = .through := by
  intro s hs
  have h1 : (S.dropLast.all fun s => s.stmt.prod == "give_stmt" || (stmtPaths F [] s).any (·.2 == .through)) =
      true := List.all_eq_true.mp hr S hS
  have h2 : (!S.dropLast.any (·.stmt.prod == "give_stmt")) = true := List.all_eq_true.mp hp S hS
  have h1s : (s.stmt.prod == "give_stmt" || (stmtPaths F [] s).any (·.2 == .through)) = true :=
    List.all_eq_true.mp h1 s hs
  have hg : (s.stmt.prod == "give_stmt") = false := by
    cases hgs : (s.stmt.prod == "give_stmt")
    · rfl
    · have hany : S.dropLast.any (·.stmt.prod == "give_stmt") = true := List.any_eq_true.mpr ⟨s, hs, hgs⟩
      rw [hany] at h2
      simp at h2
  rw [hg, Bool.false_or] at h1s
  obtain ⟨q, hq, hqe⟩ := List.any_eq_true.mp h1s
  exact ⟨q, hq, by simpa using hqe⟩

/-- A block between braces of a node agrees when its statements do. -/
theorem qb_in {F : Nat} {p : String} {kids S : List Tree} (hyp : Hyp F (.node p kids))
    (hS : S ∈ bracedBlocks kids) (hw : Wrapped S)
    (ih : ∀ y, Tree.node "stmt" [y] ∈ S → 2 * size y ≤ F → Hyp F y → QS y)
    (hsl : sizeL S ≤ sizeL kids) (hF : 2 * size (.node p kids) ≤ F) : QB S := by
  obtain ⟨hR, hP, _⟩ := hyp _ (Desc.refl _)
  have hreach := reach_block (m := .node p kids) hR hP hS
  rw [size_node] at hF
  refine qb_of S hw (fun y hy => ih y hy ?_ ?_) hreach (by omega)
  · have h1 := size_le_sizeL (mem_bracedBlocks hS hy)
    rw [size_node, sizeL_cons, sizeL_nil] at h1
    omega
  · exact hyp_wrap (hyp_kid hyp (mem_bracedBlocks hS hy))

end DeliveryProof

end Kernel
