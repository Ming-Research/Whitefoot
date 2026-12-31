module

public import Whitefoot.SyntaxProof.DeliveryBlocks

/-!
# The statements no path enters a block of

A delivery, a break, a continue, a return, an assignment, a call, an
invariant and a binding of no value form: the path judgment and the
recursion agree on each from its production alone, its children being
leaves and inert nodes.
-/

@[expose] public section


namespace Kernel

namespace DeliveryProof

theorem quiet_dl {kids : List Tree} (hq : Quiet kids) (g : Nat) : fsum (deliveries g) kids = 0 :=
  fsum_zero (fun z hz => deliveries_inert g z (hq z hz))

theorem quiet_br {kids : List Tree} (hq : Quiet kids) (lbl : Option String) (g : Nat)
    (N : List (Option String)) : kids.any (breaksTo lbl g N) = false :=
  List.any_eq_false.mpr (fun z hz => by rw [breaksTo_inert lbl g N z (hq z hz)]; simp)

theorem findIdx_lt {p : Option String → Bool} :
    ∀ {l : List (Option String)} {i : Nat}, l.findIdx? p = some i → i < l.length
  | [], i, h => by simp at h
  | x :: xs, i, h => by
    rw [List.findIdx?_cons] at h
    cases hx : p x with
    | true =>
      rw [hx] at h
      simp at h
      subst h
      simp
    | false =>
      rw [hx] at h
      cases hj : xs.findIdx? p with
      | none =>
        rw [hj] at h
        simp at h
      | some j =>
        rw [hj] at h
        have := findIdx_lt hj
        simp at h
        simp
        omega

theorem loopDepth_lt {lab : Option String} {L : List (Option String)} {d : Nat} (h : loopDepth lab L = some d) :
    d < L.length := by
  cases lab with
  | none =>
    cases L with
    | nil => simp [loopDepth] at h
    | cons x xs =>
      simp [loopDepth] at h
      subst h
      simp
  | some l => exact findIdx_lt h

/-- The index `findIdx?` gives past a prefix. -/
theorem findIdx_app {p : Option String → Bool} : ∀ (N : List (Option String)) (a : Option String)
    (L₀ : List (Option String)),
    (N ++ a :: L₀).findIdx? p = some N.length ↔ (∀ x ∈ N, p x = false) ∧ p a = true
  | [], a, L₀ => by
    rw [List.nil_append, List.findIdx?_cons]
    cases p a <;> simp
  | x :: N, a, L₀ => by
    have ih := findIdx_app (p := p) N a L₀
    rw [List.cons_append, List.findIdx?_cons]
    cases hx : p x with
    | true =>
      constructor
      · intro h
        simp at h
      · rintro ⟨h, _⟩
        have := h x (List.mem_cons.mpr (Or.inl rfl))
        rw [hx] at this
        cases this
    | false =>
      show ((N ++ a :: L₀).findIdx? p).map (· + 1) = some (x :: N).length ↔
        (∀ y ∈ x :: N, p y = false) ∧ p a = true
      cases hr : (N ++ a :: L₀).findIdx? p with
      | none =>
        constructor
        · intro h
          simp at h
        · rintro ⟨h1, h2⟩
          have := ih.mpr ⟨fun y hy => h1 y (List.mem_cons.mpr (Or.inr hy)), h2⟩
          rw [hr] at this
          cases this
      | some j =>
        constructor
        · intro h
          have hj : j = N.length := by
            simp at h
            omega
          rw [hj] at hr
          obtain ⟨h1, h2⟩ := ih.mp hr
          refine ⟨fun y hy => ?_, h2⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hx
          · exact h1 y hy
        · rintro ⟨h1, h2⟩
          have := ih.mpr ⟨fun y hy => h1 y (List.mem_cons.mpr (Or.inr hy)), h2⟩
          rw [hr] at this
          cases this
          rfl

/-- A labelled break resolves to the loop after `N` exactly when `breaksTo`
finds it does. -/
theorem breaksTo_label_iff (lbl : Option String) (l : String) (N L₀ : List (Option String)) :
    (lbl == some l && !N.contains (some l)) = true ↔ loopDepth (some l) (N ++ lbl :: L₀) = some N.length := by
  rw [show loopDepth (some l) (N ++ lbl :: L₀) = (N ++ lbl :: L₀).findIdx? (· == some l) from rfl,
    findIdx_app, Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, h1⟩
    show (x == some l) = false
    cases hxe : (x == some l)
    · rfl
    · have e : x = some l := by simpa using hxe
      subst e
      have hc : N.contains (some l) = true := by simpa using hx
      rw [hc] at h2
      simp at h2
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    cases hc : N.contains (some l)
    · rfl
    · have hm : some l ∈ N := by simpa using hc
      have := h1 _ hm
      simp at this

theorem breaksTo_none_iff (N L₀ : List (Option String)) (lbl : Option String) :
    N.isEmpty = true ↔ loopDepth none (N ++ lbl :: L₀) = some N.length := by
  cases N <;> simp [loopDepth]

theorem qs_give {kids : List Tree} (hq : Quiet kids) : QS (.node "give_stmt" kids) := by
  have hpos := size_pos (Tree.node "give_stmt" kids)
  refine ⟨rfl, fun L f g hf hg => ?_, fun N lbl L₀ f g hf hg => ?_⟩
  · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [stmtPaths_give, completes_give, deliveries_give]
    refine ⟨by simp, by simp, ?_⟩
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [stmtPaths_give, breaksTo_other (p := "give_stmt") (by decide) (by decide) (by decide), quiet_br hq]
    simp

theorem qs_brk {kids : List Tree} (hq : Quiet kids) : QS (.node "break_stmt" kids) := by
  have hpos := size_pos (Tree.node "break_stmt" kids)
  refine ⟨rfl, fun L f g hf hg => ?_, fun N lbl L₀ f g hf hg => ?_⟩
  · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [stmtPaths_break, completes_break,
      deliveries_other (p := "break_stmt") (by decide) (by decide) (by decide), quiet_dl hq]
    cases hd : loopDepth (labelOf kids) L with
    | none =>
      refine ⟨by simp, by simp, ?_⟩
      intro p hp
      have hp' : p = (0, .leaves) := by simpa using hp
      rw [hp']
      exact Or.inr ⟨by simp, rfl, by simp, by simp⟩
    | some d =>
      refine ⟨by simp, by simp, ?_⟩
      intro p hp
      have hp' : p = (0, .breakTo d) := by simpa using hp
      rw [hp']
      refine Or.inr ⟨by simp, rfl, fun d' hd' => ?_, by simp⟩
      have e : d' = d := by simp at hd'; omega
      rw [e]
      exact loopDepth_lt hd
  · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [stmtPaths_break, breaksTo_break]
    cases hl : labelOf kids with
    | none =>
      try dsimp only
      rw [breaksTo_none_iff N L₀ lbl]
      cases loopDepth none (N ++ lbl :: L₀) <;> simp
    | some l =>
      try dsimp only
      rw [breaksTo_label_iff lbl l N L₀]
      cases loopDepth (some l) (N ++ lbl :: L₀) <;> simp

theorem qs_letNone {kids : List Tree} (hq : Quiet kids) : QS (.node "let_stmt" kids) := by
  have hpos := size_pos (Tree.node "let_stmt" kids)
  have hv : valueForm? (.node "let_stmt" kids) = none := by
    rw [valueForm_let]
    exact find?_none (fun z hz => by
      obtain ⟨_, h1, h2, _⟩ := inert_prod (hq z hz)
      show (z.prod == "value_if" || z.prod == "value_match") = false
      simp [h1, h2])
  refine ⟨rfl, fun L f g hf hg => ?_, fun N lbl L₀ f g hf hg => ?_⟩
  · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [stmtPaths_let, hv, completes_let, deliveries_other (p := "let_stmt") (by decide) (by decide) (by decide),
      quiet_dl hq]
    refine ⟨by simp, by simp, ?_⟩
    intro p hp
    have hp' : p = (0, .through) := by simpa using hp
    rw [hp']
    exact pinv_through_end L 0 rfl
  · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [stmtPaths_let, hv, breaksTo_other (p := "let_stmt") (by decide) (by decide) (by decide), quiet_br hq]
    simp

theorem qs_simple {p : String} {kids : List Tree} (hp : p ∈ simpleNames) (hq : Quiet kids) :
    QS (.node p kids) := by
  have hpos := size_pos (Tree.node p kids)
  have hst : (Tree.node p kids).stmt = .node p kids := by
    simp only [simpleNames, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨hst, fun L f g hf hg => ?_, fun N lbl L₀ f g hf hg => ?_⟩
  · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hthrough : PInv L (0, .through) := pinv_through_end L 0 rfl
    simp only [simpleNames, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · rw [stmtPaths_continue, completes_continue,
        deliveries_other (p := "continue_stmt") (by decide) (by decide) (by decide), quiet_dl hq]
      cases hd : loopDepth (labelOf kids) L with
      | none =>
        refine ⟨by simp, by simp, ?_⟩
        intro p hp
        have hp' : p = (0, .leaves) := by simpa using hp
        rw [hp']
        exact Or.inr ⟨by simp, rfl, by simp, by simp⟩
      | some d =>
        refine ⟨by simp, by simp, ?_⟩
        intro p hp
        have hp' : p = (0, .continueTo d) := by simpa using hp
        rw [hp']
        refine Or.inr ⟨by simp, rfl, by simp, fun d' hd' => ?_⟩
        have e : d' = d := by simp at hd'; omega
        rw [e]
        exact loopDepth_lt hd
    · rw [stmtPaths_return, completes_return,
        deliveries_other (p := "return_stmt") (by decide) (by decide) (by decide), quiet_dl hq]
      refine ⟨by simp, by simp, ?_⟩
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact Or.inr ⟨by simp, rfl, by simp, by simp⟩
    · rw [stmtPaths_set, completes_set, deliveries_other (p := "set_stmt") (by decide) (by decide) (by decide),
        quiet_dl hq]
      refine ⟨by simp, by simp, ?_⟩
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact hthrough
    · rw [stmtPaths_expr, completes_expr, deliveries_other (p := "expr_stmt") (by decide) (by decide) (by decide),
        quiet_dl hq]
      refine ⟨by simp, by simp, ?_⟩
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact hthrough
    · rw [stmtPaths_invariant, completes_invariant,
        deliveries_other (p := "invariant_stmt") (by decide) (by decide) (by decide), quiet_dl hq]
      refine ⟨by simp, by simp, ?_⟩
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact hthrough
  · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    simp only [simpleNames, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · rw [stmtPaths_continue, breaksTo_other (p := "continue_stmt") (by decide) (by decide) (by decide),
        quiet_br hq]
      cases loopDepth (labelOf kids) (N ++ lbl :: L₀) <;> simp
    · rw [stmtPaths_return, breaksTo_other (p := "return_stmt") (by decide) (by decide) (by decide), quiet_br hq]
      simp
    · rw [stmtPaths_set, breaksTo_other (p := "set_stmt") (by decide) (by decide) (by decide), quiet_br hq]
      simp
    · rw [stmtPaths_expr, breaksTo_other (p := "expr_stmt") (by decide) (by decide) (by decide), quiet_br hq]
      simp
    · rw [stmtPaths_invariant, breaksTo_other (p := "invariant_stmt") (by decide) (by decide) (by decide),
        quiet_br hq]
      simp

end DeliveryProof

end Kernel
