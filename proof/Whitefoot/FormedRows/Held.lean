module

public import Whitefoot.FormedRows.Refill

/-! # The two rows of an operand that moves a part

An offset saved by the first row becomes a move of two tokens in the
second. Each original atom has at least one token, so doubling the token
count also covers a borrow with several saved offsets and endpoints.
-/

@[expose] public section


namespace Kernel.FormedRows

abbrev Saved (fuel : Nat) (held : List (String × Tree)) := ∀ x ∈ held, Operand fuel x.2

private theorem positive {a : Tree} (h : AtomShape a) : 0 < a.tokens.length := by
  cases h with
  | read p => cases p; simp [Tree.tokens, Tree.tokensList]
  | _ => simp [Tree.tokens, Tree.tokensList]

variable {scope : List (String × String)} {ended : List String} {fuel : Nat}
  {held : List (String × Tree)}

private theorem saved_atom {as : String → Tree} (shape : ∀ x, AtomShape (as x)) (short : ∀ x, (as x).tokens.length ≤ 2)
    {a : Tree} (ha : Operand fuel a) (hh : Saved fuel held) :
    let r := holdAs as scope ended held a
    AtomShape r.1 ∧ r.1.tokens.length ≤ 2 * a.tokens.length ∧ Saved fuel r.2 := by
  unfold holdAs
  split
  · exact ⟨ha.shape, Nat.le_mul_of_pos_left _ (by decide), hh⟩
  · refine ⟨shape _, ?_, ?_⟩
    · have := positive ha.shape
      have := short s!"#held{held.length}"
      dsimp only
      omega
    · intro x hx
      rcases List.mem_append.mp hx with mem | mem
      · exact hh _ mem
      cases List.mem_singleton.mp mem
      exact ha

private theorem saved_move {a : Tree} (ha : Operand fuel a) (hh : Saved fuel held) :
    let r := holdAs moveOf scope ended held a
    AtomShape r.1 ∧ r.1.tokens.length ≤ 2 * a.tokens.length ∧ Saved fuel r.2 :=
  saved_atom (fun _ => .move _ (.base _ [] (by simp))) (fun _ => Nat.le_refl 2) ha hh

private theorem saved_read {a : Tree} (ha : Operand fuel a) (hh : Saved fuel held) :
    let r := holdAs readOf scope ended held a
    AtomShape r.1 ∧ r.1.tokens.length ≤ 2 * a.tokens.length ∧ Saved fuel r.2 :=
  saved_atom (fun _ => .read (.base _ [] (by simp))) (fun _ => Nat.le_succ 1) ha hh

abbrev Acc := List Tree × List (String × Tree)

def saveStep (scope : List (String × String)) (ended : List String) : Acc → Tree → Acc :=
  fun (done, held) step =>
    match step.kids with
    | bracket :: .node "atom" ks :: rest =>
      let (offset, held) := holdAs readOf scope ended held (.node "atom" ks)
      match rest with
      | .node "range_tail" [dots, hi] :: close =>
        let (upper, held) := holdAs readOf scope ended held hi
        (done ++ [.node step.prod (bracket :: offset :: .node "range_tail" [dots, upper] :: close)], held)
      | _ => (done ++ [.node step.prod (bracket :: offset :: rest)], held)
    | _ => (done ++ [step], held)

abbrev count (ss : List Tree) := (Tree.tokensList ss).length

def Kept (fuel n : Nat) (acc : Acc) :=
  Steps acc.1 ∧ count acc.1 ≤ n ∧ Saved fuel acc.2

private theorem append_step {done : List Tree} {n : Nat} (hd : Steps done) (hh : Saved fuel held)
    {s : Tree} (hs : StepShape s) (le : count done + s.tokens.length ≤ n) :
    Kept fuel n (done ++ [s], held) := by
  refine ⟨fun t mem => ?_, ?_, hh⟩
  · rcases List.mem_append.mp mem with m | m
    · exact hd _ m
    cases List.mem_singleton.mp m
    exact hs
  · simpa [count, Tree.tokensList_append, Tree.tokensList] using le

private theorem index_length {a b : Tree} (l r : Tok) (n : Nat)
    (le : b.tokens.length ≤ 2 * a.tokens.length) :
    n + (Tree.node "psuffix" [.leaf l, b, .leaf r]).tokens.length ≤
      n + 2 * (Tree.node "psuffix" [.leaf l, a, .leaf r]).tokens.length := by
  simp only [Tree.tokens, Tree.tokensList, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem range_length {a b x y : Tree} (l dots r : Tok) (n : Nat)
    (lo : x.tokens.length ≤ 2 * a.tokens.length) (hi : y.tokens.length ≤ 2 * b.tokens.length) :
    n + (Tree.node "psuffix" [.leaf l, x, .node "range_tail" [.leaf dots, y], .leaf r]).tokens.length ≤
      n + 2 * (Tree.node "psuffix" [.leaf l, a, .node "range_tail" [.leaf dots, b], .leaf r]).tokens.length := by
  simp only [Tree.tokens, Tree.tokensList, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem save_step {acc : Acc} {s : Tree} (hs : StepShape s)
    (bound : 4 * s.tokens.length + 4 ≤ fuel) (hd : Steps acc.1) (hh : Saved fuel acc.2) :
    Kept fuel (count acc.1 + 2 * s.tokens.length) (saveStep scope ended acc s) := by
  obtain ⟨done, hsaved⟩ := acc
  change Saved fuel hsaved at hh
  change Steps done at hd
  dsimp only
  cases hs with
  | index l r a =>
    obtain ⟨ks, rfl⟩ := a.node
    simp only [Tree.tokens, Tree.tokensList, List.length_append, List.length_cons, List.length_nil] at bound
    have one := saved_read (scope := scope) (ended := ended)
      ⟨a, by simp only [Tree.tokens]; omega⟩ hh
    obtain ⟨shape, le, ok⟩ := one
    exact append_step hd ok (.index l r shape) (index_length l r (count done) le)
  | @range l dots r _ b a hi =>
    obtain ⟨ks, rfl⟩ := a.node
    simp only [Tree.tokens, Tree.tokensList, List.length_append, List.length_cons, List.length_nil] at bound
    have one := saved_read (scope := scope) (ended := ended)
      ⟨a, by simp only [Tree.tokens]; omega⟩ hh
    obtain ⟨shape, le, ok⟩ := one
    have two := saved_read (scope := scope) (ended := ended) ⟨hi, by omega⟩ ok
    obtain ⟨shape', le', ok'⟩ := two
    exact append_step hd ok' (.range l dots r shape shape') (range_length l dots r (count done) le le')
  | deref t => exact append_step hd hh (.deref t) (by omega)
  | field a b => exact append_step hd hh (.field a b) (by omega)
  | payload a b c d => exact append_step hd hh (.payload a b c d) (by omega)

private theorem save_steps {ss : List Tree} (hs : Steps ss) (bound : 4 * count ss + 4 ≤ fuel)
    {acc : Acc} (hd : Steps acc.1) (hh : Saved fuel acc.2) :
    Kept fuel (count acc.1 + 2 * count ss) (ss.foldl (saveStep scope ended) acc) := by
  induction ss generalizing acc with
  | nil => exact ⟨hd, Nat.le_add_right _ _, hh⟩
  | cons s ss ih =>
    have eq : count (s :: ss) = s.tokens.length + count ss := List.length_append
    obtain ⟨steps, le, saved⟩ := save_step (scope := scope) (ended := ended) hs.head (by omega) hd hh
    obtain ⟨final, len, ok⟩ := ih hs.tail (by omega) steps saved
    rw [List.foldl_cons]
    exact ⟨final, by omega, ok⟩

theorem held_operand {a : Tree} (ha : AtomShape a) (bound : 4 * a.tokens.length + 4 ≤ fuel)
    (hh : Saved fuel held) :
    let r := holdOperand scope ended held a
    Operand fuel r.1 ∧ Saved fuel r.2 := by
  have plain : Operand fuel (holdAs moveOf scope ended held a).1 ∧ Saved fuel (holdAs moveOf scope ended held a).2 := by
    obtain ⟨shape, le, saved⟩ := saved_move (scope := scope) (ended := ended) ⟨ha, by omega⟩ hh
    exact ⟨⟨shape, by omega⟩, saved⟩
  cases ha with
  | literal | move => exact plain
  | read p => cases p; exact plain
  | borrow t amp p =>
    cases p with
    | base x ss steps =>
      have len : 4 * (count ss + 2) + 4 ≤ fuel := by
        simp [count, Tree.tokens, Tree.tokensList] at bound ⊢
        omega
      have kept := save_steps (scope := scope) (ended := ended) (acc := ([], held))
        steps (by omega) (fun _ h => by cases h) hh
      let r := ss.foldl (saveStep scope ended) ([], held)
      have done : Steps r.1 ∧ count r.1 ≤ 0 + 2 * count ss ∧ Saved fuel r.2 := kept
      refine ⟨⟨.borrow t amp (.base x r.1 done.1), ?_⟩, done.2.2⟩
      have := done.2.1
      change 2 * (Tree.node "atom" [.node "borrow_expr" [.leaf t,
        .node "place" (.node "pbase" [.leaf x] :: r.1)]]).tokens.length + 4 ≤ fuel
      simp [count, Tree.tokens, Tree.tokensList] at this len ⊢
      omega

end Kernel.FormedRows
