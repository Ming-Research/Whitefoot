import Whitefoot.FormedRows.Paths

/-!
# Form through evaluation of operands

The fuel of a statement is four times its token count plus eight. The six
mutually recursive readers spend at most four calls per token. The additive
constants account for moving from an atom to a run or a place without
necessarily passing a token.
-/

namespace Kernel.FormedRows

variable {P : Type} {K : Control P → Prop}

private theorem run_ends {sub : Option Subscript} {base lo hi : Held} {k : Held → Row P}
    (hk : ∀ v, RowEnds K Other (k v)) : RowEnds K Other (withRun sub base lo hi k) := by
  simp only [withRun]
  repeat' first
    | exact .outside _ (by decide +kernel)
    | exact hk _
    | (apply RowEnds.read; intro)
    | split

private theorem count_ends {k : Held → Row P} (hk : ∀ v, RowEnds K Other (k v)) (v : Held) :
    RowEnds K Other (withCount k v) := by
  unfold withCount
  split
  · exact hk _
  · exact .outside _ (by decide +kernel)

private theorem entries_ends {k : Place → List Place → Row P} (hk : ∀ p ks, RowEnds K Other (k p ks)) (v : Held) :
    RowEnds K Other (withEntriesLength k v) := by
  unfold withEntriesLength
  split
  · exact hk _ _
  · exact .outside _ (by decide +kernel)

def Steps (ss : List Tree) := ∀ s ∈ ss, StepShape s

theorem Steps.tail {s ss} (h : Steps (s :: ss)) : Steps ss :=
  fun _ mem => h _ (List.mem_cons_of_mem _ mem)

theorem Steps.head {s ss} (h : Steps (s :: ss)) : StepShape s := h _ List.mem_cons_self

structure Evaluation (K : Control P → Prop) (prm : RowParams) (src : Source) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) : Prop where
  atom : ∀ {a}, AtomShape a → 4 * a.tokens.length + 4 ≤ fuel →
    ∀ {k : Held → Row P}, (∀ v, RowEnds K Other (k v)) → RowEnds K Other (withAtom prm src act scope fuel a k)
  place : ∀ {p}, PlaceShape p → 4 * p.tokens.length + 2 ≤ fuel →
    ∀ {k : KeyedPlace → Row P}, (∀ q, RowEnds K Other (k q)) → RowEnds K Other (withPlace prm src act scope fuel p k)
  steps : ∀ {ss}, Steps ss → 4 * (Tree.tokensList ss).length + 1 ≤ fuel →
    ∀ {p} {k : KeyedPlace → Row P}, (∀ q, RowEnds K Other (k q)) →
      RowEnds K Other (withSteps prm src act scope fuel p ss k)
  run : ∀ {r n}, RunShape r n → 4 * n + 3 ≤ fuel →
    ∀ {k : Held → Row P}, (∀ v, RowEnds K Other (k v)) → RowEnds K Other (withRunOf prm src act scope fuel r k)
  range : ∀ {s ss}, StepShape s → hasNode s.kids "range_tail" = true → Steps ss →
    4 * (Tree.tokensList (s :: ss)).length + 2 ≤ fuel →
    ∀ {v} {k : KeyedPlace → Row P}, (∀ q, RowEnds K Other (k q)) →
      RowEnds K Other (withRangeStep prm src act scope fuel v s ss k)
  element : ∀ {ss}, Steps ss → 4 * (Tree.tokensList ss).length + 2 ≤ fuel →
    ∀ {v} {k : KeyedPlace → Row P}, (∀ q, RowEnds K Other (k q)) →
      RowEnds K Other (withElement prm src act scope fuel v ss k)

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat}

private theorem read_ends (ih : Evaluation K prm src act scope fuel) {p} (h : PlaceShape p)
    (le : 4 * p.tokens.length + 3 ≤ fuel) {k : Held → Row P} (hk : ∀ v, RowEnds K Other (k v)) :
    RowEnds K Other (withAtom prm src act scope (fuel + 1) (.node "atom" [p]) k) := by
  have shape := h
  cases h with
  | base x ss steps =>
    rw [withAtom]
    cases read : measured? prm src (.node "place" (.node "pbase" [.leaf x] :: ss)) with
    | none => exact ih.place shape (by omega) fun q => .read _ _ hk
    | some pair =>
      obtain ⟨b, m⟩ := pair
      obtain ⟨base, bound⟩ := shape.measure read
      cases m with
      | constant => exact ih.place base (by omega) fun _ => hk _
      | word => exact ih.place base (by omega) fun _ => .read _ _ hk
      | elements =>
        cases run : runBorrow? b with
        | some r => exact ih.run (base.run run) (by omega) (count_ends hk)
        | none =>
          cases held : referentHolder? b with
          | none => exact .outside _ (by decide +kernel)
          | some q =>
            obtain ⟨holder, len⟩ := base.holder held
            exact ih.place holder (by omega) fun _ => .read _ _ (count_ends hk)
      | entries =>
        cases held : referentHolder? b with
        | none => exact .outside _ (by decide +kernel)
        | some q =>
          obtain ⟨holder, len⟩ := base.holder held
          exact ih.place holder (by omega) fun _ => .read _ _ (entries_ends fun _ _ => .read _ _ hk)

private theorem borrow_ends (ih : Evaluation K prm src act scope fuel) {p} (h : PlaceShape p)
    (le : 4 * p.tokens.length + 3 ≤ fuel) {t : Tok} {k : Held → Row P} (hk : ∀ v, RowEnds K Other (k v)) :
    RowEnds K Other (withAtom prm src act scope (fuel + 1)
      (.node "atom" [.node "borrow_expr" [.leaf t, p]]) k) := by
  rw [withAtom]
  cases run : runBorrow? p with
  | some r => exact ih.run (h.run run) le hk
  | none =>
    dsimp only
    split
    · rename_i b read
      obtain ⟨base, bound⟩ := h.measure read
      cases held : referentHolder? b with
      | none => exact .outside _ (by decide +kernel)
      | some q =>
        obtain ⟨holder, len⟩ := base.holder held
        exact ih.place holder (by omega) fun _ => .read _ _ (entries_ends fun _ _ => hk _)
    · exact ih.place h (by omega) fun _ => hk _

private theorem range_ends (ih : Evaluation K prm src act scope fuel) {s ss} (hs : StepShape s)
    (range : hasNode s.kids "range_tail" = true) (tail : Steps ss)
    (le : 4 * (Tree.tokensList (s :: ss)).length + 2 ≤ fuel + 1)
    {v} {k : KeyedPlace → Row P} (hk : ∀ q, RowEnds K Other (k q)) :
    RowEnds K Other (withRangeStep prm src act scope (fuel + 1) v s ss k) := by
  cases hs with
  | range l dots u lo hi =>
    obtain ⟨_, rfl⟩ := lo.node
    simp only [Tree.tokensList, Tree.tokens, List.length_append, List.length_cons, List.length_nil] at le
    rw [withRangeStep]
    exact ih.atom lo (by simp only [Tree.tokens]; omega) fun _ =>
      ih.atom hi (by omega) fun _ => run_ends fun _ => ih.element tail (by omega) hk
  | index _ _ a =>
    obtain ⟨_, rfl⟩ := a.node
    cases range
  | _ => cases range

private theorem element_ends (ih : Evaluation K prm src act scope fuel) {ss} (steps : Steps ss)
    (le : 4 * (Tree.tokensList ss).length + 2 ≤ fuel + 1)
    {v} {k : KeyedPlace → Row P} (hk : ∀ q, RowEnds K Other (k q)) :
    RowEnds K Other (withElement prm src act scope (fuel + 1) v ss k) := by
  cases ss with
  | nil => exact .outside _ (by decide +kernel)
  | cons s ss =>
    have tail := steps.tail
    cases steps.head with
    | index l r a =>
      obtain ⟨_, rfl⟩ := a.node
      simp only [Tree.tokensList, Tree.tokens, List.length_append, List.length_cons, List.length_nil] at le
      rw [withElement]
      apply ih.atom a (by simp only [Tree.tokens]; omega)
      intro i
      repeat' first | exact .outside _ (by decide +kernel) | exact ih.steps tail (by omega) hk | split
    | range _ _ _ lo _ =>
      obtain ⟨_, rfl⟩ := lo.node
      exact .outside _ (by decide +kernel)
    | _ => exact .outside _ (by decide +kernel)

end Kernel.FormedRows
