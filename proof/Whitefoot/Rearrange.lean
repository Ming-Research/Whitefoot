import Whitefoot.Confluence

/-!
# Rearranging a path by exchanges of adjacent steps, apart from the machine

A step function with one step per label, an equivalence that steps from good
states respect, and one local property: where two adjacent steps have labels
that `indep` relates, the second may be taken first, to an equivalent state.
From these, a path is rearranged into any order of its labels reached by
exchanging adjacent labels that `indep` relates (`Swaps`), and ends in a
state equivalent to the one it ended in (`Exchanges.rearrange`).

Nothing here formalizes a sentence of the specification: it knows nothing of
the machine. Part L12's simulation rearranges a taken execution into one that
runs the members of each site one after another, with a label a strand and
the exchange of two steps the statements of `ConcurrencyLemmas.lean`, which
instantiate `Exchanges` there.
-/

namespace Kernel

/-- A list reached from another by exchanging adjacent entries `a`, `b` for
which `ok a b` holds, any number of times. -/
inductive Swaps {α : Type} (ok : α → α → Prop) : List α → List α → Prop where
  | refl (l : List α) : Swaps ok l l
  | swap (pre post l : List α) (a b : α) :
      ok a b → Swaps ok (pre ++ b :: a :: post) l → Swaps ok (pre ++ a :: b :: post) l

namespace Confluence

variable {M L : Type}

/-- Two paths one after the other are one path. -/
theorem Path.append {step : M → L → Option M} {m k n : M} {u v : List L} (h₁ : Path step m u k) :
    Path step k v n → Path step m (u ++ v) n := by
  induction h₁ with
  | nil _ => exact id
  | cons m m' _ a w hs _ ih => exact fun h₂ => Path.cons m m' n a (w ++ v) hs (ih h₂)

/-- A path for the labels of `u` and then `v` passes a state after `u`. -/
theorem Path.split {step : M → L → Option M} (u : List L) :
    ∀ {m n : M} {v : List L}, Path step m (u ++ v) n → ∃ k, Path step m u k ∧ Path step k v n := by
  induction u with
  | nil => intro m n v h; exact ⟨m, Path.nil m, h⟩
  | cons a u ih =>
    intro m n v h
    have h' : Path step m (a :: (u ++ v)) n := h
    cases h' with
    | cons _ m' _ _ _ hs hp =>
      obtain ⟨k, h₁, h₂⟩ := ih hp
      exact ⟨k, Path.cons m m' k a u hs h₁, h₂⟩

/-- What rearranging a path needs of its steps. A step from a good state
gives a good state, and only steps between good states need respect the
equivalence. Where `indep a b` holds, a step of `a` and then one of `b` from a
good state may be taken in the other order, to an equivalent state. -/
structure Exchanges (step : M → L → Option M) (eqv : M → M → Prop) (good : M → Prop)
    (indep : L → L → Prop) : Prop where
  refl : ∀ m, eqv m m
  trans : ∀ m n k, eqv m n → eqv n k → eqv m k
  bisim : ∀ m m' n a, good m → good m' → eqv m m' → step m a = some n →
    ∃ n', step m' a = some n' ∧ eqv n n'
  goodStep : ∀ m n a, good m → step m a = some n → good n
  exchange : ∀ m m₁ m₂ a b, good m → indep a b → step m a = some m₁ → step m₁ b = some m₂ →
    ∃ m₁' m₂', step m b = some m₁' ∧ step m₁' a = some m₂' ∧ eqv m₂ m₂'

variable {step : M → L → Option M} {eqv : M → M → Prop} {good : M → Prop} {indep : L → L → Prop}

/-- A path from a good state passes only good states. -/
theorem Exchanges.goodPath (E : Exchanges step eqv good indep) {m n : M} {w : List L}
    (h : Path step m w n) : good m → good n := by
  induction h with
  | nil _ => exact id
  | cons m m' _ a _ hs _ ih => exact fun hg => ih (E.goodStep m m' a hg hs)

/-- A path from a good state is taken from every equivalent good state, to an
equivalent state. -/
theorem Exchanges.pathEqv (E : Exchanges step eqv good indep) {m n m' : M} {w : List L}
    (h : Path step m w n) : good m → good m' → eqv m m' → ∃ n', Path step m' w n' ∧ eqv n n' := by
  induction h generalizing m' with
  | nil _ => exact fun _ _ he => ⟨m', Path.nil m', he⟩
  | cons k k₁ _ a w hs _ ih =>
    intro hg hg' he
    obtain ⟨n₁, hs', he₁⟩ := E.bisim k m' k₁ a hg hg' he hs
    obtain ⟨n', hp', he'⟩ := ih (E.goodStep k k₁ a hg hs) (E.goodStep m' n₁ a hg' hs') he₁
    exact ⟨n', Path.cons m' n₁ n' a w hs' hp', he'⟩

/-- One exchange of adjacent labels that `indep` relates. -/
theorem Exchanges.swapOne (E : Exchanges step eqv good indep) {m n : M} (pre post : List L)
    (a b : L) (hab : indep a b) (h : Path step m (pre ++ a :: b :: post) n) (hg : good m) :
    ∃ n', Path step m (pre ++ b :: a :: post) n' ∧ eqv n n' := by
  obtain ⟨k, hpre, hrest⟩ := Path.split pre h
  have hk : good k := E.goodPath hpre hg
  cases hrest with
  | cons _ k₁ _ _ _ hs₁ hrest₁ =>
    cases hrest₁ with
    | cons _ k₂ _ _ _ hs₂ hpost =>
      obtain ⟨k₁', k₂', hb, ha, he⟩ := E.exchange k k₁ k₂ a b hk hab hs₁ hs₂
      have hg₂ : good k₂ := E.goodStep k₁ k₂ b (E.goodStep k k₁ a hk hs₁) hs₂
      have hg₂' : good k₂' := E.goodStep k₁' k₂' a (E.goodStep k k₁' b hk hb) ha
      obtain ⟨n', hpost', he'⟩ := E.pathEqv hpost hg₂ hg₂' he
      exact ⟨n', Path.append hpre
        (Path.cons k k₁' n' b (a :: post) hb (Path.cons k₁' k₂' n' a post ha hpost')), he'⟩

/-- A path from a good state is rearranged into any order of its labels
reached by exchanging adjacent labels that `indep` relates, and ends in an
equivalent state. -/
theorem Exchanges.rearrange (E : Exchanges step eqv good indep) {w w' : List L}
    (hs : Swaps indep w w') :
    ∀ {m n : M}, good m → Path step m w n → ∃ n', Path step m w' n' ∧ eqv n n' := by
  induction hs with
  | refl _ =>
    intro _ n _ h
    exact ⟨n, h, E.refl n⟩
  | swap pre post _ a b hab _ ih =>
    intro m n hg h
    obtain ⟨n₁, h₁, he₁⟩ := E.swapOne pre post a b hab h hg
    obtain ⟨n₂, h₂, he₂⟩ := ih hg h₁
    exact ⟨n₂, h₂, E.trans n n₁ n₂ he₁ he₂⟩

end Confluence

end Kernel
