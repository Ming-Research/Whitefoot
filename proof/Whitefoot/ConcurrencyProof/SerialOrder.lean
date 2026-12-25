import Whitefoot.ConcurrencyLemmas
import Whitefoot.ConcurrencyProof.MemberLineage.Origins

/-!
# The serial order of a path's steps, apart from the machine (#1870)

The rearrangement of an overlapped execution puts each step where a serial
execution takes it: the steps under a member of a taken site after those under
the members before it, and the steps under a member whose site an earlier
member left unfinished, the late ones, after all others (`Before`). The
members of the sites form a tree of names (`Tree`), from which `Before` is
transitive and relates no step to itself.

`arrange` brings the labels of a path into this order by exchanges of adjacent
ones. A label that some earlier one must follow moves left past its neighbour,
whichever that is, so the exchange must be allowed at each neighbour between
the two (`hop`).

Nothing here formalizes a sentence of the specification: it knows nothing of
the machine but its strands' names.
-/

namespace Kernel

/-! ## Exchanges of adjacent entries -/

namespace Swaps

variable {α β : Type} {ok ok' : α → α → Prop} {l l' l'' : List α}

theorem trans (h : Swaps ok l l') : Swaps ok l' l'' → Swaps ok l l'' := by
  induction h with
  | refl _ => exact id
  | swap pre post _ a b hab _ ih => exact fun g => .swap pre post _ a b hab (ih g)

theorem mono (h : Swaps ok l l') (sub : ∀ a b, ok a b → ok' a b) : Swaps ok' l l' := by
  induction h with
  | refl l => exact .refl l
  | swap pre post _ a b hab _ ih => exact .swap pre post _ a b (sub a b hab) ih

/-- The entries exchanged are entries of the list. -/
theorem among (h : Swaps ok l l') {G : α → Prop} (all : ∀ a ∈ l, G a) :
    Swaps (fun a b => ok a b ∧ G a ∧ G b) l l' := by
  induction h with
  | refl l => exact .refl l
  | swap pre post _ a b hab _ ih =>
    refine .swap pre post _ a b ⟨hab, all a (by simp), all b (by simp)⟩ (ih fun x hx => all x ?_)
    simp only [List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with h | h | h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

theorem append (h : Swaps ok l l') (t : List α) : Swaps ok (l ++ t) (l' ++ t) := by
  induction h with
  | refl l => exact .refl _
  | swap pre post k a b hab _ ih =>
    have e : ∀ x y : α, (pre ++ x :: y :: post) ++ t = pre ++ x :: y :: (post ++ t) := fun x y => by simp
    rw [e] at ih ⊢
    exact .swap pre (post ++ t) _ a b hab ih

/-- One entry moves right past others it may be exchanged with. -/
theorem past {a : α} : ∀ (l pre t : List α), (∀ b ∈ l, ok a b) →
    Swaps ok (pre ++ a :: (l ++ t)) (pre ++ (l ++ a :: t))
  | [], _, _, _ => .refl _
  | b :: l, pre, t, h => by
    refine .swap pre (l ++ t) _ a b (h b List.mem_cons_self) ?_
    have rest := past l (pre ++ [b]) t fun x hx => h x (List.mem_cons_of_mem _ hx)
    simpa using rest

/-- A block of entries moves past another. -/
theorem blocks : ∀ (l₁ l₂ pre t : List α), (∀ a ∈ l₁, ∀ b ∈ l₂, ok a b) →
    Swaps ok (pre ++ (l₁ ++ (l₂ ++ t))) (pre ++ (l₂ ++ (l₁ ++ t)))
  | [], _, _, _, _ => .refl _
  | a :: l₁, l₂, pre, t, h => by
    have rest := blocks l₁ l₂ (pre ++ [a]) t fun x hx => h x (List.mem_cons_of_mem _ hx)
    have one := past (ok := ok) (a := a) l₂ pre (l₁ ++ t) (h a List.mem_cons_self)
    refine trans ?_ one
    simpa using rest

/-- Exchanges of entries exchange the blocks the entries stand for. -/
theorem flatMap {okβ : β → β → Prop} (f : α → List β) (h : Swaps ok l l')
    (sub : ∀ a b, ok a b → ∀ x ∈ f a, ∀ y ∈ f b, okβ x y) : Swaps okβ (l.flatMap f) (l'.flatMap f) := by
  induction h with
  | refl l => exact .refl _
  | swap pre post _ a b hab _ ih =>
    refine trans ?_ ih
    have one := blocks (ok := okβ) (f a) (f b) (pre.flatMap f) (post.flatMap f) (sub a b hab)
    simpa [List.flatMap_append, List.flatMap_cons] using one

end Swaps

namespace SerialOrder

open Lineage (shorter equal lastChild)

/-! ## The order of two names -/

/-- What the order takes of the members of taken sites. `Sib a b` says that
`a` stands before `b` at one site, and `Open a` that `a` has not completed. -/
structure Tree (Sib : StrandId → StrandId → Prop) (Open : StrandId → Prop) : Prop where
  shape : ∀ a b, Sib a b → ∃ (o : StrandId) (i j : Nat), a = o ++ [i] ∧ b = o ++ [j] ∧ i ≠ j
  trans : ∀ a b c, Sib a b → Sib b c → Sib a c
  /-- A member that contains an open one is open. -/
  opens : ∀ a b c d, Sib a b → Sib c d → a <+: c → Open c → Open a

/-- `x` stands at or below a member before which one of its site is open. -/
def Late (Sib : StrandId → StrandId → Prop) (Open : StrandId → Prop) (x : StrandId) : Prop :=
  ∃ a b, Sib a b ∧ Open a ∧ b <+: x

/-- A step under `x` comes before a step under `y` in the serial order. -/
def Before (Sib : StrandId → StrandId → Prop) (Open : StrandId → Prop) (x y : StrandId) : Prop :=
  (∃ a b, Sib a b ∧ a <+: x ∧ b <+: y) ∨ (Late Sib Open y ∧ ¬ Late Sib Open x)

variable {Sib : StrandId → StrandId → Prop} {Open : StrandId → Prop} {a b c d x y z : StrandId}

namespace Tree

variable (T : Tree Sib Open)
include T

theorem left (s : Sib a b) (h : c <+: a) : c = a ∨ c <+: b := by
  obtain ⟨o, i, j, rfl, rfl, _⟩ := T.shape a b s
  rcases lastChild h with sub | same
  · exact .inr (sub.trans ⟨[j], rfl⟩)
  · exact .inl same

theorem right (s : Sib a b) (h : c <+: b) : c = b ∨ c <+: a := by
  obtain ⟨o, i, j, rfl, rfl, _⟩ := T.shape a b s
  rcases lastChild h with sub | same
  · exact .inr (sub.trans ⟨[i], rfl⟩)
  · exact .inl same

/-- No name stands under two members of one site. -/
theorem apart (s : Sib a b) (h : a <+: x) (g : b <+: x) : False := by
  obtain ⟨o, i, j, rfl, rfl, ne⟩ := T.shape a b s
  have eq := equal (shorter h g (by simp)) (by simp)
  simp at eq
  exact ne eq

/-- What stands under a later member than a late name does is late. -/
theorem lateAfter (s : Sib a b) (h : a <+: x) (g : b <+: y) (late : Late Sib Open x) : Late Sib Open y := by
  obtain ⟨c, d, s', op, below⟩ := late
  rcases List.prefix_or_prefix_of_prefix h below with sub | sub
  · rcases T.right s' sub with rfl | sub
    · exact ⟨c, b, T.trans c a b s' s, op, g⟩
    · exact ⟨a, b, s, T.opens a b c d s s' sub op, g⟩
  · rcases T.left s sub with rfl | sub
    · exact ⟨c, b, T.trans c d b s' s, op, g⟩
    · exact ⟨c, d, s', op, sub.trans g⟩

theorem irrefl : ¬ Before Sib Open x x := by
  rintro (⟨a, b, s, h, g⟩ | ⟨h, g⟩)
  · exact T.apart s h g
  · exact g h

theorem before (h : Before Sib Open x y) (g : Before Sib Open y z) : Before Sib Open x z := by
  rcases h with ⟨a, b, s, ha, hb⟩ | ⟨ly, nx⟩
  · rcases g with ⟨a', b', s', ha', hb'⟩ | ⟨lz, ny⟩
    · left
      rcases List.prefix_or_prefix_of_prefix hb ha' with sub | sub
      · rcases T.left s' sub with rfl | sub
        · exact ⟨a, b', T.trans a b b' s s', ha, hb'⟩
        · exact ⟨a, b, s, ha, sub.trans hb'⟩
      · rcases T.right s sub with rfl | sub
        · exact ⟨a, b', T.trans a a' b' s s', ha, hb'⟩
        · exact ⟨a', b', s', sub.trans ha, hb'⟩
    · exact .inr ⟨lz, fun lx => ny (T.lateAfter s ha hb lx)⟩
  · rcases g with ⟨a', b', s', ha', hb'⟩ | ⟨_, ny⟩
    · exact .inr ⟨T.lateAfter s' ha' hb' ly, nx⟩
    · exact absurd ly ny

end Tree

/-! ## Bringing a path into the order -/

section Arrange

variable {M A : Type} {step : M → A → Option M} {eqv : M → M → Prop} {good : M → Prop}
  {indep R : A → A → Prop} {name : A → StrandId}

/-- No entry must come before one that stands to its left. -/
def Sorted (Sib : StrandId → StrandId → Prop) (Open : StrandId → Prop) (name : A → StrandId) (l : List A) : Prop :=
  l.Pairwise fun a b => ¬ Before Sib Open (name b) (name a)

/-- The exchange the arrangement makes is allowed: on a path that ends as the
one given does, `g` stands left of its neighbour `y`, and `y` must come before
an entry to its left. -/
def Allowed (Sib : StrandId → StrandId → Prop) (Open : StrandId → Prop) (name : A → StrandId)
    (step : M → A → Option M) (eqv : M → M → Prop) (indep R : A → A → Prop) (first last : M) : Prop :=
  ∀ (pre post : List A) (g y : A) (n : M), Confluence.Path step first (pre ++ g :: y :: post) n → eqv last n →
    Sorted Sib Open name (pre ++ [g]) → (∃ f ∈ pre ++ [g], Before Sib Open (name y) (name f)) →
    indep g y ∧ R g y

/-- One entry moves left to its place among sorted ones. -/
theorem hop (T : Tree Sib Open) (E : Confluence.Exchanges step eqv good indep) {first last : M} (start : good first)
    (allowed : Allowed Sib Open name step eqv indep R first last) (y : A) :
    ∀ (k : Nat) (pre post : List A) (n : M), pre.length = k → Confluence.Path step first (pre ++ y :: post) n →
      eqv last n → Sorted Sib Open name pre →
      ∃ pre' n', Confluence.Path step first (pre' ++ post) n' ∧ eqv last n' ∧ Sorted Sib Open name pre' ∧
        Swaps (fun a b => indep a b ∧ R a b) (pre ++ y :: post) (pre' ++ post) ∧ ∀ f ∈ pre', f = y ∨ f ∈ pre := by
  intro k
  induction k with
  | zero =>
    intro pre post n len path same _
    obtain rfl := List.eq_nil_of_length_eq_zero len
    exact ⟨[y], n, path, same, List.pairwise_singleton _ _, .refl _, fun f hf => .inl (List.mem_singleton.mp hf)⟩
  | succ k ih =>
    intro pre post n len path same sorted
    by_cases moves : ∃ f ∈ pre, Before Sib Open (name y) (name f)
    · rcases List.eq_nil_or_concat pre with rfl | ⟨init, g, eq⟩
      · simp at len
      · rw [List.concat_eq_append] at eq
        subst eq
        have form : ∀ u : List A, (init ++ [g]) ++ u = init ++ g :: u := fun u => by simp
        rw [form] at path ⊢
        obtain ⟨ind, rel⟩ := allowed init post g y n path same sorted moves
        obtain ⟨n₁, path₁, same₁⟩ := E.swapOne init post g y ind path start
        obtain ⟨sortedInit, _, last⟩ := List.pairwise_append.mp sorted
        have short : init.length = k := by simpa using len
        obtain ⟨pre', n', path', same', sorted', swaps, from'⟩ :=
          ih init (g :: post) n₁ short path₁ (E.trans _ _ _ same same₁) sortedInit
        refine ⟨pre' ++ [g], n', ?_, same', ?_, ?_, ?_⟩
        · simpa using path'
        · refine List.pairwise_append.mpr ⟨sorted', List.pairwise_singleton _ _, ?_⟩
          intro f hf g' hg'
          obtain rfl := List.mem_singleton.mp hg'
          rcases from' f hf with rfl | hf
          · intro bad
            obtain ⟨f', hf', less⟩ := moves
            have through := T.before bad less
            rcases List.mem_append.mp hf' with hf' | hf'
            · exact last f' hf' g' List.mem_cons_self through
            · obtain rfl := List.mem_singleton.mp hf'
              exact T.irrefl through
          · exact last f hf g' List.mem_cons_self
        · have rest : Swaps (fun a b => indep a b ∧ R a b) (init ++ y :: g :: post) ((pre' ++ [g]) ++ post) := by
            simpa using swaps
          exact .swap init post _ g y ⟨ind, rel⟩ rest
        · intro f hf
          rcases List.mem_append.mp hf with hf | hf
          · exact (from' f hf).imp_right fun h => List.mem_append_left _ h
          · exact .inr (List.mem_append_right _ hf)
    · refine ⟨pre ++ [y], n, by simpa using path, same, ?_, ?_, ?_⟩
      · refine List.pairwise_append.mpr ⟨sorted, List.pairwise_singleton _ _, ?_⟩
        intro f hf y' hy' bad
        obtain rfl := List.mem_singleton.mp hy'
        exact moves ⟨f, hf, bad⟩
      · have e : (pre ++ [y]) ++ post = pre ++ y :: post := by simp
        rw [e]
        exact .refl _
      · intro f hf
        rcases List.mem_append.mp hf with hf | hf
        · exact .inr hf
        · exact .inl (List.mem_singleton.mp hf)

/-- The labels of a path are brought into the serial order by exchanges, each
allowed where it is made, and the path in that order ends alike. -/
theorem arrange (T : Tree Sib Open) (E : Confluence.Exchanges step eqv good indep) {first last : M}
    (start : good first) (allowed : Allowed Sib Open name step eqv indep R first last) {l : List A}
    (path : Confluence.Path step first l last) :
    ∃ l' n, Confluence.Path step first l' n ∧ eqv last n ∧ Sorted Sib Open name l' ∧
      Swaps (fun a b => indep a b ∧ R a b) l l' := by
  have go : ∀ (rest pre : List A) (n : M), Confluence.Path step first (pre ++ rest) n → eqv last n →
      Sorted Sib Open name pre →
      ∃ l' n', Confluence.Path step first l' n' ∧ eqv last n' ∧ Sorted Sib Open name l' ∧
        Swaps (fun a b => indep a b ∧ R a b) (pre ++ rest) l' := by
    intro rest
    induction rest with
    | nil =>
      intro pre n path same sorted
      rw [List.append_nil] at path ⊢
      exact ⟨pre, n, path, same, sorted, .refl _⟩
    | cons y rest ih =>
      intro pre n path same sorted
      obtain ⟨pre', n₁, path₁, same₁, sorted₁, swaps₁, _⟩ :=
        hop (R := R) T E start allowed y pre.length pre rest n rfl path same sorted
      obtain ⟨l', n', path', same', sorted', swaps'⟩ := ih pre' n₁ path₁ same₁ sorted₁
      exact ⟨l', n', path', same', sorted', swaps₁.trans swaps'⟩
  exact go l [] last path (E.refl last) List.Pairwise.nil

/-- In the serial order the late entries stand after all others. -/
theorem parts : ∀ {l : List A}, Sorted Sib Open name l →
    ∃ s t, l = s ++ t ∧ (∀ x ∈ s, ¬ Late Sib Open (name x)) ∧ ∀ x ∈ t, Late Sib Open (name x)
  | [], _ => ⟨[], [], rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | a :: l, h => by
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
    by_cases late : Late Sib Open (name a)
    · refine ⟨[], a :: l, rfl, fun _ h => (by cases h), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact late
      · exact Classical.byContradiction fun no => head x hx (.inr ⟨late, no⟩)
    · obtain ⟨s, t, rfl, early, rest⟩ := parts tail
      refine ⟨a :: s, t, rfl, fun x hx => ?_, rest⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact late
      · exact early x hx

end Arrange

end SerialOrder

end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

section
namespace Kernel.SerialOrder
open Lineage (chain shorter equal lastChild)
theorem either {a b x : StrandId} (h : a <+: x) (g : b <+: x) : a <+: b ∨ b <+: a :=
  List.prefix_or_prefix_of_prefix h g
end Kernel.SerialOrder
end
