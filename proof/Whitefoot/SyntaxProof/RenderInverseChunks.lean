module

public import Whitefoot.SyntaxProof.RenderInverseTree

/-!
# A rendering's chunks and its segments' bounds

A rendering cut after each item's line ends is a list of chunks, one to each
item. The segment starts of GRAM-2 fall only where a chunk begins
(`startsFrom_chunks`), and the bytes between two chunk starts are the chunks
of the items between them (`slice_eq`).
-/

@[expose] public section


namespace Kernel

namespace RenderInv

/-! ## Lists -/

theorem take_split {α : Type} (l : List α) (a b : Nat) (h : a ≤ b) :
    l.take b = l.take a ++ (l.drop a).take (b - a) := by
  induction l generalizing a b with
  | nil => simp
  | cons x l ih =>
    cases a with
    | zero => simp
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons, ih a b (by omega),
          show b + 1 - (a + 1) = b - a by omega, List.cons_append]

theorem drop_drop' {α : Type} (l : List α) (a b : Nat) : (l.drop a).drop b = l.drop (a + b) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    cases a with
    | zero => simp
    | succ a =>
      rw [List.drop_succ_cons, ih a, show a + 1 + b = (a + b) + 1 by omega, List.drop_succ_cons]

theorem take_app {α : Type} (l₁ l₂ : List α) (n : Nat) :
    (l₁ ++ l₂).take n = l₁.take n ++ l₂.take (n - l₁.length) := by
  induction l₁ generalizing n with
  | nil => simp
  | cons x l ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.cons_append, List.take_succ_cons, List.take_succ_cons, ih n, List.length_cons,
        show n + 1 - (l.length + 1) = n - l.length by omega, List.cons_append]

theorem tokensList_take_split (ns : List Tree) (a b : Nat) (h : a ≤ b) :
    Tree.tokensList (ns.take b) = Tree.tokensList (ns.take a) ++ Tree.tokensList ((ns.drop a).take (b - a)) := by
  rw [take_split ns a b h, Tree.tokensList_append]

theorem mid_split {α : Type} (ns : List α) (a j c : Nat) (h1 : a ≤ j) (h2 : j ≤ c) :
    (ns.drop a).take (c - a) = (ns.drop a).take (j - a) ++ (ns.drop j).take (c - j) := by
  rw [take_split (ns.drop a) (j - a) (c - a) (by omega), drop_drop' ns a (j - a), Nat.add_sub_of_le h1,
    show c - a - (j - a) = c - j by omega]

/-! ## Chunks -/

/-- The line ends between an item and the next are one LF or two. -/
theorem sepB_cases (k : String) (m : Tree) : sepB k m = [10] ∨ sepB k m = [10, 10] := by
  unfold sepB
  cases joinsRun k (itemKind m)
  · exact .inr rfl
  · exact .inl rfl

/-- A rendering's chunks: each item with the line ends after it. -/
def chunks : List Tree → List Bytes
  | [] => []
  | [n] => [itemBytes n ++ [10]]
  | n :: m :: rest => (itemBytes n ++ sepB (itemKind n) m) :: chunks (m :: rest)

theorem chunks_length : ∀ L : List Tree, (chunks L).length = L.length
  | [] => rfl
  | [_] => rfl
  | n :: m :: rest => by
    show (chunks (m :: rest)).length + 1 = (m :: rest).length + 1
    rw [chunks_length (m :: rest)]

theorem chunks_flatten : ∀ L : List Tree, L ≠ [] → (chunks L).flatten = bodyB L ++ [10]
  | [], h => absurd rfl h
  | [n], _ => by simp [chunks, bodyB]
  | n :: m :: rest, _ => by
    show (itemBytes n ++ sepB (itemKind n) m) ++ (chunks (m :: rest)).flatten =
      itemBytes n ++ sepB (itemKind n) m ++ bodyB (m :: rest) ++ [10]
    rw [chunks_flatten (m :: rest) (List.cons_ne_nil _ _)]
    simp only [List.append_assoc]

theorem chunks_drop : ∀ (L : List Tree) (a : Nat), (chunks L).drop a = chunks (L.drop a)
  | _, 0 => rfl
  | [], _ + 1 => rfl
  | [n], a + 1 => by simp [chunks]
  | n :: m :: rest, a + 1 => by
    show (chunks (m :: rest)).drop a = chunks ((m :: rest).drop a)
    exact chunks_drop (m :: rest) a

theorem chunks_take : ∀ (L : List Tree) (a : Nat), 1 ≤ a → a ≤ L.length →
    ∃ g, (g = [10] ∨ g = [10, 10]) ∧ ((chunks L).take a).flatten = bodyB (L.take a) ++ g
  | [], a, h1, h2 => by simp only [List.length_nil] at h2; omega
  | [n], a, h1, h2 => by
    have ha : a = 1 := by simp only [List.length_cons, List.length_nil] at h2; omega
    subst ha
    exact ⟨[10], .inl rfl, by simp [chunks, bodyB]⟩
  | n :: m :: rest, 1, _, _ => by
    refine ⟨sepB (itemKind n) m, sepB_cases _ _, ?_⟩
    simp [chunks, bodyB]
  | n :: m :: rest, a + 2, _, h2 => by
    obtain ⟨g, hg, e⟩ := chunks_take (m :: rest) (a + 1) (by omega)
      (by simp only [List.length_cons] at h2 ⊢; omega)
    refine ⟨g, hg, ?_⟩
    show (itemBytes n ++ sepB (itemKind n) m) ++ ((chunks (m :: rest)).take (a + 1)).flatten =
      itemBytes n ++ sepB (itemKind n) m ++ bodyB (m :: rest.take a) ++ g
    rw [e, List.take_succ_cons]
    simp only [List.append_assoc]

theorem chunks_mem : ∀ (L : List Tree) (c : Bytes), c ∈ chunks L →
    ∃ n ∈ L, ∃ g, (g = [10] ∨ g = [10, 10]) ∧ c = itemBytes n ++ g
  | [], c, h => by cases h
  | [n], c, h => by
    have hc : c = itemBytes n ++ [10] := List.mem_singleton.mp h
    exact ⟨n, by simp, [10], .inl rfl, hc⟩
  | n :: m :: rest, c, h => by
    rcases List.mem_cons.mp h with hc | hc
    · exact ⟨n, by simp, sepB (itemKind n) m, sepB_cases _ _, hc⟩
    · obtain ⟨n', hn', g, hg, e⟩ := chunks_mem (m :: rest) c hc
      exact ⟨n', List.mem_cons_of_mem _ hn', g, hg, e⟩

/-- The bytes of the first chunks are empty or end in an LF. -/
theorem take_chunks_ends (L : List Tree) (a : Nat) :
    ((chunks L).take a).flatten = [] ∨ ∃ w, ((chunks L).take a).flatten = w ++ [10] := by
  by_cases h0 : a = 0
  · subst h0
    exact .inl (by simp)
  by_cases hl : a ≤ L.length
  · obtain ⟨g, hg, e⟩ := chunks_take L a (by omega) hl
    rcases hg with rfl | rfl
    · exact .inr ⟨bodyB (L.take a), e⟩
    · exact .inr ⟨bodyB (L.take a) ++ [10], by rw [e]; simp⟩
  · have e : (chunks L).take a = (chunks L).take L.length := by
      rw [List.take_of_length_le (by rw [chunks_length]; omega),
        List.take_of_length_le (by rw [chunks_length]; omega)]
    rw [e]
    cases L with
    | nil => exact .inl (by simp [chunks])
    | cons n rest =>
      obtain ⟨g, hg, e2⟩ := chunks_take (n :: rest) (n :: rest).length (by simp) (Nat.le_refl _)
      rcases hg with rfl | rfl
      · exact .inr ⟨_, e2⟩
      · exact .inr ⟨bodyB ((n :: rest).take (n :: rest).length) ++ [10], by rw [e2]; simp⟩

/-! ## Offsets -/

/-- The offset of the `j`th chunk. -/
def offAt (cs : List Bytes) (j : Nat) : Nat := ((cs.take j).flatten).length

theorem offAt_zero (cs : List Bytes) : offAt cs 0 = 0 := by
  simp [offAt]

theorem offAt_succ (c : Bytes) (cs : List Bytes) (j : Nat) : offAt (c :: cs) (j + 1) = c.length + offAt cs j := by
  simp only [offAt, List.take_succ_cons, List.flatten_cons, List.length_append]

theorem offAt_add : ∀ (cs : List Bytes) (a j : Nat), offAt cs (a + j) = offAt cs a + offAt (cs.drop a) j
  | cs, 0, j => by simp [offAt]
  | [], a + 1, j => by simp [offAt]
  | c :: cs, a + 1, j => by
    rw [show a + 1 + j = (a + j) + 1 by omega, offAt_succ, offAt_succ, offAt_add cs a j, List.drop_succ_cons]
    omega

theorem offAt_length (cs : List Bytes) : offAt cs cs.length = cs.flatten.length := by
  simp [offAt]

theorem offAt_lt (cs : List Bytes) (hne : ∀ c ∈ cs, c ≠ []) (a b : Nat) (hab : a < b) (hb : b ≤ cs.length) :
    offAt cs a < offAt cs b := by
  obtain ⟨j, rfl⟩ : ∃ j, b = a + (j + 1) := ⟨b - a - 1, by omega⟩
  rw [offAt_add]
  cases hd : cs.drop a with
  | nil =>
    have := congrArg List.length hd
    simp only [List.length_drop, List.length_nil] at this
    omega
  | cons c rest =>
    rw [offAt_succ]
    have hc : c ≠ [] := hne c (List.mem_of_mem_drop (by rw [hd]; simp))
    cases c with
    | nil => exact absurd rfl hc
    | cons x y => simp only [List.length_cons]; omega

theorem offAt_inj (cs : List Bytes) (hne : ∀ c ∈ cs, c ≠ []) (a b : Nat) (ha : a ≤ cs.length)
    (hb : b ≤ cs.length) (h : offAt cs a = offAt cs b) : a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · have := offAt_lt cs hne a b hab hb
    omega
  · exact hab
  · have := offAt_lt cs hne b a hab ha
    omega

theorem offAt_mono (cs : List Bytes) (a b : Nat) (hab : a ≤ b) : offAt cs a ≤ offAt cs b := by
  obtain ⟨j, rfl⟩ : ∃ j, b = a + j := ⟨b - a, by omega⟩
  rw [offAt_add]
  omega

/-- The bytes between the starts of chunks `a` and `b`: those chunks. -/
theorem slice_eq (cs : List Bytes) (a b : Nat) (hab : a ≤ b) :
    ((cs.flatten).drop (offAt cs a)).take (offAt cs b - offAt cs a) = ((cs.drop a).take (b - a)).flatten := by
  have e1 : cs.flatten = (cs.take a).flatten ++ (cs.drop a).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  have e2 : (cs.drop a).flatten = ((cs.drop a).take (b - a)).flatten ++ ((cs.drop a).drop (b - a)).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  have e3 : offAt cs b - offAt cs a = ((cs.drop a).take (b - a)).flatten.length := by
    have := offAt_add cs a (b - a)
    rw [Nat.add_sub_of_le hab] at this
    simp only [offAt] at this ⊢
    omega
  rw [e3, e1, show offAt cs a = (cs.take a).flatten.length from rfl, List.drop_left, e2, List.take_left]

/-! ## Segment starts -/

theorem startsFrom_cons (kind : RecordKind) (acc : List Nat) (pos : Nat) (ls : Bool) (b : Nat) (rest : Bytes) :
    startsFrom kind acc pos ls (b :: rest) =
      startsFrom kind (if (ls && isStart kind (b :: rest)) = true then pos :: acc else acc) (pos + 1)
        (b == 0x0A) rest := by
  first | rfl | simp only [startsFrom]

theorem lowerWordAt_notLower {b : Nat} (rest : Bytes) (h : isLowerByte b = false) :
    lowerWordAt (b :: rest) = none := by
  simp [lowerWordAt, h]

theorem isStart_notLower (kind : RecordKind) {b : Nat} (rest : Bytes) (h : isLowerByte b = false) :
    isStart kind (b :: rest) = false := by
  unfold isStart
  rw [lowerWordAt_notLower rest h]

/-- No start lies in bytes where no line begins with a lower byte. -/
theorem startsFrom_quiet (kind : RecordKind) : ∀ (w v : Bytes) (acc : List Nat) (pos : Nat) (ls : Bool),
    quietAfter ls w → startsFrom kind acc pos ls (w ++ v) = startsFrom kind acc (pos + w.length) (lastLF ls w) v
  | [], v, acc, pos, ls, _ => by
    show startsFrom kind acc pos ls v = startsFrom kind acc (pos + 0) ls v
    rw [Nat.add_zero]
  | b :: w, v, acc, pos, ls, h => by
    obtain ⟨h1, h2⟩ := h
    have hc : (if (ls && isStart kind (b :: (w ++ v))) = true then pos :: acc else acc) = acc := by
      cases ls with
      | false => rfl
      | true =>
        rw [isStart_notLower kind _ (h1 rfl)]
        rfl
    show startsFrom kind acc pos ls (b :: (w ++ v)) =
      startsFrom kind acc (pos + (w.length + 1)) (lastLF (b == 10) w) v
    rw [startsFrom_cons, hc, startsFrom_quiet kind w v acc (pos + 1) (b == 10) h2,
      show pos + 1 + w.length = pos + (w.length + 1) by omega]

/-- The starts found in a list of chunks lie at chunk starts. -/
theorem startsFrom_chunks (kind : RecordKind) : ∀ (cs : List Bytes) (acc : List Nat) (pos : Nat) (ls : Bool),
    (∀ c ∈ cs, ItemQuiet c) → ∀ q ∈ startsFrom kind acc pos ls cs.flatten,
      q ∈ acc ∨ ∃ j, j < cs.length ∧ q = pos + offAt cs j
  | [], acc, pos, ls, _, q, hq => by
    have e : startsFrom kind acc pos ls [] = acc.reverse := rfl
    rw [List.flatten_nil, e, List.mem_reverse] at hq
    exact .inl hq
  | c :: cs, acc, pos, ls, h, q, hq => by
    obtain ⟨b, w, rfl, hb, hw⟩ := h c (by simp)
    have hb' : (b == 10) = false := by simp [hb]
    rw [List.flatten_cons, List.cons_append, startsFrom_cons, hb', startsFrom_quiet kind w _ _ _ false hw] at hq
    rcases startsFrom_chunks kind cs _ _ _ (fun c hc => h c (by simp [hc])) q hq with hq | ⟨j, hj, rfl⟩
    · by_cases hs : (ls && isStart kind (b :: (w ++ cs.flatten))) = true
      · rw [ite_eq_left hs] at hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact .inr ⟨0, by simp, by rw [offAt_zero]; rfl⟩
        · exact .inl hq
      · rw [ite_eq_right hs] at hq
        exact .inl hq
    · refine .inr ⟨j + 1, by simp only [List.length_cons]; omega, ?_⟩
      rw [offAt_succ, List.length_cons]
      omega

theorem mem_adjacent : ∀ (l : List Nat) (s e : Nat), (s, e) ∈ adjacent l → s ∈ l ∧ e ∈ l
  | [], s, e, h => by first | cases h | simp [adjacent] at h
  | [_], s, e, h => by first | cases h | simp [adjacent] at h
  | a :: b :: rest, s, e, h => by
    have h' : (s, e) = (a, b) ∨ (s, e) ∈ adjacent (b :: rest) := List.mem_cons.mp h
    rcases h' with h' | h'
    · simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨by simp, by simp⟩
    · obtain ⟨hs, he⟩ := mem_adjacent (b :: rest) s e h'
      exact ⟨List.mem_cons_of_mem _ hs, List.mem_cons_of_mem _ he⟩

/-- Each bound of a segment of nonempty bytes is their start, a start of
their kind or their end. -/
theorem segments_bounds (kind : RecordKind) (bs : Bytes) (hne : bs ≠ []) (s e : Nat)
    (h : (s, e) ∈ segments kind bs) :
    (s = 0 ∨ s ∈ startsFrom kind [] 0 true bs ∨ s = bs.length) ∧
      (e = 0 ∨ e ∈ startsFrom kind [] 0 true bs ∨ e = bs.length) := by
  have hb : bs.isEmpty = false := by
    cases bs with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  unfold segments at h
  rw [hb, ite_eq_right Bool.false_ne_true] at h
  obtain ⟨hs, he⟩ := mem_adjacent _ s e h
  rw [List.mem_eraseDups] at hs he
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_assoc, or_false] at hs he
  exact ⟨hs, he⟩

/-- The segments of a record that is one LF. -/
theorem segments_lf (kind : RecordKind) : segments kind [10] = [(0, 1)] := by
  have hs : startsFrom kind [] 0 true [10] = [] := by
    rw [startsFrom_cons, isStart_notLower kind [] rfl]
    rfl
  unfold segments
  rw [hs]
  first | rfl | decide

/-! ## Segments that tile a record -/

/-- Pairs that run one after another from `x` to `y`. -/
def Chain : Nat → List (Nat × Nat) → Nat → Prop
  | x, [], y => x = y
  | x, p :: rest, y => p.1 = x ∧ Chain p.2 rest y

theorem chain_of : ∀ (ss : List (Nat × Nat)) (x y : Nat), ss ≠ [] → ss.head?.map (·.1) = some x →
    ss.getLast?.map (·.2) = some y →
    (∀ i, i + 1 < ss.length → (ss.getD i (0, 0)).2 = (ss.getD (i + 1) (0, 0)).1) → Chain x ss y
  | [], _, _, h, _, _, _ => absurd rfl h
  | [p], x, y, _, hx, hy, _ => by
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
    simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hy
    exact And.intro hx hy
  | p :: q :: rest, x, y, _, hx, hy, hadj => by
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
    refine And.intro hx (chain_of (q :: rest) p.2 y (List.cons_ne_nil _ _) ?_ ?_ ?_)
    · have h0 := hadj 0 (by simp)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at h0
      simp [h0]
    · first
        | (rw [List.getLast?_cons_cons] at hy; exact hy)
        | simpa using hy
    · intro i hi
      have h1 := hadj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
      simpa only [List.getD_cons_succ] using h1

end RenderInv

end Kernel
