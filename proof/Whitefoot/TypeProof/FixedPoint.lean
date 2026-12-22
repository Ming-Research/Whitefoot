import Whitefoot.TypeProof.Interface
import Whitefoot.TypeProof.Subst
import Whitefoot.SyntaxProof.TablesModel

/-! # Finite growth of chapter 6 summaries

A key has one flag and a set of demanded positions. For placement the flag
records the presence of a refusal. Its payload needs no bits of its own:
the first refusal survives every later round.
-/

namespace Kernel
namespace L3.FixedPoint

/-! ## Iteration and finite observations -/

section
variable {α : Type} [BEq α] (step : α → α)

-- Move the guard to the last round. No equality laws on BEq are needed.
private theorem lastRound (n : Nat) (s : α) :
    iterateRounds step (n + 1) s =
      let t := iterateRounds step n s
      if step t == t then t else step t := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [iterateRounds]
    by_cases h : (step s == s) = true
    · rw [ite_eq_left h, iterateRounds, ite_eq_left h]
      exact (ite_eq_left h).symm
    · have next : iterateRounds step (n + 1) s = iterateRounds step n (step s) := by
        rw [iterateRounds, ite_eq_right h]
      rw [ite_eq_right h, next]
      exact ih (step s)

theorem stable (seed : α) (bound : Nat) (growth : FiniteGrowth step seed bound) :
    Stable step seed bound := by
  classical
  obtain ⟨facts, grows⟩ := growth
  let atRound := fun n => iterateRounds step n seed
  let count := fun s => (List.finRange bound).countP fun i => decide (facts s i)
  have advance (n) : atRound (n + 1) = step (atRound n) := by
    unfold atRound
    rw [lastRound]
    dsimp only
    split
    · rename_i h
      apply Classical.byContradiction
      intro ne
      have bad := ((grows n).2 (Ne.symm ne)).1
      exact Bool.noConfusion (h.symm.trans bad)
    · rfl
  have more (n) (ne : step (atRound n) ≠ atRound n) :
      count (atRound n) < count (step (atRound n)) := by
    obtain ⟨_, i, old, new⟩ := (grows n).2 ne
    exact TablesProof.countP_lt_of _ _ _ (fun k _ h =>
      decide_eq_true ((grows n).1 k (of_decide_eq_true h))) i
      (by simp) (decide_eq_true new) (decide_eq_false old)
  have lower (n) (ne : step (atRound n) ≠ atRound n) : n ≤ count (atRound n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have prev : step (atRound n) ≠ atRound n := by
        intro eq
        rw [advance, eq] at ne
        exact ne eq
      rw [advance]
      exact Nat.lt_of_le_of_lt (ih prev) (more n prev)
  have fixed : step (atRound bound) = atRound bound := by
    apply Classical.byContradiction
    intro ne
    have limit : count (step (atRound bound)) ≤ bound := by
      unfold count
      simpa using (List.countP_le_length (l := List.finRange bound)
        (p := fun i => decide (facts (step (atRound bound)) i)))
    exact Nat.not_lt_of_ge limit (Nat.lt_of_le_of_lt (lower bound ne) (more bound ne))
  refine ⟨fixed, ?_⟩
  intro n hn
  change atRound n = atRound bound
  induction hn with
  | refl => rfl
  | step _ ih => rw [advance, ih, fixed]

private theorem finiteOfTests (seed : α) {bound : Nat} (tests : List (α → Prop))
    (size : tests.length ≤ bound)
    (keep : ∀ n, ∀ p ∈ tests, p (iterateRounds step n seed) →
      p (step (iterateRounds step n seed)))
    (fresh : ∀ n, let s := iterateRounds step n seed
      step s ≠ s → (step s == s) = false ∧ ∃ p ∈ tests, ¬ p s ∧ p (step s)) :
    FiniteGrowth step seed bound := by
  let absent : α → Prop := fun _ => False
  refine ⟨fun s i => (tests.getD i.val absent) s, fun n => ⟨?_, ?_⟩⟩
  · intro i h
    by_cases hi : i.val < tests.length
    · exact keep n _ (getD_mem hi absent) h
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hi),
        Option.getD_none, absent] at h
  · intro ne
    obtain ⟨cmp, p, mem, hp⟩ := fresh n ne
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
    have lt : i < tests.length := by
      apply Nat.lt_of_not_ge
      intro h
      rw [List.getElem?_eq_none h] at hi
      contradiction
    refine ⟨cmp, ⟨i, Nat.lt_of_lt_of_le lt size⟩, ?_⟩
    simpa only [List.getD_eq_getElem?_getD, hi, Option.getD_some] using hp
end

/-! ## The facts of one row -/

private theorem memInsert (i j : Nat) (xs : List Nat) :
    i ∈ insertSorted j xs ↔ i = j ∨ i ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons a xs ih =>
    rw [insertSorted]
    split
    · simp
    · split
      · rename_i e
        simp [e]
      · simp only [List.mem_cons, ih]
        exact or_left_comm

private theorem sortedInsert (i : Nat) (xs : List Nat) (h : xs.Pairwise (· < ·)) :
    (insertSorted i xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [insertSorted]
  | cons a xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
    rw [insertSorted]
    split
    · rename_i lt
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact lt
      · exact Nat.lt_trans lt (head _ hj)
    · split
      · exact h
      · refine List.pairwise_cons.mpr ⟨?_, ih tail⟩
        intro j hj
        rcases (memInsert _ _ _).mp hj with rfl | hj
        · omega
        · exact head _ hj

private theorem memUnion (i : Nat) (xs ys : List Nat) :
    i ∈ unionSorted xs ys ↔ i ∈ xs ∨ i ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [unionSorted]
  | cons n xs ih =>
    change i ∈ unionSorted xs (insertSorted n ys) ↔ _
    rw [ih, memInsert, List.mem_cons, or_assoc, or_left_comm]

private theorem sortedUnion (xs ys : List Nat) (h : ys.Pairwise (· < ·)) :
    (unionSorted xs ys).Pairwise (· < ·) := by
  induction xs generalizing ys with
  | nil => exact h
  | cons i xs ih => exact ih _ (sortedInsert i ys h)

private theorem sortedEq {xs ys : List Nat} (a : xs.Pairwise (· < ·))
    (b : ys.Pairwise (· < ·)) (same : ∀ i, i ∈ xs ↔ i ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (by simpa using (same y).mpr List.mem_cons_self)
  | cons x xs ih =>
    have hx := (same x).mp List.mem_cons_self
    obtain ⟨ax, tx⟩ := List.pairwise_cons.mp a
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨by', ty⟩ := List.pairwise_cons.mp b
      have hy := (same y).mpr List.mem_cons_self
      have e : x = y := by
        apply Classical.byContradiction
        intro ne
        exact Nat.lt_asymm (ax y ((List.mem_cons.mp hy).resolve_left (Ne.symm ne)))
          (by' x ((List.mem_cons.mp hx).resolve_left ne))
      subst y
      refine congrArg (List.cons x) (ih tx ty ?_)
      intro i
      constructor
      · intro h
        exact (List.mem_cons.mp ((same i).mp (.tail _ h))).resolve_left (Nat.ne_of_gt (ax i h))
      · intro h
        exact (List.mem_cons.mp ((same i).mpr (.tail _ h))).resolve_left (Nat.ne_of_gt (by' i h))

-- A missing index denotes the flag. A present index denotes one demand.
private def Has (s : Summary) : Option Nat → Prop
  | none => s.hit = true
  | some i => i ∈ s.needs

private def Good (m : Nat) (s : Summary) : Prop :=
  s.needs.Pairwise (· < ·) ∧ ∀ i ∈ s.needs, i < m

private structure Grows (m : Nat) (a b : Summary) : Prop where
  keep : ∀ j, Has a j → Has b j
  good : Good m b

variable {m : Nat}

private theorem constant {s : Summary} (ok : Good m s) : Grows m s s :=
  ⟨fun _ h => h, ok⟩

private theorem emptyGood (b : Bool) : Good m { hit := b } := by simp [Good]

private theorem flags {a b : Bool} (h : a = true → b = true) :
    Grows m { hit := a } { hit := b } := by
  refine ⟨?_, emptyGood _⟩
  rintro (_ | i)
  · exact h
  · exact id

private theorem demand (i : Nat) (h : i < m) :
    Grows m { needs := [i] } { needs := [i] } :=
  constant (by simp [Good, h])

private theorem hasJoin (s t : Summary) (j) :
    Has (s.join t) j ↔ Has s j ∨ Has t j := by
  cases j <;> simp [Has, Summary.join, memUnion]

private theorem goodJoin {s t : Summary} (hs : Good m s) (ht : Good m t) :
    Good m (s.join t) := by
  refine ⟨sortedUnion _ _ ht.1, ?_⟩
  intro i hi
  exact ((memUnion _ _ _).mp hi).elim (hs.2 i) (ht.2 i)

private theorem Grows.join {s t u v : Summary} (a : Grows m s t) (b : Grows m u v) :
    Grows m (s.join u) (t.join v) :=
  ⟨fun j h => (hasJoin _ _ _).mpr (((hasJoin _ _ _).mp h).imp (a.keep j) (b.keep j)),
    goodJoin a.good b.good⟩

private def collect {ι : Type} (is : List ι) (f : ι → Summary) (s : Summary) : Summary :=
  is.foldl (fun a i => a.join (f i)) s

private theorem hasCollect {ι : Type} (is : List ι) (f : ι → Summary) (s : Summary) (j) :
    Has (collect is f s) j ↔ Has s j ∨ ∃ i ∈ is, Has (f i) j := by
  induction is generalizing s with
  | nil => simp [collect]
  | cons i is ih =>
    change Has (collect is f (s.join (f i))) j ↔ _
    simp only [ih, hasJoin, List.mem_cons, or_and_right, exists_or, exists_eq_left, or_assoc]

private theorem growCollect {ι : Type} {xs ys : List ι} {f g : ι → Summary} {s t : Summary}
    (sub : ∀ i ∈ xs, i ∈ ys) (args : ∀ i ∈ ys, Grows m (f i) (g i))
    (start : Grows m s t) : Grows m (collect xs f s) (collect ys g t) := by
  constructor
  · intro j h
    rw [hasCollect] at h ⊢
    rcases h with h | ⟨i, hi, h⟩
    · exact .inl (start.keep j h)
    · exact .inr ⟨i, sub i hi, (args i (sub i hi)).keep j h⟩
  · have ok := start.good
    clear start sub
    induction ys generalizing t with
    | nil => exact ok
    | cons i ys ih =>
      exact ih (fun x h => args x (.tail i h)) (goodJoin ok (args i List.mem_cons_self).good)

/-! ## From observations of rows to finite growth of a table -/

private abbrev Key := DeclId × Cap
private abbrev Rows (α : Type) := List (Key × α)

private def rows {α : Type} (ks : List Key) (f : Key → α) : Rows α :=
  ks.map fun k => (k, f k)

private def readRow {α : Type} (zero : α) (s : Rows α) (k : Key) : α :=
  ((s.find? (·.1 == k)).map (·.2)).getD zero

private theorem readRows {α : Type} (zero : α) (ks : List Key) (f : Key → α) (k : Key) :
    readRow zero (rows ks f) k = if k ∈ ks then f k else zero := by
  induction ks with
  | nil => simp [readRow, rows]
  | cons i ks ih =>
    by_cases e : i = k
    · subst i
      simp [readRow, rows]
    · simp [readRow, rows, e, Ne.symm e] at ih ⊢
      exact ih

private def tests {α : Type} (ks : List Key) (m : Nat) (get : Rows α → Key → Summary) :
    List (Rows α → Prop) :=
  ks.flatMap fun k => (none :: (List.range m).map some).map fun j s => Has (get s k) j

private theorem testLength {α : Type} (ks : List Key) (m : Nat) (get : Rows α → Key → Summary) :
    (tests ks m get).length = ks.length * (m + 1) := by
  unfold tests
  induction ks with
  | nil => simp
  | cons k ks ih => rw [List.flatMap_cons, List.length_append, ih]; simp [Nat.succ_mul, Nat.add_comm]

private theorem memTests {α : Type} {ks : List Key} {get : Rows α → Key → Summary}
    {p : Rows α → Prop} :
    p ∈ tests ks m get ↔ ∃ k ∈ ks, ∃ j : Option Nat, (∀ i, j = some i → i < m) ∧
      (fun s => Has (get s k) j) = p := by
  simp only [tests, List.mem_flatMap, List.mem_map]
  have indices (j : Option Nat) :
      j ∈ none :: (List.range m).map some ↔ ∀ i, j = some i → i < m := by
    cases j <;> simp
  simp only [indices]

private theorem eqOfTests {a b : Summary} (good : Good m a) (grow : Grows m a b)
    (same : ∀ j : Option Nat, (∀ i, j = some i → i < m) → Has b j → Has a j) : a = b := by
  have flag : a.hit = true ↔ b.hit = true :=
    ⟨grow.keep none, same none (by simp)⟩
  have needs : a.needs = b.needs := by
    refine sortedEq good.1 grow.good.1 (fun i => ⟨grow.keep (some i), ?_⟩)
    intro hi
    exact same (some i) (by simpa using grow.good.2 i hi) hi
  have eq : a.hit = b.hit := by
    cases ha : a.hit <;> cases hb : b.hit <;> first | rfl | simp [ha, hb] at flag
  cases a
  cases b
  rw [Summary.mk.injEq]
  exact ⟨eq, needs⟩

private theorem compareRows {α : Type} [BEq α] (see : α → Summary)
    (cmp : ∀ a b, (a == b) = true → see a = see b)
    {f g : Key → α} (ks : List Key) (h : (rows ks f == rows ks g) = true) :
    ∀ k ∈ ks, see (f k) = see (g k) := by
  induction ks with
  | nil => simp
  | cons i ks ih =>
    change ((i == i && f i == g i) && (rows ks f == rows ks g)) = true at h
    obtain ⟨head, rest⟩ := Bool.and_eq_true_iff.mp h
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact cmp _ _ (Bool.and_eq_true_iff.mp head).2
    · exact ih rest k hk

-- Each iterate is a map over the same list, so all occurrences of a key
-- have the same row. No uniqueness premise on the list is necessary.
private theorem finiteRows {α : Type} [BEq α] (ks : List Key) (zero : α)
    (see : α → Summary) (empty : see zero = {})
    (next : Rows α → Key → α) (m bound : Nat) (size : ks.length * (m + 1) ≤ bound)
    (cmp : ∀ a b, (a == b) = true → see a = see b)
    (retain : ∀ s k, see (readRow zero s k) = see (next s k) → readRow zero s k = next s k)
    (mono : ∀ s t, (∀ k, Grows m (see (readRow zero s k)) (see (readRow zero t k))) →
      ∀ k ∈ ks, Grows m (see (next s k)) (see (next t k))) :
    FiniteGrowth (fun s => rows ks (next s)) (rows ks (fun _ => zero)) bound := by
  let step := fun s => rows ks (next s)
  let seed := rows ks (fun _ => zero)
  let get := fun s k => see (readRow zero s k)
  have base : Good m (see zero) := by rw [empty]; exact emptyGood _
  have inv (n : Nat) : let s := iterateRounds step n seed
      (∃ f, s = rows ks f) ∧ (∀ k, Good m (get s k)) ∧
      ∀ k, Grows m (get s k) (get (step s) k) := by
    induction n with
    | zero =>
      have init (k) : get seed k = {} := by simp [get, seed, readRows, empty]
      have ok (k) : Good m (get seed k) := by rw [init]; exact emptyGood _
      refine ⟨⟨_, rfl⟩, ok, fun k => ?_⟩
      have h := mono seed seed (fun j => constant (ok j))
      change Grows m (get seed k) (see (readRow zero (rows ks (next seed)) k))
      rw [init, readRows]
      split
      · rename_i hk
        refine ⟨?_, (h k hk).good⟩
        rintro (_ | i) <;> simp [Has]
      · rw [empty]
        exact constant (emptyGood _)
    | succ n ih =>
      rw [lastRound]
      dsimp only
      split
      · exact ih
      · let s := iterateRounds step n seed
        have inc := ih.2.2
        have h := mono s (step s) inc
        refine ⟨⟨next s, rfl⟩, fun k => (inc k).good, fun k => ?_⟩
        change Grows m (see (readRow zero (rows ks (next s)) k))
          (see (readRow zero (rows ks (next (step s))) k))
        rw [readRows, readRows]
        split
        · exact h k ‹_›
        · exact constant base
  refine finiteOfTests step seed (tests ks m get) (by rw [testLength]; exact size) ?_ ?_
  · intro n p hp
    obtain ⟨k, _, j, _, rfl⟩ := memTests.mp hp
    exact (inv n).2.2 k |>.keep j
  · intro n s ne
    obtain ⟨⟨f, hf⟩, ok, grow⟩ := inv n
    have he : s = rows ks f := hf
    have diff : ∃ k ∈ ks, get s k ≠ get (step s) k := by
      apply Classical.byContradiction
      intro no
      apply ne
      change rows ks (next s) = s
      refine Eq.trans ?_ he.symm
      apply List.map_congr_left
      intro k hk
      have eq : get s k = get (step s) k := by
        apply Classical.byContradiction
        intro h
        exact no ⟨k, hk, h⟩
      have val : readRow zero s k = f k := by
        rw [he, readRows, ite_eq_left hk]
      change see (readRow zero s k) = see (readRow zero (rows ks (next s)) k) at eq
      rw [readRows, ite_eq_left hk] at eq
      exact congrArg (Prod.mk k) ((retain s k eq).symm.trans val)
    obtain ⟨k, hk, diff⟩ := diff
    constructor
    · change (step s == s) = false
      apply Bool.eq_false_iff.mpr
      intro h
      change (rows ks (next s) == s) = true at h
      have cmpRows : (rows ks (next s) == rows ks f) = true := by
        rw [← he]
        exact h
      have row := compareRows see cmp ks cmpRows k hk
      apply diff
      change see (readRow zero s k) = see (readRow zero (rows ks (next s)) k)
      rw [readRows, ite_eq_left hk, row, he, readRows, ite_eq_left hk]
    · apply Classical.byContradiction
      intro no
      apply diff
      apply eqOfTests (ok k) (grow k)
      intro j hj h
      apply Classical.byContradiction
      intro old
      exact no ⟨_, memTests.mpr ⟨k, hk, j, hj, rfl⟩, old, h⟩

/-! ## Bounds on the parameter positions reached from a key

Growth reads only that each field names its own declaration's type
parameters. A module's inventory has this from the source headers,
before any report about it is transferred. -/

/-- Every field type names only its declaration's type parameters. -/
def FieldParams (inv : Inventory) : Prop :=
  ∀ id d, (id, d) ∈ inv.decls → ∀ f ∈ d.allFields, ∀ i ∈ f.ty.paramsIn, i < d.tparams.length

theorem fieldParams_of {inv : Inventory} (decls : Declarations inv) : FieldParams inv :=
  fun id d mem f hf i hi => (decls.2.1.2 id d mem f hf).2 i hi

private def width (inv : Inventory) :=
  inv.decls.foldl (fun n (_, d) => max n d.tparams.length) 0

private theorem leWidth {inv : Inventory} {id : DeclId} {d : Decl} (h : inv.find? id = some d) :
    d.tparams.length ≤ width inv ∧ (id, d) ∈ inv.decls := by
  unfold Inventory.find? at h
  cases e : inv.decls.find? (·.1 == id) with
  | none => simp [e] at h
  | some pair =>
    obtain ⟨i, decl⟩ := pair
    have found := List.find?_some e
    have same : i = id := eq_of_beq found
    subst i
    simp only [e, Option.map_some, Option.some.injEq] at h
    subst d
    have mem := List.mem_of_find?_eq_some e
    refine ⟨?_, mem⟩
    suffices ∀ (xs : List (DeclId × Decl)) (n : Nat),
        decl.tparams.length ≤ n ∨ (id, decl) ∈ xs →
        decl.tparams.length ≤ xs.foldl (fun m (_, a) => max m a.tparams.length) n from
      this _ _ (.inr mem)
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      intro n hn
      refine ih _ ?_
      rcases hn with hn | hn
      · exact .inl (Nat.le_trans hn (Nat.le_max_left _ _))
      · rcases List.mem_cons.mp hn with he | ht
        · subst a
          exact .inl (Nat.le_max_right _ _)
        · exact .inr ht

private def Fits (m : Nat) (t : Ty) := ∀ i ∈ t.paramsIn, i < m

private theorem fitsNamed {d : DeclId} {ts : List Ty} {cs : List CArg} {fas : List FnTy} {fs : List FnTy} :
    Fits m (.named d ts cs fas fs) ↔ ∀ u ∈ ts, Fits m u := by
  have flat : Ty.paramsInList ts = ts.flatMap Ty.paramsIn := by
    induction ts <;> simp [Ty.paramsInList, *]
  unfold Fits
  rw [Ty.paramsIn, flat]
  constructor
  · exact fun h u hu i hi => h i (List.mem_flatMap.mpr ⟨u, hu, hi⟩)
  · intro h i hi
    obtain ⟨u, hu, hi⟩ := List.mem_flatMap.mp hi
    exact h u hu i hi

private theorem fitsSubst (ts : List Ty) (cs : List CArg) (fas : List FnTy) (fs : List FnTy) (args : ∀ u ∈ ts, Fits m u)
    (t : Ty) (ok : Fits m t) : Fits m (t.subst ts cs fas fs) := by
  induction t using tyInduction with
  | int | float | unit => simp [Fits, Ty.subst, Ty.paramsIn]
  | param j =>
    rw [Ty.subst]
    by_cases h : j < ts.length
    · exact args _ (getD_mem h _)
    · simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h),
        Option.getD_none] using ok
  | run b t ih =>
    simp only [Fits, Ty.paramsIn, Ty.subst] at ok ⊢
    exact ih ok
  | named d us ds gas gs ih =>
    rw [Ty.subst, fitsNamed, substList_eq_map]
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact ih u hu (fitsNamed.mp ok u hu)

private theorem fitsOption {t : Ty} (h : Fits m t) : Fits m t.option :=
  fitsNamed.mpr (by simpa using h)

variable {inv : Inventory}

private theorem keyFits (k : Key) : Fits (width inv) (keyTy inv k) := by
  unfold keyTy
  apply fitsNamed.mpr
  intro u hu
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
  have lt := List.mem_range.mp hi
  cases h : inv.find? k.1 with
  | none => simp [h] at lt
  | some d =>
    simp only [h, Option.map_some, Option.getD_some] at lt
    simpa [Fits, Ty.paramsIn] using Nat.lt_of_lt_of_le lt (leWidth h).1

private theorem fieldFits (params : FieldParams inv) {id : DeclId} {ts : List Ty} {cs : List CArg} {fas : List FnTy} {fs : List FnTy}
    (args : ∀ t ∈ ts, Fits (width inv) t) :
    ∀ u ∈ declFieldTys inv (.named id ts cs fas fs) ts cs fas fs, Fits (width inv) u := by
  simp only [declFieldTys, Inventory.declOf]
  cases h : inv.find? id with
  | none => simp
  | some d =>
    intro u hu
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
    obtain ⟨le, mem⟩ := leWidth h
    exact fitsSubst ts cs fas fs args _ fun i hi =>
      Nat.lt_of_lt_of_le (params id d mem f hf i hi) le

private theorem ownedFits (params : FieldParams inv) {t : Ty} (ok : Fits (width inv) t) :
    ∀ u ∈ ownedStepTys inv t, Fits (width inv) u := by
  cases t with
  | named d ts cs fas fs =>
    have args := fitsNamed.mp ok
    rw [ownedStepTys]
    cases (rowOf inv (.named d ts cs fas fs)).parts <;> simp only [partsStepTys]
    all_goals first
      | exact fieldFits params args
      | exact fun u h => args u (List.mem_of_mem_take h)
      | exact fun _ h => False.elim (List.not_mem_nil h)
      | intro u hu
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
        exact fitsOption (args _ (List.mem_of_mem_take hv))
  | _ => simp [ownedStepTys]

private theorem followFits (params : FieldParams inv) (f : Follow)
    (hf : f ∈ [copyFollow, dropFollow, eqFollow, constFollow, layoutFollow]) (k : Key) :
    ∀ u ∈ f.steps inv (keyTy inv k), Fits (width inv) u := by
  have own := ownedFits params (keyFits k)
  have args := fitsNamed.mp (keyFits (inv := inv) k)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact own
  · intro u hu
    rcases List.mem_append.mp hu with ho | hs
    · exact own u ho
    · unfold stateStepTys at hs
      generalize (rowOf inv (keyTy inv k)).drop = cell at hs
      cases cell <;> first | exact args u (List.mem_of_mem_take hs) | exact False.elim (List.not_mem_nil hs)
  · exact own
  · exact own
  · intro u hu
    change u ∈ layoutStepTys inv (keyTy inv k) at hu
    unfold layoutStepTys at hu
    generalize (rowOf inv (keyTy inv k)).layout = cell at hu
    cases cell <;> first
      | exact own u hu
      | exact args u (List.mem_of_mem_take hu)
      | exact False.elim (List.not_mem_nil hu)

private theorem placeFits (params : FieldParams inv) (k : Key) :
    ∀ p ∈ placeStepTys inv (keyTy inv k), Fits (width inv) p.1 := by
  have args := fitsNamed.mp (keyFits (inv := inv) k)
  intro p hp
  simp only [placeStepTys, keyTy] at hp
  split at hp <;> try contradiction
  all_goals
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    first
      | exact fieldFits params args v hv
      | exact args v (List.mem_of_mem_take hv)
      | exact fitsOption (args v (List.mem_of_mem_take hv))

private theorem atIndex {ι α β : Type} {xs : List ι} {f : ι → α} {g : ι → β}
    {a : α} {b : β} (r : α → β → Prop) (d : r a b) (h : ∀ x ∈ xs, r (f x) (g x))
    (i : Nat) : r ((xs.map f).getD i a) ((xs.map g).getD i b) := by
  induction xs generalizing i with
  | nil => simpa [List.getD_eq_getElem?_getD] using d
  | cons x xs ih =>
    cases i with
    | zero => exact h x List.mem_cons_self
    | succ i => exact ih (fun y hy => h y (.tail x hy)) i

/-! ## Copy, drop, equality, const admission and layout -/

private theorem sumMap (f : Follow) (inv : Inventory) (s : Table) (ts : List Ty) :
    sumList f inv s ts = ts.map (sumTy f inv s) := by
  induction ts <;> simp [sumList, *]

private theorem sumGrows (f : Follow) (s t : Table)
    (inc : ∀ k, Grows m (s.get k) (t.get k)) (u : Ty) (ok : Fits m u) :
    Grows m (sumTy f inv s u) (sumTy f inv t u) := by
  induction u using tyInduction with
  | int | float | unit | run => rw [sumTy, sumTy]; exact constant (emptyGood _)
  | param i =>
    rw [sumTy, sumTy]
    exact demand i (ok i (by simp [Ty.paramsIn]))
  | named d ts cs fas fs ih =>
    have inner := inc (d, capOf cs)
    rw [sumTy, sumTy, sumMap, sumMap]
    refine growCollect (f := fun j => (ts.map (sumTy f inv s)).getD j {})
      (g := fun j => (ts.map (sumTy f inv t)).getD j {})
      (fun i => inner.keep (some i)) ?_ (flags (inner.keep none))
    intro i _
    exact atIndex (Grows m) (constant (emptyGood _))
      (fun x hx => ih x hx (fitsNamed.mp ok x hx)) i

private theorem withinBound (inv : Inventory) (w : Nat) :
    (keys inv).length * (width inv * w + 1) ≤ roundBoundBy inv w :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.le_succ _)

theorem ordinary (params : FieldParams inv) (f : Follow)
    (hf : f ∈ [copyFollow, dropFollow, eqFollow, constFollow, layoutFollow]) :
    FiniteGrowth (round f inv) (initTable inv) (roundBound inv) := by
  let next := fun (s : Table) k =>
    collect (f.steps inv (keyTy inv k)) (sumTy f inv s) { hit := f.hitAt inv (keyTy inv k) }
  refine finiteRows (keys inv) ({} : Summary) id rfl next (width inv) _
    (by simpa only [Nat.mul_one, roundBound] using withinBound inv 1)
    (fun _ _ h => eq_of_beq h) (fun _ _ h => h) ?_
  intro s t inc k _
  exact growCollect (fun _ h => h)
    (fun u hu => sumGrows f s t inc u (followFits params f hf k u hu))
    (constant (emptyGood _))

/-! ## Placement -/

private def seePlace (p : PlaceSum) : Summary := ⟨p.refused.isSome, p.needs⟩

private theorem placeCompare (a b : PlaceSum) (h : (a == b) = true) :
    seePlace a = seePlace b := by
  obtain ⟨r, xs⟩ := a
  obtain ⟨s, ys⟩ := b
  change ((r == s) && (xs == ys)) = true at h
  obtain ⟨flag, needs⟩ := Bool.and_eq_true_iff.mp h
  have e := eq_of_beq needs
  subst ys
  cases r <;> cases s <;> first | rfl | contradiction

private theorem seeJoin (a b : PlaceSum) :
    seePlace (a.join b) = (seePlace a).join (seePlace b) := by
  cases a with
  | mk r xs => cases r <;> rfl

private theorem seeFold {ι : Type} (xs : List ι) (f : ι → PlaceSum) (a : PlaceSum) :
    seePlace (xs.foldl (fun p i => p.join (f i)) a) =
      collect xs (fun i => seePlace (f i)) (seePlace a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons, ih, seeJoin]
    rfl

private theorem ownGood (inv : Inventory) (u : Ty) (p : ValuePlace) :
    Good m (seePlace (ownPlaceSum inv u p)) := by
  unfold ownPlaceSum
  split <;> exact emptyGood _

private theorem placesMap (inv : Inventory) (s : PlaceTable) (ts : List Ty) :
    placeSumsList inv s ts = ts.map (placeSums inv s) := by
  induction ts <;> simp [placeSumsList, *]

private theorem placesGrows (s t : PlaceTable)
    (inc : ∀ k, Grows (m * siteCount) (seePlace (s.get k)) (seePlace (t.get k)))
    (u : Ty) (ok : Fits m u) (i : Nat) :
    Grows (m * siteCount) (seePlace ((placeSums inv s u).getD i {}))
      (seePlace ((placeSums inv t u).getD i {})) := by
  let rel := fun a b => Grows (m * siteCount) (seePlace a) (seePlace b)
  have empty : rel {} {} := constant (emptyGood _)
  induction u using tyInduction generalizing i with
  | int | float | unit | run =>
    rw [placeSums, placeSums]
    exact atIndex rel empty (fun _ _ => constant (ownGood _ _ _)) i
  | param k =>
    have hk := ok k (by simp [Ty.paramsIn])
    rw [placeSums, placeSums]
    refine atIndex rel empty ?_ i
    intro p _
    have lt : p.idx < siteCount := by cases p <;> decide
    exact demand (k * siteCount + p.idx) (by unfold siteCount at *; omega)
  | named d ts cs fas fs ih =>
    let k := (d, capOf cs)
    let arg := fun (r : PlaceTable) (n : Nat) =>
      ((ts.map (placeSums inv r)).getD (n / siteCount) []).getD (n % siteCount) {}
    let initial := fun (r : PlaceTable) =>
      ({ refused := (r.get k).refused.map fun (u, p) => (u.subst ts cs fas fs, p) } : PlaceSum)
    let below := fun r => (PlaceSum.needs (PlaceTable.get r k)).foldl
      (fun a n => a.join (arg r n)) (initial r)
    have inner := inc k
    have start : rel (initial s) (initial t) := by
      unfold rel
      apply flags
      simpa only [Has, seePlace, initial, Option.isSome_map] using inner.keep none
    have arguments (j n : Nat) :
        rel (((ts.map (placeSums inv s)).getD j []).getD n {})
          (((ts.map (placeSums inv t)).getD j []).getD n {}) := by
      refine atIndex (fun (a b : List PlaceSum) => rel (a.getD n {}) (b.getD n {}))
        ?_ (fun x hx => ih x hx (fitsNamed.mp ok x hx) n) j
      simpa [List.getD_eq_getElem?_getD] using empty
    have sub : rel (below s) (below t) := by
      unfold rel below
      rw [seeFold, seeFold]
      exact growCollect (fun j => inner.keep (some j))
        (fun _ _ => arguments _ _) start
    rw [placeSums, placeSums, placesMap, placesMap]
    refine atIndex rel empty ?_ i
    intro p _
    unfold rel
    rw [seeJoin, seeJoin]
    exact (constant (ownGood _ _ _)).join sub

private def foundPlace (inv : Inventory) (s : PlaceTable) (k : Key) : PlaceSum :=
  (placeStepTys inv (keyTy inv k)).foldl
    (fun (a : PlaceSum) p => a.join ((placeSums inv s p.1).getD p.2.idx {})) {}

private def nextPlace (inv : Inventory) (s : PlaceTable) (k : Key) : PlaceSum :=
  let found := foundPlace inv s k
  { found with refused := (s.get k).refused <|> found.refused }

private theorem retainPlace (s : PlaceTable) (k : Key)
    (eq : seePlace (readRow {} s k) = seePlace (nextPlace inv s k)) :
    readRow {} s k = nextPlace inv s k := by
  change seePlace (s.get k) = seePlace (nextPlace inv s k) at eq
  change s.get k = nextPlace inv s k
  unfold nextPlace at eq ⊢
  generalize s.get k = old at eq ⊢
  generalize foundPlace inv s k = found at eq ⊢
  obtain ⟨r, xs⟩ := old
  obtain ⟨f, ys⟩ := found
  cases r <;> cases f <;> simp [seePlace] at eq ⊢ <;> assumption

private theorem seeNext (s : PlaceTable) (k : Key) :
    seePlace (nextPlace inv s k) =
      ({ hit := (s.get k).refused.isSome } : Summary).join (seePlace (foundPlace inv s k)) := by
  unfold nextPlace
  cases s.get k with
  | mk r xs => cases r <;> rfl

theorem placement (params : FieldParams inv) :
    FiniteGrowth (placeRound inv) ((keys inv).map fun k => (k, ({} : PlaceSum)))
      (roundBoundBy inv siteCount) := by
  refine finiteRows (keys inv) ({} : PlaceSum) seePlace rfl (nextPlace inv) _ _
    (withinBound inv siteCount) placeCompare retainPlace ?_
  intro s t inc k _
  rw [seeNext, seeNext]
  refine (flags ((inc k).keep none)).join ?_
  unfold foundPlace
  rw [seeFold, seeFold]
  exact growCollect (fun _ h => h)
    (fun p hp => placesGrows s t inc p.1 (placeFits params k p hp) p.2.idx)
    (constant (emptyGood _))

end L3.FixedPoint

theorem summaryFixedPoint : SummaryFixedPoint :=
  ⟨@L3.FixedPoint.stable, fun _ decls =>
    ⟨L3.FixedPoint.ordinary (L3.FixedPoint.fieldParams_of decls),
      L3.FixedPoint.placement (L3.FixedPoint.fieldParams_of decls)⟩⟩

end Kernel
