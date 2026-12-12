import Lean
import Whitefoot.SyntaxProof.Lowered
import Whitefoot.SyntaxProof.TablesBits

/-!
# The model's tables below a closed table

What the model's `FIRST_2` and `FOLLOW_2` computations do, read through the
strings their sets hold (`F2.has`): each set operation is monotone; a step
only adds strings, and a table closed under every rule bounds each step; and
a round that changes a table adds a string the bound holds, so the
computation settles within `tableFuel` rounds, counting the strings the bound
holds and the table does not (`research/investigations/spec-redesign/LEAN-L2.md`,
"The route for GRAM-1's analysis"). Nothing here reads a literal.
-/

set_option Elab.async false

namespace Kernel.TablesProof

run_cmd do Lean.logInfo m!"TablesModel start {← IO.monoMsNow}"

local instance : ReflBEq F2 where
  rfl := by deriving_ReflEq_tactic

run_cmd do Lean.logInfo m!"TablesModel : {← IO.monoMsNow}"

/-! ## Strings of a set -/

/-- Whether a set of the model holds the two-symbol string `(i, j)`. -/
def T2 (f : F2) (i j : Nat) : Bool := (f.two.getD i 0).testBit j

run_cmd do Lean.logInfo m!"TablesModel T2 {← IO.monoMsNow}"

theorem le_of {f g : F2} (h0 : f.eps = true → g.eps = true)
    (h1 : ∀ i, f.one.testBit i = true → g.one.testBit i = true)
    (h2 : ∀ i j, T2 f i j = true → T2 g i j = true) : f.le g := by
  intro w hw
  match w, hw with
  | [], hw => exact h0 hw
  | [i], hw => exact h1 i hw
  | [i, j], hw => exact h2 i j hw
  | _ :: _ :: _ :: _, hw => simp [F2.has] at hw

run_cmd do Lean.logInfo m!"TablesModel le_of {← IO.monoMsNow}"

theorem le_eps {f g : F2} (h : f.le g) : f.eps = true → g.eps = true := h []

run_cmd do Lean.logInfo m!"TablesModel le_eps {← IO.monoMsNow}"

theorem le_one {f g : F2} (h : f.le g) (i : Nat) : f.one.testBit i = true → g.one.testBit i = true :=
  h [i]

run_cmd do Lean.logInfo m!"TablesModel le_one {← IO.monoMsNow}"

theorem le_two {f g : F2} (h : f.le g) (i j : Nat) : T2 f i j = true → T2 g i j = true := h [i, j]

run_cmd do Lean.logInfo m!"TablesModel le_two {← IO.monoMsNow}"

theorem le_refl' (f : F2) : f.le f := fun _ h => h

run_cmd do Lean.logInfo m!"TablesModel le_refl' {← IO.monoMsNow}"

theorem le_trans' {f g h : F2} (a : f.le g) (b : g.le h) : f.le h := fun w hw => b w (a w hw)

run_cmd do Lean.logInfo m!"TablesModel le_trans' {← IO.monoMsNow}"

/-! ## The set operations, string by string -/

theorem empty_eps : F2.empty.eps = false := rfl

run_cmd do Lean.logInfo m!"TablesModel empty_eps {← IO.monoMsNow}"

theorem empty_one (i : Nat) : F2.empty.one.testBit i = false := Nat.zero_testBit i

run_cmd do Lean.logInfo m!"TablesModel empty_one {← IO.monoMsNow}"

theorem empty_two (i j : Nat) : T2 F2.empty i j = false := by
  simp only [T2, F2.empty, getD_replicate, ite_self, Nat.zero_testBit]

run_cmd do Lean.logInfo m!"TablesModel empty_two {← IO.monoMsNow}"

theorem empty_le (g : F2) : F2.empty.le g :=
  le_of (fun h => by rw [empty_eps] at h; cases h) (fun i h => by rw [empty_one] at h; cases h)
    (fun i j h => by rw [empty_two] at h; cases h)

run_cmd do Lean.logInfo m!"TablesModel empty_le {← IO.monoMsNow}"

theorem epsilon_two (i j : Nat) : T2 F2.epsilon i j = false := by
  simp only [T2, F2.epsilon, F2.empty, getD_replicate, ite_self, Nat.zero_testBit]

run_cmd do Lean.logInfo m!"TablesModel epsilon_two {← IO.monoMsNow}"

theorem single_one (i k : Nat) : (F2.single i).one.testBit k = decide (i = k) := by
  simp only [F2.single, bit, Nat.one_shiftLeft, Nat.testBit_two_pow]

run_cmd do Lean.logInfo m!"TablesModel single_one {← IO.monoMsNow}"

theorem single_two (i a b : Nat) : T2 (F2.single i) a b = false := by
  simp only [T2, F2.single, F2.empty, getD_replicate, ite_self, Nat.zero_testBit]

run_cmd do Lean.logInfo m!"TablesModel single_two {← IO.monoMsNow}"

theorem union_eps (f g : F2) : (f.union g).eps = (f.eps || g.eps) := rfl

run_cmd do Lean.logInfo m!"TablesModel union_eps {← IO.monoMsNow}"

theorem union_one (f g : F2) (i : Nat) :
    (f.union g).one.testBit i = (f.one.testBit i || g.one.testBit i) := by
  simp only [F2.union, Nat.testBit_or]

run_cmd do Lean.logInfo m!"TablesModel union_one {← IO.monoMsNow}"

theorem union_two (f g : F2) (i j : Nat) :
    T2 (f.union g) i j = (decide (i < nLa) && (T2 f i j || T2 g i j)) := by
  simp only [T2, F2.union, orArrays, getD_ofFn]
  by_cases h : i < nLa
  · rw [dite_eq_left h, Nat.testBit_or, decide_eq_true h, Bool.true_and]
  · rw [dite_eq_right h, Nat.zero_testBit, decide_eq_false h, Bool.false_and]

run_cmd do Lean.logInfo m!"TablesModel union_two {← IO.monoMsNow}"

theorem cat_eps (f g : F2) : (f.cat g).eps = (f.eps && g.eps) := rfl

run_cmd do Lean.logInfo m!"TablesModel cat_eps {← IO.monoMsNow}"

theorem cat_one (f g : F2) (i : Nat) :
    (f.cat g).one.testBit i = ((f.eps && g.one.testBit i) || (g.eps && f.one.testBit i)) := by
  simp only [F2.cat, Nat.testBit_or, testBit_ite_zero, Bool.decide_eq_true]

run_cmd do Lean.logInfo m!"TablesModel cat_one {← IO.monoMsNow}"

theorem firsts_bit (g : F2) (j : Nat) :
    g.firsts.testBit j = true ↔ g.one.testBit j = true ∨ (j < nLa ∧ g.two.getD j 0 ≠ 0) := by
  unfold F2.firsts
  rw [testBit_foldl_ifor]
  constructor
  · rintro (h | ⟨x, hx, hc, hb⟩)
    · exact Or.inl h
    · rw [bit, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hb
      subst hb
      exact Or.inr ⟨List.mem_range.1 hx, by simpa using hc⟩
  · rintro (h | ⟨hj, hne⟩)
    · exact Or.inl h
    · refine Or.inr ⟨j, List.mem_range.2 hj, by simpa using hne, ?_⟩
      rw [bit, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]

run_cmd do Lean.logInfo m!"TablesModel firsts_bit {← IO.monoMsNow}"

theorem cat_two (f g : F2) (i j : Nat) :
    T2 (f.cat g) i j = (decide (i < nLa) &&
      (T2 f i j || (f.eps && T2 g i j) || (f.one.testBit i && g.firsts.testBit j))) := by
  simp only [T2, F2.cat, getD_ofFn]
  by_cases h : i < nLa
  · rw [dite_eq_left h, decide_eq_true h, Bool.true_and]
    simp only [Nat.testBit_or, testBit_ite_zero, Bool.decide_eq_true]
  · rw [dite_eq_right h, Nat.zero_testBit, decide_eq_false h, Bool.false_and]

run_cmd do Lean.logInfo m!"TablesModel cat_two {← IO.monoMsNow}"

/-! ## Monotonicity -/

theorem firsts_mono {g g' : F2} (hg : g.le g') (j : Nat) (h : g.firsts.testBit j = true) :
    g'.firsts.testBit j = true := by
  rw [firsts_bit] at h ⊢
  rcases h with h | ⟨hj, hne⟩
  · exact Or.inl (le_one hg j h)
  · obtain ⟨m, hm⟩ := Nat.exists_testBit_of_ne_zero hne
    exact Or.inr ⟨hj, ne_zero_of_testBit (le_two hg j m hm)⟩

run_cmd do Lean.logInfo m!"TablesModel firsts_mono {← IO.monoMsNow}"

theorem union_le {f g h : F2} (hf : f.le h) (hg : g.le h) : (f.union g).le h := by
  apply le_of
  · intro e
    rw [union_eps, Bool.or_eq_true] at e
    rcases e with e | e
    · exact le_eps hf e
    · exact le_eps hg e
  · intro i e
    rw [union_one, Bool.or_eq_true] at e
    rcases e with e | e
    · exact le_one hf i e
    · exact le_one hg i e
  · intro i j e
    rw [union_two, Bool.and_eq_true, Bool.or_eq_true] at e
    rcases e.2 with e | e
    · exact le_two hf i j e
    · exact le_two hg i j e

run_cmd do Lean.logInfo m!"TablesModel union_le {← IO.monoMsNow}"

theorem cat_le {f f' g g' : F2} (hf : f.le f') (hg : g.le g') : (f.cat g).le (f'.cat g') := by
  apply le_of
  · intro e
    rw [cat_eps, Bool.and_eq_true] at e ⊢
    exact ⟨le_eps hf e.1, le_eps hg e.2⟩
  · intro i e
    rw [cat_one, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at e ⊢
    rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨le_eps hf e1, le_one hg i e2⟩
    · exact Or.inr ⟨le_eps hg e1, le_one hf i e2⟩
  · intro i j e
    rw [cat_two] at e ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true] at e ⊢
    obtain ⟨hi, e⟩ := e
    refine ⟨hi, ?_⟩
    rcases e with (e | ⟨e1, e2⟩) | ⟨e1, e2⟩
    · exact Or.inl (Or.inl (le_two hf i j e))
    · exact Or.inl (Or.inr ⟨le_eps hf e1, le_two hg i j e2⟩)
    · exact Or.inr ⟨le_one hf i e1, firsts_mono hg j e2⟩

run_cmd do Lean.logInfo m!"TablesModel cat_le {← IO.monoMsNow}"

/-- Each set of one table lies in the same nonterminal's set of another. -/
def TblLe (x y : Array F2) : Prop := ∀ a, (x.getD a F2.empty).le (y.getD a F2.empty)

run_cmd do Lean.logInfo m!"TablesModel TblLe {← IO.monoMsNow}"

theorem tblLe_refl (x : Array F2) : TblLe x x := fun _ => le_refl' _

run_cmd do Lean.logInfo m!"TablesModel tblLe_refl {← IO.monoMsNow}"

theorem symSet_le {x y : Array F2} (h : TblLe x y) (s : ISym) : (symSet x s).le (symSet y s) := by
  cases s with
  | t i => exact le_refl' _
  | n a => exact h a

run_cmd do Lean.logInfo m!"TablesModel symSet_le {← IO.monoMsNow}"

theorem seqSet_le {x y : Array F2} (h : TblLe x y) : ∀ l : List ISym, (seqSet x l).le (seqSet y l)
  | [] => le_refl' _
  | s :: rest => cat_le (symSet_le h s) (seqSet_le h rest)

run_cmd do Lean.logInfo m!"TablesModel seqSet_le {← IO.monoMsNow}"

/-! ## Sets of symbols below `nLa` -/

/-- A set of the model's form: its rows are the `nLa` lookahead symbols, and
its strings are of symbols below `nLa`. -/
structure SetWF (f : F2) : Prop where
  size : f.two.size = nLa
  one : ∀ k, f.one.testBit k = true → k < nLa
  two : ∀ i j, T2 f i j = true → j < nLa

run_cmd do Lean.logInfo m!"TablesModel SetWF {← IO.monoMsNow}"

theorem SetWF.row_lt {f : F2} (hf : SetWF f) {i j : Nat} (h : T2 f i j = true) : i < nLa := by
  apply Nat.lt_of_not_le
  intro hi
  unfold T2 at h
  rw [getD_of_ge f.two (by rw [hf.size]; exact hi) 0, Nat.zero_testBit] at h
  cases h

run_cmd do Lean.logInfo m!"TablesModel SetWF.row_lt {← IO.monoMsNow}"

theorem empty_wf : SetWF F2.empty := by
  refine ⟨by simp [F2.empty], ?_, ?_⟩
  · simp [empty_one]
  · simp [empty_two]

run_cmd do Lean.logInfo m!"TablesModel empty_wf {← IO.monoMsNow}"

theorem epsilon_wf : SetWF F2.epsilon :=
  ⟨empty_wf.size, empty_wf.one, empty_wf.two⟩

run_cmd do Lean.logInfo m!"TablesModel epsilon_wf {← IO.monoMsNow}"

theorem single_wf {i : Nat} (hi : i < nLa) : SetWF (F2.single i) :=
  ⟨by simp [F2.single, F2.empty],
    fun k h => by rw [single_one, decide_eq_true_eq] at h; exact h ▸ hi,
    fun a b h => by rw [single_two] at h; cases h⟩

run_cmd do Lean.logInfo m!"TablesModel single_wf {← IO.monoMsNow}"

theorem union_wf {f g : F2} (hf : SetWF f) (hg : SetWF g) : SetWF (f.union g) := by
  refine ⟨by simp [F2.union, orArrays], fun k h => ?_, fun i j h => ?_⟩
  · rw [union_one, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hf.one k h
    · exact hg.one k h
  · rw [union_two, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with h | h
    · exact hf.two i j h
    · exact hg.two i j h

run_cmd do Lean.logInfo m!"TablesModel union_wf {← IO.monoMsNow}"

theorem cat_wf {f g : F2} (hf : SetWF f) (hg : SetWF g) : SetWF (f.cat g) := by
  refine ⟨by simp [F2.cat], fun k h => ?_, fun i j h => ?_⟩
  · rw [cat_one, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact hg.one k h
    · exact hf.one k h
  · rw [cat_two] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with (h | ⟨_, h⟩) | ⟨_, h⟩
    · exact hf.two i j h
    · exact hg.two i j h
    · rw [firsts_bit] at h
      rcases h with h | ⟨h, _⟩
      · exact hg.one j h
      · exact h

run_cmd do Lean.logInfo m!"TablesModel cat_wf {← IO.monoMsNow}"

theorem symSet_wf {x : Array F2} (hx : ∀ a, SetWF (x.getD a F2.empty)) (s : ISym)
    (hs : ∀ i, s = ISym.t i → i < nLa) : SetWF (symSet x s) := by
  cases s with
  | t i => exact single_wf (hs i rfl)
  | n a => exact hx a

run_cmd do Lean.logInfo m!"TablesModel symSet_wf {← IO.monoMsNow}"

theorem seqSet_wf {x : Array F2} (hx : ∀ a, SetWF (x.getD a F2.empty)) :
    ∀ l : List ISym, (∀ i, ISym.t i ∈ l → i < nLa) → SetWF (seqSet x l)
  | [], _ => epsilon_wf
  | s :: rest, h =>
    cat_wf (symSet_wf hx s fun i hi => h i (by rw [← hi]; exact List.mem_cons.2 (Or.inl rfl)))
      (seqSet_wf hx rest fun i hi => h i (List.mem_cons.2 (Or.inr hi)))

run_cmd do Lean.logInfo m!"TablesModel seqSet_wf {← IO.monoMsNow}"

theorem le_union_left {f : F2} (hf : SetWF f) (g : F2) : f.le (f.union g) :=
  le_of (fun e => by simp [union_eps, e]) (fun i e => by simp [union_one, e])
    (fun i j e => by simp [union_two, e, hf.row_lt e])

run_cmd do Lean.logInfo m!"TablesModel le_union_left {← IO.monoMsNow}"

/-! ## Tables -/

/-- A table of `n` sets of the model's form, each in the bound's set. -/
structure TblOk (C : Array F2) (n : Nat) (x : Array F2) : Prop where
  size : x.size = n
  wf : ∀ a, SetWF (x.getD a F2.empty)
  le : TblLe x C

run_cmd do Lean.logInfo m!"TablesModel TblOk {← IO.monoMsNow}"

/-- A table reached from `x` by adding strings, below the bound `C`. -/
structure TblInv (C x : Array F2) (n : Nat) (acc : Array F2) : Prop where
  ok : TblOk C n acc
  ge : TblLe x acc

run_cmd do Lean.logInfo m!"TablesModel TblInv {← IO.monoMsNow}"

theorem TblInv.modify_union {C x acc : Array F2} {n : Nat} (h : TblInv C x n acc) (b : Nat) {g : F2}
    (hg : SetWF g) (hgle : g.le (C.getD b F2.empty)) :
    TblInv C x n (acc.modify b fun f => f.union g) := by
  refine ⟨⟨by simp [h.ok.size], fun a => ?_, fun a => ?_⟩, fun a => ?_⟩
  · rw [getD_modify]
    split
    · exact union_wf (h.ok.wf a) hg
    · exact h.ok.wf a
  · rw [getD_modify]
    split
    · rename_i hc
      exact union_le (h.ok.le a) (hc.1 ▸ hgle)
    · exact h.ok.le a
  · rw [getD_modify]
    split
    · exact le_trans' (h.ge a) (le_union_left (h.ok.wf a) g)
    · exact h.ge a

run_cmd do Lean.logInfo m!"TablesModel TblInv.modify_union {← IO.monoMsNow}"

/-! ## Settling by counting -/

/-- The strings of one symbol below `n`. -/
def onesUpTo : Nat → List (List Nat)
  | 0 => []
  | n + 1 => onesUpTo n ++ [[n]]

run_cmd do Lean.logInfo m!"TablesModel onesUpTo {← IO.monoMsNow}"

/-- The strings of two symbols, the first below `n` and the second below
`m`. -/
def twosUpTo (m : Nat) : Nat → List (List Nat)
  | 0 => []
  | n + 1 => twosUpTo m n ++ (onesUpTo m).map (n :: ·)

run_cmd do Lean.logInfo m!"TablesModel twosUpTo {← IO.monoMsNow}"

/-- Every string of at most two symbols below `m`. -/
def strsOf (m : Nat) : List (List Nat) := [] :: (onesUpTo m ++ twosUpTo m m)

run_cmd do Lean.logInfo m!"TablesModel strsOf {← IO.monoMsNow}"

/-- Each nonterminal below `n` with each string of `S`. -/
def cellsUpTo (S : List (List Nat)) : Nat → List (Nat × List Nat)
  | 0 => []
  | n + 1 => cellsUpTo S n ++ S.map ((n, ·))

run_cmd do Lean.logInfo m!"TablesModel cellsUpTo {← IO.monoMsNow}"

theorem length_onesUpTo : ∀ n, (onesUpTo n).length = n
  | 0 => rfl
  | n + 1 => by simp [onesUpTo, length_onesUpTo n]

run_cmd do Lean.logInfo m!"TablesModel length_onesUpTo {← IO.monoMsNow}"

theorem length_twosUpTo (m : Nat) : ∀ n, (twosUpTo m n).length = n * m
  | 0 => by simp [twosUpTo]
  | n + 1 => by simp [twosUpTo, length_twosUpTo m n, length_onesUpTo, Nat.add_mul]

run_cmd do Lean.logInfo m!"TablesModel length_twosUpTo {← IO.monoMsNow}"

theorem length_strsOf (m : Nat) : (strsOf m).length = 1 + m + m * m := by
  simp [strsOf, length_onesUpTo, length_twosUpTo]
  omega

run_cmd do Lean.logInfo m!"TablesModel length_strsOf {← IO.monoMsNow}"

theorem length_cellsUpTo (S : List (List Nat)) : ∀ n, (cellsUpTo S n).length = n * S.length
  | 0 => by simp [cellsUpTo]
  | n + 1 => by simp [cellsUpTo, length_cellsUpTo S n, Nat.add_mul]

run_cmd do Lean.logInfo m!"TablesModel length_cellsUpTo {← IO.monoMsNow}"

theorem mem_onesUpTo {i : Nat} : ∀ n, i < n → [i] ∈ onesUpTo n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    unfold onesUpTo
    by_cases hi : i < n
    · exact List.mem_append.2 (Or.inl (mem_onesUpTo n hi))
    · have hin : i = n := by omega
      subst hin
      exact List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl))

run_cmd do Lean.logInfo m!"TablesModel mem_onesUpTo {← IO.monoMsNow}"

theorem mem_twosUpTo {m i j : Nat} (hj : j < m) : ∀ n, i < n → [i, j] ∈ twosUpTo m n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    unfold twosUpTo
    by_cases hi : i < n
    · exact List.mem_append.2 (Or.inl (mem_twosUpTo hj n hi))
    · have hin : i = n := by omega
      subst hin
      exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨[j], mem_onesUpTo m hj, rfl⟩))

run_cmd do Lean.logInfo m!"TablesModel mem_twosUpTo {← IO.monoMsNow}"

theorem mem_cellsUpTo {S : List (List Nat)} {a : Nat} {s : List Nat} (hs : s ∈ S) :
    ∀ n, a < n → (a, s) ∈ cellsUpTo S n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    unfold cellsUpTo
    by_cases ha : a < n
    · exact List.mem_append.2 (Or.inl (mem_cellsUpTo hs n ha))
    · have han : a = n := by omega
      subst han
      exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨s, hs, rfl⟩))

run_cmd do Lean.logInfo m!"TablesModel mem_cellsUpTo {← IO.monoMsNow}"

theorem mem_strs_nil (m : Nat) : ([] : List Nat) ∈ strsOf m := List.mem_cons.2 (Or.inl rfl)

run_cmd do Lean.logInfo m!"TablesModel mem_strs_nil {← IO.monoMsNow}"

theorem mem_strs_one {m i : Nat} (h : i < m) : [i] ∈ strsOf m :=
  List.mem_cons.2 (Or.inr (List.mem_append.2 (Or.inl (mem_onesUpTo m h))))

run_cmd do Lean.logInfo m!"TablesModel mem_strs_one {← IO.monoMsNow}"

theorem mem_strs_two {m i j : Nat} (hi : i < m) (hj : j < m) : [i, j] ∈ strsOf m :=
  List.mem_cons.2 (Or.inr (List.mem_append.2 (Or.inr (mem_twosUpTo hj m hi))))

run_cmd do Lean.logInfo m!"TablesModel mem_strs_two {← IO.monoMsNow}"

theorem countP_le_of {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = true → q x = true) → l.countP p ≤ l.countP q
  | [], _ => by simp
  | x :: xs, h => by
    have ih := countP_le_of p q xs (fun y hy => h y (List.mem_cons.2 (Or.inr hy)))
    have hx := h x (List.mem_cons.2 (Or.inl rfl))
    rw [List.countP_cons, List.countP_cons]
    split <;> split <;> rename_i h1 h2
    all_goals first | omega | exact absurd (hx h1) h2

run_cmd do Lean.logInfo m!"TablesModel countP_le_of {← IO.monoMsNow}"

theorem countP_lt_of {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = true → q x = true) →
      ∀ y ∈ l, q y = true → p y = false → l.countP p < l.countP q
  | [], _, y, hy, _, _ => by simp at hy
  | x :: xs, h, y, hy, hqy, hpy => by
    have hle := countP_le_of p q xs (fun z hz => h z (List.mem_cons.2 (Or.inr hz)))
    have hx := h x (List.mem_cons.2 (Or.inl rfl))
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.1 hy with hyx | hy'
    · subst hyx
      rw [hqy, hpy]
      simp
      omega
    · have hlt := countP_lt_of p q xs (fun z hz => h z (List.mem_cons.2 (Or.inr hz))) y hy' hqy hpy
      split <;> split <;> rename_i h1 h2
      all_goals first | omega | exact absurd (hx h1) h2

run_cmd do Lean.logInfo m!"TablesModel countP_lt_of {← IO.monoMsNow}"

/-- How many strings of `cells` the bound `C` holds and the table `x` does
not. -/
def missing (C : Array F2) (cells : List (Nat × List Nat)) (x : Array F2) : Nat :=
  cells.countP fun c => (C.getD c.1 F2.empty).has c.2 && !(x.getD c.1 F2.empty).has c.2

run_cmd do Lean.logInfo m!"TablesModel missing {← IO.monoMsNow}"

/-- Two sets of the model's form with the same strings of at most two symbols
below `nLa` are equal. -/
theorem eq_of_strs {f g : F2} (hf : SetWF f) (hg : SetWF g)
    (h : ∀ s ∈ strsOf nLa, f.has s = g.has s) : f = g := by
  have he : f.eps = g.eps := h [] (mem_strs_nil nLa)
  have hone : f.one = g.one := Nat.eq_of_testBit_eq fun k => by
    by_cases hk : k < nLa
    · exact h [k] (mem_strs_one hk)
    · rw [testBit_false_of_bits hf.one hk, testBit_false_of_bits hg.one hk]
  have htwo : f.two = g.two := by
    apply Array.ext (by rw [hf.size, hg.size])
    intro i hi1 hi2
    rw [← getD_of_lt f.two hi1 0, ← getD_of_lt g.two hi2 0]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < nLa
    · exact h [i, j] (mem_strs_two (by rw [← hf.size]; exact hi1) hj)
    · rw [testBit_false_of_bits (hf.two i) hj, testBit_false_of_bits (hg.two i) hj]
  cases f
  cases g
  simp only [F2.mk.injEq]
  exact ⟨he, hone, htwo⟩

run_cmd do Lean.logInfo m!"TablesModel eq_of_strs {← IO.monoMsNow}"

/-- A table that holds every string a table of the model's form of the same
size holds, below each nonterminal of `cells`, and only those, is that
table. -/
theorem eq_of_cells {C x y : Array F2} {n : Nat} (hx : TblOk C n x) (hy : TblOk C n y) (hxy : TblLe x y)
    (h : ∀ c ∈ cellsUpTo (strsOf nLa) n,
      (y.getD c.1 F2.empty).has c.2 = true → (x.getD c.1 F2.empty).has c.2 = true) : y = x := by
  have hall : ∀ a, a < n → y.getD a F2.empty = x.getD a F2.empty := by
    intro a ha
    apply eq_of_strs (hy.wf a) (hx.wf a)
    intro s hs
    exact bool_eq_of (h (a, s) (mem_cellsUpTo hs n ha)) (hxy a s)
  apply Array.ext (by rw [hy.size, hx.size])
  intro a ha1 ha2
  rw [← getD_of_lt y ha1 F2.empty, ← getD_of_lt x ha2 F2.empty]
  exact hall a (by rw [← hy.size]; exact ha1)

run_cmd do Lean.logInfo m!"TablesModel eq_of_cells {← IO.monoMsNow}"

/-- A round that changes a table adds a string the bound holds. -/
theorem missing_lt {C x y : Array F2} {n : Nat} (hx : TblOk C n x) (hy : TblOk C n y)
    (hxy : TblLe x y) (hne : (y == x) = false) :
    missing C (cellsUpTo (strsOf nLa) n) y < missing C (cellsUpTo (strsOf nLa) n) x := by
  have hneq : ¬ y = x := not_eq_of_beq_eq_false hne
  have hex : ∃ c ∈ cellsUpTo (strsOf nLa) n,
      (y.getD c.1 F2.empty).has c.2 = true ∧ (x.getD c.1 F2.empty).has c.2 = false := by
    apply Classical.byContradiction
    intro hno
    apply hneq
    apply eq_of_cells hx hy hxy
    intro c hc h1
    cases h2 : (x.getD c.1 F2.empty).has c.2
    · exact (hno ⟨c, hc, h1, h2⟩).elim
    · rfl
  obtain ⟨c, hc, h1, h2⟩ := hex
  unfold missing
  refine countP_lt_of _ _ _ ?_ c hc ?_ ?_
  · intro d _ hp
    have hd := hxy d.1 d.2
    revert hp hd
    cases (C.getD d.1 F2.empty).has d.2 <;> cases (y.getD d.1 F2.empty).has d.2 <;>
      cases (x.getD d.1 F2.empty).has d.2 <;> decide
  · rw [Bool.and_eq_true]
    exact ⟨hy.le c.1 c.2 h1, by rw [h2]; rfl⟩
  · simp only [h1, Bool.not_true, Bool.and_false]

run_cmd do Lean.logInfo m!"TablesModel missing_lt {← IO.monoMsNow}"

/-- A computation whose every step keeps a table of the model's form below a
bound and only adds strings settles within the strings the bound can add. -/
theorem fixpoint_settles (step : Array F2 → Array F2) (C : Array F2) (n : Nat)
    (hstep : ∀ x, TblOk C n x → TblOk C n (step x) ∧ TblLe x (step x)) :
    ∀ fuel x, TblOk C n x → missing C (cellsUpTo (strsOf nLa) n) x < fuel →
      ∃ T, fixpoint step fuel x = some T ∧ TblOk C n T
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | fuel + 1, x, hx, hm => by
    simp only [fixpoint]
    split
    · exact ⟨x, rfl, hx⟩
    · rename_i hb
      have hne : (step x == x) = false := by simpa using hb
      obtain ⟨hs, hle⟩ := hstep x hx
      have hlt := missing_lt hx hs hle hne
      exact fixpoint_settles step C n hstep fuel (step x) hs (by omega)

run_cmd do Lean.logInfo m!"TablesModel fixpoint_settles {← IO.monoMsNow}"

theorem old_missing_lt_fuel (C x : Array F2) :
    missing C (cellsUpTo (strsOf nLa) ntNames.length) x < tableFuel := by
  have h1 := List.countP_le_length
    (p := fun c : Nat × List Nat => (C.getD c.1 F2.empty).has c.2 && !(x.getD c.1 F2.empty).has c.2)
    (l := cellsUpTo (strsOf nLa) ntNames.length)
  rw [length_cellsUpTo, length_strsOf] at h1
  unfold missing tableFuel
  exact Nat.lt_add_one_of_le h1

run_cmd do Lean.logInfo m!"TablesModel old_missing_lt_fuel {← IO.monoMsNow}"

theorem old_eofIndex_lt : eofIndex < nLa := by
  unfold eofIndex nLa
  exact Nat.lt_add_one_of_le (Nat.le_refl _)

run_cmd do Lean.logInfo m!"TablesModel old_eofIndex_lt {← IO.monoMsNow}"

/-- Keep the sizes variable while comparing the count with the height.
Reducing the closed sizes would compute the grammar. -/
theorem missing_lt_height (C x : Array F2) (w n : Nat) :
    missing C (cellsUpTo (strsOf w) n) x < n * (1 + w + w * w) + 1 := by
  have h1 := List.countP_le_length
    (p := fun c : Nat × List Nat => (C.getD c.1 F2.empty).has c.2 && !(x.getD c.1 F2.empty).has c.2)
    (l := cellsUpTo (strsOf w) n)
  rw [length_cellsUpTo, length_strsOf] at h1
  exact Nat.lt_add_one_of_le h1

run_cmd do Lean.logInfo m!"TablesModel missing_lt_height {← IO.monoMsNow}"

theorem fuel_eq : tableFuel = ntNames.length * (1 + nLa + nLa * nLa) + 1 := rfl

run_cmd do Lean.logInfo m!"TablesModel fuel_eq {← IO.monoMsNow}"

theorem missing_lt_fuel (C x : Array F2) :
    missing C (cellsUpTo (strsOf nLa) ntNames.length) x < tableFuel := by
  rw [fuel_eq]
  exact missing_lt_height C x nLa ntNames.length

run_cmd do Lean.logInfo m!"TablesModel missing_lt_fuel {← IO.monoMsNow}"

/-! ## `FIRST_2` -/

theorem replicate_ok (C : Array F2) :
    TblOk C ntNames.length (Array.replicate ntNames.length F2.empty) := by
  refine ⟨by simp, fun a => ?_, fun a => ?_⟩
  · rw [getD_replicate, ite_self]
    exact empty_wf
  · rw [getD_replicate, ite_self]
    exact empty_le _

run_cmd do Lean.logInfo m!"TablesModel replicate_ok {← IO.monoMsNow}"

/-- The model's `FIRST_2` settles below a table closed under every lowered
rule, as a table of the model's form. -/
theorem first_bounded (C : Array F2)
    (hterm : ∀ r ∈ iRules.toList, ∀ i, ISym.t i ∈ r.2 → i < nLa)
    (hclosed : ∀ r ∈ iRules.toList, (seqSet C r.2).le (C.getD r.1 F2.empty)) :
    ∃ T, first2? = some T ∧ TblOk C ntNames.length T := by
  have key : ∀ (x : Array F2) (rs : List (Nat × List ISym)), (∀ r ∈ rs, r ∈ iRules.toList) →
      ∀ acc, TblInv C x ntNames.length acc →
      TblInv C x ntNames.length
        (rs.foldl (fun acc (a, rhs) => acc.modify a fun f => f.union (seqSet acc rhs)) acc) := by
    intro x rs
    induction rs with
    | nil => intro _ acc h; exact h
    | cons r rs ih =>
      intro hrs acc hacc
      rw [List.foldl_cons]
      apply ih (fun r' h => hrs r' (List.mem_cons.2 (Or.inr h)))
      obtain ⟨a, rhs⟩ := r
      have hr := hrs (a, rhs) (List.mem_cons.2 (Or.inl rfl))
      exact hacc.modify_union a (seqSet_wf hacc.ok.wf rhs (hterm _ hr))
        (le_trans' (seqSet_le hacc.ok.le rhs) (hclosed _ hr))
  have hstep : ∀ x, TblOk C ntNames.length x →
      TblOk C ntNames.length (firstStep x) ∧ TblLe x (firstStep x) := by
    intro x hx
    have h := key x iRules.toList (fun r h => h) x ⟨hx, tblLe_refl x⟩
    unfold firstStep
    rw [← Array.foldl_toList]
    exact ⟨h.ok, h.ge⟩
  exact fixpoint_settles firstStep C ntNames.length hstep tableFuel _ (replicate_ok C)
    (missing_lt_fuel C _)

run_cmd do Lean.logInfo m!"TablesModel first_bounded {← IO.monoMsNow}"

/-! ## `FOLLOW_2` -/

theorem width_eq : nLa = grammarTerms.length + 1 := rfl

run_cmd do Lean.logInfo m!"TablesModel width_eq {← IO.monoMsNow}"

theorem eofIndex_lt : eofIndex < nLa := by
  rw [width_eq]
  exact Nat.lt_add_one_of_le (Nat.le_refl grammarTerms.length)

run_cmd do Lean.logInfo m!"TablesModel eofIndex_lt {← IO.monoMsNow}"

theorem endEnd_eps : endEnd.eps = false := rfl

run_cmd do Lean.logInfo m!"TablesModel endEnd_eps {← IO.monoMsNow}"

theorem endEnd_one (i : Nat) : endEnd.one.testBit i = false := Nat.zero_testBit i

run_cmd do Lean.logInfo m!"TablesModel endEnd_one {← IO.monoMsNow}"

theorem endEnd_two (i j : Nat) : T2 endEnd i j = (decide (eofIndex = i) && decide (eofIndex = j)) := by
  simp only [T2, endEnd, F2.empty, getD_set!, Array.size_replicate, getD_replicate, ite_self]
  by_cases h : eofIndex = i
  · subst h
    rw [ite_eq_left ⟨rfl, eofIndex_lt⟩, bit, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true rfl,
      Bool.true_and]
  · rw [ite_eq_right (fun hc => h hc.1), Nat.zero_testBit, decide_eq_false h, Bool.false_and]

run_cmd do Lean.logInfo m!"TablesModel endEnd_two {← IO.monoMsNow}"

theorem endEnd_wf : SetWF endEnd := by
  refine ⟨by simp [endEnd, F2.empty], fun k h => ?_, fun i j h => ?_⟩
  · rw [endEnd_one] at h
    cases h
  · rw [endEnd_two, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    rw [← h.2]
    exact eofIndex_lt

run_cmd do Lean.logInfo m!"TablesModel endEnd_wf {← IO.monoMsNow}"

theorem splits_sub {α : Type} : ∀ (l : List α) (sr : α × List α), sr ∈ splits l → ∀ x ∈ sr.2, x ∈ l
  | [], _, h => by simp [splits] at h
  | y :: ys, sr, h => by
    intro x hx
    unfold splits at h
    rcases List.mem_cons.1 h with h | h
    · subst h
      exact List.mem_cons.2 (Or.inr hx)
    · exact List.mem_cons.2 (Or.inr (splits_sub ys sr h x hx))

run_cmd do Lean.logInfo m!"TablesModel splits_sub {← IO.monoMsNow}"

-- Keep unification from computing the actual start indices when matching
-- the initial table against the one in follow2?.
attribute [local irreducible] startNames ntNames ntIndex

/-- The model's `FOLLOW_2` settles below a table that holds `SOURCE_END`
twice for each start production and is closed under every lowered rule,
given `FIRST_2` below a table. -/
theorem follow_bounded (CF CL : Array F2) (hF : TblLe first2 CF)
    (hFwf : ∀ a, SetWF (first2.getD a F2.empty))
    (hterm : ∀ r ∈ iRules.toList, ∀ i, ISym.t i ∈ r.2 → i < nLa)
    (hstarts : ∀ s ∈ startNames, endEnd.le (CL.getD (ntIndex s) F2.empty))
    (hclosed : ∀ r ∈ iRules.toList, ∀ sr ∈ splits r.2, ∀ b, sr.1 = ISym.n b →
      ((seqSet CF sr.2).cat (CL.getD r.1 F2.empty)).le (CL.getD b F2.empty)) :
    ∃ U, follow2? = some U ∧ TblOk CL ntNames.length U := by
  have inner : ∀ (x : Array F2) (a : Nat) (rhs : List ISym), (a, rhs) ∈ iRules.toList →
      ∀ (sl : List (ISym × List ISym)), (∀ sr ∈ sl, sr ∈ splits rhs) →
      ∀ acc, TblInv CL x ntNames.length acc →
      TblInv CL x ntNames.length
        (sl.foldl (fun acc2 (s, rest) =>
          match s with
          | .t _ => acc2
          | .n b => acc2.modify b fun f => f.union ((seqSet first2 rest).cat (acc2.getD a F2.empty)))
          acc) := by
    intro x a rhs hr sl
    induction sl with
    | nil => intro _ acc h; exact h
    | cons sr sl ih =>
      intro hsl acc hacc
      rw [List.foldl_cons]
      apply ih (fun sr' h => hsl sr' (List.mem_cons.2 (Or.inr h)))
      obtain ⟨s, rest⟩ := sr
      have hsr := hsl (s, rest) (List.mem_cons.2 (Or.inl rfl))
      cases s with
      | t _ => exact hacc
      | n b =>
        have hrest : ∀ i, ISym.t i ∈ rest → i < nLa :=
          fun i hi => hterm _ hr i (splits_sub rhs (ISym.n b, rest) hsr _ hi)
        exact hacc.modify_union b (cat_wf (seqSet_wf hFwf rest hrest) (hacc.ok.wf a))
          (le_trans' (cat_le (seqSet_le hF rest) (hacc.ok.le a)) (hclosed _ hr _ hsr b rfl))
  have key : ∀ (x : Array F2) (rs : List (Nat × List ISym)), (∀ r ∈ rs, r ∈ iRules.toList) →
      ∀ acc, TblInv CL x ntNames.length acc →
      TblInv CL x ntNames.length
        (rs.foldl (fun acc (a, rhs) =>
          (splits rhs).foldl (fun acc2 (s, rest) =>
            match s with
            | .t _ => acc2
            | .n b => acc2.modify b fun f => f.union ((seqSet first2 rest).cat (acc2.getD a F2.empty)))
            acc) acc) := by
    intro x rs
    induction rs with
    | nil => intro _ acc h; exact h
    | cons r rs ih =>
      intro hrs acc hacc
      rw [List.foldl_cons]
      apply ih (fun r' h => hrs r' (List.mem_cons.2 (Or.inr h)))
      obtain ⟨a, rhs⟩ := r
      exact inner x a rhs (hrs (a, rhs) (List.mem_cons.2 (Or.inl rfl))) (splits rhs) (fun sr h => h) acc hacc
  have hstep : ∀ x, TblOk CL ntNames.length x →
      TblOk CL ntNames.length (followStep x) ∧ TblLe x (followStep x) := by
    intro x hx
    have h := key x iRules.toList (fun r h => h) x ⟨hx, tblLe_refl x⟩
    unfold followStep
    rw [← Array.foldl_toList]
    exact ⟨h.ok, h.ge⟩
  have hinit : ∀ (l : List String), (∀ s ∈ l, s ∈ startNames) → ∀ acc, TblOk CL ntNames.length acc →
      TblOk CL ntNames.length (l.foldl (fun acc s => acc.set! (ntIndex s) endEnd) acc) := by
    intro l
    induction l with
    | nil => intro _ acc h; exact h
    | cons s l ih =>
      intro hl acc hacc
      rw [List.foldl_cons]
      apply ih (fun s' h => hl s' (List.mem_cons.2 (Or.inr h)))
      have hs := hstarts s (hl s (List.mem_cons.2 (Or.inl rfl)))
      refine ⟨by simp [hacc.size], fun a => ?_, fun a => ?_⟩
      · rw [getD_set!]
        split
        · exact endEnd_wf
        · exact hacc.wf a
      · rw [getD_set!]
        split
        · rename_i hc
          rw [← hc.1]
          exact hs
        · exact hacc.le a
  have h0 := hinit startNames (fun s h => h) _ (replicate_ok CL)
  unfold follow2?
  exact fixpoint_settles followStep CL ntNames.length hstep tableFuel _ h0 (missing_lt_fuel CL _)

run_cmd do Lean.logInfo m!"TablesModel follow_bounded {← IO.monoMsNow}"

/-! ## The arms -/

/-- A nonterminal's arms are its lowered rules, in order, each with its
`SELECT_2` rows. -/
theorem arms_getD (k : Nat) (hk : k < ntNames.length) :
    arms.getD k [] = (iRules.toList.filter fun r => r.1 == k).map fun r => (r.2, select2 r.1 r.2) := by
  have key : ∀ (rs : List (Nat × List ISym)) (acc : Array (List (List ISym × Array Nat))),
      k < acc.size →
      (rs.foldl (fun acc (a, rhs) => acc.modify a fun l => l ++ [(rhs, select2 a rhs)]) acc).getD k [] =
        acc.getD k [] ++ (rs.filter fun r => r.1 == k).map fun r => (r.2, select2 r.1 r.2) := by
    intro rs
    induction rs with
    | nil => intro acc _; simp
    | cons r rs ih =>
      intro acc hacc
      rw [List.foldl_cons]
      obtain ⟨a, rhs⟩ := r
      dsimp only
      rw [ih (acc.modify a fun l => l ++ [(rhs, select2 a rhs)]) (by simp [hacc]), getD_modify,
        List.filter_cons]
      by_cases ha : a = k
      · subst ha
        simp [hacc]
      · have hb : (a == k) = false := by simpa using ha
        simp [ha, hb]
  have h := key iRules.toList (Array.replicate ntNames.length []) (by simp [hk])
  rw [getD_replicate, ite_eq_left hk, List.nil_append] at h
  unfold arms
  rw [← Array.foldl_toList]
  exact h

run_cmd do Lean.logInfo m!"TablesModel arms_getD {← IO.monoMsNow}"

theorem pairsOf_cons {α : Type} (x : α) (xs : List α) :
    pairsOf (x :: xs) = xs.map (fun y => (x, y)) ++ pairsOf xs := rfl

run_cmd do Lean.logInfo m!"TablesModel pairsOf_cons {← IO.monoMsNow}"

theorem mem_pairsOf {α : Type} : ∀ {l : List α} {x y : α}, (x, y) ∈ pairsOf l → x ∈ l ∧ y ∈ l
  | [], _, _, h => by simp [pairsOf] at h
  | z :: zs, x, y, h => by
    rw [pairsOf_cons, List.mem_append, List.mem_map] at h
    rcases h with ⟨w, hw, he⟩ | h
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨List.mem_cons.2 (Or.inl rfl), List.mem_cons.2 (Or.inr hw)⟩
    · obtain ⟨h1, h2⟩ := mem_pairsOf h
      exact ⟨List.mem_cons.2 (Or.inr h1), List.mem_cons.2 (Or.inr h2)⟩

run_cmd do Lean.logInfo m!"TablesModel mem_pairsOf {← IO.monoMsNow}"

theorem pairsOf_map {α β : Type} (f : α → β) :
    ∀ l : List α, pairsOf (l.map f) = (pairsOf l).map fun p => (f p.1, f p.2)
  | [] => rfl
  | x :: xs => by
    rw [List.map_cons, pairsOf_cons, pairsOf_cons, pairsOf_map f xs, List.map_append, List.map_map,
      List.map_map]
    rfl

run_cmd do Lean.logInfo m!"TablesModel pairsOf_map {← IO.monoMsNow}"

theorem pairsOf_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α} {x y : α}, (x, y) ∈ pairsOf (l.filter p) → (x, y) ∈ pairsOf l
  | [], _, _, h => by simp [pairsOf] at h
  | z :: zs, x, y, h => by
    rw [List.filter_cons] at h
    rw [pairsOf_cons, List.mem_append]
    split at h
    · rw [pairsOf_cons, List.mem_append, List.mem_map] at h
      rcases h with ⟨w, hw, he⟩ | h
      · exact Or.inl (List.mem_map.2 ⟨w, (List.mem_filter.1 hw).1, he⟩)
      · exact Or.inr (pairsOf_filter p h)
    · exact Or.inr (pairsOf_filter p h)

run_cmd do Lean.logInfo m!"TablesModel pairsOf_filter {← IO.monoMsNow}"

theorem snd_mem_of_mem_zip {α β : Type} : ∀ {l1 : List α} {l2 : List β} {z : α × β}, z ∈ l1.zip l2 → z.2 ∈ l2
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: as, b :: bs, z, h => by
    rw [List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons.2 (Or.inl rfl)
    · exact List.mem_cons.2 (Or.inr (snd_mem_of_mem_zip h))

run_cmd do Lean.logInfo m!"TablesModel snd_mem_of_mem_zip {← IO.monoMsNow}"

theorem pairsOf_zip {α β : Type} : ∀ {l1 : List α} {l2 : List β} {x y : α × β},
    (x, y) ∈ pairsOf (l1.zip l2) → (x.2, y.2) ∈ pairsOf l2
  | [], _, _, _, h => by simp [pairsOf] at h
  | _ :: _, [], _, _, h => by simp [pairsOf] at h
  | a :: as, b :: bs, x, y, h => by
    rw [List.zip_cons_cons, pairsOf_cons, List.mem_append, List.mem_map] at h
    rw [pairsOf_cons, List.mem_append]
    rcases h with ⟨w, hw, he⟩ | h
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact Or.inl (List.mem_map.2 ⟨w.2, snd_mem_of_mem_zip hw, rfl⟩)
    · exact Or.inr (pairsOf_zip h)

run_cmd do Lean.logInfo m!"TablesModel pairsOf_zip {← IO.monoMsNow}"

theorem pairsOf_numbered {α : Type} {l : List α} {x y : Nat × α} (h : (x, y) ∈ pairsOf (numbered l)) :
    (x.2, y.2) ∈ pairsOf l :=
  pairsOf_zip h

run_cmd do Lean.logInfo m!"TablesModel pairsOf_numbered {← IO.monoMsNow}"

/-- No decision has two arms whose rows meet, when no two arms of one
nonterminal have rows that meet. -/
theorem conflicts_isEmpty
    (h : ∀ a, a < ntNames.length → ∀ x y, (x, y) ∈ pairsOf (numbered (arms.getD a [])) →
      rowsMeet x.2.2 y.2.2 = false) : conflicts.isEmpty = true := by
  unfold conflicts
  rw [List.isEmpty_iff, List.flatMap_eq_nil_iff]
  intro a ha
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  obtain ⟨x, y⟩ := p
  have hm := h a (List.mem_range.1 ha) x y hp
  simp [hm]

run_cmd do Lean.logInfo m!"TablesModel conflicts_isEmpty {← IO.monoMsNow}"

/-- Rows that meet: a pair of symbols of the first and a pair of the second
that one pair of tokens can match. -/
theorem rowsMeet_sem {x y : Array Nat} (h : rowsMeet x y = true) :
    ∃ a b c d, a < nLa ∧ b < nLa ∧ c < nLa ∧ (overlapMasks.getD a 0).testBit b = true ∧
      (x.getD a 0).testBit c = true ∧ (overlapMasks.getD c 0).testBit d = true ∧
      (y.getD b 0).testBit d = true := by
  unfold rowsMeet at h
  rw [List.any_eq_true] at h
  obtain ⟨a, ha, h⟩ := h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at h
  obtain ⟨_, b, hb, hw⟩ := h
  unfold maskIndices at hb
  rw [List.mem_filter, List.mem_range] at hb
  obtain ⟨d, hd⟩ := Nat.exists_testBit_of_ne_zero hw
  rw [Nat.testBit_and, Bool.and_eq_true] at hd
  obtain ⟨hwd, hyd⟩ := hd
  unfold widen at hwd
  rw [testBit_foldl_or] at hwd
  rcases hwd with h0 | ⟨c, hc, hcd⟩
  · rw [Nat.zero_testBit] at h0
    cases h0
  · unfold maskIndices at hc
    rw [List.mem_filter, List.mem_range] at hc
    exact ⟨a, b, c, d, List.mem_range.1 ha, hb.1, hc.1, hb.2, hc.2, hcd, hyd⟩

run_cmd do Lean.logInfo m!"TablesModel rowsMeet_sem {← IO.monoMsNow}"

end Kernel.TablesProof
