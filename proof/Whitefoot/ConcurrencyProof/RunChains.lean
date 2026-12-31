module

public import Whitefoot.DescribeProof.Formed.Targets
public import Whitefoot.ConcurrencyProof.OwedJoins

/-!
# How control comes to a statement of a run

The statements of a run stand in one block, each leading to the next directly
and none of them starting a context (`Chain`). A walk that arrives at one of
them, or inside it, comes from inside it, or arrives at its first point. That
one is the run's first statement, or the walk comes from the statement before
it (`Near`). So control that is inside no statement of a run comes into the run
only at its first statement.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the construct table's rows.
-/

@[expose] public section


namespace Kernel.RunChains

open DescribeProof.Formed OwedJoins

variable {body : List Tree} {b pos : SPos} {n count k : Nat} {ss : List Tree}

/-- The first statement that runs from an index on, and what stands before it. -/
theorem first_found : ∀ {l : List Tree} {i j : Nat}, firstRunnable l i = some j →
    i ≤ j ∧ (∃ t, l[j - i]? = some t ∧ t.stmt.prod ≠ "invariant_stmt") ∧
      ∀ x, i ≤ x → x < j → ∀ t, l[x - i]? = some t → t.stmt.prod = "invariant_stmt"
  | [], i, j, h => by cases h
  | s :: rest, i, j, h => by
    rw [firstRunnable] at h
    split at h
    · rename_i skip
      have skip : s.stmt.prod = "invariant_stmt" := by simpa using skip
      obtain ⟨le, ⟨t, at_, runs⟩, before⟩ := first_found h
      refine ⟨by omega, ⟨t, ?_, runs⟩, fun x low high u at' => ?_⟩
      · rw [show j - i = (j - (i + 1)) + 1 by omega, List.getElem?_cons_succ]
        exact at_
      · by_cases eq : x = i
        · subst eq
          rw [Nat.sub_self, List.getElem?_cons_zero] at at'
          cases at'
          exact skip
        · rw [show x - i = (x - (i + 1)) + 1 by omega, List.getElem?_cons_succ] at at'
          exact before x (by omega) high u at'
    · rename_i runs
      cases h
      refine ⟨Nat.le_refl _, ⟨s, by rw [Nat.sub_self, List.getElem?_cons_zero], by simpa using runs⟩, ?_⟩
      intro x low high
      omega

theorem dropped {i x : Nat} (le : i ≤ x) : (ss.drop i)[x - i]? = ss[x]? := by
  rw [List.getElem?_drop, show i + (x - i) = x by omega]

theorem runnable_at (even : b.length % 2 = 0) (block : blockAt body b = some ss) {j : Nat} {t : Tree}
    (at_ : ss[j]? = some t) (runs : t.stmt.prod ≠ "invariant_stmt") : Runnable body (b ++ [j]) :=
  ⟨t, by rw [stmtAt_snoc b body j even, block, Option.bind_some, at_], runs⟩

theorem found_runs (even : b.length % 2 = 0) (block : blockAt body b = some ss) {i j : Nat}
    (h : firstRunnable (ss.drop i) i = some j) : Runnable body (b ++ [j]) := by
  obtain ⟨le, ⟨t, at_, runs⟩, _⟩ := first_found h
  rw [dropped le] at at_
  exact runnable_at even block at_ runs

/-- A statement that runs is passed by no walk. -/
theorem not_passed (even : b.length % 2 = 0) (block : blockAt body b = some ss) {i j x : Nat}
    (h : firstRunnable (ss.drop i) i = some j) (low : i ≤ x) (high : x < j) : ¬ Runnable body (b ++ [x]) := by
  rintro ⟨t, at_, runs⟩
  rw [stmtAt_snoc b body x even, block, Option.bind_some] at at_
  refine runs ((first_found h).2.2 x low high t ?_)
  rw [dropped low]
  exact at_

/-- A walk that arrives at the first point of a statement of the block it
starts in finds a statement that runs there, and no join before it. -/
theorem lands_runs (even : b.length % 2 = 0) (block : blockAt body b = some ss) {j : Nat} :
    ∀ {fuel : Nat} {here : Bool} {i : Nat} {a : Arrival}, resumeCore body fuel here b i = some a →
      a.1 = (b ++ [j], 0) → Runnable body (b ++ [j])
  | 0, _, _, _, h, _ => by cases h
  | fuel + 1, here, i, a, h, at_ => by
    have own : ∀ {ph : Nat}, a.1 = (b.dropLast, ph) → ph ≠ 0 → Runnable body (b ++ [j]) := by
      intro ph eq ne
      rw [at_] at eq
      exact absurd (congrArg Prod.snd eq).symm ne
    rcases resume_cases block h with ⟨s, _, eq⟩ | ⟨j', key, eq, _⟩ | ⟨_, m, split, climb⟩
    · rw [at_] at eq
      cases congrArg Prod.snd eq
    · rw [at_] at eq
      have same : j = j' := by simpa using congrArg Prod.fst eq
      rw [same]
      exact found_runs even block key
    · rcases climb with ⟨_, eq⟩ | ⟨_, _, r, inner, eq⟩ | ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, r, inner, eq⟩
      · exact own eq (by decide)
      · exact lands_runs even block inner (eq.trans at_)
      · exact own eq (by decide)
      · exact own eq (by decide)
      · have short := (resume_short body _ _ _ _ _ inner).1
        rw [eq, at_] at short
        have len := congrArg List.length split
        simp only [List.length_append, List.length_singleton, List.length_dropLast] at short len
        omega

/-- The statements of a run from index `n` of the block at `b`. -/
structure Chain (body : List Tree) (b : SPos) (n count : Nat) : Prop where
  even : b.length % 2 = 0
  first : Runnable body (b ++ [n])
  plain : ∀ k, k < count → ∀ t, stmtAt body (b ++ [n + k]) = some t → spawnBinding? t = none
  next : ∀ k, k + 1 < count → followingWith body (b ++ [n + k]) = some ((b ++ [n + (k + 1)], 0), [])

namespace Chain

theorem following (C : Chain body b n count) (lt : k + 1 < count) :
    resumeCore body (((b ++ [n + k]).length * 2 + 7) + 1) true b (n + (k + 1)) =
      some ((b ++ [n + (k + 1)], 0), []) := by
  have h := C.next k lt
  unfold followingWith resumeAtWith at h
  rw [List.dropLast_concat, List.getLast?_concat, Option.getD_some] at h
  exact h

theorem block (C : Chain body b n count) : ∃ ss, blockAt body b = some ss := by
  obtain ⟨t, at_, _⟩ := C.first
  rw [stmtAt_snoc b body n C.even] at at_
  obtain ⟨ss, eq, _⟩ := Option.bind_eq_some_iff.mp at_
  exact ⟨ss, eq⟩

theorem runs (C : Chain body b n count) (lt : k < count) : Runnable body (b ++ [n + k]) := by
  cases k with
  | zero => exact C.first
  | succ k =>
    obtain ⟨ss, block⟩ := C.block
    exact lands_runs C.even block (C.following lt) rfl

/-- No starting call is joined before a later statement of a run. -/
theorem quiet (C : Chain body b n count) (lt : k + 1 < count) (block : blockAt body b = some ss) :
    joinsAt body b ss (some (n + (k + 1))) = [] := by
  rcases resume_cases block (C.following lt) with ⟨s, _, eq⟩ | ⟨j, _, eq, quiet⟩ | ⟨none_, _⟩
  · cases congrArg Prod.snd eq
  · have same : n + (k + 1) = j := by simpa using congrArg Prod.fst eq
    rw [same]
    exact quiet rfl
  · obtain ⟨t, at_, run⟩ := C.runs lt
    rw [stmtAt_snoc b body _ C.even, block, Option.bind_some] at at_
    have some_ : ∀ {l : List Tree} {i : Nat}, l[0]? = some t → firstRunnable l i ≠ none := by
      intro l i head
      cases l with
      | nil => cases head
      | cons s rest =>
        rw [List.getElem?_cons_zero] at head
        cases head
        rw [firstRunnable, ite_eq_right (by simpa using run)]
        exact Option.some_ne_none _
    refine absurd none_ (some_ ?_)
    rw [List.getElem?_drop, Nat.add_zero]
    exact at_

end Chain

/-- Control at `q` stands at the first point of statement `k` of a run, which is
the first, or `p` stands in the one before. -/
def Enters (b : SPos) (n k : Nat) (p : SPos) (q : SPos × Nat) : Prop :=
  q = (b ++ [n + k], 0) ∧ (k = 0 ∨ ∃ j, k = j + 1 ∧ b ++ [n + j] <+: p)

/-- A walk resumed at index `i` of the block at `c` that arrives in a statement
of a run starts in it, or enters it. -/
theorem walk_enters (C : Chain body b n count) (lt : k < count) : ∀ {fuel : Nat} {here : Bool} {c : SPos} {i : Nat}
    {a : Arrival}, c.length % 2 = 0 → resumeCore body fuel here c i = some a → b ++ [n + k] <+: a.1.1 →
      b ++ [n + k] <+: c ∨ a.1 = (b ++ [n + k], 0) ∧
        (k = 0 ∨ (c = b ∧ i = n + k) ∨ ∃ j, k = j + 1 ∧ b ++ [n + j] <+: c)
  | 0, _, _, _, _, _, h, _ => by cases h
  | fuel + 1, here, c, i, a, even, h, under => by
    cases block : blockAt body c with
    | none =>
      rw [resumeCore] at h
      simp [block] at h
    | some ss =>
      have own : ∀ {ph : Nat}, a.1 = (c.dropLast, ph) → b ++ [n + k] <+: c := by
        intro ph eq
        rw [eq] at under
        exact List.IsPrefix.trans under (List.dropLast_prefix c)
      rcases resume_cases block h with ⟨s, joined, eq⟩ | ⟨j, key, eq, _⟩ | ⟨_, m, split, climb⟩
      · rw [eq] at under
        rcases List.prefix_concat_iff.mp under with same | inner
        · obtain ⟨t, x, ck, at_, start, _⟩ := mem_joinsAt joined
          have none_ := C.plain k lt t (by rw [same, stmtAt_snoc c body s even, block, Option.bind_some, at_])
          rw [none_] at start
          cases start
        · exact .inl inner
      · rw [eq] at under
        rcases List.prefix_concat_iff.mp under with same | inner
        · obtain ⟨rfl, tail⟩ := List.append_inj' same rfl
          have here_ : n + k = j := by simpa using tail
          subst here_
          refine .inr ⟨eq, ?_⟩
          cases k with
          | zero => exact .inl rfl
          | succ k =>
            refine .inr (.inl ⟨rfl, ?_⟩)
            have le := (first_found key).1
            by_cases low : i = n + (k + 1)
            · exact low
            · exact absurd (C.runs (Nat.lt_of_succ_lt lt)) (not_passed even block key (by omega) (by omega))
        · exact .inl inner
      · rcases climb with ⟨_, eq⟩ | ⟨_, _, r, inner, eq⟩ | ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, r, inner, eq⟩
        · exact .inl (own eq)
        · rcases walk_enters C lt even inner (by rw [eq]; exact under) with left | ⟨at_, enters⟩
          · exact .inl left
          · refine .inr ⟨eq.symm.trans at_, ?_⟩
            rcases enters with zero | ⟨_, zero⟩ | before
            · exact .inl zero
            · exact .inl (by omega)
            · exact .inr (.inr before)
        · exact .inl (own eq)
        · exact .inl (own eq)
        · have len := congrArg List.length split
          simp only [List.length_append, List.length_singleton] at len
          have up : c.dropLast.dropLast <+: c := (List.dropLast_prefix _).trans (List.dropLast_prefix c)
          rcases walk_enters C lt (by simp only [List.length_dropLast]; omega) inner (by rw [eq]; exact under) with
            left | ⟨at_, enters⟩
          · exact .inl (left.trans up)
          · refine .inr ⟨eq.symm.trans at_, ?_⟩
            rcases enters with zero | ⟨same, index⟩ | ⟨j, eq, before⟩
            · exact .inl zero
            · cases k with
              | zero => exact .inl rfl
              | succ k =>
                refine .inr (.inr ⟨k, rfl, ?_⟩)
                have ne : c.dropLast ≠ [] := by
                  intro e
                  rw [e] at len
                  simp only [List.length_nil] at len
                  omega
                have whole : c.dropLast = c.dropLast.dropLast ++ [c.dropLast.getLast?.getD 0] := by
                  rw [List.getLast?_eq_some_getLast ne, Option.getD_some]
                  exact (List.dropLast_concat_getLast ne).symm
                rw [show n + k = c.dropLast.getLast?.getD 0 by omega, ← same, ← whole]
                exact List.dropLast_prefix c
            · exact .inr (.inr ⟨j, eq, before.trans up⟩)

/-- A phase of a statement's own at which its row neither begins, nor begins again,
nor enters a block it tested for. -/
abbrev Later (ph : Nat) : Prop := ph ≠ 0 ∧ ph ≠ afterPartMove ∧ ph ≠ leavePhase 0

/-- Control goes from `p` into a statement of a run only at its first point, and
that of a later one only from the one before. At a later phase of a call
statement it does not begin that statement again but by such a way. A point past
the joins of a site stands at the starting call joined last. -/
def Near (body : List Tree) (p q : SPos × Nat) : Prop :=
  (p.2 = 6 → ∃ t x, stmtAt body p.1 = some t ∧ spawnBinding? t = some x) →
  ∀ b n count, Chain body b n count → ∀ k, k < count → b ++ [n + k] <+: q.1 →
    (b ++ [n + k] <+: p.1 ∧
      (b ++ [n + k] = p.1 → q.1 = p.1 → Later p.2 → Later q.2 ∨ prodAt body p.1 ≠ some "expr_stmt")) ∨
      Enters b n k p.1 q

theorem near_own {ph ph' : Nat} (h : Later ph → Later ph' ∨ prodAt body pos ≠ some "expr_stmt") :
    Near body (pos, ph) (pos, ph') := fun _ _ _ _ _ _ _ under => .inl ⟨under, fun _ _ => h⟩

theorem near_same {p : SPos × Nat} : Near body p p :=
  fun _ _ _ _ _ _ _ under => .inl ⟨under, fun _ _ => .inl⟩

theorem near_loop {q : SPos} {ph ph' : Nat} (under : q <+: pos)
    (h : Later ph' ∨ prodAt body pos ≠ some "expr_stmt") : Near body (pos, ph) (q, ph') :=
  fun _ _ _ _ _ _ _ inner => .inl ⟨List.IsPrefix.trans inner under, fun _ _ _ => h⟩

theorem near_following {q : SPos} {ph : Nat} {a : Arrival} {s : Tree} (at' : stmtAt body q = some s) (under : q <+: pos)
    (h : followingWith body q = some a) : Near body (pos, ph) a.1 := by
  intro _ b n count C k lt inner
  obtain ⟨whole, even⟩ := snoc_of_statement at'
  have short : q.dropLast.length < pos.length := by
    have le := under.length_le
    have eq := congrArg List.length whole
    simp only [List.length_append, List.length_singleton] at eq
    omega
  rcases walk_enters C lt even h inner with left | ⟨at_, enters⟩
  · refine .inl ⟨(left.trans (List.dropLast_prefix q)).trans under, fun same => ?_⟩
    have le := left.length_le
    rw [show b ++ [n + k] = pos from same] at le
    omega
  · refine .inr ⟨at_, ?_⟩
    rcases enters with zero | ⟨same, index⟩ | ⟨j, eq, before⟩
    · exact .inl zero
    · cases k with
      | zero => exact .inl rfl
      | succ k =>
        refine .inr ⟨k, rfl, ?_⟩
        rw [show n + k = q.getLast?.getD 0 by omega, ← same, ← whole]
        exact under
    · exact .inr ⟨j, eq, (before.trans (List.dropLast_prefix q)).trans under⟩

/-- A call statement holds no block. -/
theorem no_block {q : SPos} {k : Nat} (block : blockAt body (q ++ [k]) = some ss) :
    prodAt body q ≠ some "expr_stmt" := by
  intro expr
  rw [blockAt_snoc] at block
  unfold prodAt at expr
  cases eq : stmtAt body q with
  | none => simp [eq] at expr
  | some s =>
    simp only [eq, Option.map_some, Option.some.injEq] at expr
    simp only [eq, Option.bind_some] at block
    have value : valueForm? s.stmt = none := by simp [valueForm?, expr]
    simp [blocksOf, value, formBlocks, expr] at block

theorem near_entering {q : SPos} {k' ph : Nat} {a : Arrival} {s : Tree} (at' : stmtAt body q = some s)
    (under : q <+: pos) (h : enterWith body q k' = some a) : Near body (pos, ph) a.1 := by
  intro _ b n count C k lt inner
  have odd := stmtAt_length _ _ _ at'
  have even : (q ++ [k']).length % 2 = 0 := by
    simp only [List.length_append, List.length_singleton]
    omega
  have down : ∀ {j : Nat}, b ++ [j] <+: q ++ [k'] → b ++ [j] <+: q := by
    intro j low
    rcases List.prefix_concat_iff.mp low with same | low
    · have eq := congrArg List.length same
      have := C.even
      simp only [List.length_append, List.length_singleton] at eq
      omega
    · exact low
  have blocks : ∃ ss, blockAt body (q ++ [k']) = some ss := by
    unfold enterWith resumeAtWith at h
    rw [show q.length * 2 + 8 = (q.length * 2 + 7) + 1 from rfl, resumeCore] at h
    cases block : blockAt body (q ++ [k']) with
    | none => simp [block] at h
    | some ss => exact ⟨ss, rfl⟩
  obtain ⟨ss, block⟩ := blocks
  rcases walk_enters C lt even h inner with left | ⟨at_, enters⟩
  · have low := down left
    refine .inl ⟨low.trans under, fun same _ _ => .inr ?_⟩
    have same : b ++ [n + k] = pos := same
    rw [← same] at under
    rw [show pos = q from same.symm.trans (low.eq_of_length (Nat.le_antisymm low.length_le under.length_le))]
    exact no_block block
  · refine .inr ⟨at_, ?_⟩
    rcases enters with zero | ⟨_, zero⟩ | ⟨j, eq, before⟩
    · exact .inl zero
    · exact .inl (by omega)
    · exact .inr ⟨j, eq, (down before).trans under⟩

/-- An activation comes into a run only at its first statement. -/
theorem entry_enters {a : Arrival} (h : resumeAtWith body 8 [] 0 = some a) (C : Chain body b n count) (lt : k < count)
    (under : b ++ [n + k] <+: a.1.1) : k = 0 ∧ a.1 = (b ++ [n], 0) := by
  rcases walk_enters C lt rfl h under with left | ⟨at_, enters⟩
  · have := left.length_le
    simp at this
  · rcases enters with rfl | ⟨_, zero⟩ | ⟨j, _, before⟩
    · exact ⟨rfl, at_⟩
    · have zero : k = 0 := by omega
      subst zero
      exact ⟨rfl, at_⟩
    · have := before.length_le
      simp at this

/-- The join point of a starting call stands at no statement of a run. -/
theorem near_join {j ph ph' : Nat} {t : Tree} {x : String × List Tree}
    (ne : pos ≠ []) (at_ : stmtAt body (pos.dropLast ++ [j]) = some t) (start : spawnBinding? t = some x) :
    Near body (pos, ph) (pos.dropLast ++ [j], ph') := by
  intro _ b n count C k lt inner
  rcases List.prefix_concat_iff.mp inner with same | low
  · have none_ := C.plain k lt t (by rw [same]; exact at_)
    rw [none_] at start
    cases start
  · refine .inl ⟨low.trans (List.dropLast_prefix pos), fun same => ?_⟩
    have le := low.length_le
    rw [show b ++ [n + k] = pos from same, List.length_dropLast] at le
    have := List.length_pos_iff.mpr ne
    omega

private theorem taken_while {P : Tree → Bool} : ∀ (l : List Tree) (r : Nat), r < (l.takeWhile P).length →
    ∃ t, l[r]? = some t ∧ P t = true
  | [], r, h => by simp at h
  | s :: l, r, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · rename_i yes
      cases r with
      | zero => exact ⟨s, rfl, yes⟩
      | succ r =>
        obtain ⟨t, at_, ok⟩ := taken_while l r (by simpa using h)
        exact ⟨t, by simpa using at_, ok⟩
    · simp at h

/-- The first of the proof steps that stand directly before an index. -/
private theorem passed_back {e : Nat} (le : e ≤ ss.length)
    (some_ : 0 < ((ss.take e).reverse.takeWhile (·.stmt.prod == "invariant_stmt")).length) :
    ∃ t, ss[e - ((ss.take e).reverse.takeWhile (·.stmt.prod == "invariant_stmt")).length]? = some t ∧
      t.stmt.prod = "invariant_stmt" := by
  generalize size : ((ss.take e).reverse.takeWhile (·.stmt.prod == "invariant_stmt")).length = r at some_ ⊢
  obtain ⟨t, at_, ok⟩ := taken_while (P := (·.stmt.prod == "invariant_stmt")) (ss.take e).reverse (r - 1)
    (by rw [size]; omega)
  have whole : (ss.take e).length = e := by rw [List.length_take]; omega
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  rw [List.length_reverse, whole] at inside
  rw [List.getElem?_reverse (by rw [whole]; exact inside), whole, List.getElem?_take_of_lt (by omega),
    show e - 1 - (r - 1) = e - r by omega] at at_
  exact ⟨t, at_, by simpa using ok⟩

private theorem key_bound {key : Option Nat} {c : SPos} {s : Nat} (joined : s ∈ joinsAt body c ss key) :
    key.getD ss.length ≤ ss.length := by
  obtain ⟨_, x, _, _, _, is⟩ := mem_joinsAt joined
  cases key with
  | none => exact Nat.le_refl _
  | some m =>
    cases site : joinSiteOf body c ss s x with
    | blockEnd =>
      rw [site] at is
      cases is
    | before j =>
      rw [site] at is
      obtain ⟨le, ⟨t, at_, _⟩, _⟩ := first_found (show firstRunnable (ss.drop j) j = some m from is)
      rw [dropped le] at at_
      exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp at_).1

/-- What control reaches once the calls joined at a site are is no later
statement of a run: such a one has no join before it. -/
theorem near_joined {key : Option Nat} {s ph : Nat} {a : Arrival} {t : Tree} (at' : stmtAt body pos = some t)
    (block : blockAt body pos.dropLast = some ss) (joined : s ∈ joinsAt body pos.dropLast ss key)
    (h : joinTarget body pos.dropLast ss key = some a) : Near body (pos, ph) a.1 := by
  intro _ b n count C k lt inner
  obtain ⟨whole, even⟩ := snoc_of_statement at'
  have len := congrArg List.length whole
  simp only [List.length_append, List.length_singleton] at len
  have h : resumeCore body (pos.dropLast.length * 2 + 8) false pos.dropLast
      (key.getD ss.length - ((ss.take (key.getD ss.length)).reverse.takeWhile
        (·.stmt.prod == "invariant_stmt")).length) = some a := h
  rcases walk_enters C lt even h inner with left | ⟨at_, enters⟩
  · refine .inl ⟨left.trans (List.dropLast_prefix pos), fun same => ?_⟩
    have le := left.length_le
    rw [show b ++ [n + k] = pos from same] at le
    omega
  · refine .inr ⟨at_, ?_⟩
    rcases enters with zero | ⟨same, index⟩ | ⟨j, eq, before⟩
    · exact .inl zero
    · cases k with
      | zero => exact .inl rfl
      | succ k =>
        exfalso
        subst same
        have quiet := C.quiet lt block
        have runs := C.runs lt
        obtain ⟨u, stands, run⟩ := runs
        rw [stmtAt_snoc _ body _ C.even, block, Option.bind_some, ← index] at stands
        by_cases some_ : ((ss.take (key.getD ss.length)).reverse.takeWhile
            (·.stmt.prod == "invariant_stmt")).length = 0
        · rw [some_, Nat.sub_zero] at stands index
          cases key with
          | none =>
            rw [Option.getD_none] at stands
            exact absurd (List.getElem?_eq_some_iff.mp stands).1 (Nat.lt_irrefl _)
          | some m =>
            rw [Option.getD_some] at index
            rw [index, quiet] at joined
            cases joined
        · obtain ⟨v, at_, proof⟩ := passed_back (key_bound joined) (Nat.pos_of_ne_zero some_)
          rw [stands] at at_
          cases at_
          exact run proof
    · exact .inr ⟨j, eq, before.trans (List.dropLast_prefix pos)⟩

/-! ## The body of a counted loop -/

/-- Control at `q` stands in the body of a counted loop only from inside it, or
by the test of the loop's header, whose edge into the body may have a phase of
its own (`leavePhase`). -/
def Around (body : List Tree) (p q : SPos × Nat) : Prop :=
  ∀ l, prodAt body l = some "for_stmt" →
    (l ++ [0] <+: q.1 → l ++ [0] <+: p.1 ∨ (p.1 = l ∧ (p.2 = 2 ∨ p.2 = leavePhase 0))) ∧
      (q.1 = l → q.2 = leavePhase 0 → p.1 = l ∧ (p.2 = 2 ∨ p.2 = leavePhase 0))

theorem loop_odd {l : SPos} (loop : prodAt body l = some "for_stmt") : l.length % 2 = 1 := by
  unfold prodAt at loop
  cases eq : stmtAt body l with
  | none => simp [eq] at loop
  | some s => exact stmtAt_length l body s eq

theorem under_snoc {l c : SPos} {j : Nat} (loop : prodAt body l = some "for_stmt") (even : c.length % 2 = 0)
    (under : l ++ [0] <+: c ++ [j]) : l ++ [0] <+: c := by
  have odd := loop_odd loop
  rcases List.prefix_concat_iff.mp under with same | low
  · have eq := congrArg List.length same
    simp only [List.length_append, List.length_singleton] at eq
    omega
  · exact low

/-- A walk arrives in the body of a counted loop only from inside it, and at no
phase that takes an edge of a test. -/
theorem walk_around {l : SPos} (loop : prodAt body l = some "for_stmt") :
    ∀ {fuel : Nat} {here : Bool} {c : SPos} {i : Nat} {a : Arrival}, c.length % 2 = 0 →
      resumeCore body fuel here c i = some a → (l ++ [0] <+: a.1.1 → l ++ [0] <+: c) ∧ a.1.2 ≠ leavePhase 0
  | 0, _, _, _, _, _, h => by cases h
  | fuel + 1, here, c, i, a, even, h => by
    cases block : blockAt body c with
    | none =>
      rw [resumeCore] at h
      simp [block] at h
    | some ss =>
      have own : ∀ {ph : Nat}, a.1 = (c.dropLast, ph) → ph ≠ leavePhase 0 →
          (l ++ [0] <+: a.1.1 → l ++ [0] <+: c) ∧ a.1.2 ≠ leavePhase 0 := by
        intro ph eq ne
        rw [eq]
        exact ⟨fun under => List.IsPrefix.trans under (List.dropLast_prefix c), ne⟩
      rcases resume_cases block h with ⟨s, _, eq⟩ | ⟨j, _, eq, _⟩ | ⟨_, m, split, climb⟩
      · rw [eq]
        exact ⟨under_snoc loop even, show (5 : Nat) ≠ leavePhase 0 by decide⟩
      · rw [eq]
        exact ⟨under_snoc loop even, show (0 : Nat) ≠ leavePhase 0 by decide⟩
      · rcases climb with ⟨_, eq⟩ | ⟨_, _, r, inner, eq⟩ | ⟨_, eq⟩ | ⟨_, eq⟩ | ⟨_, r, inner, eq⟩
        · exact own eq (by decide)
        · rw [← eq]
          exact walk_around loop even inner
        · exact own eq (by decide)
        · exact own eq (by decide)
        · have len := congrArg List.length split
          simp only [List.length_append, List.length_singleton] at len
          have up := walk_around loop (by simp only [List.length_dropLast]; omega) inner
          rw [← eq]
          exact ⟨fun under => (up.1 under).trans ((List.dropLast_prefix _).trans (List.dropLast_prefix c)), up.2⟩

theorem around_walk {c : SPos} {fuel i ph : Nat} {here : Bool} {a : Arrival} (even : c.length % 2 = 0)
    (h : resumeCore body fuel here c i = some a) (under : c <+: pos) : Around body (pos, ph) a.1 := by
  intro l loop
  obtain ⟨inner, phase⟩ := walk_around loop even h
  exact ⟨fun low => .inl ((inner low).trans under), fun _ eq => absurd eq phase⟩

theorem around_following {q : SPos} {ph : Nat} {a : Arrival} {s : Tree} (at' : stmtAt body q = some s)
    (under : q <+: pos) (h : followingWith body q = some a) : Around body (pos, ph) a.1 :=
  around_walk (snoc_of_statement at').2 h ((List.dropLast_prefix q).trans under)

theorem around_entering {q : SPos} {k ph : Nat} {a : Arrival} {s : Tree} (at' : stmtAt body q = some s)
    (under : q <+: pos)
    (test : prodAt body q = some "for_stmt" → pos = q ∧ (ph = 2 ∨ ph = leavePhase 0))
    (h : enterWith body q k = some a) : Around body (pos, ph) a.1 := by
  intro l loop
  have odd := stmtAt_length _ _ _ at'
  obtain ⟨inner, phase⟩ := walk_around loop (c := q ++ [k])
    (by simp only [List.length_append, List.length_singleton]; omega) h
  refine ⟨fun low => ?_, fun _ eq => absurd eq phase⟩
  rcases List.prefix_concat_iff.mp (inner low) with same | low
  · obtain ⟨rfl, _⟩ := List.append_inj' same rfl
    obtain ⟨here, phases⟩ := test loop
    exact .inr ⟨here, phases⟩
  · exact .inl (low.trans under)

theorem around_loop {q : SPos} {ph ph' : Nat} (under : q <+: pos)
    (h : prodAt body q = some "for_stmt" → ph' = leavePhase 0 → pos = q ∧ (ph = 2 ∨ ph = leavePhase 0)) :
    Around body (pos, ph) (q, ph') := by
  intro l loop
  refine ⟨fun low => .inl (List.IsPrefix.trans low under), fun same phase => ?_⟩
  have same : q = l := same
  subst same
  exact h loop phase

theorem around_same {p : SPos × Nat} : Around body p p := by
  intro l _
  exact ⟨.inl, fun same phase => ⟨same, .inr phase⟩⟩

theorem around_join {j ph ph' : Nat} (even : pos.dropLast.length % 2 = 0) (ne : ph' ≠ leavePhase 0) :
    Around body (pos, ph) (pos.dropLast ++ [j], ph') := by
  intro l loop
  exact ⟨fun low => .inl ((under_snoc loop even low).trans (List.dropLast_prefix pos)), fun _ eq => absurd eq ne⟩

theorem for_blocks {s : Tree} (is : s.prod = "for_stmt") : (blocksOf s).length = 1 := by
  have same : s.stmt = s := by
    unfold Tree.stmt
    split
    · exact absurd is (show ("stmt" : String) ≠ "for_stmt" by decide)
    · rfl
  simp [blocksOf, valueForm?, formBlocks, same, is]

end Kernel.RunChains
