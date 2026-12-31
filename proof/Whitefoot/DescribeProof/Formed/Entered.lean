module

public import Whitefoot.DescribeProof.Formed.Later
public import Whitefoot.DescribeProof.Formed.Targets

/-!
# How control gets past a statement

A statement that has no block is left on ways that go on after it in its
block, and there is no other way there: an edge that arrives past it (`Beyond`)
starts at the statement or past it already (`Enters`). Past the statement at
index `i` of the block `b` are the points at and inside the later statements
of the block, the statement's own later phases, and the points that make and
complete the joins of a site after it: a starting call's join has the starting
statement's position, which may be before the statement or be its own.

No edge gets inside a statement but from the statement or from inside it: its
later phases and its blocks are reached through it (`Inside`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

/-- A statement that runs and has no block is at index `i` of the block at
`b`. -/
structure Blockless (body : List Tree) (b : SPos) (i : Nat) : Prop where
  even : b.length % 2 = 0
  stmt : ∃ s, stmtAt body (b ++ [i]) = some s ∧ s.stmt.prod ≠ "invariant_stmt" ∧ blocksOf s = []

/-- The starting call bound at index `k` of the block at `b` is joined at the
site whose index is `n`, the block's length at its end. -/
def JoinIndex (body : List Tree) (b : SPos) (k n : Nat) : Prop :=
  ∃ ss key, blockAt body b = some ss ∧ k ∈ joinsAt body b ss key ∧ key.getD ss.length = n

/-- The position is at or inside a statement after index `i` of the block at
`b`. -/
def Following (b : SPos) (i : Nat) (pos : SPos) : Prop :=
  ∃ k c, pos = b ++ k :: c ∧ i < k

/-- The point `(pos, phase)` is past the start that the statement at index `i`
of the block at `b` makes at its phase `made`. -/
def Beyond (body : List Tree) (b : SPos) (i made : Nat) (pos : SPos) (phase : Nat) : Prop :=
  Following b i pos ∨ ∃ k, pos = b ++ [k] ∧
    ((k = i ∧ phase ≠ 0 ∧ phase ≠ made) ∨ ((phase = 5 ∨ phase = 6) ∧ ∀ n, JoinIndex body b k n → i < n))

/-- The point `(pos, phase)` is inside the statement at `q`, or at a phase of
it other than its first and the one that makes its join. -/
def Inside (q : SPos) (pos : SPos) (phase : Nat) : Prop :=
  q <+: pos ∧ (pos = q → phase ≠ 0 ∧ phase ≠ 5)

/-- An edge from `(pos, phase)` to `(pos', phase')` gets past no statement
without a block that it does not start at, and inside no statement that it does
not start at or in. -/
structure Enters (body : List Tree) (pos : SPos) (phase : Nat) (pos' : SPos) (phase' : Nat) : Prop where
  past : ∀ b i made, Blockless body b i → Beyond body b i made pos' phase' →
    pos = b ++ [i] ∨ Beyond body b i made pos phase
  inside : ∀ q : SPos, q.length % 2 = 1 → Inside q pos' phase' → q <+: pos

/-- A walk that arrives inside a statement resumed in a block of it. -/
theorem resume_in {body : List Tree} {q : SPos} : ∀ (fuel : Nat) (here : Bool) (c : SPos) (j : Nat) (a : Arrival),
    resumeCore body fuel here c j = some a → Inside q a.1.1 a.1.2 → q <+: c := by
  intro fuel
  induction fuel with
  | zero => intro here c j a h; simp [resumeCore] at h
  | succ fuel ih =>
    intro here c j a h within
    cases block : blockAt body c with
    | none =>
      rw [resumeCore] at h
      simp [block] at h
    | some ss =>
      rcases resume_step block h with ⟨m, at1, first⟩ | ⟨_, _, _, rest⟩
      · obtain ⟨under, own⟩ := within
        rw [at1] at under own
        rcases List.prefix_concat_iff.1 under with same | under
        · obtain ⟨zero, five⟩ := own same.symm
          rcases first with e | e
          · exact absurd e zero
          · exact absurd e five
        · exact under
      · have out : ∀ ph, a.1 = (c.dropLast, ph) → q <+: c := by
          intro ph at1
          have under := within.1
          rw [at1] at under
          exact under.trans (List.dropLast_prefix c)
        rcases rest with ⟨_, at1⟩ | ⟨_, _, r, inner, eq⟩ | ⟨_, at1⟩ | ⟨_, at1⟩ | ⟨_, r, inner, eq⟩
        · exact out _ at1
        · exact ih _ _ _ _ inner (by rw [eq]; exact within)
        · exact out _ at1
        · exact out _ at1
        · exact (ih _ _ _ _ inner (by rw [eq]; exact within)).trans
            ((List.dropLast_prefix _).trans (List.dropLast_prefix _))

theorem Blockless.no_block {body : List Tree} {b : SPos} {i k : Nat} {ss : List Tree} (h : Blockless body b i)
    (block : blockAt body ((b ++ [i]) ++ [k]) = some ss) : False := by
  obtain ⟨s, at', _, none'⟩ := h.stmt
  rw [blockAt_snoc, at'] at block
  simp [none'] at block

theorem Following.extend {b pos rest : SPos} {i : Nat} (h : Following b i pos) : Following b i (pos ++ rest) := by
  obtain ⟨k, c, eq, lt⟩ := h
  exact ⟨k, c ++ rest, by rw [eq]; simp, lt⟩

theorem joinIndex_after {body : List Tree} {b : SPos} {k n : Nat} (h : JoinIndex body b k n) : k < n := by
  obtain ⟨ss, key, block, mem, rfl⟩ := h
  obtain ⟨t, x, ck, at', _, site⟩ := mem_joinsAt mem
  cases key with
  | none => exact (List.getElem?_eq_some_iff.1 at').1
  | some m => exact siteKey_after site

theorem joinIndex_same {body : List Tree} {b : SPos} {k n n' : Nat} (h : JoinIndex body b k n)
    (h' : JoinIndex body b k n') : n = n' := by
  obtain ⟨ss, key, block, mem, rfl⟩ := h
  obtain ⟨ss', key', block', mem', rfl⟩ := h'
  rw [block] at block'
  cases block'
  rw [joinsAt_key mem mem']

/-- A position is its block's extended by its index. -/
theorem last_split {q : SPos} (ne : q ≠ []) : q = q.dropLast ++ [q.getLast?.getD 0] := by
  rw [List.getLast?_eq_some_getLast ne, Option.getD_some]
  exact (List.dropLast_concat_getLast ne).symm

/-- A walk from before a statement that runs arrives at the first such
statement, or at a join that is due there. -/
theorem resume_first {body : List Tree} {fuel : Nat} {here : Bool} {b : SPos} {j m : Nat} {a : Arrival}
    {ss : List Tree} (block : blockAt body b = some ss) (first : firstRunnable (ss.drop j) j = some m)
    (h : resumeCore body fuel here b j = some a) :
    a.1 = (b ++ [m], 0) ∨ ∃ s, a.1 = (b ++ [s], 5) ∧ s ∈ joinsAt body b ss (some m) := by
  cases fuel with
  | zero => simp [resumeCore] at h
  | succ fuel =>
    rw [resumeCore] at h
    simp only [block] at h
    simp only [first] at h
    split at h
    · split at h
      · rename_i s rest joins
        cases h
        exact .inr ⟨s, rfl, by rw [joins]; exact List.mem_cons_self⟩
      · cases h
        exact .inl rfl
    · cases h
      exact .inl rfl

/-- Past the statement at `q` is past the statement at index `i`, or `q` is
that statement. -/
theorem past_following {q b : SPos} {i n : Nat} (back : q = q.dropLast ++ [n])
    (h : (q.dropLast = b ∧ i < n + 1) ∨ Following b i q.dropLast) : q = b ++ [i] ∨ Following b i q := by
  rcases h with ⟨same, lt⟩ | after
  · rw [same] at back
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with lt | e
    · exact .inr ⟨n, [], back, lt⟩
    · exact .inl (by rw [back, e])
  · exact .inr (by rw [back]; exact after.extend)

/-- A walk that arrives past a statement without a block resumed after it in
its block, or inside a later statement of the block. -/
theorem resume_beyond {body : List Tree} {b : SPos} {i made : Nat} (less : Blockless body b i) :
    ∀ (fuel : Nat) (here : Bool) (c : SPos) (j : Nat) (a : Arrival), c.length % 2 = 0 →
      resumeCore body fuel here c j = some a → Beyond body b i made a.1.1 a.1.2 →
        (c = b ∧ i < j) ∨ Following b i c := by
  intro fuel
  induction fuel with
  | zero => intro here c j a _ h; simp [resumeCore] at h
  | succ fuel ih =>
    intro here c j a even h beyond
    cases block : blockAt body c with
    | none =>
      rw [resumeCore] at h
      simp [block] at h
    | some ss =>
      by_cases own : c = b
      · by_cases lt : i < j
        · exact .inl ⟨own, lt⟩
        · exfalso
          rw [← own] at less beyond
          obtain ⟨s, at1, runs, _⟩ := less.stmt
          rw [stmtAt_snoc _ _ _ even, block] at at1
          have at2 : ss[i]? = some s := by simpa using at1
          obtain ⟨m, first, le⟩ := first_before (ss.drop j) j (i - j) s
            (by rw [List.getElem?_drop, show j + (i - j) = i by omega]; exact at2) runs
          rcases resume_first block first h with at3 | ⟨s', at3, mem⟩
          · have here : Beyond body c i made (c ++ [m]) 0 := by rw [at3] at beyond; exact beyond
            rcases here with ⟨k, r, eq, lt'⟩ | ⟨k, eq, ⟨_, ne, _⟩ | ⟨ph, _⟩⟩
            · cases List.append_cancel_left eq
              omega
            · exact ne rfl
            · omega
          · have here : Beyond body c i made (c ++ [s']) 5 := by rw [at3] at beyond; exact beyond
            have index : JoinIndex body c s' m := ⟨ss, some m, block, mem, rfl⟩
            have low := joinIndex_after index
            rcases here with ⟨k, r, eq, lt'⟩ | ⟨k, eq, ⟨same, _⟩ | ⟨_, all⟩⟩
            · cases List.append_cancel_left eq
              omega
            · cases List.append_cancel_left eq
              omega
            · cases List.append_cancel_left eq
              have := all m index
              omega
      · refine .inr ?_
        rcases resume_step block h with ⟨m, at3, _⟩ | ⟨_, k, split, rest⟩
        · rcases beyond with ⟨k, r, eq, lt⟩ | ⟨k, eq, _⟩
          · rw [at3] at eq
            rcases List.eq_nil_or_concat r with rfl | ⟨r', l, rfl⟩
            · exact absurd (List.append_inj_left' eq rfl) own
            · have eq' : c ++ [m] = (b ++ k :: r') ++ [l] := by rw [eq]; simp
              exact ⟨k, r', List.append_inj_left' eq' rfl, lt⟩
          · rw [at3] at eq
            exact absurd (List.append_inj_left' eq rfl) own
        · have climb : (c.dropLast = b ++ [i] ∨ Following b i c.dropLast) → Following b i c := by
            rintro (eq | after)
            · exfalso
              rw [split, eq] at block
              exact less.no_block block
            · rw [split]
              exact after.extend
          have out : ∀ ph, a.1 = (c.dropLast, ph) → ph ≠ 5 → ph ≠ 6 → Following b i c := by
            intro ph at3 five six
            have here : Beyond body b i made c.dropLast ph := by rw [at3] at beyond; exact beyond
            refine climb ?_
            rcases here with after | ⟨k', eq, ⟨rfl, _⟩ | ⟨ph', _⟩⟩
            · exact .inr after
            · exact .inl eq
            · omega
          rcases rest with ⟨_, at3⟩ | ⟨_, _, r, inner, eq⟩ | ⟨_, at3⟩ | ⟨_, at3⟩ | ⟨prod, r, inner, eq⟩
          · exact out 1 at3 (by decide) (by decide)
          · rcases ih true c 0 r even inner (by rw [eq]; exact beyond) with ⟨_, lt⟩ | after
            · exact absurd lt (Nat.not_lt_zero _)
            · exact after
          · exact out 3 at3 (by decide) (by decide)
          · exact out 7 at3 (by decide) (by decide)
          · have ne : c.dropLast ≠ [] := by
              intro e
              rw [e] at prod
              simp [prodAt, stmtAt] at prod
            refine climb (past_following (last_split ne) (ih true _ _ r ?_ inner (by rw [eq]; exact beyond)))
            simp only [List.length_dropLast]
            omega

/-! ## The ways an edge goes -/

variable {body : List Tree}

theorem following_beyond {b q : SPos} {i made : Nat} {a : Arrival} (less : Blockless body b i)
    (odd : q.length % 2 = 1) (h : followingWith body q = some a) (beyond : Beyond body b i made a.1.1 a.1.2) :
    q = b ++ [i] ∨ Following b i q := by
  have ne : q ≠ [] := by intro e; simp [e] at odd
  refine past_following (last_split ne) (resume_beyond less _ _ _ _ a ?_ h beyond)
  rw [List.length_dropLast]
  omega

theorem enter_beyond {b q : SPos} {i made k : Nat} {a : Arrival} (less : Blockless body b i)
    (odd : q.length % 2 = 1) (h : enterWith body q k = some a) (beyond : Beyond body b i made a.1.1 a.1.2) :
    Following b i q := by
  have even : (q ++ [k]).length % 2 = 0 := by
    rw [List.length_append, List.length_singleton]
    omega
  rcases resume_beyond less _ _ _ _ a even h beyond with ⟨_, lt⟩ | ⟨k', r, eq, lt⟩
  · exact absurd lt (Nat.not_lt_zero _)
  · rcases List.eq_nil_or_concat r with rfl | ⟨r', l, rfl⟩
    · have len := congrArg List.length eq
      simp only [List.length_append, List.length_singleton] at len
      have := less.even
      omega
    · have eq' : q ++ [k] = (b ++ k' :: r') ++ [l] := by rw [eq]; simp
      exact ⟨k', r', List.append_inj_left' eq' rfl, lt⟩

/-- What is inside a statement, or is it, is past what the statement is
past. -/
theorem inside_beyond {pos q b : SPos} {i made phase : Nat} (less : Blockless body b i) (run : Runnable body pos)
    (under : q <+: pos) (odd : q.length % 2 = 1) (h : q = b ++ [i] ∨ Following b i q) :
    pos = b ++ [i] ∨ Beyond body b i made pos phase := by
  obtain ⟨rest, rfl⟩ := under
  rcases h with rfl | after
  · cases rest with
    | nil => exact .inl (List.append_nil _)
    | cons k rest =>
      obtain ⟨s, at1, _⟩ := run
      obtain ⟨ss, block⟩ := under_block (b ++ [i]) body k rest s odd at1
      exact (less.no_block block).elim
  · exact .inr (.inl after.extend)

theorem enters_following {pos q : SPos} {phase : Nat} {a : Arrival} (run : Runnable body pos) (under : q <+: pos)
    (odd : q.length % 2 = 1) (h : followingWith body q = some a) : Enters body pos phase a.1.1 a.1.2 :=
  ⟨fun _ _ _ less beyond => inside_beyond less run under odd (following_beyond less odd h beyond),
    fun _ _ within => (resume_in _ _ _ _ _ h within).trans ((List.dropLast_prefix q).trans under)⟩

theorem enters_entering {pos q : SPos} {phase k : Nat} {a : Arrival} (run : Runnable body pos) (under : q <+: pos)
    (odd : q.length % 2 = 1) (h : enterWith body q k = some a) : Enters body pos phase a.1.1 a.1.2 := by
  refine ⟨fun _ _ _ less beyond => inside_beyond less run under odd (.inr (enter_beyond less odd h beyond)),
    fun q' odd' within => ?_⟩
  rcases List.prefix_concat_iff.1 (resume_in _ _ _ _ _ h within) with same | inner
  · rw [same, List.length_append, List.length_singleton] at odd'
    omega
  · exact inner.trans under

/-- To a phase that joins nothing of a statement the point is at or
inside. -/
theorem enters_phase {pos q : SPos} {phase p : Nat} (run : Runnable body pos) (under : q <+: pos)
    (odd : q.length % 2 = 1) (five : p ≠ 5) (six : p ≠ 6) : Enters body pos phase q p := by
  refine ⟨?_, fun _ _ within => within.1.trans under⟩
  intro b i made less beyond
  refine inside_beyond less run under odd ?_
  rcases beyond with after | ⟨k, eq, ⟨rfl, _⟩ | ⟨ph, _⟩⟩
  · exact .inr after
  · exact .inl eq
  · omega

theorem enters_own {pos : SPos} {phase p : Nat} (five : p ≠ 5) (six : p ≠ 6) : Enters body pos phase pos p := by
  refine ⟨?_, fun _ _ within => within.1⟩
  intro b i made _ beyond
  rcases beyond with after | ⟨k, eq, ⟨rfl, _⟩ | ⟨ph, _⟩⟩
  · exact .inr (.inl after)
  · exact .inl eq
  · omega

theorem enters_six {pos : SPos} : Enters body pos 5 pos 6 := by
  refine ⟨?_, fun _ _ within => within.1⟩
  intro b i made _ beyond
  rcases beyond with after | ⟨k, eq, ⟨rfl, _⟩ | ⟨_, all⟩⟩
  · exact .inr (.inl after)
  · exact .inl eq
  · exact .inr (.inr ⟨k, eq, .inr ⟨.inl rfl, all⟩⟩)

/-- What the first phase is past, every phase is. -/
theorem Enters.moved {pos pos' : SPos} {phase phase' : Nat} (h : Enters body pos 0 pos' phase') :
    Enters body pos phase pos' phase' := by
  refine ⟨?_, h.inside⟩
  intro b i made less beyond
  rcases h.past b i made less beyond with eq | after | ⟨k, eq, ⟨rfl, zero, _⟩ | ⟨ph, _⟩⟩
  · exact .inl eq
  · exact .inr (.inl after)
  · exact absurd rfl zero
  · omega

/-- From one join of a site to another of it. -/
theorem enters_chain {c : SPos} {i0 j : Nat} {ss : List Tree} {key : Option Nat} (block : blockAt body c = some ss)
    (from' : i0 ∈ joinsAt body c ss key) (to' : j ∈ joinsAt body c ss key) :
    Enters body (c ++ [i0]) 5 (c ++ [j]) 5 := by
  refine ⟨?_, fun q _ within => ?_⟩
  case refine_2 =>
    rcases List.prefix_concat_iff.1 within.1 with same | under
    · exact absurd rfl (within.2 same.symm).2
    · exact under.trans (List.prefix_append _ _)
  intro b i made _ beyond
  have source : JoinIndex body c i0 (key.getD ss.length) := ⟨ss, key, block, from', rfl⟩
  have target : JoinIndex body c j (key.getD ss.length) := ⟨ss, key, block, to', rfl⟩
  have low := joinIndex_after target
  have settle : c = b → i < key.getD ss.length → c ++ [i0] = b ++ [i] ∨ Beyond body b i made (c ++ [i0]) 5 := by
    rintro rfl lt
    exact .inr (.inr ⟨i0, rfl, .inr ⟨.inl rfl, fun n index => joinIndex_same source index ▸ lt⟩⟩)
  rcases beyond with ⟨k, r, eq, lt⟩ | ⟨k, eq, which⟩
  · rcases List.eq_nil_or_concat r with rfl | ⟨r', l, rfl⟩
    · have same := List.append_inj_left' eq rfl
      subst same
      cases List.append_cancel_left eq
      exact settle rfl (by omega)
    · have eq' : c ++ [j] = (b ++ k :: r') ++ [l] := by rw [eq]; simp
      have after : Following b i c := ⟨k, r', List.append_inj_left' eq' rfl, lt⟩
      exact .inr (.inl after.extend)
  · have same := List.append_inj_left' eq rfl
    subst same
    cases List.append_cancel_left eq
    rcases which with ⟨rfl, _⟩ | ⟨_, all⟩
    · exact settle rfl low
    · exact settle rfl (all _ target)

/-- From a site's last join to where control goes on. -/
theorem enters_joined {c : SPos} {i0 : Nat} {ss : List Tree} {key : Option Nat} {a : Arrival}
    (even : c.length % 2 = 0) (only : ∀ n, JoinIndex body c i0 n → n = key.getD ss.length)
    (h : joinTarget body c ss key = some a) : Enters body (c ++ [i0]) 6 a.1.1 a.1.2 := by
  unfold joinTarget at h
  dsimp only at h
  refine ⟨?_, fun _ _ within => (resume_in _ _ _ _ _ h within).trans (List.prefix_append _ _)⟩
  intro b i made less beyond
  rcases resume_beyond less _ _ _ _ a even h beyond with ⟨same, lt⟩ | after
  · subst same
    refine .inr (.inr ⟨i0, rfl, .inr ⟨.inr rfl, fun n index => ?_⟩⟩)
    rw [only n index]
    exact Nat.lt_of_lt_of_le lt (Nat.sub_le _ _)
  · exact .inr (.inl after.extend)

end Kernel.DescribeProof.Formed
