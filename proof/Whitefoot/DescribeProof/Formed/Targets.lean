module

public import Whitefoot.DescribeProof.Formed.Arrivals

/-!
# Which way a walk goes

An edge of a test arrives inside its own block, at its own phase of the
statement, or, on the one edge the statement has no block for, past the
statement (`Onto`). Going on past a statement arrives at no point inside it
nor at one of its own later phases (`Past`). So the ways out of one statement
arrive at different points.
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

/-- The point `(pos, phase)` is not inside the statement at `q`, and at `q`
itself only where the statement starts again. -/
def Past (q : SPos) (pos : SPos) (phase : Nat) : Prop :=
  pos.length ≤ q.length ∧ (pos = q → phase = 0 ∨ phase = 5)

/-- The point `(pos, phase)` is one that edge `k` of the test at `q`, a
statement with `n` blocks, may arrive at. -/
def Onto (q : SPos) (n k : Nat) (pos : SPos) (phase : Nat) : Prop :=
  inBlock (q ++ [k]) pos = true ∨ (pos = q ∧ phase = leavePhase k) ∨ (k = n ∧ Past q pos phase)

/-- The point `(pos, phase)` is a later phase of the statement at `q`. -/
def LaterPhase (q : SPos) (pos : SPos) (phase : Nat) : Prop :=
  pos = q ∧ phase ≠ 0 ∧ phase ≠ 5

theorem inside_block {q pos : SPos} {k : Nat} (h : inBlock (q ++ [k]) pos = true) :
    q.length + 1 < pos.length ∧ pos.take (q.length + 1) = q ++ [k] := by
  unfold inBlock at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.length_append, List.length_singleton] at h
  exact h

/-- Different edges of a test arrive at different points. -/
theorem onto_same {q pos : SPos} {n k k' phase : Nat} (h : Onto q n k pos phase) (h' : Onto q n k' pos phase) :
    k = k' := by
  rcases h with h | ⟨at1, h⟩ | ⟨h, past⟩
  · obtain ⟨long, cut⟩ := inside_block h
    rcases h' with h' | ⟨at2, _⟩ | ⟨_, past'⟩
    · have same := cut.symm.trans (inside_block h').2
      exact (List.cons.inj (List.append_cancel_left same)).1
    · rw [at2] at long
      omega
    · have := past'.1
      omega
  · rcases h' with h' | ⟨_, h'⟩ | ⟨_, past'⟩
    · have long := (inside_block h').1
      rw [at1] at long
      omega
    · unfold leavePhase at h h'
      omega
    · have := past'.2 at1
      unfold leavePhase at h
      omega
  · rcases h' with h' | ⟨at2, h'⟩ | ⟨h', _⟩
    · have long := (inside_block h').1
      have := past.1
      omega
    · have := past.2 at2
      unfold leavePhase at h'
      omega
    · exact h.trans h'.symm

theorem past_later {q pos : SPos} {phase : Nat} (h : Past q pos phase) (h' : LaterPhase q pos phase) : False := by
  rcases h.2 h'.1 with e | e
  · exact h'.2.1 e
  · exact h'.2.2 e

/-- One level of a walk: it arrives at the join point of a starting call of the
block, at the first statement to run, or, past the last one, goes where the
statement the block belongs to says. -/
theorem resume_cases {body : List Tree} {fuel : Nat} {here : Bool} {b : SPos} {i : Nat} {a : Arrival}
    {ss : List Tree} (block : blockAt body b = some ss) (h : resumeCore body (fuel + 1) here b i = some a) :
    (∃ s ∈ joinsAt body b ss (firstRunnable (ss.drop i) i), a.1 = (b ++ [s], 5)) ∨
      (∃ j, firstRunnable (ss.drop i) i = some j ∧ a.1 = (b ++ [j], 0) ∧
        (here = true → joinsAt body b ss (some j) = [])) ∨
      (firstRunnable (ss.drop i) i = none ∧ ∃ k, b = b.dropLast ++ [k] ∧
        ((prodAt body b.dropLast = some "loop_stmt" ∧ a.1 = (b.dropLast, 1)) ∨
          (prodAt body b.dropLast = some "loop_stmt" ∧ firstRunnable ss 0 ≠ none ∧
            ∃ r, resumeCore body fuel true b 0 = some r ∧ r.1 = a.1) ∨
          (prodAt body b.dropLast = some "for_stmt" ∧ a.1 = (b.dropLast, 3)) ∨
          (prodAt body b.dropLast = some "atomic_stmt" ∧ a.1 = (b.dropLast, 7)) ∨
          ((prodAt body b.dropLast = some "if_stmt" ∨ prodAt body b.dropLast = some "match_stmt") ∧
            ∃ r, resumeCore body fuel true b.dropLast.dropLast (b.dropLast.getLast?.getD 0 + 1) = some r ∧
              r.1 = a.1))) := by
  have joined : ∀ (k : Option Nat) (hd : List Passed) (r : Option Arrival),
      (if here = true then
        match joinsAt body b ss k with
        | s :: _ => some ((b ++ [s], 5), hd)
        | [] => r
      else r) = some a → (∃ s ∈ joinsAt body b ss k, a.1 = (b ++ [s], 5)) ∨
        r = some a ∧ (here = true → joinsAt body b ss k = []) := by
    intro k hd r h
    split at h
    · split at h
      · rename_i s _ joins
        cases h
        exact .inl ⟨s, by rw [joins]; exact List.mem_cons_self, rfl⟩
      · rename_i joins
        exact .inr ⟨h, fun _ => joins⟩
    · rename_i no
      exact .inr ⟨h, fun yes => absurd yes no⟩
  rw [resumeCore] at h
  simp only [block] at h
  cases key : firstRunnable (ss.drop i) i with
  | some j =>
    simp only [key] at h
    rcases joined (some j) _ _ h with h | ⟨h, quiet⟩
    · exact .inl h
    · cases h
      exact .inr (.inl ⟨j, rfl, rfl, quiet⟩)
  | none =>
    simp only [key] at h
    rcases joined none _ _ h with h | ⟨h, _⟩
    · exact .inl h
    · refine .inr (.inr ⟨rfl, ?_⟩)
      cases last : b.getLast? with
      | none => simp [last] at h
      | some k =>
        simp only [last] at h
        have split : b = b.dropLast ++ [k] := by
          have ne : b ≠ [] := by intro e; simp [e] at last
          have := List.dropLast_concat_getLast ne
          rw [List.getLast?_eq_some_getLast ne, Option.some.injEq] at last
          rw [last] at this
          exact this.symm
        refine ⟨k, split, ?_⟩
        split at h
        · rename_i prod
          split at h
          · rename_i some0
            obtain ⟨⟨t, more⟩, inner, eq⟩ := Option.map_eq_some_iff.1 h
            subst eq
            exact .inr (.inl ⟨prod, fun e => by rw [e] at some0; simp at some0, (t, more), inner, rfl⟩)
          · cases h
            exact .inl ⟨prod, rfl⟩
        · rename_i prod
          cases h
          exact .inr (.inr (.inl ⟨prod, rfl⟩))
        · rename_i prod
          cases h
          exact .inr (.inr (.inr (.inl ⟨prod, rfl⟩)))
        all_goals
          first
          | simp at h; done
          | rename_i prod
            have two : prodAt body b.dropLast = some "if_stmt" ∨ prodAt body b.dropLast = some "match_stmt" := by
              first
              | exact .inl prod
              | exact .inr prod
            obtain ⟨⟨t, more⟩, inner, eq⟩ := Option.map_eq_some_iff.1 h
            subst eq
            exact .inr (.inr (.inr (.inr ⟨two, (t, more), inner, rfl⟩)))

/-- One level of a walk: it arrives at a statement of the block, or, past the
block's last statement to run, goes where the statement the block belongs to
says. -/
theorem resume_step {body : List Tree} {fuel : Nat} {here : Bool} {b : SPos} {i : Nat} {a : Arrival}
    {ss : List Tree} (block : blockAt body b = some ss) (h : resumeCore body (fuel + 1) here b i = some a) :
    (∃ j, a.1.1 = b ++ [j] ∧ (a.1.2 = 0 ∨ a.1.2 = 5)) ∨
      (firstRunnable (ss.drop i) i = none ∧ ∃ k, b = b.dropLast ++ [k] ∧
        ((prodAt body b.dropLast = some "loop_stmt" ∧ a.1 = (b.dropLast, 1)) ∨
          (prodAt body b.dropLast = some "loop_stmt" ∧ firstRunnable ss 0 ≠ none ∧
            ∃ r, resumeCore body fuel true b 0 = some r ∧ r.1 = a.1) ∨
          (prodAt body b.dropLast = some "for_stmt" ∧ a.1 = (b.dropLast, 3)) ∨
          (prodAt body b.dropLast = some "atomic_stmt" ∧ a.1 = (b.dropLast, 7)) ∨
          ((prodAt body b.dropLast = some "if_stmt" ∨ prodAt body b.dropLast = some "match_stmt") ∧
            ∃ r, resumeCore body fuel true b.dropLast.dropLast (b.dropLast.getLast?.getD 0 + 1) = some r ∧
              r.1 = a.1))) := by
  rcases resume_cases block h with ⟨s, _, eq⟩ | ⟨j, _, eq, _⟩ | climb
  · exact .inl ⟨s, by rw [eq], .inr (by rw [eq])⟩
  · exact .inl ⟨j, by rw [eq], .inl (by rw [eq])⟩
  · exact .inr climb

/-- A walk resumed in a block arrives at one of its statements or further
out. -/
theorem resume_short (body : List Tree) : ∀ (fuel : Nat) (here : Bool) (b : SPos) (i : Nat) (a : Arrival),
    resumeCore body fuel here b i = some a →
      a.1.1.length ≤ b.length + 1 ∧ (a.1.1.length = b.length + 1 → a.1.2 = 0 ∨ a.1.2 = 5) := by
  intro fuel
  induction fuel with
  | zero => intro here b i a h; simp [resumeCore] at h
  | succ fuel ih =>
    intro here b i a h
    cases block : blockAt body b with
    | none =>
      rw [resumeCore] at h
      simp [block] at h
    | some ss =>
      rcases resume_step block h with ⟨j, p, ph⟩ | ⟨_, _, same, rest⟩
      · exact ⟨by rw [p]; simp, fun _ => ph⟩
      · have len := congrArg List.length same
        simp only [List.length_append, List.length_singleton] at len
        have out : ∀ ph, a.1 = (b.dropLast, ph) →
            a.1.1.length ≤ b.length + 1 ∧ (a.1.1.length = b.length + 1 → a.1.2 = 0 ∨ a.1.2 = 5) := by
          intro ph at'
          have at1 : a.1.1 = b.dropLast := by rw [at']
          rw [at1]
          exact ⟨by omega, fun e => by omega⟩
        rcases rest with ⟨_, at'⟩ | ⟨_, _, r, inner, eq⟩ | ⟨_, at'⟩ | ⟨_, at'⟩ | ⟨_, r, inner, eq⟩
        · exact out _ at'
        · rw [← eq]; exact ih _ _ _ _ inner
        · exact out _ at'
        · exact out _ at'
        · have short := (ih _ _ _ _ inner).1
          simp only [List.length_dropLast] at short
          rw [← eq]
          exact ⟨by omega, fun e => by omega⟩

/-- A walk resumed inside the block of an atomic statement stays there or
arrives at the statement's end. -/
theorem resume_inside {body : List Tree} {c : SPos} (atomic : prodAt body c = some "atomic_stmt")
    (odd : c.length % 2 = 1) : ∀ (fuel : Nat) (here : Bool) (b : SPos) (i : Nat) (a : Arrival),
    b.length % 2 = 0 → (c ++ [0]) <+: b → resumeCore body fuel here b i = some a →
      ((c ++ [0]) <+: a.1.1 ∧ (c ++ [0]).length < a.1.1.length) ∨ a.1 = (c, 7) := by
  intro fuel
  induction fuel with
  | zero => intro here b i a _ _ h; simp [resumeCore] at h
  | succ fuel ih =>
    intro here b i a even under h
    have le := under.length_le
    cases block : blockAt body b with
    | none =>
      rw [resumeCore] at h
      simp [block] at h
    | some ss =>
      rcases resume_step block h with ⟨j, p, _⟩ | ⟨_, _, _, rest⟩
      · rw [p]
        have one : (b ++ [j]).length = b.length + 1 := by simp
        exact .inl ⟨under.trans (List.prefix_append _ _), by omega⟩
      · by_cases own : c ++ [0] = b
        · have q : b.dropLast = c := by rw [← own, List.dropLast_concat]
          rw [q, atomic] at rest
          rcases rest with ⟨prod, _⟩ | ⟨prod, _⟩ | ⟨prod, _⟩ | ⟨_, at'⟩ | ⟨prod, _⟩
          · simp at prod
          · simp at prod
          · simp at prod
          · exact .inr at'
          · simp at prod
        · have longer : (c ++ [0]).length + 2 ≤ b.length := by
            have ne : (c ++ [0]).length ≠ b.length := fun e => own (under.eq_of_length e)
            rw [List.length_append, List.length_singleton] at le ne ⊢
            omega
          have up : (c ++ [0]) <+: b.dropLast :=
            List.prefix_of_prefix_length_le under (List.dropLast_prefix b) (by
              rw [List.length_dropLast]; omega)
          have out : ∀ ph, a.1 = (b.dropLast, ph) →
              ((c ++ [0]) <+: a.1.1 ∧ (c ++ [0]).length < a.1.1.length) ∨ a.1 = (c, 7) := by
            intro ph at'
            have at1 : a.1.1 = b.dropLast := by rw [at']
            rw [at1]
            exact .inl ⟨up, by rw [List.length_dropLast]; omega⟩
          rcases rest with ⟨_, at'⟩ | ⟨_, _, r, inner, eq⟩ | ⟨_, at'⟩ | ⟨_, at'⟩ | ⟨_, r, inner, eq⟩
          · exact out _ at'
          · rw [← eq]; exact ih _ _ _ _ even under inner
          · exact out _ at'
          · exact out _ at'
          · rw [← eq]
            refine ih _ _ _ _ ?_ ?_ inner
            · simp only [List.length_dropLast]; omega
            · exact List.prefix_of_prefix_length_le up (List.dropLast_prefix _) (by
                simp only [List.length_dropLast]; omega)

/-- A block that holds a statement is there. -/
theorem under_block : ∀ (c : SPos) (body : List Tree) (k : Nat) (rest : SPos) (s : Tree),
    c.length % 2 = 1 → stmtAt body (c ++ k :: rest) = some s → ∃ ss, blockAt body (c ++ [k]) = some ss
  | [], _, _, _, _, odd, _ => by simp at odd
  | [i], body, k, rest, s, _, h => by
    simp only [List.cons_append, List.nil_append, stmtAt] at h
    rw [blockAt_snoc]
    cases at' : body[i]? with
    | none => simp [at'] at h
    | some t =>
      cases b : (blocksOf t)[k]? with
      | none => simp [at', b] at h
      | some ss => exact ⟨ss, by simp [stmtAt, at', b]⟩
  | i :: j :: c, body, k, rest, s, odd, h => by
    have odd' : c.length % 2 = 1 := by
      simp only [List.length_cons] at odd
      omega
    have even : (c ++ [k]).length % 2 = 0 := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [show (i :: j :: c) ++ [k] = i :: j :: (c ++ [k]) from rfl, blockAt_two _ _ _ _ even]
    simp only [List.cons_append, stmtAt] at h
    cases at' : body[i]? with
    | none => simp [at'] at h
    | some t =>
      cases b : (blocksOf t)[j]? with
      | none => simp [at', b] at h
      | some ss =>
        simp only [at', b] at h
        obtain ⟨r, e⟩ := under_block c ss k rest s odd' h
        exact ⟨r, by simp [b, e]⟩

theorem atomic_block {body : List Tree} {q : SPos} {k : Nat} {ss : List Tree}
    (block : blockAt body (q ++ [k]) = some ss) (atomic : prodAt body q = some "atomic_stmt") : k = 0 := by
  rw [blockAt_snoc] at block
  unfold prodAt at atomic
  cases eq : stmtAt body q with
  | none => simp [eq] at atomic
  | some s =>
    simp only [eq, Option.map_some, Option.some.injEq] at atomic
    simp only [eq, Option.bind_some] at block
    have value : valueForm? s.stmt = none := by simp [valueForm?, atomic]
    simp only [blocksOf, value, formBlocks, atomic] at block
    cases k with
    | zero => rfl
    | succ k => simp at block

/-- The atomic statement around a statement holds it in its one block. -/
theorem around_under {body : List Tree} {pos c : SPos} {s : Tree} (at' : stmtAt body pos = some s)
    (h : atomicAround body pos = some c) : prodAt body c = some "atomic_stmt" ∧ (c ++ [0]) <+: pos := by
  unfold atomicAround at h
  have is := List.find?_some h
  have mem := List.mem_of_find?_eq_some h
  have prod : prodAt body c = some "atomic_stmt" := by
    unfold prodAt
    cases eq : stmtAt body c with
    | none => simp [eq] at is
    | some t => simpa [eq] using is
  unfold enclosing at mem
  obtain ⟨n, hn, cut⟩ := List.mem_map.1 mem
  rw [List.mem_reverse, List.mem_filter, List.mem_range] at hn
  have odd : n % 2 = 1 := by simpa using hn.2
  have len : c.length = n := by rw [← cut, List.length_take]; omega
  have split : c ++ pos[n]'hn.1 :: pos.drop (n + 1) = pos := by
    rw [← cut, ← List.drop_eq_getElem_cons hn.1, List.take_append_drop]
  obtain ⟨ss, block⟩ := under_block c body (pos[n]'hn.1) (pos.drop (n + 1)) s (by rw [len]; exact odd)
    (by rw [split]; exact at')
  have k0 : pos[n]'hn.1 = 0 := atomic_block block prod
  rw [k0] at split
  exact ⟨prod, pos.drop (n + 1), by rw [List.append_assoc]; exact split⟩

/-- Going to a point inside each atomic statement's block around a statement, or to
the end of that block, leaves none of them. -/
theorem reached_stays {body : List Tree} {pos : SPos} {phase : Nat} {a : Arrival} {s : Tree}
    (at' : stmtAt body pos = some s)
    (reach : ∀ c, prodAt body c = some "atomic_stmt" → c.length % 2 = 1 → (c ++ [0]) <+: pos →
      ((c ++ [0]) <+: a.1.1 ∧ (c ++ [0]).length < a.1.1.length) ∨ a.1 = (c, 7)) :
    throughCompletion body pos phase a = a := by
  have no : leavesAtomic body pos a.1.1 a.1.2 = false := by
    unfold leavesAtomic
    cases around : atomicAround body pos with
    | none => rfl
    | some c =>
      obtain ⟨prod, under⟩ := around_under at' around
      have oddc : c.length % 2 = 1 := by
        unfold prodAt at prod
        cases eq : stmtAt body c with
        | none => simp [eq] at prod
        | some t => exact stmtAt_length c body t eq
      show (!inBlock (c ++ [0]) a.1.1 && !(a.1.1 == c && a.1.2 == 7)) = false
      rcases reach c prod oddc under with ⟨pre, lt⟩ | eq
      · have inside : inBlock (c ++ [0]) a.1.1 = true := by
          unfold inBlock
          rw [Bool.and_eq_true]
          exact ⟨decide_eq_true lt, beq_iff_eq.2 (List.prefix_iff_eq_take.1 pre).symm⟩
        rw [inside]
        rfl
      · rw [eq]
        simp
  unfold throughCompletion
  simp [no]

/-- Going on in the statement's own block, or past it, leaves no atomic
statement's block but at its end. -/
theorem resumed_stays {body : List Tree} {pos : SPos} {phase fuel i : Nat} {here : Bool} {a : Arrival} {s : Tree}
    (at' : stmtAt body pos = some s) (h : resumeCore body fuel here pos.dropLast i = some a) :
    throughCompletion body pos phase a = a := by
  refine reached_stays at' fun c prod oddc under => ?_
  have odd := stmtAt_length pos body s at'
  have le := under.length_le
  rw [List.length_append, List.length_singleton] at le
  refine resume_inside prod oddc _ _ _ _ a ?_ ?_ h
  · rw [List.length_dropLast]; omega
  · exact List.prefix_of_prefix_length_le under (List.dropLast_prefix pos) (by
      rw [List.length_append, List.length_singleton, List.length_dropLast]; omega)

/-- Entering a block of a statement, and going on past it, leaves no atomic
statement's block but at its end. -/
theorem stays {body : List Tree} {pos : SPos} {phase : Nat} {a : Arrival} {s : Tree}
    (at' : stmtAt body pos = some s)
    (h : followingWith body pos = some a ∨ ∃ k, enterWith body pos k = some a) :
    throughCompletion body pos phase a = a := by
  rcases h with h | ⟨k, h⟩
  · exact resumed_stays at' h
  · refine reached_stays at' fun c prod oddc under => ?_
    have odd := stmtAt_length pos body s at'
    refine resume_inside prod oddc _ _ _ _ a ?_ (under.trans (List.prefix_append _ _)) h
    rw [List.length_append, List.length_singleton]; omega

theorem next_past {body : List Tree} {pos : SPos} {a : Arrival} {s : Tree} (at' : stmtAt body pos = some s)
    (h : followingWith body pos = some a) : Past pos a.1.1 a.1.2 := by
  have odd := stmtAt_length pos body s at'
  obtain ⟨short, own⟩ := resume_short body _ _ _ _ a h
  rw [List.length_dropLast] at short own
  exact ⟨by omega, fun e => own (by rw [e]; omega)⟩

/-- A move between positions in one block cannot leave an atomic statement. -/
theorem same_block_stays {body : List Tree} {pos q : SPos} {s : Tree}
    (at' : stmtAt body pos = some s) (block : q.dropLast = pos.dropLast) (len : q.length = pos.length) (p : Nat) :
    leavesAtomic body pos q p = false := by
  unfold leavesAtomic
  cases around : atomicAround body pos with
  | none => rfl
  | some c =>
    obtain ⟨prod, under⟩ := around_under at' around
    have odd := stmtAt_length pos body s at'
    have oddc : c.length % 2 = 1 := by
      unfold prodAt at prod
      cases eq : stmtAt body c with
      | none => simp [eq] at prod
      | some t => exact stmtAt_length c body t eq
    have le := under.length_le
    rw [List.length_append, List.length_singleton] at le
    have lt : (c ++ [0]).length < pos.length := by
      rw [List.length_append, List.length_singleton]
      omega
    have pre : (c ++ [0]) <+: q := by
      have small := List.prefix_of_prefix_length_le under (List.dropLast_prefix pos) (by
        rw [List.length_dropLast]; omega)
      rw [← block] at small
      exact small.trans (List.dropLast_prefix q)
    have inside : inBlock (c ++ [0]) q = true := by
      unfold inBlock
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true (len.symm ▸ lt), beq_iff_eq.2 (List.prefix_iff_eq_take.1 pre).symm⟩
    show (!inBlock (c ++ [0]) q && !(q == c && p == 7)) = false
    rw [inside]
    rfl

theorem own_stays {body : List Tree} {pos : SPos} {s : Tree} (at' : stmtAt body pos = some s) (p : Nat) :
    leavesAtomic body pos pos p = false :=
  same_block_stays at' rfl rfl p

theorem stays_in_block {body : List Tree} {pos q : SPos} {phase p : Nat} {passed : List Passed} {s : Tree}
    (at' : stmtAt body pos = some s) (block : q.dropLast = pos.dropLast) (len : q.length = pos.length) :
    throughCompletion body pos phase ((q, p), passed) = ((q, p), passed) := by
  unfold throughCompletion
  simp [same_block_stays at' block len p]

/-- A statement's own position leaves no atomic statement's block. -/
theorem stays_here {body : List Tree} {pos : SPos} {phase p : Nat} {passed : List Passed} {s : Tree}
    (at' : stmtAt body pos = some s) :
    throughCompletion body pos phase ((pos, p), passed) = ((pos, p), passed) :=
  stays_in_block at' rfl rfl

/-- Where the row that makes a test goes on its edge `k`. -/
theorem target_onto {f : SourceFn} {pos : SPos} {phase k : Nat} {established : List String} {s s1 : Tree}
    {a : Arrival} (at' : stmtAt f.body pos = some s1)
    (h : testTarget posInfo f pos phase established s k
      (testEdge f.body pos s (followingWith f.body pos) k) = some a) :
    Onto pos (blocksOf s).length k (throughCompletion f.body pos phase a).1.1
      (throughCompletion f.body pos phase a).1.2 := by
  unfold testTarget at h
  obtain ⟨t, found, eq⟩ := Option.map_eq_some_iff.1 h
  have stay : throughCompletion f.body pos phase t = t := by
    refine stays at' ?_
    unfold testEdge at found
    split at found
    · exact .inr ⟨k, found⟩
    · exact .inl found
  dsimp only at eq
  rw [stay] at eq
  split at eq
  · rename_i direct
    subst eq
    rw [stay]
    have apart := (Bool.and_eq_true_iff.1 direct).2
    unfold arrivesApart at apart
    rcases Bool.or_eq_true_iff.1 apart with inside | last
    · exact .inl inside
    · have last : k = (blocksOf s).length := beq_iff_eq.1 last
      refine .inr (.inr ⟨last, ?_⟩)
      unfold testEdge at found
      rw [last, ite_eq_right (Nat.lt_irrefl _)] at found
      exact next_past at' found
  · subst eq
    rw [stays_here at']
    exact .inr (.inl ⟨rfl, rfl⟩)

end Kernel.DescribeProof.Formed
