import Whitefoot.DescribeProof.Formed.Arrivals

/-!
# Which way a walk goes

Entering a block of a statement arrives inside that block or at the point the
block has at the statement's own position (`Onto`), and going on past a
statement arrives at no point inside it nor at one of its own later phases
(`Past`). So the ways out of one statement arrive at different points.
-/

namespace Kernel.DescribeProof.Formed

/-- The point `(pos, phase)` is where control stands on entering block `k` of
the statement at `q`: at a statement of the block, or at the statement's own
position in the phase that stands for the block's end. -/
def Onto (q : SPos) (k : Nat) (pos : SPos) (phase : Nat) : Prop :=
  (∃ j, pos = q ++ [k] ++ [j]) ∨
    (pos = q ∧ (phase = emptyBlockPhase k ∨ k = 0 ∧ (phase = 1 ∨ phase = 3 ∨ phase = 7)))

/-- The point `(pos, phase)` is not inside the statement at `q`, and at `q`
itself only where the statement starts again. -/
def Past (q : SPos) (pos : SPos) (phase : Nat) : Prop :=
  pos.length ≤ q.length ∧ (pos = q → phase = 0 ∨ phase = 5)

/-- Where the second way of a two-way test goes: its other block, or past the
statement. -/
def Other (q : SPos) (pos : SPos) (phase : Nat) : Prop :=
  Onto q 1 pos phase ∨ Past q pos phase

/-- The point `(pos, phase)` is a later phase of the statement at `q`. -/
def Later (q : SPos) (pos : SPos) (phase : Nat) : Prop :=
  pos = q ∧ phase ≠ 0 ∧ phase ≠ 5

theorem onto_same {q pos : SPos} {k k' phase : Nat} (h : Onto q k pos phase) (h' : Onto q k' pos phase) :
    k = k' := by
  have long : ∀ (n j : Nat), q ≠ q ++ [n] ++ [j] := fun n j e => by
    have := congrArg List.length e
    simp only [List.length_append, List.length_singleton] at this
    omega
  rcases h with ⟨j, rfl⟩ | ⟨rfl, h⟩
  · rcases h' with ⟨j', e⟩ | ⟨e, _⟩
    · simp only [List.append_assoc, List.cons_append, List.nil_append] at e
      exact (List.cons.inj (List.append_cancel_left e)).1
    · exact absurd e.symm (long k j)
  · rcases h' with ⟨j', e⟩ | ⟨_, h'⟩
    · exact absurd e (long k' j')
    · simp only [emptyBlockPhase] at h h'
      omega

theorem onto_past {q pos : SPos} {k phase : Nat} (h : Onto q k pos phase) (h' : Past q pos phase) : False := by
  obtain ⟨le, at'⟩ := h'
  rcases h with ⟨j, rfl⟩ | ⟨e, h⟩
  · simp only [List.length_append, List.length_singleton] at le
    omega
  · have := at' e
    simp only [emptyBlockPhase] at h
    omega

theorem past_later {q pos : SPos} {phase : Nat} (h : Past q pos phase) (h' : Later q pos phase) : False := by
  rcases h.2 h'.1 with e | e
  · exact h'.2.1 e
  · exact h'.2.2 e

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
            a.1 = (b.dropLast, emptyBlockPhase k)) ∨
          ((prodAt body b.dropLast = some "if_stmt" ∨ prodAt body b.dropLast = some "match_stmt") ∧
            firstRunnable ss 0 ≠ none ∧
            ∃ r, resumeCore body fuel true b.dropLast.dropLast (b.dropLast.getLast?.getD 0 + 1) = some r ∧
              r.1 = a.1))) := by
  have joined : ∀ (k : Option Nat) (hd : List Passed) (r : Option Arrival),
      (if here = true then
        match joinsAt body b ss k with
        | s :: _ => some ((b ++ [s], 5), hd)
        | [] => r
      else r) = some a → (∃ j, a.1.1 = b ++ [j] ∧ (a.1.2 = 0 ∨ a.1.2 = 5)) ∨ r = some a := by
    intro k hd r h
    split at h
    · split at h
      · cases h
        exact .inl ⟨_, rfl, .inr rfl⟩
      · exact .inr h
    · exact .inr h
  rw [resumeCore] at h
  simp only [block] at h
  cases key : firstRunnable (ss.drop i) i with
  | some j =>
    simp only [key] at h
    rcases joined (some j) _ _ h with h | h
    · exact .inl h
    · cases h
      exact .inl ⟨j, rfl, .inl rfl⟩
  | none =>
    simp only [key] at h
    rcases joined none _ _ h with h | h
    · exact .inl h
    · refine .inr ⟨rfl, ?_⟩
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
            split at h
            · cases h
              exact .inr (.inr (.inr (.inr (.inl ⟨two, rfl⟩))))
            · rename_i some0
              obtain ⟨⟨t, more⟩, inner, eq⟩ := Option.map_eq_some_iff.1 h
              subst eq
              exact .inr (.inr (.inr (.inr (.inr ⟨two, fun e => by rw [e] at some0; simp at some0,
                (t, more), inner, rfl⟩))))

/-- Entering block `k` arrives there. -/
theorem enter_onto {body : List Tree} {q : SPos} {k : Nat} {a : Arrival} (h : enterWith body q k = some a) :
    Onto q k a.1.1 a.1.2 := by
  have h : resumeCore body ((q.length * 2 + 7) + 1) true (q ++ [k]) 0 = some a := h
  cases block : blockAt body (q ++ [k]) with
  | none =>
    rw [resumeCore] at h
    simp [block] at h
  | some ss =>
    rcases resume_step block h with ⟨j, p, _⟩ | ⟨key, _, same, rest⟩
    · exact .inl ⟨j, p⟩
    · have key : firstRunnable ss 0 = none := key
      rw [List.dropLast_concat] at same rest
      cases List.append_cancel_left same
      rcases rest with ⟨prod, at'⟩ | ⟨_, some0, _⟩ | ⟨prod, at'⟩ | ⟨prod, at'⟩ | ⟨_, at'⟩ | ⟨_, some0, _⟩
      · exact .inr ⟨by rw [at'], .inr ⟨single_block block prod (.inl rfl), .inl (by rw [at'])⟩⟩
      · exact absurd key some0
      · exact .inr ⟨by rw [at'], .inr ⟨single_block block prod (.inr (.inl rfl)), .inr (.inl (by rw [at']))⟩⟩
      · exact .inr ⟨by rw [at'], .inr ⟨single_block block prod (.inr (.inr rfl)), .inr (.inr (by rw [at']))⟩⟩
      · exact .inr ⟨by rw [at'], .inl (by rw [at'])⟩
      · exact absurd key some0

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
        rcases rest with ⟨_, at'⟩ | ⟨_, _, r, inner, eq⟩ | ⟨_, at'⟩ | ⟨_, at'⟩ | ⟨_, at'⟩ | ⟨_, _, r, inner, eq⟩
        · exact out _ at'
        · rw [← eq]; exact ih _ _ _ _ inner
        · exact out _ at'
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
          rcases rest with ⟨prod, _⟩ | ⟨prod, _⟩ | ⟨prod, _⟩ | ⟨_, at'⟩ | ⟨prod, _⟩ | ⟨prod, _⟩
          · simp at prod
          · simp at prod
          · simp at prod
          · exact .inr at'
          · simp at prod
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
          rcases rest with ⟨_, at'⟩ | ⟨_, _, r, inner, eq⟩ | ⟨_, at'⟩ | ⟨_, at'⟩ | ⟨_, at'⟩ |
            ⟨_, _, r, inner, eq⟩
          · exact out _ at'
          · rw [← eq]; exact ih _ _ _ _ even under inner
          · exact out _ at'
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
  have k0 : pos[n]'hn.1 = 0 := single_block block prod (.inr (.inr rfl))
  rw [k0] at split
  exact ⟨prod, pos.drop (n + 1), by rw [List.append_assoc]; exact split⟩

/-- Entering a block of a statement, and going on past it, leaves no atomic
statement's block but at its end. -/
theorem stays {body : List Tree} {pos : SPos} {phase : Nat} {a : Arrival} {s : Tree}
    (at' : stmtAt body pos = some s)
    (h : followingWith body pos = some a ∨ ∃ k, enterWith body pos k = some a) :
    throughCompletion body pos phase a = a := by
  have no : leavesAtomic body pos a.1.1 a.1.2 = false := by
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
      have reach : ((c ++ [0]) <+: a.1.1 ∧ (c ++ [0]).length < a.1.1.length) ∨ a.1 = (c, 7) := by
        have le := under.length_le
        rw [List.length_append, List.length_singleton] at le
        rcases h with h | ⟨k, h⟩
        · refine resume_inside prod oddc _ _ _ _ a ?_ ?_ h
          · rw [List.length_dropLast]; omega
          · exact List.prefix_of_prefix_length_le under (List.dropLast_prefix pos) (by
              rw [List.length_append, List.length_singleton, List.length_dropLast]; omega)
        · refine resume_inside prod oddc _ _ _ _ a ?_ (under.trans (List.prefix_append _ _)) h
          rw [List.length_append, List.length_singleton]; omega
      show (!inBlock (c ++ [0]) a.1.1 && !(a.1.1 == c && a.1.2 == 7)) = false
      rcases reach with ⟨pre, lt⟩ | eq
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

theorem next_past {body : List Tree} {pos : SPos} {a : Arrival} {s : Tree} (at' : stmtAt body pos = some s)
    (h : followingWith body pos = some a) : Past pos a.1.1 a.1.2 := by
  have odd := stmtAt_length pos body s at'
  obtain ⟨short, own⟩ := resume_short body _ _ _ _ a h
  rw [List.length_dropLast] at short own
  exact ⟨by omega, fun e => own (by rw [e]; omega)⟩

end Kernel.DescribeProof.Formed
