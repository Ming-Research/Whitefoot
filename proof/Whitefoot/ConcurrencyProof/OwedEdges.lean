module

public import Whitefoot.ConcurrencyProof.OwedJoins
public import Whitefoot.BodyPositions

/-!
# An edge that leaves a block leaves no call unjoined

The join site of a binding statement's starting call lies at or before the
first later statement that holds an edge leaving the call's block
(`leavesBlock`) [WAIT-3]. So at a statement that takes such an edge no call of
the blocks the edge leaves is owed a join: a return owes none at all
(`returns_owed`), and a break, a continue or a delivery owes what the loop or
the initializer it goes to does (`loop_owed`, `init_owed`). A walk past a
statement inside an atomic block stays in the block or arrives at its end
(`resume_stays`), so no join lies on the way out of one.
-/

@[expose] public section


namespace Kernel.OwedJoins

open DescribeProof.Formed

variable {body : List Tree} {i j k : Nat} {x pos : SPos} {s : Tree}

/-- A statement below a block is one of the block's own positions. -/
theorem stmtAt_append : ∀ (b : SPos) (body : List Tree) (r : SPos), b.length % 2 = 0 → r ≠ [] →
    stmtAt body (b ++ r) = (blockAt body b).bind (stmtAt · r)
  | [], body, r, _, _ => by simp [blockAt]
  | [_], _, _, even, _ => by simp at even
  | i :: k :: rest, body, r, even, ne => by
    have even' : rest.length % 2 = 0 := by
      simp only [List.length_cons] at even
      omega
    rw [blockAt_two body i k rest even']
    cases h : rest ++ r with
    | nil => exact absurd (List.append_eq_nil_iff.1 h).2 ne
    | cons y more =>
      have shape : (i :: k :: rest) ++ r = i :: k :: y :: more := by simp [← h]
      rw [shape, stmtAt, ← h]
      cases body[i]? with
      | none => simp
      | some t =>
        cases hb : (blocksOf t)[k]? with
        | none => simp [hb]
        | some b => simpa [hb] using stmtAt_append rest b r even' ne

theorem find_le {p : Nat → Bool} {n : Nat} : ∀ (l : List Nat), l.Pairwise (· < ·) → n ∈ l → p n = true →
    ∃ m, l.find? p = some m ∧ m ≤ n
  | [], _, mem, _ => by cases mem
  | y :: rest, sorted, mem, yes => by
    cases here : p y with
    | true =>
      refine ⟨y, by simp [here], ?_⟩
      rcases List.mem_cons.1 mem with rfl | mem
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.1 sorted).1 n mem)
    | false =>
      rcases List.mem_cons.1 mem with rfl | mem
      · rw [here] at yes
        cases yes
      · obtain ⟨m, found, le⟩ := find_le rest (List.pairwise_cons.1 sorted).2 mem yes
        exact ⟨m, by simp [here, found], le⟩

/-- Where a statement inside statement `i` of a block takes an edge that
leaves the block, a call started before `i` is joined at or before `i`. -/
theorem joined_before {a c : SPos} (at' : stmtAt body (a ++ i :: c) = some s) (runs : s.stmt.prod ≠ "invariant_stmt")
    (even : a.length % 2 = 0)
    (leaves : ∀ q, a ++ i :: c ∈ positionsUnder body q → leavesBlock body a q = true)
    (joined : JoinedAt body a j k) (lt : j < i) : k ≤ i := by
  rw [stmtAt_append a body (i :: c) even (by simp)] at at'
  obtain ⟨ss, block, inner⟩ := Option.bind_eq_some_iff.1 at'
  have single := stmtAt_snoc a body i even
  rw [block, Option.bind_some] at single
  have here : ∃ t, ss[i]? = some t ∧ t.stmt.prod ≠ "invariant_stmt" ∧
      a ++ i :: c ∈ positionsUnder body (a ++ [i]) := by
    match c, inner with
    | [], inner =>
      have own : ss[i]? = some s := inner
      exact ⟨s, own, runs, mem_positionsUnder_self (single.trans own)⟩
    | n :: rest, inner =>
      simp only [stmtAt] at inner
      split at inner
      · rename_i t found
        split at inner
        · rename_i blk hb
          refine ⟨t, found, fun inv => ?_, ?_⟩
          · have value : valueForm? t.stmt = none := by simp [valueForm?, inv]
            simp [blocksOf, value, formBlocks, inv] at hb
          · have := mem_positionsUnder (single.trans found) hb inner
            simpa using this
        · cases inner
      · cases inner
  obtain ⟨t, found, runs', under⟩ := here
  obtain ⟨u, y, ck, _, _, site⟩ := joined.block block
  have mem : i ∈ (List.range ss.length).filter (· > j) :=
    List.mem_filter.2 ⟨List.mem_range.2 (index_lt found), by simpa using lt⟩
  obtain ⟨m, first, le⟩ := find_le
    (p := fun n => namesBinding body (a ++ [n]) y (binderName y (a ++ [j])) (executableOnly := true) ||
      leavesBlock body a (a ++ [n])) _ (List.Pairwise.filter _ List.pairwise_lt_range) mem
    (by simp [leaves _ under])
  unfold siteIndex joinSiteOf at site
  dsimp only at site
  rw [first] at site
  rw [← site]
  exact first_le le found runs'

/-- What a statement owes at a plain phase, over the blocks around it. -/
theorem owed_iff (at' : stmtAt body pos = some s) : Owed body pos 0 x ↔
    ∃ a i c j k, pos = a ++ i :: c ∧ a.length % 2 = 0 ∧ JoinedAt body a j k ∧ j < i ∧ i < k ∧ x = a ++ [j] := by
  obtain ⟨eq, even⟩ := snoc_of_statement at'
  have plain : ∀ j, AtLevel body pos.dropLast (pos.getLast?.getD 0) 0 j ↔ _ :=
    fun j => atLevel_plain (by decide) (by decide)
  constructor
  · rintro (⟨a, i, c, j, k, shape, evenA, joined, lt, past, rfl⟩ | ⟨j, rfl, level⟩)
    · exact ⟨a, i, c ++ [pos.getLast?.getD 0], j, k,
        eq.trans ((congrArg (· ++ [pos.getLast?.getD 0]) shape).trans (by simp)), evenA, joined, lt, past, rfl⟩
    · obtain ⟨k, joined, lt, past⟩ := (plain j).1 level
      exact ⟨_, _, [], j, k, eq, even, joined, lt, past, rfl⟩
  · rintro ⟨a, i, c, j, k, shape, evenA, joined, lt, past, rfl⟩
    rcases split_tail (eq.symm.trans shape) with ⟨_, same, same'⟩ | ⟨c', _, same⟩
    · refine .inr ⟨j, by rw [same], (plain j).2 ⟨k, ?_, ?_, ?_⟩⟩
      · rw [same]
        exact joined
      · rw [same']
        exact lt
      · rw [same']
        exact past
    · exact .inl ⟨a, i, c', j, k, same, evenA, joined, lt, past, rfl⟩

theorem mem_enclosing {q : SPos} (h : q ∈ enclosing pos) : ∃ r, r ≠ [] ∧ pos = q ++ r ∧ q.length % 2 = 1 := by
  obtain ⟨n, mem, rfl⟩ := List.mem_map.1 h
  have mem := List.mem_filter.1 (List.mem_reverse.1 mem)
  have lt := List.mem_range.1 mem.1
  have odd : n % 2 = 1 := by simpa using mem.2
  refine ⟨pos.drop n, ?_, (List.take_append_drop n pos).symm, ?_⟩
  · intro none
    have := List.drop_eq_nil_iff.1 none
    omega
  · rw [List.length_take]
    omega

/-- A statement that takes an edge out of every block around it owes nothing. -/
theorem owed_nothing (at' : stmtAt body pos = some s) (runs : s.stmt.prod ≠ "invariant_stmt")
    (leaves : ∀ a q, pos ∈ positionsUnder body q → leavesBlock body a q = true) : ¬ Owed body pos 0 x := by
  intro owed
  obtain ⟨a, i, c, j, k, rfl, even, joined, lt, past, _⟩ := (owed_iff at').1 owed
  have := joined_before at' runs even (leaves a) joined lt
  omega

/-- A statement that takes an edge out of every block inside the statement at
`q` owes what that one does. -/
theorem owed_up {q : SPos} {t : Tree} (at' : stmtAt body pos = some s) (runs : s.stmt.prod ≠ "invariant_stmt")
    (around : q ∈ enclosing pos) (outer : stmtAt body q = some t)
    (leaves : ∀ a, q.length ≤ a.length → ∀ p, pos ∈ positionsUnder body p → leavesBlock body a p = true) :
    Owed body pos 0 x ↔ Owed body q 0 x := by
  obtain ⟨r, ne, shape, odd⟩ := mem_enclosing around
  rw [owed_iff at', owed_iff outer]
  constructor
  · rintro ⟨a, i, c, j, k, shape', even, joined, lt, past, rfl⟩
    rcases Nat.lt_or_ge a.length q.length with short | long
    · rcases List.append_eq_append_iff.1 (shape'.symm.trans shape) with ⟨a', same, rest⟩ | ⟨c', same, _⟩
      · cases a' with
        | nil =>
          rw [List.append_nil] at same
          rw [same] at short
          omega
        | cons n c' =>
          simp only [List.cons_append, List.cons.injEq] at rest
          exact ⟨a, i, c', j, k, by rw [same, rest.1], even, joined, lt, past, rfl⟩
      · have := congrArg List.length same
        simp only [List.length_append] at this
        omega
    · subst shape'
      have := joined_before at' runs even (leaves a long) joined lt
      omega
  · rintro ⟨a, i, c, j, k, shape', even, joined, lt, past, rfl⟩
    exact ⟨a, i, c ++ r, j, k, by rw [shape, shape']; simp, even, joined, lt, past, rfl⟩

theorem not_inBlock {b q : SPos} (le : q.length ≤ b.length) : inBlock b q = false := by
  have : decide (b.length < q.length) = false := by simpa using le
  simp [inBlock, this]

/-- A return owes nothing [WAIT-3]. -/
theorem returns_owed (at' : stmtAt body pos = some s) (prod : s.stmt.prod = "return_stmt") :
    ¬ Owed body pos 0 x :=
  owed_nothing at' (by rw [prod]; decide) fun _ _ mem =>
    List.any_eq_true.2 ⟨pos, mem, by simp [at', prod]⟩

/-- A propagation, whose failure returns [ERR-3], owes nothing. -/
theorem propagates_owed (at' : stmtAt body pos = some s) (prod : s.stmt.prod = "let_stmt")
    (rhs : hasNode s.stmt.kids "propagate_let_rhs" = true) : ¬ Owed body pos 0 x :=
  owed_nothing at' (by rw [prod]; decide) fun _ _ mem =>
    List.any_eq_true.2 ⟨pos, mem, by simp [at', prod, rhs]⟩

theorem enclosingLoop_mem {q : SPos} {label : Option String} (h : enclosingLoop body pos label = some q) :
    q ∈ enclosing pos ∧ ∃ t, stmtAt body q = some t ∧ (t.stmt.prod = "loop_stmt" ∨ t.stmt.prod = "for_stmt") := by
  unfold enclosingLoop at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have found := List.find?_some h
  cases outer : stmtAt body q with
  | none => simp [outer] at found
  | some t =>
    simp only [outer, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at found
    exact ⟨t, rfl, found.1⟩

theorem enclosingInit_mem {q : SPos} {y : String} (h : enclosingInit body pos = some (q, y)) :
    q ∈ enclosing pos ∧ ∃ t v, stmtAt body q = some t ∧ valueForm? t.stmt = some v := by
  unfold enclosingInit at h
  obtain ⟨q', mem, found⟩ := List.exists_of_findSome?_eq_some h
  cases outer : stmtAt body q' with
  | none => simp [outer] at found
  | some t =>
    simp only [outer] at found
    split at found
    · rename_i v _ _ _ value _
      cases found
      exact ⟨mem, t, v, outer, value⟩
    · cases found

/-- A break or a continue owes what its loop does [WAIT-3]. -/
theorem loop_owed {q : SPos} (at' : stmtAt body pos = some s)
    (prod : s.stmt.prod = "break_stmt" ∨ s.stmt.prod = "continue_stmt")
    (loop : enclosingLoop body pos (labelOf s.stmt.kids) = some q) : Owed body pos 0 x ↔ Owed body q 0 x := by
  obtain ⟨around, t, outer, _⟩ := enclosingLoop_mem loop
  refine owed_up at' (by rcases prod with prod | prod <;> rw [prod] <;> decide) around outer fun _ le _ mem =>
    List.any_eq_true.2 ⟨pos, mem, ?_⟩
  rcases prod with prod | prod <;> simp [at', prod, loop, not_inBlock le]

/-- A delivery owes what its initializer does [WAIT-3]. -/
theorem init_owed {q : SPos} {y : String} (at' : stmtAt body pos = some s) (prod : s.stmt.prod = "give_stmt")
    (init : enclosingInit body pos = some (q, y)) : Owed body pos 0 x ↔ Owed body q 0 x := by
  obtain ⟨around, t, _, outer, _⟩ := enclosingInit_mem init
  refine owed_up at' (by rw [prod]; decide) around outer fun _ le _ mem =>
    List.any_eq_true.2 ⟨pos, mem, ?_⟩
  simp [at', prod, init, not_inBlock le]

/-! ## The way out of an atomic block -/

/-- A walk resumed inside the block of an atomic statement stays inside it or
arrives at the statement's end. -/
theorem resume_stays {a : SPos} (atomic : (stmtAt body a).map (·.stmt.prod) = some "atomic_stmt") :
    ∀ (fuel : Nat) (here : Bool) (b : SPos) (i : Nat) (r : Arrival), (∃ c, b = a ++ 0 :: c) → b.length % 2 = 0 →
      resumeCore body fuel here b i = some r → (∃ c, c ≠ [] ∧ r.1.1 = a ++ 0 :: c) ∨ r.1 = (a, 7) := by
  have oddA : a.length % 2 = 1 := by
    obtain ⟨t, at', _⟩ := Option.map_eq_some_iff.1 atomic
    exact stmtAt_length _ _ _ at'
  intro fuel
  induction fuel with
  | zero => intro here b i r _ _ h; simp [resumeCore] at h
  | succ fuel ih =>
    intro here b i r inside even h
    obtain ⟨c, shape⟩ := inside
    rw [resumeCore] at h
    cases block : blockAt body b with
    | none => simp [block] at h
    | some ss =>
      simp only [block] at h
      generalize (if (i == 0 && isLoopBody body b) = true then [Passed.header b.dropLast] else []) = header at h
      generalize header ++ (leadingInvariants (ss.drop i) i).map (fun j => Passed.invariant (b ++ [j])) = passed at h
      have level : ∀ {n ph : Nat} {more : List Passed}, some ((b ++ [n], ph), more) = some r →
          (∃ c, c ≠ [] ∧ r.1.1 = a ++ 0 :: c) ∨ r.1 = (a, 7) := by
        intro n ph more eq
        cases eq
        exact .inl ⟨c ++ [n], by simp, by simp [shape]⟩
      have joined : ∀ (keyed : Option Nat) (o : Option Arrival),
          (if here = true then
            match joinsAt body b ss keyed with
            | s :: _ => some ((b ++ [s], 5), header)
            | [] => o
          else o) = some r → (o = some r → (∃ c, c ≠ [] ∧ r.1.1 = a ++ 0 :: c) ∨ r.1 = (a, 7)) →
            (∃ c, c ≠ [] ∧ r.1.1 = a ++ 0 :: c) ∨ r.1 = (a, 7) := by
        intro keyed o h rest
        split at h
        · split at h
          · exact level h
          · exact rest h
        · exact rest h
      cases key : firstRunnable (ss.drop i) i with
      | some n =>
        simp only [key] at h
        exact joined (some n) _ h level
      | none =>
        simp only [key] at h
        refine joined none _ h fun h => ?_
        cases last : b.getLast? with
        | none => simp [last] at h
        | some n =>
          simp only [last] at h
          -- The statement that holds the block is the atomic one or inside its block.
          have holder : b.dropLast = a ∨ ∃ c, c ≠ [] ∧ b.dropLast = a ++ 0 :: c := by
            rcases List.eq_nil_or_concat c with rfl | ⟨c', m, rfl⟩
            · exact .inl (by simp [shape])
            · have shape' : b = (a ++ 0 :: c') ++ [m] := by simpa using shape
              refine .inr ⟨c', fun none => ?_, by rw [shape', List.dropLast_concat]⟩
              rw [shape', none] at even
              simp only [List.length_append, List.length_cons, List.length_nil] at even
              omega
          have own : ∀ {p : String} {ph : Nat} {more : List Passed},
              (stmtAt body b.dropLast).map (·.stmt.prod) = some p → p ≠ "atomic_stmt" ∨ ph = 7 →
                some ((b.dropLast, ph), more) = some r → (∃ c, c ≠ [] ∧ r.1.1 = a ++ 0 :: c) ∨ r.1 = (a, 7) := by
            intro p ph more is other eq
            cases eq
            rcases holder with same | inside
            · rcases other with other | rfl
              · rw [same, atomic, Option.some.injEq] at is
                exact absurd is.symm other
              · exact .inr (by rw [same])
            · exact .inl inside
          have above : ∀ {p : String}, (stmtAt body b.dropLast).map (·.stmt.prod) = some p → p ≠ "atomic_stmt" →
              (resumeCore body fuel true b.dropLast.dropLast (b.dropLast.getLast?.getD 0 + 1)).map
                (fun (t, more) => (t, passed ++ more)) = some r →
                (∃ c, c ≠ [] ∧ r.1.1 = a ++ 0 :: c) ∨ r.1 = (a, 7) := by
            intro p is other h
            obtain ⟨o, inner, eq⟩ := Option.map_eq_some_iff.1 h
            subst eq
            rcases holder with same | ⟨c', ne, same⟩
            · rw [same, atomic, Option.some.injEq] at is
              exact absurd is.symm other
            · have shape' : b.dropLast = (a ++ 0 :: c'.dropLast) ++ [c'.getLast ne] := by
                rw [same]
                conv => lhs; rw [← List.dropLast_concat_getLast ne]
                simp
              refine ih true _ _ o ⟨c'.dropLast, by rw [shape', List.dropLast_concat]⟩ ?_ inner
              have := congrArg List.length same
              simp only [List.length_dropLast, List.length_append, List.length_cons] at *
              omega
          split at h
          · rename_i is
            split at h
            · obtain ⟨o, inner, eq⟩ := Option.map_eq_some_iff.1 h
              subst eq
              exact ih true b 0 o ⟨c, shape⟩ even inner
            · exact own is (.inl (by decide)) h
          · rename_i is
            exact own is (.inl (by decide)) h
          · rename_i is
            exact own is (.inr rfl) h
          · rename_i is
            exact above is (by decide) h
          · rename_i is
            exact above is (by decide) h
          · cases h

/-- A statement in an atomic statement is in its one block. -/
theorem atomicAround_shape {a : SPos} (at' : stmtAt body pos = some s) (h : atomicAround body pos = some a) :
    (stmtAt body a).map (·.stmt.prod) = some "atomic_stmt" ∧ ∃ c, c ≠ [] ∧ pos = a ++ 0 :: c := by
  unfold atomicAround at h
  obtain ⟨r, ne, shape, odd⟩ := mem_enclosing (List.mem_of_find?_eq_some h)
  have found := List.find?_some h
  cases outer : stmtAt body a with
  | none => simp [outer] at found
  | some t =>
    have prod : t.stmt.prod = "atomic_stmt" := by simpa [outer] using found
    refine ⟨by simp [prod], ?_⟩
    have oddP := stmtAt_length _ _ _ at'
    match r, ne, shape with
    | [n], _, shape =>
      rw [shape] at oddP
      simp only [List.length_append, List.length_singleton] at oddP
      omega
    | n :: m :: more, _, shape =>
      have even : (a ++ [n]).length % 2 = 0 := by
        simp only [List.length_append, List.length_singleton]
        omega
      have shape' : pos = (a ++ [n]) ++ m :: more := by simp [shape]
      rw [shape', stmtAt_append _ _ _ even (by simp)] at at'
      obtain ⟨ss, block, _⟩ := Option.bind_eq_some_iff.1 at'
      rw [blockAt_snoc, outer, Option.bind_some] at block
      have value : valueForm? t.stmt = none := by simp [valueForm?, prod]
      simp only [blocksOf, value, formBlocks, prod] at block
      cases n with
      | zero => exact ⟨m :: more, by simp, shape⟩
      | succ n => simp at block

/-- A walk from the block of a statement does not leave an atomic block
around the statement before its end. -/
theorem stays {b : SPos} {fuel : Nat} {here : Bool} {r : Arrival} (at' : stmtAt body pos = some s)
    (from' : b = pos.dropLast ∨ ∃ n, b = pos ++ [n]) (h : resumeCore body fuel here b i = some r) :
    leavesAtomic body pos r.1.1 r.1.2 = false := by
  unfold leavesAtomic
  cases around : atomicAround body pos with
  | none => rfl
  | some a =>
    obtain ⟨atomic, c, ne, shape⟩ := atomicAround_shape at' around
    have odd := stmtAt_length _ _ _ at'
    have inside : (∃ c, b = a ++ 0 :: c) ∧ b.length % 2 = 0 := by
      rcases from' with rfl | ⟨n, rfl⟩
      · refine ⟨⟨c.dropLast, ?_⟩, by simp only [List.length_dropLast]; omega⟩
        have shape' : pos = (a ++ 0 :: c.dropLast) ++ [c.getLast ne] := by
          rw [shape]
          conv => lhs; rw [← List.dropLast_concat_getLast ne]
          simp
        rw [shape', List.dropLast_concat]
      · exact ⟨⟨c ++ [n], by simp [shape]⟩, by simp only [List.length_append, List.length_singleton]; omega⟩
    rcases resume_stays atomic fuel here b i r inside.1 inside.2 h with ⟨c', ne', eq⟩ | eq
    · have : inBlock (a ++ [0]) r.1.1 = true := by
        have split : a ++ 0 :: c' = (a ++ [0]) ++ c' := by simp
        rw [eq, split]
        have pos' : 0 < c'.length := List.length_pos_iff.2 ne'
        simp only [inBlock, List.length_append, List.length_singleton, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨by omega, ?_⟩
        exact List.take_left' (by simp)
      simp [this]
    · simp [eq]

theorem following_stays {r : Arrival} (at' : stmtAt body pos = some s) (h : followingWith body pos = some r) :
    leavesAtomic body pos r.1.1 r.1.2 = false := stays at' (.inl rfl) h

theorem enter_stays {n : Nat} {r : Arrival} (at' : stmtAt body pos = some s) (h : enterWith body pos n = some r) :
    leavesAtomic body pos r.1.1 r.1.2 = false := stays at' (.inr ⟨n, rfl⟩) h

theorem target_stays {ss : List Tree} {key : Option Nat} {r : Arrival} (at' : stmtAt body pos = some s)
    (h : joinTarget body pos.dropLast ss key = some r) :
    leavesAtomic body pos r.1.1 r.1.2 = false := stays at' (.inl rfl) h

theorem through_stays {ph : Nat} {r : Arrival} (h : leavesAtomic body pos r.1.1 r.1.2 = false) :
    throughCompletion body pos ph r = r := by
  simp [throughCompletion, h]

end Kernel.OwedJoins
