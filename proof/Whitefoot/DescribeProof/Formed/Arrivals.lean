module

public import Whitefoot.StateSourceEdges

/-!
# Where a walk arrives

Every point a transfer goes to is a statement that runs, and the header of a
loop the walk passes is a function of the point it arrives at (`entryLoop`).
So two transfers that pass different loops' headers, or one a header and one
none, arrive at different points.
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

/-- The production of the statement at a position. -/
def prodAt (body : List Tree) (pos : SPos) : Option String :=
  (stmtAt body pos).map (·.stmt.prod)

/-- A statement that runs is at the position. -/
def Runnable (body : List Tree) (pos : SPos) : Prop :=
  ∃ s, stmtAt body pos = some s ∧ s.stmt.prod ≠ "invariant_stmt"

/-- The loop whose header a walk passes. -/
def headerOf (passed : List Passed) : Option SPos :=
  passed.findSome? fun
    | .header q => some q
    | _ => none

/-- The loop whose header every transfer to a point passes, and none where no
transfer there passes one: a counted loop's header phase, the point of an
empty ordinary loop body, and the first statement or first join point of an
ordinary loop's body. -/
def entryLoop (body : List Tree) (pos : SPos) (phase : Nat) : Option SPos :=
  if phase = 2 ∧ prodAt body pos = some "for_stmt" then some pos
  else if phase = emptyBodyPhase ∧ prodAt body pos = some "loop_stmt" ∧
      (blockAt body (pos ++ [0])).bind (firstRunnable · 0) = none then some pos
  else
    match blockAt body pos.dropLast with
    | some ss =>
      if isLoopBody body pos.dropLast = true ∧
          (phase = 0 ∧ firstRunnable ss 0 = some (pos.getLast?.getD 0) ∨
            phase = 5 ∧ (joinsAt body pos.dropLast ss (firstRunnable ss 0)).head? = some (pos.getLast?.getD 0))
        then some pos.dropLast.dropLast
      else none
    | none => none

/-- The suffix shared by entry and continue. A counted header or a
pending join stops before the leading statements of the body. -/
def bodyStart (body : List Tree) (q : SPos) (phase : Nat) : List Passed :=
  if phase = 2 ∨ phase = 5 then [] else
    let b := q ++ [0]
    (leadingInvariants ((blockAt body b).getD []) 0).map fun j => .invariant (b ++ [j])

def headerTail : List Passed → List Passed
  | [] => []
  | .header _ :: rest => rest
  | .invariant _ :: rest => headerTail rest

theorem tail_append {xs : List Passed} (h : headerOf xs = none) (ys : List Passed) :
    headerTail (xs ++ ys) = headerTail ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | header => cases h
    | invariant => exact ih h

/-- An arrival at a statement that runs, passing the header its point has. -/
structure Good (body : List Tree) (a : Arrival) : Prop where
  headed : headerOf a.2 = entryLoop body a.1.1 a.1.2
  runs : Runnable body a.1.1
  suffix : ∀ q, headerOf a.2 = some q → headerTail a.2 = bodyStart body q a.1.2

theorem blockAt_snoc (body : List Tree) (q : SPos) (k : Nat) :
    blockAt body (q ++ [k]) = (stmtAt body q).bind fun s => (blocksOf s)[k]? := by
  simp [blockAt]

theorem stmtAt_length : ∀ (pos : SPos) (body : List Tree) (s : Tree),
    stmtAt body pos = some s → pos.length % 2 = 1
  | [], _, _, h => by simp [stmtAt] at h
  | [_], _, _, _ => by simp
  | [_, _], _, _, h => by
    simp only [stmtAt] at h
    split at h
    · split at h
      · simp at h
      · simp at h
    · simp at h
  | i :: k :: j :: rest, body, s, h => by
    simp only [stmtAt] at h
    split at h
    · split at h
      · have := stmtAt_length (j :: rest) _ s h
        simp only [List.length_cons] at this ⊢
        omega
      · simp at h
    · simp at h

theorem blockAt_two (body : List Tree) (i k : Nat) (rest : SPos) (even : rest.length % 2 = 0) :
    blockAt body (i :: k :: rest) =
      (body[i]?.bind fun s => (blocksOf s)[k]?).bind fun b => blockAt b rest := by
  rcases List.eq_nil_or_concat rest with rfl | ⟨init, last, rfl⟩
  · have := blockAt_snoc body [i] k
    simp only [List.cons_append, List.nil_append] at this
    rw [this]
    simp only [stmtAt]
    cases body[i]? <;> simp [blockAt]
  · simp only [List.concat_eq_append] at even ⊢
    have outer : i :: k :: (init ++ [last]) = (i :: k :: init) ++ [last] := by simp
    rw [outer, blockAt_snoc]
    cases init with
    | nil => simp at even
    | cons j more =>
      cases hs : body[i]? with
      | none => simp [stmtAt, hs]
      | some s =>
        cases h : (blocksOf s)[k]? with
        | none => simp [stmtAt, hs, h]
        | some b =>
          simp only [stmtAt, hs, h, Option.bind_some]
          exact (blockAt_snoc b (j :: more) last).symm

/-- A statement of a block is at the block's position extended by its
index. -/
theorem stmtAt_snoc : ∀ (b : SPos) (body : List Tree) (j : Nat), b.length % 2 = 0 →
    stmtAt body (b ++ [j]) = (blockAt body b).bind (·[j]?)
  | [], body, j, _ => by simp [stmtAt, blockAt]
  | [_], _, _, even => by simp at even
  | i :: k :: rest, body, j, even => by
    have even' : rest.length % 2 = 0 := by
      simp only [List.length_cons] at even
      omega
    rw [blockAt_two body i k rest even']
    cases h : rest ++ [j] with
    | nil => simp at h
    | cons x more =>
      have shape : (i :: k :: rest) ++ [j] = i :: k :: x :: more := by simp [← h]
      rw [shape, stmtAt, ← h]
      cases body[i]? with
      | none => simp
      | some s =>
        cases hb : (blocksOf s)[k]? with
        | none => simp [hb]
        | some b => simpa [hb] using stmtAt_snoc rest b j even'

theorem first_some : ∀ (l : List Tree) (n j : Nat), firstRunnable l n = some j →
    n ≤ j ∧ ∃ s, l[j - n]? = some s ∧ s.stmt.prod ≠ "invariant_stmt"
  | [], _, _, h => by simp [firstRunnable] at h
  | x :: rest, n, j, h => by
    by_cases inv : x.stmt.prod = "invariant_stmt"
    · simp only [firstRunnable, inv, beq_self_eq_true, ite_true] at h
      obtain ⟨le, s, at', runs⟩ := first_some rest (n + 1) j h
      refine ⟨by omega, s, ?_, runs⟩
      have : j - n = (j - (n + 1)) + 1 := by omega
      rw [this]
      simpa using at'
    · have : (x.stmt.prod == "invariant_stmt") = false := by simpa using inv
      simp only [firstRunnable, this, Bool.false_eq_true, ite_false, Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, x, by simp, inv⟩

theorem first_before : ∀ (l : List Tree) (n m : Nat) (s : Tree), l[m]? = some s →
    s.stmt.prod ≠ "invariant_stmt" → ∃ j, firstRunnable l n = some j ∧ j ≤ n + m
  | [], _, _, _, h, _ => by simp at h
  | x :: rest, n, m, s, h, runs => by
    by_cases inv : x.stmt.prod = "invariant_stmt"
    · cases m with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        exact absurd (h ▸ inv) runs
      | succ m =>
        obtain ⟨j, eq, le⟩ := first_before rest (n + 1) m s (by simpa using h) runs
        refine ⟨j, ?_, by omega⟩
        simpa only [firstRunnable, inv, beq_self_eq_true, ite_true] using eq
    · have : (x.stmt.prod == "invariant_stmt") = false := by simpa using inv
      exact ⟨n, by simp only [firstRunnable, this, Bool.false_eq_true, ite_false], by omega⟩

theorem headerOf_append (a b : List Passed) : headerOf (a ++ b) = (headerOf a).or (headerOf b) := by
  simp [headerOf, List.findSome?_append]

theorem headerOf_invariants (l : List Nat) (b : SPos) :
    headerOf (l.map fun j => Passed.invariant (b ++ [j])) = none := by
  simp [headerOf, List.findSome?_eq_none_iff]

theorem spawnBinding_prod {t : Tree} {r : String × List Tree} (h : spawnBinding? t = some r) :
    t.stmt.prod = "let_stmt" := by
  by_cases eq : t.stmt.prod = "let_stmt"
  · exact eq
  · have : (t.stmt.prod != "let_stmt") = true := by simpa using eq
    simp [spawnBinding?, this] at h

theorem mem_joinsAt {body : List Tree} {b : SPos} {ss : List Tree} {key : Option Nat} {s : Nat}
    (h : s ∈ joinsAt body b ss key) :
    ∃ t x ck, ss[s]? = some t ∧ spawnBinding? t = some (x, ck) ∧
      siteKey ss (joinSiteOf body b ss s x) = key := by
  simp only [joinsAt, List.mem_filter, List.head?_drop] at h
  obtain ⟨_, p⟩ := h
  split at p
  · rename_i t eq
    split at p
    · rename_i x ck spawn
      exact ⟨t, x, ck, eq, spawn, by simpa using p⟩
    · simp at p
  · simp at p

/-- A starting call is joined at one site. -/
theorem joinsAt_key {body : List Tree} {b : SPos} {ss : List Tree} {key key' : Option Nat} {s : Nat}
    (h : s ∈ joinsAt body b ss key) (h' : s ∈ joinsAt body b ss key') : key = key' := by
  obtain ⟨t, x, ck, at', spawn, site⟩ := mem_joinsAt h
  obtain ⟨t', x', ck', at'', spawn', site'⟩ := mem_joinsAt h'
  rw [at'] at at''
  cases at''
  rw [spawn] at spawn'
  cases spawn'
  rw [← site, ← site']

theorem joinsAt_nodup (body : List Tree) (b : SPos) (ss : List Tree) (key : Option Nat) :
    (joinsAt body b ss key).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem joinsAt_runnable {body : List Tree} {b : SPos} {ss : List Tree} {key : Option Nat} {s : Nat}
    (even : b.length % 2 = 0) (block : blockAt body b = some ss) (h : s ∈ joinsAt body b ss key) :
    Runnable body (b ++ [s]) := by
  obtain ⟨t, x, ck, at', spawn, _⟩ := mem_joinsAt h
  exact ⟨t, by rw [stmtAt_snoc b body s even, block]; simpa using at', by
    rw [spawnBinding_prod spawn]; decide⟩

theorem loop_block {body : List Tree} {q : SPos} {k : Nat} {ss : List Tree}
    (block : blockAt body (q ++ [k]) = some ss) (loop : prodAt body q = some "loop_stmt") : k = 0 := by
  rw [blockAt_snoc] at block
  unfold prodAt at loop
  cases eq : stmtAt body q with
  | none => simp [eq] at loop
  | some s =>
    simp only [eq, Option.map_some, Option.some.injEq] at loop
    simp only [eq, Option.bind_some] at block
    have value : valueForm? s.stmt = none := by simp [valueForm?, loop]
    simp only [blocksOf, value, formBlocks, loop] at block
    cases k with
    | zero => rfl
    | succ k => simp at block

/-- A walk resumed inside a block comes after a statement of it that runs, or
starts the block. -/
def Resumes (body : List Tree) (b : SPos) (i : Nat) : Prop :=
  ∀ ss, blockAt body b = some ss →
    i = 0 ∨ ∃ k < i, ∃ s, ss[k]? = some s ∧ s.stmt.prod ≠ "invariant_stmt"

/-- A walk that resumes past a block's start does not arrive at its first
statement to run. -/
theorem past_first {ss : List Tree} {i k : Nat} {s : Tree} (lt : k < i) (at' : ss[k]? = some s)
    (runs : s.stmt.prod ≠ "invariant_stmt") :
    ∃ j0, firstRunnable ss 0 = some j0 ∧ j0 < i ∧
      firstRunnable (ss.drop i) i ≠ firstRunnable ss 0 := by
  obtain ⟨j0, first, le⟩ := first_before ss 0 k s at' runs
  refine ⟨j0, first, by omega, fun same => ?_⟩
  rw [first] at same
  have := (first_some _ _ _ same).1
  omega

theorem entry_first {body : List Tree} {b : SPos} {ss : List Tree} {i j : Nat}
    (block : blockAt body b = some ss) (resumes : Resumes body b i)
    (first : firstRunnable (ss.drop i) i = some j) :
    entryLoop body (b ++ [j]) 0 = if i = 0 ∧ isLoopBody body b = true then some b.dropLast else none := by
  have zero : (0 : Nat) ≠ emptyBodyPhase := by decide
  simp only [entryLoop, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 5 by decide, zero, false_and,
    ite_false, List.dropLast_concat, block, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    Option.getD_some, true_and, or_false]
  rcases resumes ss block with rfl | ⟨k, lt, s, at', runs⟩
  · simp only [List.drop_zero] at first
    simp [first]
  · obtain ⟨j0, first0, _, ne⟩ := past_first lt at' runs
    have i0 : i ≠ 0 := by omega
    have ne' : firstRunnable ss 0 ≠ some j := fun h => ne (by rw [first, h])
    simp [i0, ne']

theorem entry_join {body : List Tree} {b : SPos} {ss : List Tree} {i s : Nat} {rest : List Nat}
    (block : blockAt body b = some ss) (resumes : Resumes body b i)
    (joins : joinsAt body b ss (firstRunnable (ss.drop i) i) = s :: rest) :
    entryLoop body (b ++ [s]) 5 = if i = 0 ∧ isLoopBody body b = true then some b.dropLast else none := by
  have five : (5 : Nat) ≠ emptyBodyPhase := by decide
  simp only [entryLoop, show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 0 by decide, five, false_and,
    ite_false, List.dropLast_concat, block, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    Option.getD_some, true_and, false_or]
  rcases resumes ss block with rfl | ⟨k, lt, t, at', runs⟩
  · simp only [List.drop_zero] at joins
    simp [joins]
  · obtain ⟨j0, _, _, ne⟩ := past_first lt at' runs
    have i0 : i ≠ 0 := by omega
    have ne' : (joinsAt body b ss (firstRunnable ss 0)).head? ≠ some s := fun h =>
      ne (joinsAt_key (by rw [joins]; exact List.mem_cons_self) (List.mem_of_head? h))
    simp [i0, ne']

/-- No transfer to a phase other than those of `entryLoop` passes a
header. -/
theorem entryLoop_none {body : List Tree} {pos : SPos} {phase : Nat} (zero : phase ≠ 0)
    (one : phase = emptyBodyPhase → prodAt body pos ≠ some "loop_stmt")
    (two : phase = 2 → prodAt body pos ≠ some "for_stmt") (five : phase ≠ 5) :
    entryLoop body pos phase = none := by
  unfold entryLoop
  rw [ite_eq_right (fun h => two h.1 h.2), ite_eq_right (fun h => one h.1 h.2.1)]
  split
  · simp [zero, five]
  · rfl

theorem resume_good (body : List Tree) : ∀ (fuel : Nat) (here : Bool) (b : SPos) (i : Nat) (a : Arrival),
    b.length % 2 = 0 → Resumes body b i → resumeCore body fuel here b i = some a → Good body a := by
  intro fuel
  induction fuel with
  | zero => intro here b i a _ _ h; simp [resumeCore] at h
  | succ fuel ih =>
    intro here b i a even resumes h
    rw [resumeCore] at h
    cases block : blockAt body b with
    | none => simp [block] at h
    | some ss =>
      simp only [block] at h
      generalize headerEq : (if (i == 0 && isLoopBody body b) = true then [Passed.header b.dropLast] else []) =
        header at h
      have headed : headerOf header = if i = 0 ∧ isLoopBody body b = true then some b.dropLast else none := by
        subst headerEq
        by_cases c : i = 0 ∧ isLoopBody body b = true
        · simp [c, headerOf]
        · have : (i == 0 && isLoopBody body b) = false := by
            simpa using fun h => by
              cases hb : isLoopBody body b
              · rfl
              · exact absurd ⟨h, hb⟩ c
          simp [this, c, headerOf]
      have passedEq : headerOf (header ++ (leadingInvariants (ss.drop i) i).map
          fun j => Passed.invariant (b ++ [j])) = headerOf header := by
        rw [headerOf_append, headerOf_invariants, Option.or_none]
      have suffix : ∀ phase, phase ≠ 2 → phase ≠ 5 → ∀ q,
          headerOf (header ++ (leadingInvariants (ss.drop i) i).map
            fun j => Passed.invariant (b ++ [j])) = some q →
          headerTail (header ++ (leadingInvariants (ss.drop i) i).map
            fun j => Passed.invariant (b ++ [j])) = bodyStart body q phase := by
        intro phase two five q hit
        rw [passedEq, headed] at hit
        split at hit
        · rename_i yes
          obtain ⟨zero, loop⟩ := yes
          have last : b.getLast? = some 0 := by
            unfold isLoopBody at loop
            split at loop
            · assumption
            · cases loop
          have ne : b ≠ [] := by intro e; simp [e] at last
          have eq := List.dropLast_concat_getLast ne
          rw [List.getLast?_eq_some_getLast ne, Option.some.injEq] at last
          rw [last] at eq
          cases hit
          rw [← headerEq]
          simp [zero, loop, headerTail, bodyStart, two, five, eq, block]
        · cases hit
      -- A join at this level.
      have joinGood : ∀ s rest, joinsAt body b ss (firstRunnable (ss.drop i) i) = s :: rest →
          Good body ((b ++ [s], 5), header) := by
        intro s rest joins
        refine ⟨?_, joinsAt_runnable even block (by rw [joins]; exact List.mem_cons_self), ?_⟩
        · rw [headed]
          exact (entry_join block resumes joins).symm
        · intro q _
          rw [← headerEq]
          split <;> rfl
      have joinedGood : ∀ (k : Option Nat) (r : Option Arrival), k = firstRunnable (ss.drop i) i →
          (if here = true then
            match joinsAt body b ss k with
            | s :: _ => some ((b ++ [s], 5), header)
            | [] => r
          else r) = some a → (r = some a → Good body a) → Good body a := by
        intro k r same h good
        subst same
        split at h
        · split at h
          · rename_i s rest joins
            cases h
            exact joinGood s rest joins
          · exact good h
        · exact good h
      cases key : firstRunnable (ss.drop i) i with
      | some j =>
        have plain : Good body ((b ++ [j], 0), header ++ (leadingInvariants (ss.drop i) i).map
            fun j => Passed.invariant (b ++ [j])) := by
          refine ⟨?_, ?_, suffix 0 (by decide) (by decide)⟩
          · rw [passedEq, headed]
            exact (entry_first block resumes key).symm
          · obtain ⟨le, s, at', runs⟩ := first_some _ _ _ key
            rw [List.getElem?_drop, show i + (j - i) = j by omega] at at'
            exact ⟨s, by rw [stmtAt_snoc b body j even, block]; simpa using at', runs⟩
        simp only [key] at h
        exact joinedGood (some j) _ key.symm h fun h' => by cases h'; exact plain
      | none =>
        simp only [key] at h
        refine joinedGood none _ key.symm h fun h' => ?_
        clear h joinedGood
        cases last : b.getLast? with
        | none => simp [last] at h'
        | some k =>
          simp only [last] at h'
          have split : b = b.dropLast ++ [k] := by
            have ne : b ≠ [] := by intro e; simp [e] at last
            have := List.dropLast_concat_getLast ne
            rw [List.getLast?_eq_some_getLast ne, Option.some.injEq] at last
            rw [last] at this
            exact this.symm
          have odd : b.dropLast.length % 2 = 1 := by
            have := congrArg List.length split
            simp only [List.length_append, List.length_singleton] at this
            omega
          -- What the walk passes on this level holds no header once it
          -- is past the block's start.
          have noLoop : prodAt body b.dropLast ≠ some "loop_stmt" → isLoopBody body b = false := by
            intro ne
            unfold isLoopBody
            unfold prodAt at ne
            split
            · rename_i s _ eq
              simp only [eq, Option.map_some, ne_eq, Option.some.injEq] at ne
              simpa using ne
            · rfl
          have past : ∀ (a' : Arrival), Good body a' → headerOf header = none →
              Good body (a'.1, (header ++ (leadingInvariants (ss.drop i) i).map
                fun j => Passed.invariant (b ++ [j])) ++ a'.2) := by
            intro a' good none'
            refine ⟨?_, good.2, ?_⟩
            · show headerOf (_ ++ a'.2) = _
              rw [headerOf_append, passedEq, none', Option.none_or]
              exact good.1
            · intro q hit
              rw [headerOf_append, passedEq, none', Option.none_or] at hit
              rw [tail_append (passedEq.trans none')]
              exact good.suffix q hit
          have runs : ∀ p : String, prodAt body b.dropLast = some p → p ≠ "invariant_stmt" →
              Runnable body b.dropLast := by
            intro p prod ne
            unfold prodAt at prod
            cases eq : stmtAt body b.dropLast with
            | none => simp [eq] at prod
            | some s =>
              simp only [eq, Option.map_some, Option.some.injEq] at prod
              exact ⟨s, eq, prod ▸ ne⟩
          have other : ∀ p phase : _, prodAt body b.dropLast = some p → p ≠ "invariant_stmt" →
              p ≠ "loop_stmt" → phase = 3 ∨ phase = 7 →
              Good body ((b.dropLast, phase), header ++ (leadingInvariants (ss.drop i) i).map
                fun j => Passed.invariant (b ++ [j])) := by
            intro p phase prod ne nl ph
            refine ⟨?_, runs p prod ne, suffix phase (by omega) (by omega)⟩
            have body' : isLoopBody body b = false := noLoop (by rw [prod]; simpa using nl)
            rw [passedEq, headed]
            simp only [body', Bool.false_eq_true, and_false, ite_false]
            refine (entryLoop_none (by omega) ?_ (by omega) (by omega)).symm
            intro e
            simp only [emptyBodyPhase] at e
            omega
          change (match prodAt body b.dropLast with
            | some "loop_stmt" =>
              if (firstRunnable ss 0).isSome = true then
                (resumeCore body fuel true b 0).map fun (t, more) =>
                  (t, (header ++ (leadingInvariants (ss.drop i) i).map
                    fun j => Passed.invariant (b ++ [j])) ++ more)
              else some ((b.dropLast, emptyBodyPhase), header ++ (leadingInvariants (ss.drop i) i).map
                fun j => Passed.invariant (b ++ [j]))
            | some "for_stmt" => some ((b.dropLast, 3), header ++ (leadingInvariants (ss.drop i) i).map
                fun j => Passed.invariant (b ++ [j]))
            | some "atomic_stmt" => some ((b.dropLast, 7), header ++ (leadingInvariants (ss.drop i) i).map
                fun j => Passed.invariant (b ++ [j]))
            | some "if_stmt" | some "match_stmt" =>
              (resumeCore body fuel true b.dropLast.dropLast (b.dropLast.getLast?.getD 0 + 1)).map
                fun (t, more) => (t, (header ++ (leadingInvariants (ss.drop i) i).map
                  fun j => Passed.invariant (b ++ [j])) ++ more)
            | _ => none) = some a at h'
          split at h'
          · rename_i prod
            split at h'
            · rename_i some0
              have i0 : i ≠ 0 := by
                intro e
                rw [e, List.drop_zero] at key
                rw [key] at some0
                simp at some0
              cases inner : resumeCore body fuel true b 0 with
              | none => simp [inner] at h'
              | some r =>
                simp only [inner, Option.map_some, Option.some.injEq] at h'
                subst h'
                exact past r (ih true b 0 r even (fun _ _ => .inl rfl) inner)
                  (by rw [headed]; simp [i0])
            · rename_i none0
              have first0 : firstRunnable ss 0 = none := by simpa using none0
              have i0 : i = 0 := by
                rcases resumes ss block with e | ⟨j, _, s, at', run⟩
                · exact e
                · obtain ⟨_, first, _⟩ := first_before ss 0 j s at' run
                  rw [first0] at first
                  cases first
              have k0 : k = 0 := loop_block (split ▸ block) prod
              have loopBody : isLoopBody body b = true := by
                unfold prodAt at prod
                cases eq : stmtAt body b.dropLast with
                | none => simp [eq] at prod
                | some s =>
                  simp only [eq, Option.map_some, Option.some.injEq] at prod
                  simp [isLoopBody, last, k0, eq, prod]
              cases h'
              refine ⟨?_, runs _ prod (by decide), suffix emptyBodyPhase (by decide) (by decide)⟩
              rw [passedEq, headed, ite_eq_left ⟨i0, loopBody⟩]
              have inner : blockAt body (b.dropLast ++ [0]) = some ss := by
                rw [← k0, ← split]; exact block
              simp only [entryLoop, show emptyBodyPhase ≠ 2 by decide, false_and, ite_false, prod, inner,
                Option.bind_some, first0, and_self, ite_true]
          · rename_i prod
            cases h'
            exact other _ 3 prod (by decide) (by decide) (.inl rfl)
          · rename_i prod
            cases h'
            exact other _ 7 prod (by decide) (by decide) (.inr rfl)
          all_goals
            first
            | simp at h'; done
            | rename_i prod
              have nl : prodAt body b.dropLast ≠ some "loop_stmt" := by rw [prod]; decide
              have run : Runnable body b.dropLast := runs _ prod (by decide)
              have evenQ : b.dropLast.dropLast.length % 2 = 0 := by
                simp only [List.length_dropLast] at odd ⊢
                omega
              have resumesQ : Resumes body b.dropLast.dropLast (b.dropLast.getLast?.getD 0 + 1) := by
                intro ss' block'
                obtain ⟨s, at', ne⟩ := run
                have ne0 : b.dropLast ≠ [] := by intro e; simp [e] at odd
                have q : b.dropLast = b.dropLast.dropLast ++ [b.dropLast.getLast?.getD 0] := by
                  rw [List.getLast?_eq_some_getLast ne0, Option.getD_some]
                  exact (List.dropLast_concat_getLast ne0).symm
                have at'' : stmtAt body (b.dropLast.dropLast ++ [b.dropLast.getLast?.getD 0]) = some s :=
                  q ▸ at'
                rw [stmtAt_snoc _ _ _ evenQ, block'] at at''
                exact .inr ⟨_, Nat.lt_succ_self _, s, by simpa using at'', ne⟩
              have body' : isLoopBody body b = false := noLoop nl
              cases inner : resumeCore body fuel true b.dropLast.dropLast
                  (b.dropLast.getLast?.getD 0 + 1) with
              | none => simp [inner] at h'
              | some r =>
                simp only [inner, Option.map_some, Option.some.injEq] at h'
                subst h'
                exact past r (ih true _ _ r evenQ resumesQ inner)
                  (by rw [headed]; simp [body'])

theorem following_good {body : List Tree} {pos : SPos} {a : Arrival} (runs : Runnable body pos)
    (h : followingWith body pos = some a) : Good body a := by
  obtain ⟨s, at', ne⟩ := runs
  have odd := stmtAt_length pos body s at'
  have ne0 : pos ≠ [] := by intro e; simp [e] at odd
  have q : pos = pos.dropLast ++ [pos.getLast?.getD 0] := by
    rw [List.getLast?_eq_some_getLast ne0, Option.getD_some]
    exact (List.dropLast_concat_getLast ne0).symm
  have even : pos.dropLast.length % 2 = 0 := by
    simp only [List.length_dropLast]
    omega
  refine resume_good body _ true _ _ a even (fun ss block => .inr ?_) h
  have at'' : stmtAt body (pos.dropLast ++ [pos.getLast?.getD 0]) = some s := q ▸ at'
  rw [stmtAt_snoc _ _ _ even, block] at at''
  exact ⟨_, Nat.lt_succ_self _, s, by simpa using at'', ne⟩

theorem enter_good {body : List Tree} {q : SPos} {k : Nat} {a : Arrival} (odd : q.length % 2 = 1)
    (h : enterWith body q k = some a) : Good body a := by
  refine resume_good body _ true _ _ a ?_ (fun _ _ => .inl rfl) h
  simp only [List.length_append, List.length_singleton]
  omega

theorem joinTarget_good {body : List Tree} {b : SPos} {ss : List Tree} {key : Option Nat} {a : Arrival}
    (even : b.length % 2 = 0) (block : blockAt body b = some ss)
    (valid : ∀ n, key = some n → n ≤ ss.length) (h : joinTarget body b ss key = some a) : Good body a := by
  refine resume_good body _ false _ _ a even (fun ss' block' => ?_) h
  rw [block] at block'
  cases block'
  have le : key.getD ss.length ≤ ss.length := by
    cases key with
    | none => simp
    | some n => simpa using valid n rfl
  generalize key.getD ss.length = endAt at le ⊢
  generalize proofsEq : (ss.take endAt).reverse.takeWhile (·.stmt.prod == "invariant_stmt") = proofs
  generalize iEq : endAt - proofs.length = i
  cases i with
  | zero => exact .inl rfl
  | succ i =>
    refine .inr ⟨i, Nat.lt_succ_self _, ?_⟩
    have len : (ss.take endAt).reverse.length = endAt := by simp [List.length_take]; omega
    have short : proofs.length < (ss.take endAt).reverse.length := by omega
    have split := List.takeWhile_append_dropWhile
      (p := fun s : Tree => s.stmt.prod == "invariant_stmt") (l := (ss.take endAt).reverse)
    rw [proofsEq] at split
    cases rest : (ss.take endAt).reverse.dropWhile (·.stmt.prod == "invariant_stmt") with
    | nil =>
      rw [rest, List.append_nil] at split
      rw [← split] at short
      omega
    | cons x more =>
      have run : x.stmt.prod ≠ "invariant_stmt" := by
        have := List.head?_dropWhile_not (fun s : Tree => s.stmt.prod == "invariant_stmt")
          (ss.take endAt).reverse
        rw [rest] at this
        simpa using this
      refine ⟨x, ?_, run⟩
      have at' : (ss.take endAt).reverse[proofs.length]? = some x := by
        rw [← split, rest]
        simp
      rw [List.getElem?_reverse (by simpa using short), List.length_take,
        show min endAt ss.length - 1 - proofs.length = i by omega,
        List.getElem?_take_of_lt (by omega)] at at'
      exact at'

end Kernel.DescribeProof.Formed
