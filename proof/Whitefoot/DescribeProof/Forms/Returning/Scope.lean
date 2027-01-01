module

public import Whitefoot.DescribeProof.Formed.Entered
public import Whitefoot.DescribeProof.RootTypes.Backed
public import Whitefoot.DescribeProof.RootTypes.Names
public import Whitefoot.DescribeProof.Forms.Edges

/-!
# The scope where a walk arrives (part L8, #2124)

A walk between two statements brings no binding into scope. What is in scope
where it arrives is in scope where it starts: before index `j` of the block it
resumes in (`walk_scope`). So past a statement are the bindings that were in
scope before it and those it binds (`following_scope`), and at the start of its
block `k` are those and what it binds inside that block (`enter_scope`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Scope

open _root_.Kernel.DescribeProof.Formed
open _root_.Kernel.FormsProof (leavingScope)

/-! ## What a statement's block has in scope -/

theorem mem_lets : ∀ (ss : List Tree) (b : SPos) (j i : Nat) (env : List (String × String)) (e : String × String),
    e ∈ letsBefore ss b j i env ↔
      e ∈ env ∨ ∃ n s, ss[n]? = some s ∧ j + n < i ∧ e.1 ∈ bindsAfter s ∧ e.2 = binderName e.1 (b ++ [j + n])
  | [], _, _, _, _, _ => by simp [letsBefore]
  | s :: rest, b, j, i, env, e => by
    simp only [letsBefore]
    split
    · rename_i lt
      rw [mem_lets rest b (j + 1) i _ e, List.mem_append]
      constructor
      · rintro ((mem | mem) | ⟨n, t, at', lt', binds, eq⟩)
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
          exact .inr ⟨0, s, rfl, lt, List.mem_reverse.1 hx, rfl⟩
        · exact .inl mem
        · refine .inr ⟨n + 1, t, by simpa using at', by omega, binds, ?_⟩
          rw [eq, show j + 1 + n = j + (n + 1) by omega]
      · rintro (mem | ⟨n, t, at', lt', binds, eq⟩)
        · exact .inl (.inr mem)
        · cases n with
          | zero =>
            cases at'
            refine .inl (.inl (List.mem_map.2 ⟨e.1, List.mem_reverse.2 binds, ?_⟩))
            exact Prod.ext rfl eq.symm
          | succ n =>
            refine .inr ⟨n, t, by simpa using at', by omega, binds, ?_⟩
            rw [eq, show j + 1 + n = j + (n + 1) by omega]
    · rename_i ge
      constructor
      · exact .inl
      · rintro (mem | ⟨n, _, _, lt', _⟩)
        · exact mem
        · omega

/-- The scope inside the block `k` of the statement at `pos`. -/
theorem scope_inside (keeps : Tree → SPos → List (String × String)) : ∀ (pos : SPos) (ss : List Tree) (b : SPos)
    (env : List (String × String)) {s : Tree} {k : Nat} {blk : List Tree}, stmtAt ss pos = some s →
    (blocksOf s)[k]? = some blk → ∀ j,
    scopeIn keeps ss b (pos ++ [k, j]) env =
      letsBefore blk (b ++ pos ++ [k]) 0 j (boundIn s k (b ++ pos ++ [k]) ++
        (keeps s (b ++ pos) ++ scopeIn keeps ss b pos env))
  | [], _, _, _, _, _, _, h, _, _ => by simp [stmtAt] at h
  | [i], ss, b, env, s, k, blk, h, hb, j => by
    have h : ss[i]? = some s := h
    have shape : b ++ [i] ++ [k] = b ++ [i, k] := List.append_assoc b [i] [k]
    show scopeIn _ ss b [i, k, j] env = _
    rw [shape]
    simp only [scopeIn, h, hb]
  | i :: k' :: rest, ss, b, env, s, k, blk, h, hb, j => by
    simp only [stmtAt] at h
    split at h
    · next s0 hs =>
      split at h
      · next blk0 hk =>
        have shape : b ++ i :: k' :: rest = b ++ [i, k'] ++ rest := (List.append_assoc b [i, k'] rest).symm
        show scopeIn _ ss b (i :: k' :: (rest ++ [k, j])) env = _
        rw [shape]
        simp only [scopeIn, hs, hk]
        exact scope_inside keeps rest blk0 (b ++ [i, k']) _ h hb j
      · cases h
    · cases h

/-- The captures a counted loop keeps in scope around its body. -/
def captured (s : Tree) (q : SPos) : List String := if s.stmt.prod == "for_stmt" then countedCaptures q else []

/-- The roots in scope before index `j` of the block at `b`. -/
abbrev before (f : SourceFn) (b : SPos) (j : Nat) : List String := rootsBefore f (b ++ [j])

variable {f : SourceFn}

/-- What is in scope before index `j` of a block is in scope at its start, or
bound by a statement before the index. -/
theorem mem_before {b : SPos} {ss : List Tree} (block : blockAt f.body b = some ss) {j : Nat} {z : String} :
    z ∈ before f b j ↔ z ∈ before f b 0 ∨
      ∃ n s x, ss[n]? = some s ∧ n < j ∧ x ∈ bindsAfter s ∧ z = binderName x (b ++ [n]) := by
  have all : ∃ env : List (String × String), ∀ j, before f b j = (letsBefore ss b 0 j env).map (·.2) := by
    rcases List.eq_nil_or_concat b with rfl | ⟨q, k, rfl⟩
    · cases block
      exact ⟨_, fun j => rfl⟩
    · rw [List.concat_eq_append] at block ⊢
      rw [blockAt_snoc] at block
      obtain ⟨s, at', blk⟩ := Option.bind_eq_some_iff.1 block
      have inner : ∀ keeps env0, ∃ env, ∀ j, scopeIn keeps f.body [] (q ++ [k] ++ [j]) env0 =
          letsBefore ss (q ++ [k]) 0 j env := fun keeps env0 =>
        ⟨boundIn s k (q ++ [k]) ++ (keeps s q ++ scopeIn keeps f.body [] q env0), fun j => by
          rw [List.append_assoc]
          exact scope_inside keeps q f.body [] env0 at' blk j⟩
      obtain ⟨env, is⟩ := inner
        (fun s q => if s.stmt.prod == "for_stmt" then (countedCaptures q).map fun x => (x, x) else [])
        (f.params.reverse.map fun p => (p, p))
      exact ⟨env, fun j => congrArg (List.map fun e : String × String => e.2) (is j)⟩
  obtain ⟨env, is⟩ := all
  have zero : before f b 0 = env.map (·.2) := by rw [is, RootTypes.lets_zero]
  rw [zero, is, List.mem_map, List.mem_map]
  constructor
  · rintro ⟨e, mem, rfl⟩
    rcases (mem_lets ss b 0 j env e).1 mem with mem | ⟨n, s, at', lt, binds, eq⟩
    · exact .inl ⟨e, mem, rfl⟩
    · exact .inr ⟨n, s, e.1, at', by omega, binds, by rw [eq, Nat.zero_add]⟩
  · rintro (⟨e, mem, rfl⟩ | ⟨n, s, x, at', lt, binds, rfl⟩)
    · exact ⟨e, (mem_lets ss b 0 j env e).2 (.inl mem), rfl⟩
    · exact ⟨(x, binderName x (b ++ [n])),
        (mem_lets ss b 0 j env _).2 (.inr ⟨n, s, at', by omega, binds, by rw [Nat.zero_add]⟩), rfl⟩

/-- At the start of a block of a statement are what the statement binds there,
what it keeps around it and the scope before the statement. -/
theorem mem_inside {q : SPos} {k : Nat} {s : Tree} {ss : List Tree} (stands : stmtAt f.body q = some s)
    (block : (blocksOf s)[k]? = some ss) {z : String} :
    z ∈ before f (q ++ [k]) 0 ↔
      z ∈ (boundIn s k (q ++ [k])).map (·.2) ∨ z ∈ captured s q ∨ z ∈ rootsBefore f q := by
  have is := scope_inside (fun s q => if s.stmt.prod == "for_stmt" then (countedCaptures q).map fun x => (x, x) else [])
    q f.body [] (f.params.reverse.map fun p => (p, p)) stands block 0
  have kept : (if s.stmt.prod == "for_stmt" then (countedCaptures q).map fun x => (x, x) else []).map (·.2) =
      captured s q := by
    unfold captured
    split
    · simp [Function.comp_def]
    · rfl
  have shape : before f (q ++ [k]) 0 =
      (boundIn s k (q ++ [k])).map (·.2) ++ (captured s q ++ rootsBefore f q) := by
    show rootsBefore f (q ++ [k] ++ [0]) = _
    unfold rootsBefore
    rw [List.append_assoc]
    refine (congrArg (List.map (·.2)) is).trans ?_
    rw [RootTypes.lets_zero, List.map_append, List.map_append]
    exact congrArg _ (congrArg (· ++ _) kept)
  rw [shape, List.mem_append, List.mem_append]

/-- A block's scope only grows. -/
theorem before_mono {b : SPos} {ss : List Tree} (block : blockAt f.body b = some ss) {i j : Nat} (le : i ≤ j)
    {z : String} (h : z ∈ before f b i) : z ∈ before f b j := by
  rcases (mem_before block).1 h with h | ⟨n, s, x, at', lt, binds, eq⟩
  · exact (mem_before block).2 (.inl h)
  · exact (mem_before block).2 (.inr ⟨n, s, x, at', by omega, binds, eq⟩)

/-- A statement that binds names is a `let`, wrapped or not. -/
theorem stmt_binds {s : Tree} {x : String} (h : x ∈ bindsAfter s) :
    s.stmt.prod = "let_stmt" ∧ x ∈ bindsAfter s.stmt := by
  have kind : s.stmt.prod = "let_stmt" := by
    by_cases is : s.stmt.prod = "let_stmt"
    · exact is
    · simp [bindsAfter, is] at h
  refine ⟨kind, ?_⟩
  have again : s.stmt.stmt = s.stmt := RootTypes.stmt_same (by rw [kind]; decide)
  unfold bindsAfter at h ⊢
  rw [again]
  exact h

/-- The bindings the statement at a position makes for those after it in its
block. -/
def own (f : SourceFn) (pos : SPos) : List String :=
  match stmtAt f.body pos with
  | some s => (bindsAfter s).map (binderName · pos)
  | none => []

theorem own_none {pos : SPos} {s : Tree} (stands : stmtAt f.body pos = some s) (other : s.stmt.prod ≠ "let_stmt") :
    own f pos = [] := by
  unfold own
  rw [stands]
  simp [bindsAfter, other]

/-- Past a statement are its bindings and the scope before it. -/
theorem before_step {b : SPos} {ss : List Tree} (even : b.length % 2 = 0) (block : blockAt f.body b = some ss) {n : Nat}
    {z : String} (h : z ∈ before f b (n + 1)) : z ∈ own f (b ++ [n]) ∨ z ∈ rootsBefore f (b ++ [n]) := by
  rcases (mem_before block).1 h with h | ⟨m, s, x, at', lt, binds, eq⟩
  · exact .inr ((mem_before block).2 (.inl h))
  · by_cases same : m = n
    · subst same
      refine .inl ?_
      have stands : stmtAt f.body (b ++ [m]) = some s := by
        rw [stmtAt_snoc b f.body m even, block]
        exact at'
      unfold own
      rw [stands]
      exact List.mem_map.2 ⟨x, binds, eq.symm⟩
    · exact .inr ((mem_before block).2 (.inr ⟨m, s, x, at', by omega, binds, eq⟩))

/-- An invariant statement binds nothing, so the scope before the first
statement to run is that before the invariants it follows. -/
theorem before_first {b : SPos} {ss : List Tree} (block : blockAt f.body b = some ss) {j : Nat} {z : String}
    (h : z ∈ before f b ((firstRunnable (ss.drop j) j).getD ss.length)) : z ∈ before f b j := by
  rcases (mem_before block).1 h with h | ⟨n, s, x, at', lt, binds, eq⟩
  · exact (mem_before block).2 (.inl h)
  · by_cases le : n < j
    · exact (mem_before block).2 (.inr ⟨n, s, x, at', le, binds, eq⟩)
    · exfalso
      have runs : s.stmt.prod ≠ "invariant_stmt" := by rw [(stmt_binds binds).1]; decide
      obtain ⟨m, first, le'⟩ := first_before (ss.drop j) j (n - j) s
        (by rw [List.getElem?_drop, show j + (n - j) = n by omega]; exact at') runs
      rw [first, Option.getD_some] at lt
      omega

/-! ## The scope at a point -/

variable {pos : SPos} {s0 : Tree}

/-- What the scope at the phases of a statement has before its end. -/
theorem info_at (stands : stmtAt f.body pos = some s0) :
    ∃ i, posInfo f pos = some i ∧ i.stmt = s0.stmt ∧ i.here = scopeOfPoint f pos 0 ∧ i.header = scopeOfPoint f pos 2 ∧
      i.site = (match spawnBinding? s0.stmt with
        | some (x, _) => siteScope f pos x
        | none => []) := by
  unfold posInfo
  rw [stands]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem mem_own (stands : stmtAt f.body pos = some s0) {z : String}
    (h : z ∈ (bindsAfter s0).reverse.map (binderName · pos)) : z ∈ own f pos := by
  obtain ⟨x, mem, eq⟩ := List.mem_map.1 h
  unfold own
  rw [stands]
  exact List.mem_map.2 ⟨x, List.mem_reverse.1 mem, eq⟩

theorem mem_here (stands : stmtAt f.body pos = some s0) {z : String} (h : z ∈ scopeOfPoint f pos 0) :
    z ∈ own f pos ∨ z ∈ rootsBefore f pos := by
  unfold scopeOfPoint at h
  rw [stands] at h
  simp only [show decide ((0 : Nat) ≥ 2) = false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  exact (List.mem_append.1 h).imp_left (mem_own stands)

theorem here_mem {phase : Nat} {z : String} (h : z ∈ rootsBefore f pos) : z ∈ scopeOfPoint f pos phase := by
  unfold scopeOfPoint
  exact List.mem_append_right _ h

/-- Where the statement at `pos` starts is what is in scope before it, but its
own bindings. -/
theorem start_mem (stands : stmtAt f.body pos = some s0) {z : String} (h : z ∈ leavingScope f pos 0) :
    z ∈ rootsBefore f pos ∧ z ∉ own f pos := by
  obtain ⟨i, info, stmt, here, _⟩ := info_at stands
  unfold leavingScope at h
  rw [ite_eq_left (beq_self_eq_true 0), info] at h
  dsimp only at h
  rw [List.mem_filter, here, stmt, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at h
  have no : z ∉ own f pos := by
    intro mem
    unfold own at mem
    rw [stands] at mem
    obtain ⟨x, binds, eq⟩ := List.mem_map.1 mem
    exact h.2 (List.mem_map.2 ⟨x, (stmt_binds binds).2, eq⟩)
  exact ⟨(mem_here stands h.1).resolve_left no, no⟩

theorem mem_start (stands : stmtAt f.body pos = some s0) (bare : s0.stmt.stmt = s0.stmt) {z : String}
    (h : z ∈ rootsBefore f pos) (no : z ∉ own f pos) : z ∈ leavingScope f pos 0 := by
  obtain ⟨i, info, stmt, here, _⟩ := info_at stands
  unfold leavingScope
  rw [ite_eq_left (beq_self_eq_true 0), info]
  dsimp only
  rw [List.mem_filter, here, stmt, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
  refine ⟨here_mem h, fun mem => no ?_⟩
  obtain ⟨x, binds, eq⟩ := List.mem_map.1 mem
  unfold own
  rw [stands]
  refine List.mem_map.2 ⟨x, ?_, eq⟩
  unfold bindsAfter at binds ⊢
  rw [bare] at binds
  exact binds

/-- The scope at a later phase that is of no join and of no atomic block's
completion. -/
theorem mem_phase {phase : Nat} (stands : stmtAt f.body pos = some s0) (low : phase < 20) (zero : phase ≠ 0)
    (five : phase ≠ 5) (six : phase ≠ 6) (around : [4, 9, 12, 13, 14].contains phase = false ∨
      atomicAround f.body pos = none) :
    leavingScope f pos phase = if 2 ≤ phase then scopeOfPoint f pos 2 else scopeOfPoint f pos 0 := by
  obtain ⟨i, info, _, here, header, _⟩ := info_at stands
  have away : (if [4, 9, 12, 13, 14].contains phase then atomicAround f.body pos else none) = none := by
    rcases around with no | no
    · rw [no]
      rfl
    · rw [no]
      split <;> rfl
  have site : (phase == 5 || phase == 6) = false := by
    rw [beq_eq_false_iff_ne.2 five, beq_eq_false_iff_ne.2 six]
    rfl
  have early : ¬ leavePhase 0 ≤ phase := by
    unfold leavePhase
    omega
  unfold leavingScope
  rw [ite_eq_right (by simpa using zero)]
  unfold pointScopeBy
  rw [ite_eq_right early, away]
  dsimp only
  rw [info]
  dsimp only
  rw [site, ite_eq_right Bool.false_ne_true, here, header]

/-- What a point's scope past its statement's start has. -/
theorem mem_header (stands : stmtAt f.body pos = some s0) {z : String} (h : z ∈ scopeOfPoint f pos 2) :
    (z ∈ own f pos ∨ z ∈ rootsBefore f pos) ∨
      (s0.stmt.prod = "for_stmt" ∧ (z ∈ (boundIn s0 0 (pos ++ [0])).map (·.2) ∨ z ∈ captured s0 pos)) ∨
      (s0.stmt.prod = "atomic_stmt" ∧ z ∈ (boundIn s0 0 (pos ++ [0])).map (·.2)) := by
  unfold scopeOfPoint at h
  rw [stands] at h
  simp only [show decide ((2 : Nat) ≥ 2) = true from rfl, Bool.and_true] at h
  rcases List.mem_append.1 h with h | h
  · split at h
    · rename_i loop
      refine .inr (.inl ⟨eq_of_beq loop, ?_⟩)
      unfold captured
      rw [ite_eq_left loop]
      exact List.mem_append.1 h
    · split at h
      · rename_i atomic
        exact .inr (.inr ⟨eq_of_beq atomic, h⟩)
      · exact .inl (.inl (mem_own stands h))
  · exact .inl (.inr h)

/-- The scope of a counted loop's header and of an atomic statement's end has
what the start of the statement's block has. -/
theorem header_inside {ss : List Tree} (stands : stmtAt f.body pos = some s0)
    (kind : s0.stmt.prod = "for_stmt" ∨ s0.stmt.prod = "atomic_stmt") (block : (blocksOf s0)[0]? = some ss) {z : String} :
    z ∈ scopeOfPoint f pos 2 ↔ z ∈ before f (pos ++ [0]) 0 := by
  rw [mem_inside stands block]
  unfold scopeOfPoint
  rw [stands]
  simp only [show decide ((2 : Nat) ≥ 2) = true from rfl, Bool.and_true, List.mem_append]
  unfold captured
  rcases kind with is | is
  · simp [is, or_assoc]
  · simp [is]

/-- The scope at the join point of a starting call: that before its join
site. -/
theorem mem_site {b : SPos} {ss : List Tree} {key : Option Nat} {s : Nat} {phase : Nat} (even : b.length % 2 = 0)
    (block : blockAt f.body b = some ss) (joins : s ∈ joinsAt f.body b ss key) (is : phase = 5 ∨ phase = 6) {z : String} :
    z ∈ leavingScope f (b ++ [s]) phase ↔ z ∈ before f b (key.getD ss.length) := by
  obtain ⟨t, x, ck, at', spawn, site⟩ := mem_joinsAt joins
  have stands : stmtAt f.body (b ++ [s]) = some t := by
    rw [stmtAt_snoc b f.body s even, block]
    exact at'
  obtain ⟨i, info, _, _, _, atSite⟩ := info_at stands
  have again : spawnBinding? t.stmt = some (x, ck) := by
    have bare : t.stmt.stmt = t.stmt := RootTypes.stmt_same (by rw [spawnBinding_prod spawn]; decide)
    unfold spawnBinding? at spawn ⊢
    rw [bare]
    exact spawn
  rw [again] at atSite
  have scope : leavingScope f (b ++ [s]) phase = siteScope f (b ++ [s]) x := by
    unfold leavingScope pointScopeBy
    rcases is with rfl | rfl <;> simp [leavePhase, info, atSite]
  rw [scope]
  unfold siteScope
  dsimp only
  rw [List.dropLast_concat, block]
  dsimp only
  rw [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some, site]
  cases key with
  | some n => rfl
  | none =>
    have bound := (List.getElem?_eq_some_iff.1 at').1
    show z ∈ scopeOfPoint f (b ++ [ss.length - 1]) 0 ↔ z ∈ before f b ss.length
    obtain ⟨u, hu⟩ : ∃ u, ss[ss.length - 1]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have standsLast : stmtAt f.body (b ++ [ss.length - 1]) = some u := by
      rw [stmtAt_snoc b f.body _ even, block]
      exact hu
    constructor
    · intro h
      rcases mem_here standsLast h with h | h
      · unfold own at h
        rw [standsLast] at h
        obtain ⟨y, binds, eq⟩ := List.mem_map.1 h
        exact (mem_before block).2 (.inr ⟨_, u, y, hu, by omega, binds, eq.symm⟩)
      · exact before_mono block (by omega) h
    · intro h
      unfold scopeOfPoint
      rw [standsLast]
      simp only [show decide ((0 : Nat) ≥ 2) = false from rfl, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rcases (mem_before block).1 h with h | ⟨m, s', y, hm, lt, binds, eq⟩
      · exact List.mem_append_right _ ((mem_before block).2 (.inl h))
      · by_cases same : m = ss.length - 1
        · subst same
          rw [hu] at hm
          cases hm
          exact List.mem_append_left _ (List.mem_map.2 ⟨y, List.mem_reverse.2 binds, eq.symm⟩)
        · exact List.mem_append_right _ ((mem_before block).2 (.inr ⟨m, s', y, hm, by omega, binds, eq⟩))

end Kernel.DescribeProof.Scope
