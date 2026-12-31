module

public import Whitefoot.DescribeProof.Formed.Later

/-!
# Which starting calls a point still owes a join

A binding statement's starting call is owed a join from its start to its join
point [WAIT-3]. `outstanding` reads off a function's body, at a point, the
calls started before it whose join site lies past it, in its own block and in
each block around it. A walk that goes on from a place in a block owes at the
point it arrives at what is owed at that place (`resume_owed`): it passes no
join site without going to its first join point. So a join point removes its
own call, a start adds its own, and an edge that only goes on changes nothing.
-/

@[expose] public section


namespace Kernel

open DescribeProof.Formed

/-- The index a join site stands at in its block, its length at its end. -/
def siteIndex (body : List Tree) (b : SPos) (ss : List Tree) (s : Nat) (x : String) : Nat :=
  (siteKey ss (joinSiteOf body b ss s x)).getD ss.length

/-- Of the binding statements' starting calls of the block at `b`, those owed
a join at a point of its statement `i`: the calls before it whose join site
lies past it. At a join point (phases 5 and 6) control stands at the site: of
the site's own calls, those joined before it are gone. -/
def owedAt (body : List Tree) (b : SPos) (i phase : Nat) : List SPos :=
  match blockAt body b with
  | none => []
  | some ss =>
    let sites : List (Nat × Nat) := ss.zipIdx.filterMap fun (s, j) =>
      (spawnBinding? s).map fun (x, _) => (j, siteIndex body b ss j x)
    let owed := sites.filter fun (j, k) =>
      if phase == 5 || phase == 6 then
        sites.any fun (n, at') => n == i && (decide (j < at' ∧ at' < k) || phase == 5 && k == at' && decide (i ≤ j))
      else decide (j < i ∧ i < k)
    owed.map fun (j, _) => b ++ [j]

-- spec WAIT-3 9dd439ed7b3159fa
/-- The positions of the binding statements whose starting calls a point still
owes a join [WAIT-3], those of the blocks around it included. -/
def outstanding (body : List Tree) (pos : SPos) (phase : Nat) : List SPos :=
  (enclosing pos).flatMap (fun q => owedAt body q.dropLast (q.getLast?.getD 0) 0) ++
    owedAt body pos.dropLast (pos.getLast?.getD 0) phase

namespace OwedJoins

/-- The statement `j` of the block at `b` binds a starting call that is joined
at index `k` of the block. -/
def JoinedAt (body : List Tree) (b : SPos) (j k : Nat) : Prop :=
  ∃ ss t x ck, blockAt body b = some ss ∧ ss[j]? = some t ∧ spawnBinding? t = some (x, ck) ∧
    siteIndex body b ss j x = k

/-- `owedAt`, of the call of statement `j`. -/
def AtLevel (body : List Tree) (b : SPos) (i phase j : Nat) : Prop :=
  ∃ k, JoinedAt body b j k ∧
    if phase = 5 ∨ phase = 6 then
      ∃ at', JoinedAt body b i at' ∧ (j < at' ∧ at' < k ∨ phase = 5 ∧ k = at' ∧ i ≤ j)
    else j < i ∧ i < k

/-- The call at `x` is owed a join in a block around the block at `b`. -/
def Outer (body : List Tree) (b x : SPos) : Prop :=
  ∃ a i c j k, b = a ++ i :: c ∧ a.length % 2 = 0 ∧ JoinedAt body a j k ∧ j < i ∧ i < k ∧ x = a ++ [j]

/-- `outstanding` as a condition on a position. -/
def Owed (body : List Tree) (pos : SPos) (phase : Nat) (x : SPos) : Prop :=
  Outer body pos.dropLast x ∨
    ∃ j, x = pos.dropLast ++ [j] ∧ AtLevel body pos.dropLast (pos.getLast?.getD 0) phase j

variable {body : List Tree} {b : SPos} {ss : List Tree} {i j k phase : Nat} {x : SPos}

theorem first_at (h : firstRunnable (ss.drop i) i = some k) :
    i ≤ k ∧ ∃ s, ss[k]? = some s ∧ s.stmt.prod ≠ "invariant_stmt" := by
  obtain ⟨le, s, at', runs⟩ := first_some _ _ _ h
  rw [List.getElem?_drop, show i + (k - i) = k by omega] at at'
  exact ⟨le, s, at', runs⟩

theorem index_lt {l : List Tree} {n : Nat} {s : Tree} (h : l[n]? = some s) : n < l.length :=
  (List.getElem?_eq_some_iff.1 h).1

/-- The first statement that runs from `i` on is at or before any that does. -/
theorem first_le {n : Nat} {s : Tree} (le : i ≤ n) (at' : ss[n]? = some s)
    (runs : s.stmt.prod ≠ "invariant_stmt") : (firstRunnable (ss.drop i) i).getD ss.length ≤ n := by
  have here : (ss.drop i)[n - i]? = some s := by
    rw [List.getElem?_drop, show i + (n - i) = n by omega]
    exact at'
  obtain ⟨m, first, before⟩ := first_before (ss.drop i) i (n - i) s here runs
  rw [first, Option.getD_some]
  omega

theorem JoinedAt.block (h : JoinedAt body b j k) (block : blockAt body b = some ss) :
    ∃ t x ck, ss[j]? = some t ∧ spawnBinding? t = some (x, ck) ∧ siteIndex body b ss j x = k := by
  obtain ⟨ss', t, x, ck, block', at', spawn, site⟩ := h
  rw [block] at block'
  cases block'
  exact ⟨t, x, ck, at', spawn, site⟩

theorem JoinedAt.runs (h : JoinedAt body b j k) (block : blockAt body b = some ss) :
    ∃ t, ss[j]? = some t ∧ t.stmt.prod ≠ "invariant_stmt" := by
  obtain ⟨t, x, ck, at', spawn, _⟩ := h.block block
  exact ⟨t, at', by rw [spawnBinding_prod spawn]; decide⟩

theorem JoinedAt.unique {k' : Nat} (h : JoinedAt body b j k) (h' : JoinedAt body b j k') : k = k' := by
  obtain ⟨ss, t, x, ck, block, at', spawn, site⟩ := h
  obtain ⟨t', x', ck', at'', spawn', site'⟩ := h'.block block
  rw [at'] at at''
  cases at''
  rw [spawn] at spawn'
  cases spawn'
  rw [← site, ← site']

/-- A call is joined after it is started. -/
theorem JoinedAt.lt (h : JoinedAt body b j k) : j < k := by
  obtain ⟨ss, t, x, ck, _, at', _, site⟩ := h
  unfold siteIndex at site
  cases key : siteKey ss (joinSiteOf body b ss j x) with
  | none =>
    rw [key, Option.getD_none] at site
    have := index_lt at'
    omega
  | some n =>
    rw [key, Option.getD_some] at site
    have := siteKey_after key
    omega

/-- A join site is the block's end or a statement that runs. -/
theorem JoinedAt.site (h : JoinedAt body b j k) (block : blockAt body b = some ss) :
    k = ss.length ∨ ∃ s, ss[k]? = some s ∧ s.stmt.prod ≠ "invariant_stmt" := by
  obtain ⟨t, x, ck, _, _, site⟩ := h.block block
  unfold siteIndex at site
  cases found : joinSiteOf body b ss j x with
  | blockEnd =>
    rw [found] at site
    exact .inl site.symm
  | before m =>
    rw [found] at site
    simp only [siteKey] at site
    cases first : firstRunnable (ss.drop m) m with
    | none =>
      rw [first] at site
      exact .inl site.symm
    | some n =>
      rw [first, Option.getD_some] at site
      subst site
      exact .inr (first_at first).2

theorem siteKey_at {s : JoinSite} {n : Nat} (h : siteKey ss s = some n) : n < ss.length := by
  cases s with
  | blockEnd => simp [siteKey] at h
  | before m =>
    obtain ⟨_, s, at', _⟩ := first_at (show firstRunnable (ss.drop m) m = some n from h)
    exact index_lt at'

/-- The calls joined on arriving at a key are those joined at its index. -/
theorem joins_iff {key : Option Nat} (block : blockAt body b = some ss) (valid : ∀ n, key = some n → n < ss.length) :
    j ∈ joinsAt body b ss key ↔ JoinedAt body b j (key.getD ss.length) := by
  constructor
  · intro h
    obtain ⟨t, x, ck, at', spawn, site⟩ := mem_joinsAt h
    exact ⟨ss, t, x, ck, block, at', spawn, by rw [siteIndex, site]⟩
  · intro h
    obtain ⟨t, x, ck, at', spawn, site⟩ := h.block block
    have same : siteKey ss (joinSiteOf body b ss j x) = key := by
      unfold siteIndex at site
      cases found : siteKey ss (joinSiteOf body b ss j x) with
      | none =>
        cases key with
        | none => rfl
        | some n =>
          rw [found] at site
          simp only [Option.getD_none, Option.getD_some] at site
          have := valid n rfl
          omega
      | some m =>
        have := siteKey_at found
        rw [found] at site
        cases key with
        | none =>
          simp only [Option.getD_none, Option.getD_some] at site
          omega
        | some n =>
          simp only [Option.getD_some] at site
          rw [site]
    simp only [joinsAt, List.mem_filter, List.mem_range, List.head?_drop, at', spawn, same, beq_self_eq_true,
      and_true]
    exact index_lt at'

theorem joins_sorted (body : List Tree) (b : SPos) (ss : List Tree) (key : Option Nat) :
    (joinsAt body b ss key).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem joins_head {key : Option Nat} {s : Nat} {rest : List Nat} (h : joinsAt body b ss key = s :: rest)
    (mem : j ∈ joinsAt body b ss key) : s ≤ j := by
  have sorted := joins_sorted body b ss key
  rw [h] at sorted mem
  rcases List.mem_cons.1 mem with rfl | mem
  · exact Nat.le_refl _
  · exact Nat.le_of_lt ((List.pairwise_cons.1 sorted).1 _ mem)

theorem atLevel_plain (five : phase ≠ 5) (six : phase ≠ 6) :
    AtLevel body b i phase j ↔ ∃ k, JoinedAt body b j k ∧ j < i ∧ i < k := by
  simp [AtLevel, five, six]

theorem owed_plain {pos : SPos} (five : phase ≠ 5) (six : phase ≠ 6) :
    Owed body pos phase x ↔ Owed body pos 0 x := by
  simp only [Owed, atLevel_plain five six, atLevel_plain (show (0 : Nat) ≠ 5 by decide) (show (0 : Nat) ≠ 6 by decide)]

theorem owed_snoc : Owed body (b ++ [i]) phase x ↔
    Outer body b x ∨ ∃ j, x = b ++ [j] ∧ AtLevel body b i phase j := by
  simp [Owed]

theorem split_tail {a c : SPos} {n m : Nat} (h : b ++ [n] = a ++ m :: c) :
    (c = [] ∧ b = a ∧ n = m) ∨ ∃ c', c = c' ++ [n] ∧ b = a ++ m :: c' := by
  rcases List.eq_nil_or_concat c with rfl | ⟨c', l, rfl⟩
  · have := List.append_inj' h rfl
    exact .inl ⟨rfl, this.1, by simpa using this.2⟩
  · have same : b ++ [n] = (a ++ m :: c') ++ [l] := by simpa using h
    have := List.append_inj' same rfl
    have eq : n = l := by simpa using this.2
    exact .inr ⟨c', by simp [eq], this.1⟩

/-- Around a block of the statement `n` of the block at `b` lies what the
statement owes. -/
theorem outer_two {c : Nat} (even : b.length % 2 = 0) :
    Outer body (b ++ [i, c]) x ↔ Outer body b x ∨ ∃ j, x = b ++ [j] ∧ AtLevel body b i 0 j := by
  simp only [atLevel_plain (show (0 : Nat) ≠ 5 by decide) (show (0 : Nat) ≠ 6 by decide)]
  constructor
  · rintro ⟨a, n, r, j, k, eq, evenA, joined, before, past, rfl⟩
    have eq' : (b ++ [i]) ++ [c] = a ++ n :: r := by simpa using eq
    rcases split_tail eq' with ⟨_, same, _⟩ | ⟨r', _, eq''⟩
    · rw [← same] at evenA
      simp only [List.length_append, List.length_singleton] at evenA
      omega
    · rcases split_tail eq'' with ⟨_, rfl, rfl⟩ | ⟨r'', _, eq3⟩
      · exact .inr ⟨j, rfl, k, joined, before, past⟩
      · exact .inl ⟨a, n, r'', j, k, eq3, evenA, joined, before, past, rfl⟩
  · rintro (⟨a, n, r, j, k, rfl, evenA, joined, before, past, rfl⟩ | ⟨j, rfl, k, joined, before, past⟩)
    · exact ⟨a, n, r ++ [i, c], j, k, by simp, evenA, joined, before, past, rfl⟩
    · exact ⟨b, i, [c], j, k, rfl, even, joined, before, past, rfl⟩

theorem snoc_of_statement {pos : SPos} {s : Tree} (at' : stmtAt body pos = some s) :
    pos = pos.dropLast ++ [pos.getLast?.getD 0] ∧ pos.dropLast.length % 2 = 0 := by
  have odd := stmtAt_length pos body s at'
  have ne : pos ≠ [] := by intro e; simp [e] at odd
  refine ⟨?_, by simp only [List.length_dropLast]; omega⟩
  rw [List.getLast?_eq_some_getLast ne, Option.getD_some]
  exact (List.dropLast_concat_getLast ne).symm

/-- Around a block of a statement lies what the statement owes. -/
theorem outer_statement {pos : SPos} {s : Tree} {c : Nat} (at' : stmtAt body pos = some s) :
    Outer body (pos ++ [c]) x ↔ Owed body pos 0 x := by
  obtain ⟨eq, even⟩ := snoc_of_statement at'
  have shape : pos ++ [c] = pos.dropLast ++ [pos.getLast?.getD 0, c] := by
    rw [show pos.dropLast ++ [pos.getLast?.getD 0, c] = (pos.dropLast ++ [pos.getLast?.getD 0]) ++ [c] by simp, ← eq]
  rw [shape, outer_two even]
  exact Iff.rfl

/-- What is owed past the statement at a position. -/
def After (body : List Tree) (pos x : SPos) : Prop :=
  Outer body pos.dropLast x ∨ ∃ j k, x = pos.dropLast ++ [j] ∧ JoinedAt body pos.dropLast j k ∧
    j < pos.getLast?.getD 0 + 1 ∧ pos.getLast?.getD 0 + 1 ≤ k

theorem JoinedAt.at_statement {pos : SPos} {s : Tree} (at' : stmtAt body pos = some s)
    (h : JoinedAt body pos.dropLast (pos.getLast?.getD 0) k) : (spawnBinding? s).isSome := by
  obtain ⟨eq, even⟩ := snoc_of_statement at'
  obtain ⟨ss, t, x, ck, block, there, spawn, _⟩ := h
  have here := stmtAt_snoc pos.dropLast body (pos.getLast?.getD 0) even
  rw [← eq, block, at', Option.bind_some, there] at here
  cases here
  rw [spawn]
  rfl

/-- Past a statement that binds no starting call, what it owes is owed. -/
theorem after_other {pos : SPos} {s : Tree} (at' : stmtAt body pos = some s) (other : spawnBinding? s = none) :
    After body pos x ↔ Owed body pos 0 x := by
  unfold After Owed
  simp only [atLevel_plain (show (0 : Nat) ≠ 5 by decide) (show (0 : Nat) ≠ 6 by decide)]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨j, k, rfl, joined, before, past⟩
    refine ⟨j, rfl, k, joined, ?_, by omega⟩
    rcases Nat.lt_or_ge j (pos.getLast?.getD 0) with lt | ge
    · exact lt
    · have same : j = pos.getLast?.getD 0 := by omega
      subst same
      have := joined.at_statement at'
      rw [other] at this
      cases this
  · rintro ⟨j, rfl, k, joined, before, past⟩
    exact ⟨j, k, rfl, joined, by omega, by omega⟩

/-- Past a binding statement's starting call that call is owed too. -/
theorem after_start {pos : SPos} {s : Tree} {r : String × List Tree} (at' : stmtAt body pos = some s)
    (start : spawnBinding? s = some r) : After body pos x ↔ Owed body pos 0 x ∨ x = pos := by
  obtain ⟨eq, even⟩ := snoc_of_statement at'
  have joined : ∃ k, JoinedAt body pos.dropLast (pos.getLast?.getD 0) k := by
    have here := stmtAt_snoc pos.dropLast body (pos.getLast?.getD 0) even
    rw [← eq, at'] at here
    obtain ⟨ss, block, there⟩ := Option.bind_eq_some_iff.1 here.symm
    exact ⟨_, ss, s, r.1, r.2, block, there, start, rfl⟩
  unfold After Owed
  simp only [atLevel_plain (show (0 : Nat) ≠ 5 by decide) (show (0 : Nat) ≠ 6 by decide)]
  constructor
  · rintro (outer | ⟨j, k, rfl, joined, before, past⟩)
    · exact .inl (.inl outer)
    · rcases Nat.lt_or_ge j (pos.getLast?.getD 0) with lt | ge
      · exact .inl (.inr ⟨j, rfl, k, joined, lt, by omega⟩)
      · have same : j = pos.getLast?.getD 0 := by omega
        subst same
        exact .inr eq.symm
  · rintro ((outer | ⟨j, rfl, k, joined, before, past⟩) | same)
    · exact .inl outer
    · exact .inr ⟨j, k, rfl, joined, by omega, by omega⟩
    · obtain ⟨k, joined⟩ := joined
      have := joined.lt
      exact .inr ⟨_, k, same.trans eq, joined, by omega, by omega⟩

/-- A statement of the form a walk goes on past binds no starting call. -/
theorem not_start {s : Tree} (ne : s.stmt.prod ≠ "let_stmt") : spawnBinding? s = none := by
  cases found : spawnBinding? s with
  | none => rfl
  | some r => exact absurd (spawnBinding_prod found) ne

/-- What is owed at index `i` of the block at `b`: the calls before it whose
site it is not past, and with the site's own joins made, those past the
site. -/
def Resumed (body : List Tree) (here : Bool) (b : SPos) (ss : List Tree) (i : Nat) (x : SPos) : Prop :=
  Outer body b x ∨ ∃ j k, x = b ++ [j] ∧ JoinedAt body b j k ∧ j < i ∧
    if here = true then i ≤ k else (firstRunnable (ss.drop i) i).getD ss.length < k

/-- Where a walk arrives, the point owes what is owed where it resumes. -/
theorem resume_owed (body : List Tree) : ∀ (fuel : Nat) (here : Bool) (b : SPos) (i : Nat) (a : Arrival)
    (ss : List Tree), b.length % 2 = 0 → blockAt body b = some ss → i ≤ ss.length →
    resumeCore body fuel here b i = some a → ∀ x, Owed body a.1.1 a.1.2 x ↔ Resumed body here b ss i x := by
  intro fuel
  induction fuel with
  | zero => intro here b i a ss _ _ _ h; simp [resumeCore] at h
  | succ fuel ih =>
    intro here b i a ss even block le h x
    rw [resumeCore] at h
    simp only [block] at h
    generalize (if (i == 0 && isLoopBody body b) = true then [Passed.header b.dropLast] else []) = header at h
    generalize header ++ (leadingInvariants (ss.drop i) i).map (fun j => Passed.invariant (b ++ [j])) = passed at h
    -- The index the walk arrives at on this level.
    have valid : ∀ n, firstRunnable (ss.drop i) i = some n → n < ss.length := fun _ first => by
      obtain ⟨_, _, at', _⟩ := first_at first
      exact index_lt at'
    have from' : i ≤ (firstRunnable (ss.drop i) i).getD ss.length := by
      cases first : firstRunnable (ss.drop i) i with
      | none => exact le
      | some n => exact (first_at first).1
    have to' : (firstRunnable (ss.drop i) i).getD ss.length ≤ ss.length := by
      cases first : firstRunnable (ss.drop i) i with
      | none => exact Nat.le_refl _
      | some n => exact Nat.le_of_lt (valid n first)
    have before : ∀ {j k}, JoinedAt body b j k → j < (firstRunnable (ss.drop i) i).getD ss.length → j < i := by
      intro j k joined lt
      rcases Nat.lt_or_ge j i with yes | ge
      · exact yes
      · obtain ⟨t, at', runs⟩ := joined.runs block
        have := first_le ge at' runs
        omega
    have past : ∀ {j k}, JoinedAt body b j k → i ≤ k → (firstRunnable (ss.drop i) i).getD ss.length ≤ k := by
      intro j k joined le'
      rcases joined.site block with rfl | ⟨s, at', runs⟩
      · exact to'
      · exact first_le le' at' runs
    have members := fun {j : Nat} => joins_iff (body := body) (j := j) block valid
    -- Either the first join point of the site, or what lies past it.
    have joined : ∀ (key : Option Nat) (r : Option Arrival), key = firstRunnable (ss.drop i) i →
        (if here = true then
          match joinsAt body b ss key with
          | s :: _ => some ((b ++ [s], 5), header)
          | [] => r
        else r) = some a → (r = some a → (here = true → joinsAt body b ss key = []) →
          (Owed body a.1.1 a.1.2 x ↔ Resumed body here b ss i x)) →
          (Owed body a.1.1 a.1.2 x ↔ Resumed body here b ss i x) := by
      intro key r same h rest
      subst same
      split at h
      · rename_i yes
        split at h
        · rename_i s others joins
          cases h
          subst yes
          have own := members.1 (show s ∈ joinsAt body b ss _ by rw [joins]; exact List.mem_cons_self)
          show Owed body (b ++ [s]) 5 x ↔ _
          rw [owed_snoc]
          simp only [Resumed, ite_true]
          refine or_congr Iff.rfl ⟨?_, ?_⟩
          · rintro ⟨j, rfl, k, here', cond⟩
            simp only [true_or, ite_true] at cond
            obtain ⟨at', own', cond⟩ := cond
            obtain rfl := own.unique own'
            rcases cond with ⟨lt, lt'⟩ | ⟨_, rfl, _⟩
            · exact ⟨j, k, rfl, here', before here' lt, by omega⟩
            · exact ⟨j, _, rfl, here', before here' here'.lt, from'⟩
          · rintro ⟨j, k, rfl, here', lt, le'⟩
            refine ⟨j, rfl, k, here', ?_⟩
            simp only [true_or, ite_true]
            refine ⟨_, own, ?_⟩
            rcases Nat.lt_or_eq_of_le (past here' le') with lt' | eq
            · exact .inl ⟨by omega, lt'⟩
            · refine .inr ⟨trivial, eq.symm, joins_head joins (members.2 ?_)⟩
              rw [eq]
              exact here'
        · rename_i none'
          exact rest h fun _ => none'
      · rename_i no
        exact rest h fun yes => absurd yes no
    -- With no join left to make at the site, what is owed lies past it.
    have beyond : (here = true → joinsAt body b ss (firstRunnable (ss.drop i) i) = []) → ∀ {j k},
        JoinedAt body b j k → ((if here = true then i ≤ k else (firstRunnable (ss.drop i) i).getD ss.length < k) ↔
          (firstRunnable (ss.drop i) i).getD ss.length < k) := by
      intro none' j k here'
      split
      · rename_i yes
        refine ⟨fun le' => ?_, fun lt => by omega⟩
        rcases Nat.lt_or_eq_of_le (past here' le') with lt | eq
        · exact lt
        · have mem := members.2 (eq ▸ here')
          rw [none' yes] at mem
          cases mem
      · exact Iff.rfl
    cases key : firstRunnable (ss.drop i) i with
    | some n =>
      simp only [key] at h
      refine joined (some n) _ key.symm h fun h none' => ?_
      cases h
      rw [← key] at none'
      show Owed body (b ++ [n]) 0 x ↔ _
      rw [owed_snoc]
      simp only [atLevel_plain (show (0 : Nat) ≠ 5 by decide) (show (0 : Nat) ≠ 6 by decide), Resumed]
      have at' : (firstRunnable (ss.drop i) i).getD ss.length = n := by rw [key]; rfl
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨j, rfl, k, here', lt, lt'⟩
        exact ⟨j, k, rfl, here', before here' (by omega), (beyond none' here').2 (by omega)⟩
      · rintro ⟨j, k, rfl, here', lt, cond⟩
        have := (beyond none' here').1 cond
        exact ⟨j, rfl, k, here', by omega, by omega⟩
    | none =>
      simp only [key] at h
      refine joined none _ key.symm h fun h none' => ?_
      rw [← key] at none'
      -- At the block's end this level owes nothing more.
      have level : Resumed body here b ss i x ↔ Outer body b x := by
        refine ⟨?_, .inl⟩
        rintro (outer | ⟨j, k, _, here', _, cond⟩)
        · exact outer
        · have lt := (beyond none' here').1 cond
          rw [key, Option.getD_none] at lt
          rcases here'.site block with rfl | ⟨s, at', _⟩
          · omega
          · have := index_lt at'
            omega
      rw [level]
      cases last : b.getLast? with
      | none => simp [last] at h
      | some c =>
        simp only [last] at h
        have ne : b ≠ [] := by intro e; simp [e] at last
        have split' : b.dropLast ++ [c] = b := by
          have := List.dropLast_concat_getLast ne
          rw [List.getLast?_eq_some_getLast ne, Option.some.injEq] at last
          rw [last] at this
          exact this
        -- The point is one of the statement that holds the block.
        have own : ∀ {p : String} {ph : Nat} {more : List Passed},
            (stmtAt body b.dropLast).map (·.stmt.prod) = some p → ph ≠ 5 → ph ≠ 6 →
              some ((b.dropLast, ph), more) = some a → (Owed body a.1.1 a.1.2 x ↔ Outer body b x) := by
          intro p ph more is five six eq
          cases eq
          obtain ⟨s, at', _⟩ := Option.map_eq_some_iff.1 is
          show Owed body b.dropLast ph x ↔ _
          rw [owed_plain five six, ← outer_statement (c := c) at', split']
        have above : ∀ {p : String}, (stmtAt body b.dropLast).map (·.stmt.prod) = some p → p ≠ "let_stmt" →
            (resumeCore body fuel true b.dropLast.dropLast (b.dropLast.getLast?.getD 0 + 1)).map
              (fun (t, more) => (t, passed ++ more)) = some a → (Owed body a.1.1 a.1.2 x ↔ Outer body b x) := by
          intro p is other h
          obtain ⟨s, at', prod⟩ := Option.map_eq_some_iff.1 is
          obtain ⟨r, inner, eq⟩ := Option.map_eq_some_iff.1 h
          subst eq
          obtain ⟨eq, evenQ⟩ := snoc_of_statement at'
          have there := stmtAt_snoc b.dropLast.dropLast body (b.dropLast.getLast?.getD 0) evenQ
          rw [← eq, at'] at there
          obtain ⟨ss', block', there⟩ := Option.bind_eq_some_iff.1 there.symm
          refine (ih true _ _ r ss' evenQ block' (index_lt there) inner x).trans ?_
          have past' : Resumed body true b.dropLast.dropLast ss' (b.dropLast.getLast?.getD 0 + 1) x ↔
              After body b.dropLast x := by
            simp only [Resumed, ite_true]
            exact Iff.rfl
          rw [past', after_other at' (not_start (by rw [prod]; exact other)), ← outer_statement (c := c) at', split']
        split at h
        · rename_i is
          split at h
          · obtain ⟨r, inner, eq⟩ := Option.map_eq_some_iff.1 h
            subst eq
            refine (ih true b 0 r ss even block (Nat.zero_le _) inner x).trans ⟨?_, .inl⟩
            rintro (outer | ⟨_, _, _, _, lt, _⟩)
            · exact outer
            · omega
          · exact own is (by decide) (by decide) h
        · rename_i is
          exact own is (by decide) (by decide) h
        · rename_i is
          exact own is (by decide) (by decide) h
        · rename_i is
          exact above is (by decide) h
        · rename_i is
          exact above is (by decide) h
        · cases h

/-- The normal successor of a statement owes what is owed past it. -/
theorem following_owed {pos : SPos} {s : Tree} {a : Arrival} (at' : stmtAt body pos = some s)
    (h : followingWith body pos = some a) : Owed body a.1.1 a.1.2 x ↔ After body pos x := by
  obtain ⟨eq, even⟩ := snoc_of_statement at'
  have there := stmtAt_snoc pos.dropLast body (pos.getLast?.getD 0) even
  rw [← eq, at'] at there
  obtain ⟨ss, block, there⟩ := Option.bind_eq_some_iff.1 there.symm
  refine (resume_owed body _ true _ _ a ss even block (index_lt there) h x).trans ?_
  simp only [Resumed, ite_true]
  exact Iff.rfl

/-- The entry of a block of a statement owes what the statement does. -/
theorem enter_owed {pos : SPos} {s : Tree} {c : Nat} {a : Arrival} (at' : stmtAt body pos = some s)
    (h : enterWith body pos c = some a) : Owed body a.1.1 a.1.2 x ↔ Owed body pos 0 x := by
  have odd := stmtAt_length _ _ _ at'
  cases block : blockAt body (pos ++ [c]) with
  | none => simp [enterWith, resumeAtWith, resumeCore, block] at h
  | some ss =>
    refine (resume_owed body _ true _ _ a ss (by simp only [List.length_append, List.length_singleton]; omega) block
      (Nat.zero_le _) h x).trans ?_
    rw [← outer_statement (c := c) at']
    refine ⟨?_, .inl⟩
    rintro (outer | ⟨_, _, _, _, lt, _⟩)
    · exact outer
    · omega

theorem outer_nil : ¬ Outer body [] x := by
  rintro ⟨a, i, c, _, _, eq, _⟩
  simp at eq

/-- A function's first point owes nothing. -/
theorem entry_owed {fuel : Nat} {a : Arrival} (h : resumeAtWith body fuel [] 0 = some a) :
    ¬ Owed body a.1.1 a.1.2 x := by
  intro owed
  rcases (resume_owed body _ true [] 0 a body rfl rfl (Nat.zero_le _) h x).1 owed with outer | ⟨_, _, _, _, lt, _⟩
  · exact outer_nil outer
  · omega

/-- Past the last join of a site, what the site's last join point owes after
its join is owed. -/
theorem target_owed {pos : SPos} {s : Tree} {x' : String} {ck : List Tree} {ss : List Tree} {a : Arrival}
    (at' : stmtAt body pos = some s) (start : spawnBinding? s = some (x', ck))
    (block : blockAt body pos.dropLast = some ss)
    (h : joinTarget body pos.dropLast ss (siteKey ss (joinSiteOf body pos.dropLast ss (pos.getLast?.getD 0) x')) =
      some a) : Owed body a.1.1 a.1.2 x ↔ Owed body pos 6 x := by
  obtain ⟨eq, even⟩ := snoc_of_statement at'
  have there := stmtAt_snoc pos.dropLast body (pos.getLast?.getD 0) even
  rw [← eq, at', block, Option.bind_some] at there
  have own : JoinedAt body pos.dropLast (pos.getLast?.getD 0)
      ((siteKey ss (joinSiteOf body pos.dropLast ss (pos.getLast?.getD 0) x')).getD ss.length) :=
    ⟨ss, s, x', ck, block, there.symm, start, rfl⟩
  unfold joinTarget at h
  dsimp only at h
  generalize atEq : (siteKey ss (joinSiteOf body pos.dropLast ss (pos.getLast?.getD 0) x')).getD ss.length = site
    at h own
  have site_le : site ≤ ss.length := by
    rcases own.site block with rfl | ⟨_, at'', _⟩
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (index_lt at'')
  -- Nothing between the place the walk resumes at and the site runs.
  have erased : ∀ n t, site - ((ss.take site).reverse.takeWhile (·.stmt.prod == "invariant_stmt")).length ≤ n →
      n < site → ss[n]? = some t → t.stmt.prod = "invariant_stmt" := by
    intro n t le lt found
    apply Classical.byContradiction
    intro runs
    have rev : (ss.take site).reverse[site - 1 - n]? = some t := by
      rw [List.getElem?_reverse (by simp only [List.length_take]; omega), List.length_take,
        show min site ss.length - 1 - (site - 1 - n) = n by omega, List.getElem?_take_of_lt lt]
      exact found
    have := takeWhile_short (·.stmt.prod == "invariant_stmt") _ _ t rev (by simpa using runs)
    omega
  generalize resumesEq :
    site - ((ss.take site).reverse.takeWhile (·.stmt.prod == "invariant_stmt")).length = i at h erased
  have i_le : i ≤ site := by omega
  have first : (firstRunnable (ss.drop i) i).getD ss.length = site := by
    apply Nat.le_antisymm
    · rcases own.site block with eq | ⟨t, at'', runs⟩
      · rw [eq]
        cases found : firstRunnable (ss.drop i) i with
        | none => exact Nat.le_refl _
        | some n =>
          obtain ⟨_, _, at'', _⟩ := first_at found
          exact Nat.le_of_lt (index_lt at'')
      · exact first_le i_le at'' runs
    · cases found : firstRunnable (ss.drop i) i with
      | none => exact site_le
      | some n =>
        obtain ⟨le, t, at'', runs⟩ := first_at found
        rcases Nat.lt_or_ge n site with lt | ge
        · exact absurd (erased n t le lt at'') runs
        · exact ge
  refine (resume_owed body _ false _ _ a ss even block (by omega) h x).trans ?_
  simp only [Resumed, Owed, first, Bool.false_eq_true, ite_false]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨j, k, rfl, joined, lt, past⟩
    refine ⟨j, rfl, k, joined, ?_⟩
    simp only [or_true, ite_true]
    exact ⟨site, own, .inl ⟨by omega, past⟩⟩
  · rintro ⟨j, rfl, k, joined, cond⟩
    simp only [or_true, ite_true] at cond
    obtain ⟨at'', own', cond⟩ := cond
    obtain rfl := own.unique own'
    rcases cond with ⟨lt, past⟩ | ⟨no, _⟩
    · refine ⟨j, k, rfl, joined, ?_, past⟩
      rcases Nat.lt_or_ge j i with yes | ge
      · exact yes
      · obtain ⟨t, at'', runs⟩ := joined.runs block
        exact absurd (erased j t ge lt at'') runs
    · exact absurd no (by decide)

/-- What a join point's joins leave: the next join point of the site, where
the site has one, or the point past the last. -/
theorem joined_owed {pos : SPos} {s : Tree} {x' : String} {ck : List Tree} {ss : List Tree}
    (at' : stmtAt body pos = some s) (start : spawnBinding? s = some (x', ck))
    (block : blockAt body pos.dropLast = some ss) :
    (∀ n more, (joinsAt body pos.dropLast ss
        (siteKey ss (joinSiteOf body pos.dropLast ss (pos.getLast?.getD 0) x'))).dropWhile
          (· != pos.getLast?.getD 0) = n :: j :: more →
        (Owed body (pos.dropLast ++ [j]) 5 x ↔ Owed body pos 5 x ∧ x ≠ pos)) ∧
      ((∀ n j more, (joinsAt body pos.dropLast ss
        (siteKey ss (joinSiteOf body pos.dropLast ss (pos.getLast?.getD 0) x'))).dropWhile
          (· != pos.getLast?.getD 0) ≠ n :: j :: more) →
        (Owed body pos 6 x ↔ Owed body pos 5 x ∧ x ≠ pos)) := by
  obtain ⟨eq, even⟩ := snoc_of_statement at'
  have there := stmtAt_snoc pos.dropLast body (pos.getLast?.getD 0) even
  rw [← eq, at', block, Option.bind_some] at there
  have own : JoinedAt body pos.dropLast (pos.getLast?.getD 0)
      ((siteKey ss (joinSiteOf body pos.dropLast ss (pos.getLast?.getD 0) x')).getD ss.length) :=
    ⟨ss, s, x', ck, block, there.symm, start, rfl⟩
  have members := fun {j : Nat} => joins_iff (body := body) (j := j) block (fun _ h => siteKey_at h)
    (key := siteKey ss (joinSiteOf body pos.dropLast ss (pos.getLast?.getD 0) x'))
  have sorted := joins_sorted body pos.dropLast ss
    (siteKey ss (joinSiteOf body pos.dropLast ss (pos.getLast?.getD 0) x'))
  have mine := members.2 own
  generalize (siteKey ss (joinSiteOf body pos.dropLast ss (pos.getLast?.getD 0) x')) = key at own members sorted mine ⊢
  generalize joinsAt body pos.dropLast ss key = chain at members sorted mine ⊢
  -- The chain from this call on.
  obtain ⟨front, back, chained⟩ := List.append_of_mem mine
  have apart : ∀ n ∈ front, n < pos.getLast?.getD 0 := by
    intro n mem
    rw [chained] at sorted
    exact (List.pairwise_append.1 sorted).2.2 n mem _ List.mem_cons_self
  have dropped : chain.dropWhile (· != pos.getLast?.getD 0) = pos.getLast?.getD 0 :: back := by
    rw [chained, List.dropWhile_append_of_pos]
    · simp
    · intro n mem
      have := apart n mem
      simp only [bne_iff_ne, ne_eq]
      omega
  have later : ∀ n, JoinedAt body pos.dropLast n (key.getD ss.length) → pos.getLast?.getD 0 < n → n ∈ back := by
    intro n joined lt
    have mem := members.2 joined
    rw [chained, List.mem_append, List.mem_cons] at mem
    rcases mem with mem | rfl | mem
    · have := apart n mem
      omega
    · omega
    · exact mem
  -- A position of this block is this one where its index is.
  have same : ∀ {n : Nat}, pos.dropLast ++ [n] = pos ↔ n = pos.getLast?.getD 0 := by
    intro n
    constructor
    · intro h
      have := List.append_inj' (h.trans eq) rfl
      simpa using this.2
    · rintro rfl
      exact eq.symm
  -- No call of a block around this one stands here.
  have outside : ∀ {y}, Outer body pos.dropLast y → y ≠ pos := by
    rintro y ⟨a, i, c, j, k, shape, _, _, _, _, rfl⟩ h
    have := congrArg List.length h
    have := congrArg List.length shape
    have := congrArg List.length eq
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    omega
  constructor
  · intro n more next
    rw [dropped] at next
    cases next
    rw [chained] at sorted
    have tail := (List.pairwise_cons.1 (List.pairwise_append.1 sorted).2.1)
    have after : pos.getLast?.getD 0 < j := tail.1 j List.mem_cons_self
    have least : ∀ m ∈ j :: more, j ≤ m := by
      intro m mem
      rcases List.mem_cons.1 mem with rfl | mem
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.1 tail.2).1 m mem)
    have next : JoinedAt body pos.dropLast j (key.getD ss.length) := members.1 (by rw [chained]; simp)
    rw [owed_snoc]
    unfold Owed
    constructor
    · rintro (outer | ⟨m, rfl, k, joined, cond⟩)
      · exact ⟨.inl outer, outside outer⟩
      · simp only [true_or, ite_true] at cond
        obtain ⟨site, next', cond⟩ := cond
        obtain rfl := next.unique next'
        refine ⟨.inr ⟨m, rfl, k, joined, ?_⟩, fun h => ?_⟩
        · simp only [true_or, ite_true]
          refine ⟨_, own, ?_⟩
          rcases cond with inside | ⟨_, last, le⟩
          · exact .inl inside
          · exact .inr ⟨trivial, last, by omega⟩
        · have h := same.1 h
          subst h
          rcases cond with ⟨_, lt⟩ | ⟨_, _, le⟩
          · have := own.unique joined
            omega
          · omega
    · rintro ⟨outer | ⟨m, rfl, k, joined, cond⟩, other⟩
      · exact .inl outer
      · refine .inr ⟨m, rfl, k, joined, ?_⟩
        simp only [true_or, ite_true] at cond ⊢
        obtain ⟨site, own', cond⟩ := cond
        obtain rfl := own.unique own'
        refine ⟨_, next, ?_⟩
        rcases cond with inside | ⟨_, rfl, le⟩
        · exact .inl inside
        · have ne : m ≠ pos.getLast?.getD 0 := fun h => other (same.2 h)
          exact .inr ⟨trivial, rfl, least m (later m joined (by omega))⟩
  · intro none'
    rw [dropped] at none'
    have empty : back = [] := by
      cases back with
      | nil => rfl
      | cons j more => exact absurd rfl (none' _ j more)
    unfold Owed
    constructor
    · rintro (outer | ⟨m, rfl, k, joined, cond⟩)
      · exact ⟨.inl outer, outside outer⟩
      · simp only [or_true, ite_true] at cond
        obtain ⟨site, own', cond⟩ := cond
        obtain rfl := own.unique own'
        rcases cond with ⟨lt, past⟩ | ⟨no, _⟩
        · refine ⟨.inr ⟨m, rfl, k, joined, ?_⟩, fun h => ?_⟩
          · simp only [true_or, ite_true]
            exact ⟨_, own, .inl ⟨lt, past⟩⟩
          · have h := same.1 h
            subst h
            have := own.unique joined
            omega
        · exact absurd no (by decide)
    · rintro ⟨outer | ⟨m, rfl, k, joined, cond⟩, other⟩
      · exact .inl outer
      · refine .inr ⟨m, rfl, k, joined, ?_⟩
        simp only [true_or, or_true, ite_true] at cond ⊢
        obtain ⟨site, own', cond⟩ := cond
        obtain rfl := own.unique own'
        refine ⟨_, own, ?_⟩
        rcases cond with inside | ⟨_, rfl, le⟩
        · exact .inl inside
        · have ne : m ≠ pos.getLast?.getD 0 := fun h => other (same.2 h)
          have mem := later m joined (by omega)
          rw [empty] at mem
          cases mem

/-- A join point owes its own call. -/
theorem own_owed {pos : SPos} {s : Tree} {r : String × List Tree} (at' : stmtAt body pos = some s)
    (start : spawnBinding? s = some r) : Owed body pos 5 pos := by
  obtain ⟨eq, even⟩ := snoc_of_statement at'
  have here := stmtAt_snoc pos.dropLast body (pos.getLast?.getD 0) even
  rw [← eq, at'] at here
  obtain ⟨ss, block, there⟩ := Option.bind_eq_some_iff.1 here.symm
  have own : JoinedAt body pos.dropLast (pos.getLast?.getD 0) _ := ⟨ss, s, r.1, r.2, block, there, start, rfl⟩
  refine .inr ⟨_, eq, _, own, ?_⟩
  simp only [true_or, ite_true]
  exact ⟨_, own, .inr ⟨trivial, rfl, Nat.le_refl _⟩⟩

/-- A call a statement owes at a plain phase is none of its own. -/
theorem not_own {pos : SPos} {s : Tree} (at' : stmtAt body pos = some s) : ¬ Owed body pos 0 pos := by
  obtain ⟨eq, _⟩ := snoc_of_statement at'
  rintro (⟨a, i, c, j, k, shape, _, _, _, _, h⟩ | ⟨j, h, k, _, cond⟩)
  · have := congrArg List.length h
    have := congrArg List.length shape
    have := congrArg List.length eq
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    omega
  · have := List.append_inj' (eq.symm.trans h) rfl
    have : pos.getLast?.getD 0 = j := by simpa using this.2
    simp only [show ¬ ((0 : Nat) = 5 ∨ (0 : Nat) = 6) by decide, ite_false] at cond
    omega

end OwedJoins

end Kernel
