import Whitefoot.DescribeProof.Forms.Returning.ScopeWalk

/-!
# No way passes a join (part L8, #2124)

The result of a starting call at index `i` of the block `b` is bound at its join
site, whose index is `n`. The points past that join are `Joined`: those in the
statements of the block from `n` on, and the join points of a later site or of a
later call of the same site. An edge that arrives there comes from there or is
the join of the call itself (`walk_joined`, `chain_joined`, `site_joined`).
-/

namespace Kernel.DescribeProof.Scope

open _root_.Kernel.DescribeProof.Formed

variable {body : List Tree} {b : SPos} {i n : Nat}

/-- The point is past the join of the call at index `i` of the block at `b`,
whose site has the index `n`. -/
def Joined (body : List Tree) (b : SPos) (i n : Nat) (pos : SPos) (phase : Nat) : Prop :=
  (∃ k c, pos = b ++ k :: c ∧ n ≤ k ∧ (c = [] → phase ≠ 5 ∧ phase ≠ 6)) ∨
    ∃ k m, pos = b ++ [k] ∧ JoinIndex body b k m ∧
      ((phase = 5 ∧ (n < m ∨ n = m ∧ i < k)) ∨ (phase = 6 ∧ n ≤ m))

/-- The index of the first statement to run from `j` on, the block's length
where none is left. -/
abbrev firstAt (ss : List Tree) (j : Nat) : Nat := (firstRunnable (ss.drop j) j).getD ss.length

theorem first_le {ss : List Tree} {j k : Nat} (key : Option Nat) (runs : ∀ m, key = some m → ∃ s, ss[m]? = some s ∧
    s.stmt.prod ≠ "invariant_stmt") (is : key.getD ss.length = k) (le : j ≤ k) : firstAt ss j ≤ k := by
  cases key with
  | some m =>
    obtain ⟨s, at', run⟩ := runs m rfl
    have same : m = k := is
    subst same
    obtain ⟨m', first, le'⟩ := first_before (ss.drop j) j (m - j) s
      (by rw [List.getElem?_drop, show j + (m - j) = m by omega]; exact at') run
    show (firstRunnable (ss.drop j) j).getD ss.length ≤ m
    rw [first, Option.getD_some]
    omega
  | none =>
    have same : ss.length = k := is
    show (firstRunnable (ss.drop j) j).getD ss.length ≤ k
    cases first : firstRunnable (ss.drop j) j with
    | none => rw [Option.getD_none, same]; exact Nat.le_refl _
    | some m =>
      obtain ⟨le', s, at', _⟩ := first_some _ _ _ first
      rw [List.getElem?_drop] at at'
      have := (List.getElem?_eq_some_iff.1 at').1
      rw [Option.getD_some]
      omega

theorem site_runs {ss : List Tree} {b : SPos} {key : Option Nat} {s : Nat} (joins : s ∈ joinsAt body b ss key) :
    ∀ m, key = some m → ∃ t, ss[m]? = some t ∧ t.stmt.prod ≠ "invariant_stmt" := by
  intro m is
  obtain ⟨_, x, _, _, _, site⟩ := mem_joinsAt joins
  rw [is] at site
  cases join : joinSiteOf body b ss s x with
  | blockEnd => rw [join] at site; cases site
  | before j =>
    rw [join] at site
    obtain ⟨le, t, at', run⟩ := first_some _ _ _ site
    rw [List.getElem?_drop, show j + (m - j) = m by omega] at at'
    exact ⟨t, at', run⟩

theorem first_runs {ss : List Tree} {j : Nat} : ∀ m, firstRunnable (ss.drop j) j = some m →
    ∃ t, ss[m]? = some t ∧ t.stmt.prod ≠ "invariant_stmt" := by
  intro m is
  obtain ⟨le, t, at', run⟩ := first_some _ _ _ is
  rw [List.getElem?_drop, show j + (m - j) = m by omega] at at'
  exact ⟨t, at', run⟩

/-- Two sites of one index are one. -/
theorem key_same {ss : List Tree} {key key' : Option Nat}
    (runs : ∀ m, key = some m → ∃ t, ss[m]? = some t ∧ t.stmt.prod ≠ "invariant_stmt")
    (runs' : ∀ m, key' = some m → ∃ t, ss[m]? = some t ∧ t.stmt.prod ≠ "invariant_stmt")
    (same : key.getD ss.length = key'.getD ss.length) : key = key' := by
  have low : ∀ {k : Option Nat} {m : Nat}, (∀ m, k = some m → ∃ t, ss[m]? = some t ∧ t.stmt.prod ≠ "invariant_stmt") →
      k = some m → m < ss.length := by
    intro k m runs is
    obtain ⟨_, at', _⟩ := runs m is
    exact (List.getElem?_eq_some_iff.1 at').1
  cases key with
  | none =>
    cases key' with
    | none => rfl
    | some m =>
      have := low runs' rfl
      have same : ss.length = m := same
      omega
  | some m =>
    cases key' with
    | none =>
      have := low runs rfl
      have same : m = ss.length := same
      omega
    | some m' => exact congrArg some same

theorem index_joins {ss : List Tree} (block : blockAt body b = some ss) (h : JoinIndex body b i n) :
    ∃ key, i ∈ joinsAt body b ss key ∧ key.getD ss.length = n := by
  obtain ⟨ts, key, block', mem, is⟩ := h
  rw [block] at block'
  cases block'
  exact ⟨key, mem, is⟩

theorem joins_sorted (body : List Tree) (b : SPos) (ss : List Tree) (key : Option Nat) :
    (joinsAt body b ss key).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem append_length {p q r : SPos} {k j : Nat} (h : p ++ [k] = q ++ j :: r) :
    (r = [] ∧ p = q ∧ k = j) ∨ ∃ r', p = q ++ j :: r' := by
  rcases List.eq_nil_or_concat r with rfl | ⟨r', l, rfl⟩
  · obtain ⟨one, two⟩ := List.append_inj' h rfl
    exact .inl ⟨rfl, one, (List.cons.inj two).1⟩
  · refine .inr ⟨r', ?_⟩
    have shape : q ++ j :: (r' ++ [l]) = (q ++ j :: r') ++ [l] := by simp
    rw [List.concat_eq_append, shape] at h
    exact List.append_inj_left' h rfl

/-- A walk that arrives past the join of a call resumed past it, or, where the
joins of its own site are made, at that site. -/
theorem walk_joined (index : JoinIndex body b i n) : ∀ (fuel : Nat) (here : Bool) (c : SPos) (j : Nat) (a : Arrival),
    resumeCore body fuel here c j = some a → Joined body b i n a.1.1 a.1.2 →
      (c = b ∧ (n < j ∨ (here = false ∧ ∀ ss, blockAt body b = some ss → n ≤ firstAt ss j))) ∨
        ∃ k r, c = b ++ k :: r ∧ n ≤ k := by
  intro fuel
  induction fuel with
  | zero => intro here c j a h; simp [resumeCore] at h
  | succ fuel ih =>
    intro here c j a h joined
    cases block : blockAt body c with
    | none =>
      rw [resumeCore] at h
      simp [block] at h
    | some ss =>
      -- Where the walk arrives at a point of the block it resumes in.
      have level : ∀ m phase, a.1 = (c ++ [m], phase) →
          (c = b ∧ Joined body b i n (b ++ [m]) phase) ∨ ∃ k r, c = b ++ k :: r ∧ n ≤ k := by
        intro m phase at'
        rw [at'] at joined
        have joined : Joined body b i n (c ++ [m]) phase := joined
        by_cases own : c = b
        · exact .inl ⟨own, by rwa [own] at joined⟩
        · refine .inr ?_
          rcases joined with ⟨k, r, eq, le, _⟩ | ⟨k, _, eq, _⟩
          · rcases append_length eq with ⟨_, same, _⟩ | ⟨r', shape⟩
            · exact absurd same own
            · exact ⟨k, r', shape, le⟩
          · exact absurd (List.append_inj_left' eq rfl) own
      rcases resume_level block h with ⟨s, rest, due, at'⟩ | ⟨none_, ⟨m, key, at'⟩ | ⟨key, k, split, out⟩⟩
      · rcases level s 5 at' with ⟨own, joined⟩ | inner
        · subst own
          refine .inl ⟨rfl, .inl ?_⟩
          have mem : s ∈ joinsAt body c ss (firstRunnable (ss.drop j) j) := by rw [due]; exact List.mem_cons_self
          obtain ⟨key, joins, is⟩ := index_joins block index
          have before : n < firstAt ss j := by
            rcases joined with ⟨k, r, eq, _, no⟩ | ⟨k, m, eq, index', ⟨_, h⟩ | ⟨six, _⟩⟩
            · obtain ⟨_, two⟩ := List.append_inj' (show c ++ [s] = c ++ k :: r from eq) (by
                have := congrArg List.length eq
                simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
                omega)
              exact absurd rfl (no (List.cons.inj two).2.symm).1
            · have same : s = k := (List.cons.inj (List.append_inj_right eq rfl)).1
              subst same
              have at_ := joinIndex_same index' ⟨ss, _, block, mem, rfl⟩
              rcases h with lt | ⟨eq', later⟩
              · exact at_ ▸ lt
              · exfalso
                have one : key = firstRunnable (ss.drop j) j :=
                  key_same (site_runs joins) first_runs (is.trans (eq'.trans at_))
                rw [one, due] at joins
                have sorted := joins_sorted body c ss (firstRunnable (ss.drop j) j)
                rw [due] at sorted
                rcases List.mem_cons.1 joins with same | later'
                · omega
                · have := (List.pairwise_cons.1 sorted).1 i later'
                  omega
            · cases six
          by_cases lt : n < j
          · exact lt
          · have := first_le key (site_runs joins) is (Nat.le_of_not_lt lt)
            omega
        · exact .inr inner
      · rcases level m 0 at' with ⟨own, joined⟩ | inner
        · subst own
          have le : n ≤ m := by
            rcases joined with ⟨k, r, eq, le, _⟩ | ⟨_, _, _, _, ⟨five, _⟩ | ⟨six, _⟩⟩
            · rcases append_length eq with ⟨_, _, same⟩ | ⟨r', shape⟩
              · omega
              · exfalso
                have := congrArg List.length shape
                simp only [List.length_append, List.length_cons] at this
                omega
            · cases five
            · cases six
          have at_ : firstAt ss j = m := by
            show (firstRunnable (ss.drop j) j).getD ss.length = m
            rw [key]
            rfl
          cases on : here with
          | false =>
            refine .inl ⟨rfl, .inr ⟨rfl, fun ts block' => ?_⟩⟩
            rw [block] at block'
            cases block'
            omega
          | true =>
            refine .inl ⟨rfl, .inl ?_⟩
            obtain ⟨key', joins, is⟩ := index_joins block index
            by_cases lt : n < j
            · exact lt
            · exfalso
              have := first_le key' (site_runs joins) is (Nat.le_of_not_lt lt)
              have one : key' = firstRunnable (ss.drop j) j :=
                key_same (site_runs joins) first_runs (is.trans (by
                  show n = firstAt ss j
                  omega))
              rw [one, none_ on] at joins
              cases joins
        · exact .inr inner
      · -- A point of the statement the block belongs to is past the join only where the block is.
        have outside : ∀ phase, a.1 = (c.dropLast, phase) → phase ≠ 5 → phase ≠ 6 → ∃ k r, c = b ++ k :: r ∧ n ≤ k := by
          intro phase at' five six
          rw [at'] at joined
          have joined : Joined body b i n c.dropLast phase := joined
          rcases joined with ⟨k', r, eq, le, _⟩ | ⟨_, _, _, _, ⟨is, _⟩ | ⟨is, _⟩⟩
          · exact ⟨k', r ++ [k], by rw [split, eq]; simp, le⟩
          · exact absurd is five
          · exact absurd is six
        rcases out with ⟨_, at'⟩ | ⟨_, _, r, inner, eq⟩ | ⟨_, at'⟩ | ⟨_, at'⟩ | ⟨prod, r, inner, eq⟩
        · exact .inr (outside 1 at' (by decide) (by decide))
        · rcases ih true c 0 r inner (by rw [eq]; exact joined) with ⟨_, lt | ⟨off, _⟩⟩ | inner
          · exact absurd lt (Nat.not_lt_zero _)
          · cases off
          · exact .inr inner
        · exact .inr (outside 3 at' (by decide) (by decide))
        · exact .inr (outside 7 at' (by decide) (by decide))
        · have ne : c.dropLast ≠ [] := by
            intro e
            rw [e] at prod
            simp [prodAt, stmtAt] at prod
          refine .inr ?_
          rcases ih true _ _ r inner (by rw [eq]; exact joined) with ⟨own, lt | ⟨off, _⟩⟩ | ⟨k', r', shape, le⟩
          · refine ⟨c.dropLast.getLast?.getD 0, [k], ?_, by omega⟩
            have there := last_split ne
            rw [own] at there
            rw [split, there]
            simp
          · cases off
          · refine ⟨k', r' ++ [c.dropLast.getLast?.getD 0, k], ?_, le⟩
            have there := last_split ne
            rw [shape] at there
            rw [split, there]
            simp

/-- A point at or inside a statement from the site on is past the join. -/
theorem inside_joined {k : Nat} {r rest : SPos} {phase : Nat} (le : n ≤ k) (five : phase ≠ 5) (six : phase ≠ 6) :
    Joined body b i n (b ++ k :: r ++ rest) phase :=
  .inl ⟨k, r ++ rest, by simp, le, fun _ => ⟨five, six⟩⟩

variable {pos : SPos} {phase : Nat}

/-- A way that goes on after a statement `pos` is at or inside. -/
theorem after_joined (index : JoinIndex body b i n) {q : SPos} (ne : q ≠ []) (under : q <+: pos) (five : phase ≠ 5)
    (six : phase ≠ 6) {a : Arrival} (h : followingWith body q = some a) (joined : Joined body b i n a.1.1 a.1.2) :
    Joined body b i n pos phase := by
  obtain ⟨rest, rfl⟩ := under
  rcases walk_joined index _ _ _ _ a h joined with ⟨own, lt | ⟨off, _⟩⟩ | ⟨k, r, shape, le⟩
  · have there := last_split ne
    rw [own] at there
    rw [there]
    exact inside_joined (r := []) (by omega) five six
  · cases off
  · have there := last_split ne
    rw [shape] at there
    rw [there, List.append_assoc, List.append_assoc]
    exact inside_joined le five six

/-- A way into a block of a statement `pos` is at or inside. -/
theorem into_joined (index : JoinIndex body b i n) (even : b.length % 2 = 0) {q : SPos} (odd : q.length % 2 = 1)
    (under : q <+: pos) (five : phase ≠ 5) (six : phase ≠ 6) {k : Nat} {a : Arrival}
    (h : enterWith body q k = some a) (joined : Joined body b i n a.1.1 a.1.2) : Joined body b i n pos phase := by
  obtain ⟨rest, rfl⟩ := under
  rcases walk_joined index _ _ _ _ a h joined with ⟨own, _⟩ | ⟨k', r, shape, le⟩
  · exfalso
    have := congrArg List.length own
    rw [List.length_append, List.length_singleton] at this
    omega
  · rcases append_length shape with ⟨_, same, _⟩ | ⟨r', shape⟩
    · exfalso
      rw [same] at odd
      omega
    · rw [shape]
      exact inside_joined le five six

/-- A way between phases of a statement that are of no join, or to a phase of
a statement around it. -/
theorem phase_joined {q : SPos} {to' : Nat} (under : q <+: pos) (five : phase ≠ 5) (six : phase ≠ 6) (five' : to' ≠ 5)
    (six' : to' ≠ 6) (joined : Joined body b i n q to') : Joined body b i n pos phase := by
  obtain ⟨rest, rfl⟩ := under
  rcases joined with ⟨k, r, rfl, le, _⟩ | ⟨_, _, _, _, ⟨is, _⟩ | ⟨is, _⟩⟩
  · exact inside_joined le five six
  · exact absurd is five'
  · exact absurd is six'

/-- From a join of a site to the next one of the site. -/
theorem chain_joined (index : JoinIndex body b i n) {c : SPos} {ss : List Tree} {key : Option Nat} {i0 j x : Nat}
    {rest : List Nat} (block : blockAt body c = some ss)
    (chain : (joinsAt body c ss key).dropWhile (· != i0) = x :: j :: rest)
    (joined : Joined body b i n (c ++ [j]) 5) :
    Joined body b i n (c ++ [i0]) 5 ∨ (c = b ∧ i0 = i) := by
  have split := List.takeWhile_append_dropWhile (p := (· != i0)) (l := joinsAt body c ss key)
  rw [chain] at split
  have first : x = i0 := by
    have is := List.head?_dropWhile_not (· != i0) (joinsAt body c ss key)
    rw [chain] at is
    simpa using is
  subst first
  have mem : j ∈ joinsAt body c ss key := by rw [← split]; simp
  have mem0 : x ∈ joinsAt body c ss key := by rw [← split]; simp
  rcases joined with ⟨k, r, eq, le, no⟩ | ⟨k, m, eq, index', h⟩
  · rcases append_length eq with ⟨empty, _, _⟩ | ⟨r', shape⟩
    · exact absurd rfl (no empty).1
    · refine .inl (.inl ⟨k, r' ++ [x], by rw [shape]; simp, le, fun e => by simp at e⟩)
  · have own : c = b := List.append_inj_left' eq rfl
    subst own
    have same : j = k := (List.cons.inj (List.append_inj_right eq rfl)).1
    subst same
    have at_ := joinIndex_same index' ⟨ss, key, block, mem, rfl⟩
    rcases h with ⟨_, lt | ⟨eq', later⟩⟩ | ⟨six, _⟩
    · exact .inl (.inr ⟨x, m, rfl, ⟨ss, key, block, mem0, at_.symm⟩, .inl ⟨rfl, .inl lt⟩⟩)
    · obtain ⟨key', joins, is⟩ := index_joins block index
      have one : key' = key := key_same (site_runs joins) (site_runs mem) (is.trans (eq'.trans at_))
      subst one
      have sorted := joins_sorted body c ss key'
      rw [← split] at sorted joins
      obtain ⟨_, back, _⟩ := List.pairwise_append.1 sorted
      have heads := List.pairwise_cons.1 back
      have tails := List.pairwise_cons.1 heads.2
      rcases List.mem_append.1 joins with front | joins
      · have low := (List.pairwise_append.1 sorted).2.2 i front x List.mem_cons_self
        exact .inl (.inr ⟨x, m, rfl, ⟨ss, key', block, mem0, at_.symm⟩, .inl ⟨rfl, .inr ⟨eq', low⟩⟩⟩)
      · rcases List.mem_cons.1 joins with same | joins
        · exact .inr ⟨rfl, same.symm⟩
        · exfalso
          rcases List.mem_cons.1 joins with same | joins
          · omega
          · have := tails.1 i joins
            omega
    · cases six

/-- From the last join of a site to the point past them. -/
theorem last_joined (index : JoinIndex body b i n) {c : SPos} {ss : List Tree} {key : Option Nat} {i0 : Nat}
    (block : blockAt body c = some ss) (mem : i0 ∈ joinsAt body c ss key)
    (last : ∀ x j rest, (joinsAt body c ss key).dropWhile (· != i0) ≠ x :: j :: rest)
    (joined : Joined body b i n (c ++ [i0]) 6) : Joined body b i n (c ++ [i0]) 5 ∨ (c = b ∧ i0 = i) := by
  rcases joined with ⟨k, r, eq, le, no⟩ | ⟨k, m, eq, index', h⟩
  · rcases append_length eq with ⟨empty, _, _⟩ | ⟨r', shape⟩
    · exact absurd rfl (no empty).2
    · refine .inl (.inl ⟨k, r' ++ [i0], by rw [shape]; simp, le, fun e => by simp at e⟩)
  · have own : c = b := List.append_inj_left' eq rfl
    subst own
    have same : i0 = k := (List.cons.inj (List.append_inj_right eq rfl)).1
    subst same
    have at_ := joinIndex_same index' ⟨ss, key, block, mem, rfl⟩
    rcases h with ⟨five, _⟩ | ⟨_, le⟩
    · cases five
    · rcases Nat.lt_or_eq_of_le le with lt | eq'
      · exact .inl (.inr ⟨i0, m, rfl, index', .inl ⟨rfl, .inl lt⟩⟩)
      · obtain ⟨key', joins, is⟩ := index_joins block index
        have one : key' = key := key_same (site_runs joins) (site_runs mem) (is.trans (eq'.trans at_))
        subst one
        have split := List.takeWhile_append_dropWhile (p := (· != i0)) (l := joinsAt body c ss key')
        have sorted := joins_sorted body c ss key'
        cases back : (joinsAt body c ss key').dropWhile (· != i0) with
        | nil =>
          exfalso
          rw [back, List.append_nil] at split
          rw [← split] at mem
          have := List.mem_takeWhile_imp mem
          simp at this
        | cons x rest =>
          cases rest with
          | cons j rest => exact absurd back (last x j rest)
          | nil =>
            rw [back] at split
            have first : x = i0 := by
              have is := List.head?_dropWhile_not (· != i0) (joinsAt body c ss key')
              rw [back] at is
              simpa using is
            subst first
            rw [← split] at joins sorted
            rcases List.mem_append.1 joins with front | joins
            · have low := (List.pairwise_append.1 sorted).2.2 i front x List.mem_cons_self
              exact .inl (.inr ⟨x, m, rfl, index', .inl ⟨rfl, .inr ⟨eq', low⟩⟩⟩)
            · exact .inr ⟨rfl, (List.mem_singleton.1 joins).symm⟩

/-- From past the last join of a site on. -/
theorem site_joined (index : JoinIndex body b i n) {c : SPos} {ss : List Tree} {key : Option Nat} {i0 : Nat}
    {a : Arrival} (block : blockAt body c = some ss) (mem : i0 ∈ joinsAt body c ss key)
    (h : joinTarget body c ss key = some a) (joined : Joined body b i n a.1.1 a.1.2) :
    Joined body b i n (c ++ [i0]) 6 := by
  unfold joinTarget at h
  dsimp only at h
  rcases walk_joined index _ _ _ _ a h joined with ⟨own, low⟩ | ⟨k, r, shape, le⟩
  · subst own
    refine .inr ⟨i0, key.getD ss.length, rfl, ⟨ss, key, block, mem, rfl⟩, .inr ⟨rfl, ?_⟩⟩
    rcases low with lt | ⟨_, le⟩
    · omega
    · exact Nat.le_trans (le ss block) (first_le key (site_runs mem) rfl (Nat.sub_le _ _))
  · rw [shape]
    exact .inl ⟨k, r ++ [i0], by simp, le, fun e => by simp at e⟩

end Kernel.DescribeProof.Scope
