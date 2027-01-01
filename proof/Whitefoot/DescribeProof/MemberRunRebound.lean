module

public import Whitefoot.ConcurrencyProof.OwedEdges
public import Whitefoot.DescribeProof.MemberRunScope
public import Whitefoot.DescribeProof.ScopeRoots
public import Whitefoot.SourceStarts

/-!
# A run prepares each older reference it may assign (part L8, #2350)

A run reads, before its first statement, the reference variables its
statements name. One a statement of the run assigns, at whatever depth, is
found by the same source name at the first statement, or declared by the run
itself (`scope_split`). So a reference the first statement keeps, that a
member may hand back, is among those read (`rebound_used`).
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

private abbrev Env := List (String × String)

/-! ## The scope grows at its front -/

private theorem lets_grow : ∀ (ss : List Tree) (b : SPos) (s j : Nat) (env : Env),
    ∃ adds : Env, letsBefore ss b s j env = adds ++ env ∧ ∀ e ∈ adds, ∃ n, s ≤ n ∧ e.2 = binderName e.1 (b ++ [n])
  | [], _, _, _, _ => ⟨[], by simp only [letsBefore, List.nil_append], fun _ h => by cases h⟩
  | t :: rest, b, s, j, env => by
    by_cases before : s < j
    · obtain ⟨adds, eq, all⟩ := lets_grow rest b (s + 1) j
        ((bindsAfter t).reverse.map (fun x => (x, binderName x (b ++ [s]))) ++ env)
      refine ⟨adds ++ (bindsAfter t).reverse.map (fun x => (x, binderName x (b ++ [s]))), ?_, fun e he => ?_⟩
      · simp only [letsBefore, before, ↓reduceIte]
        rw [eq, List.append_assoc]
      · rcases List.mem_append.mp he with he | he
        · obtain ⟨n, le, is⟩ := all e he
          exact ⟨n, by omega, is⟩
        · obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
          exact ⟨s, Nat.le_refl s, rfl⟩
    · exact ⟨[], by simp only [letsBefore, before, ↓reduceIte, List.nil_append], fun _ h => by cases h⟩

private theorem lets_split {i j : Nat} (le : i ≤ j) : ∀ (ss : List Tree) (b : SPos) (s : Nat) (env : Env),
    ∃ adds : Env, letsBefore ss b s j env = adds ++ letsBefore ss b s i env ∧
      ∀ e ∈ adds, ∃ n, i ≤ n ∧ e.2 = binderName e.1 (b ++ [n])
  | [], _, _, _ => ⟨[], by simp only [letsBefore, List.nil_append], fun _ h => by cases h⟩
  | t :: rest, b, s, env => by
    by_cases early : s < i
    · have before : s < j := by omega
      simp only [letsBefore, early, before, ↓reduceIte]
      exact lets_split le rest b (s + 1) _
    · obtain ⟨adds, eq, all⟩ := lets_grow (t :: rest) b s j env
      refine ⟨adds, ?_, fun e he => ?_⟩
      · rw [eq]
        simp only [letsBefore, early, ↓reduceIte]
      · obtain ⟨n, low, is⟩ := all e he
        exact ⟨n, by omega, is⟩

private theorem scope_grow : ∀ (pos : SPos) (ss : List Tree) (b : SPos) (env : Env),
    ∃ adds : Env, scopeIn (fun _ _ => []) ss b pos env = adds ++ env ∧
      ∀ e ∈ adds, ∃ h t, e.2 = binderName e.1 (b ++ h :: t)
  | [], _, _, _ => ⟨[], by simp only [scopeIn, List.nil_append], fun _ h => by cases h⟩
  | [i], ss, b, env => by
    simp only [scopeIn]
    obtain ⟨adds, eq, all⟩ := lets_grow ss b 0 i env
    refine ⟨adds, eq, fun e he => ?_⟩
    obtain ⟨n, _, is⟩ := all e he
    exact ⟨n, [], is⟩
  | i :: k :: rest, ss, b, env => by
    obtain ⟨first, eq, all⟩ := lets_grow ss b 0 i env
    have front : ∀ e ∈ first, ∃ h t, e.2 = binderName e.1 (b ++ h :: t) := by
      intro e he
      obtain ⟨n, _, is⟩ := all e he
      exact ⟨n, [], is⟩
    simp only [scopeIn]
    cases ss[i]? with
    | none => exact ⟨first, eq, front⟩
    | some s =>
      have around : boundIn s k (b ++ [i, k]) ++ ([] ++ letsBefore ss b 0 i env) =
          (boundIn s k (b ++ [i, k]) ++ first) ++ env := by
        rw [eq, List.nil_append, List.append_assoc]
      have block : ∀ e ∈ boundIn s k (b ++ [i, k]) ++ first, ∃ h t, e.2 = binderName e.1 (b ++ h :: t) := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
          exact ⟨i, [k], rfl⟩
        · exact front e he
      dsimp only
      cases (blocksOf s)[k]? with
      | none => exact ⟨_, around, block⟩
      | some inner =>
        obtain ⟨more, eq', all'⟩ := scope_grow rest inner (b ++ [i, k])
          (boundIn s k (b ++ [i, k]) ++ ([] ++ letsBefore ss b 0 i env))
        refine ⟨more ++ (boundIn s k (b ++ [i, k]) ++ first), eq'.trans ?_, fun e he => ?_⟩
        · rw [around, ← List.append_assoc]
        · rcases List.mem_append.mp he with he | he
          · obtain ⟨h, t, is⟩ := all' e he
            exact ⟨i, k :: h :: t, by rw [is, List.append_assoc]; rfl⟩
          · exact block e he

/-- At a later statement of a block, or inside one, the scope is that at the
earlier statement with bindings of the statements between and around on top. -/
private theorem scope_split {i j : Nat} (le : i ≤ j) (rest : SPos) : ∀ (c : SPos) (ss : List Tree) (b : SPos)
    (env : Env), c.length % 2 = 0 → ∃ adds : Env,
      scopeIn (fun _ _ => []) ss b (c ++ j :: rest) env = adds ++ scopeIn (fun _ _ => []) ss b (c ++ [i]) env ∧
        ∀ e ∈ adds, ∃ j' l, i ≤ j' ∧ e.2 = binderName e.1 (b ++ (c ++ j' :: l))
  | [], ss, b, env, _ => by
    obtain ⟨first, eq, all⟩ := lets_split le ss b 0 env
    have front : ∀ e ∈ first, ∃ j' l, i ≤ j' ∧ e.2 = binderName e.1 (b ++ j' :: l) := by
      intro e he
      obtain ⟨n, low, is⟩ := all e he
      exact ⟨n, [], low, is⟩
    simp only [List.nil_append]
    cases rest with
    | nil =>
      simp only [scopeIn]
      exact ⟨first, eq, front⟩
    | cons k rest =>
      simp only [scopeIn]
      cases ss[j]? with
      | none => exact ⟨first, eq, front⟩
      | some s =>
        have around : boundIn s k (b ++ [j, k]) ++ ([] ++ letsBefore ss b 0 j env) =
            (boundIn s k (b ++ [j, k]) ++ first) ++ letsBefore ss b 0 i env := by
          rw [eq, List.nil_append, List.append_assoc]
        have block : ∀ e ∈ boundIn s k (b ++ [j, k]) ++ first,
            ∃ j' l, i ≤ j' ∧ e.2 = binderName e.1 (b ++ j' :: l) := by
          intro e he
          rcases List.mem_append.mp he with he | he
          · obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
            exact ⟨j, [k], le, rfl⟩
          · exact front e he
        dsimp only
        cases (blocksOf s)[k]? with
        | none => exact ⟨_, around, block⟩
        | some inner =>
          obtain ⟨more, eq', all'⟩ := scope_grow rest inner (b ++ [j, k])
            (boundIn s k (b ++ [j, k]) ++ ([] ++ letsBefore ss b 0 j env))
          refine ⟨more ++ (boundIn s k (b ++ [j, k]) ++ first), eq'.trans ?_, fun e he => ?_⟩
          · rw [around, ← List.append_assoc]
          · rcases List.mem_append.mp he with he | he
            · obtain ⟨h, t, is⟩ := all' e he
              exact ⟨j, k :: h :: t, le, by rw [is, List.append_assoc]; rfl⟩
            · exact block e he
  | [_], _, _, _, even => by simp at even
  | h :: k :: c, ss, b, env, even => by
    have even : c.length % 2 = 0 := by
      simp only [List.length_cons] at even
      omega
    simp only [List.cons_append, scopeIn]
    cases ss[h]? with
    | none => exact ⟨[], rfl, fun _ h => by cases h⟩
    | some s =>
      dsimp only
      cases (blocksOf s)[k]? with
      | none => exact ⟨[], rfl, fun _ h => by cases h⟩
      | some inner =>
        obtain ⟨adds, eq, all⟩ := scope_split le rest c inner (b ++ [h, k])
          (boundIn s k (b ++ [h, k]) ++ ([] ++ letsBefore ss b 0 h env)) even
        refine ⟨adds, eq, fun e he => ?_⟩
        obtain ⟨j', l, low, is⟩ := all e he
        exact ⟨j', l, low, by rw [is, List.append_assoc]; rfl⟩

/-! ## A reference a statement binds is read before the run -/

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {fn : SourceFn} {n : String}

/-- A reference older than a run, that one of the run's statements may bind, is
one its preparation reads. -/
theorem rebound_used (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) {site : SourceSite}
    {b : SPos} {i k : Nat} {rest : List SPos} {out : List String} (even : b.length % 2 = 0)
    (head : site.positions = (b ++ [i]) :: rest) (hp : b ++ [i + k] ∈ site.positions)
    (old : n ∈ rootsBefore fn (b ++ [i])) (binds : n ∈ boundRefs fn (b ++ [i + k]) out) :
    n ∈ usedRefs fn site.positions := by
  have apart : ∀ y l, n ≠ binderName y (b ++ (i + k) :: l) :=
    FormsProof.roots_short reads hf even (Nat.le_add_right i k) n old
  unfold boundRefs at binds
  obtain ⟨mem, both⟩ := List.mem_filter.mp binds
  have is := (Bool.and_eq_true_iff.mp both).2
  obtain ⟨q, _, made⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp mem)
  have made : (if (b ++ [i + k]).isPrefixOf q = true then some () else none).bind (fun _ =>
      (sourceBindingAt fn q).bind fun bd =>
        (if bd.declaration.all (· == b ++ [i + k]) = true then some () else none).bind fun _ => some bd.name) =
      some n := made
  obtain ⟨_, first, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨bd, at_, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_, third, made⟩ := Option.bind_eq_some_iff.mp made
  have under : (b ++ [i + k]).isPrefixOf q = true := by
    split at first
    · assumption
    · cases first
  have own : bd.declaration.all (· == b ++ [i + k]) = true := by
    split at third
    · assumption
    · cases third
  have named : bd.name = n := Option.some.inj made
  obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.mp under
  -- What the statement declares itself is not older than it.
  have declares : ∀ q x, bd = ⟨binderName x q, some q, bd.value⟩ → False := by
    intro q x eq
    rw [congrArg SourceBinding.declaration eq] at own
    rw [congrArg SourceBinding.name eq] at named
    have own : (q == b ++ [i + k]) = true := own
    have same : q = b ++ [i + k] := eq_of_beq own
    subst same
    exact apart x [] named.symm
  unfold sourceBindingAt at at_
  obtain ⟨t', inner, at_⟩ := Option.bind_eq_some_iff.mp at_
  dsimp only at at_
  split at at_
  · split at at_
    · cases at_
      exact (declares _ _ rfl).elim
    · cases at_
  split at at_
  · split at at_
    · rename_i x place
      obtain ⟨n', look, eq⟩ := Option.map_eq_some_iff.mp at_
      subst eq
      have named : n' = n := named
      subst named
      have shift : b ++ [i + k] ++ r = b ++ (i + k) :: r := by simp
      have seen := look
      rw [shift] at look
      obtain ⟨adds, split_, all⟩ := scope_split (Nat.le_add_right i k) r b fn.body []
        (fn.params.reverse.map fun p => (p, p)) even
      unfold scopeAt at look
      rw [split_, List.lookup_append] at look
      have first : (scopeAt fn (b ++ [i])).lookup x.text = some n' := by
        cases hit : adds.lookup x.text with
        | none =>
          rw [hit] at look
          exact look
        | some z =>
          rw [hit] at look
          have same : z = n' := Option.some.inj look
          subst same
          obtain ⟨j', l, low, is⟩ := all _ (StateProof.mem_of_lookup _ hit)
          have is : z = binderName x.text (b ++ j' :: l) := is
          exact (FormsProof.roots_short reads hf even low z old _ _ is).elim
      have kind := List.find?_some place
      simp only [beq_iff_eq] at kind
      have own : Tree.node "pbase" [.leaf x] ∈ t'.stmt.own := by
        refine SourceStarts.own_le (n := 3) (by omega) ?_
        refine SourceStarts.own_kid (List.mem_of_find?_eq_some place) (by rw [kind]; simp)
          (.inr (by rw [kind]; simp)) ?_
        exact SourceStarts.own_kid List.mem_cons_self (by simp [Tree.prod]) (.inr (by simp [Tree.prod]))
          (SourceStarts.own_self _)
      have among : (b ++ [i + k] ++ r, Tree.node "pbase" [.leaf x]) ∈
          site.positions.flatMap fun q => (SoloMember.statement (b ++ [i]) q).statementNodes fn := by
        refine List.mem_flatMap.mpr ⟨_, hp, List.mem_flatMap.mpr ⟨b ++ [i + k] ++ r,
          List.mem_filter.mpr ⟨mem_bodyPositions inner, under⟩, ?_⟩⟩
        simp only [inner, Option.map_some]
        exact List.mem_map.mpr ⟨_, own, rfl⟩
      rw [head] at among ⊢
      exact List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_, among, seen⟩),
        Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr
          ⟨_, StateProof.mem_of_lookup _ first, beq_self_eq_true _⟩, is⟩⟩
    · cases at_
  split at at_
  · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.mp at_
    subst eq
    exact (declares _ _ rfl).elim
  · cases at_

#print axioms rebound_used

end Kernel.DescribeProof.MemberStacks
