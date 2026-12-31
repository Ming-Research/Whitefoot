module

public import Whitefoot.DescribeProof.Formed.Targets
public import Whitefoot.DescribeProof.RootTypes.Rowed

/-!
# Leaving a counted loop ends a scope (part L8, #2122)

A counted loop captures its upper endpoint in a binding of its own, which is in
scope at its header, in its block and nowhere else (`upper_scope`). So the edge
that leaves the loop from the header ends a scope, and goes to the phase that
does so before it goes on (`leaves_loop`). The header of a loop that is a site
goes there itself where its range is empty.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes DescribeProof.Formed

/-! ## The scope of the capture -/

/-- Each name a statement of these binds is one the source can write. -/
def WordsBind (ss : List Tree) : Prop :=
  ∀ p s, stmtAt ss p = some s → (∀ x ∈ bindsAfter s, RootTypes.Word x) ∧ ∀ k, ∀ x ∈ bindsIn s k, RootTypes.Word x

theorem word_upper {x : String} (word : RootTypes.Word x) {q P : SPos} : binderName x q ≠ hiddenName "upper" P := by
  intro same
  have same : x = "#" ++ "upper" := binder_name same
  exact word.1 (by rw [same]; decide)

theorem captured_upper {x : String} {p P : SPos} (mem : x ∈ countedCaptures p) (same : x = hiddenName "upper" P) :
    P = p := by
  subst same
  rcases List.mem_cons.1 mem with same | mem
  · exact binder_position (x := "#" ++ "upper") (y := "#" ++ "upper") same
  · have same : hiddenName "upper" P = hiddenName "lower" p := List.mem_singleton.1 mem
    exact absurd (binder_name (x := "#" ++ "upper") (y := "#" ++ "lower") same) (by decide)

theorem lets_upper {ss : List Tree} {b P : SPos} {i : Nat} {env : List (String × String)} {e : String × String}
    (words : WordsBind ss) (mem : e ∈ letsBefore ss b 0 i env) (is : e.2 = hiddenName "upper" P) : e ∈ env := by
  rcases lets_from ss b 0 i env e mem with mem | ⟨n, s, hs, bound, root⟩
  · exact mem
  · exact absurd (root.symm.trans is) (word_upper ((words [n] s (by simpa only [stmtAt] using hs)).1 _ bound))

/-- What encloses a position keeps the capture of a loop only from a position
above it. -/
theorem upper_in {P : SPos} {keeps : Tree → SPos → List (String × String)}
    (keep : ∀ s p, ∀ e ∈ keeps s p, e.2 = hiddenName "upper" P → P = p) :
    ∀ (pos : SPos) (ss : List Tree) (b : SPos) (env : List (String × String)), WordsBind ss →
      ∀ e ∈ scopeIn keeps ss b pos env, e.2 = hiddenName "upper" P → e ∈ env ∨ P.length < b.length + pos.length
  | [], _, _, _, _, _, mem, _ => .inl (by simpa only [scopeIn] using mem)
  | [i], ss, b, env, words, e, mem, is => by
    rw [scopeIn] at mem
    exact .inl (lets_upper words mem is)
  | i :: k :: rest, ss, b, env, words, e, mem, is => by
    have inner : ∀ s, ss[i]? = some s →
        e ∈ boundIn s k (b ++ [i, k]) ++ (keeps s (b ++ [i]) ++ letsBefore ss b 0 i env) →
        e ∈ env ∨ P.length < b.length + (i :: k :: rest).length := by
      intro s hs mem
      rcases List.mem_append.1 mem with mem | mem
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
        exact absurd is (word_upper ((words [i] s (by simpa only [stmtAt] using hs)).2 k x (List.mem_reverse.1 hx)))
      rcases List.mem_append.1 mem with mem | mem
      · right
        rw [keep s _ e mem is]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · exact .inl (lets_upper words mem is)
    rw [scopeIn] at mem
    dsimp only at mem
    split at mem
    · rename_i s hs
      split at mem
      · rename_i blk hk
        rcases upper_in keep rest blk (b ++ [i, k]) _ (fun p s' at' => words (i :: k :: p) s' (by
          simp only [stmtAt, hs, hk]
          exact at')) e mem is with mem | short
        · exact inner s hs mem
        · right
          simp only [List.length_append, List.length_cons, List.length_nil] at short ⊢
          omega
      · exact inner s hs mem
    · exact .inl (lets_upper words mem is)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}
  {f : SourceFn} {P q : SPos}

section Scope

variable (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
include reads hf

theorem words_bind : WordsBind f.body :=
  fun _ _ stands => ⟨after_word reads hf stands, fun _ => in_word reads hf stands⟩

theorem upper_before (mem : hiddenName "upper" P ∈ rootsBefore f q) : P.length < q.length := by
  unfold rootsBefore at mem
  dsimp only at mem
  obtain ⟨e, mem, is⟩ := List.mem_map.1 mem
  refine (upper_in (P := P) ?_ q f.body [] _ (words_bind reads hf) e mem is).elim (fun mem => ?_) fun short => ?_
  · intro s p e he same
    have he : e ∈ (if s.stmt.prod == "for_stmt" then (countedCaptures p).map fun x => (x, x) else []) := he
    split at he
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      exact captured_upper hx same
    · cases he
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 mem
    exact absurd is (param_binder reads hf (List.mem_reverse.1 hp) _ _)
  · simpa using short

theorem upper_point {ph : Nat} (mem : hiddenName "upper" P ∈ scopeOfPoint f q ph) :
    P.length < q.length ∨ (P = q ∧ 2 ≤ ph ∧ (stmtAt f.body q).isSome = true) := by
  have named : ∀ {s k blk}, stmtAt f.body q = some s → hiddenName "upper" P ∉ (boundIn s k blk).map (·.2) := by
    intro s k blk hs mem
    obtain ⟨e, he, is⟩ := List.mem_map.1 mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    exact word_upper (in_word reads hf hs x (List.mem_reverse.1 hx)) is
  unfold scopeOfPoint at mem
  dsimp only at mem
  rcases List.mem_append.1 mem with mem | mem
  · split at mem
    · rename_i s hs
      split at mem
      · rename_i header
        rcases List.mem_append.1 mem with mem | mem
        · exact absurd mem (named hs)
        · exact .inr ⟨captured_upper mem rfl, of_decide_eq_true (Bool.and_eq_true_iff.1 header).2, by rw [hs]; rfl⟩
      · split at mem
        · exact absurd mem (named hs)
        · obtain ⟨x, hx, is⟩ := List.mem_map.1 mem
          exact absurd is (word_upper (after_word reads hf hs x (List.mem_reverse.1 hx)))
    · cases mem
  · exact .inl (upper_before reads hf mem)

theorem upper_site {x : String} (some_ : q ≠ []) (mem : hiddenName "upper" P ∈ siteScope f q x) :
    P.length < q.length := by
  have long : q.dropLast.length + 1 = q.length := by
    have := List.length_pos_iff.2 some_
    rw [List.length_dropLast]
    omega
  unfold siteScope at mem
  dsimp only at mem
  split at mem
  · cases mem
  · split at mem
    · have short := upper_before reads hf mem
      rw [List.length_append, List.length_singleton] at short
      omega
    · rcases upper_point reads hf mem with short | ⟨_, no, _⟩
      · rw [List.length_append, List.length_singleton] at short
        omega
      · omega

omit reads hf in
theorem around_short {body : List Tree} {a : SPos} (around : atomicAround body q = some a) : a.length < q.length := by
  unfold atomicAround at around
  have mem := List.mem_of_find?_eq_some around
  unfold enclosing at mem
  obtain ⟨n, hn, cut⟩ := List.mem_map.1 mem
  rw [List.mem_reverse, List.mem_filter, List.mem_range] at hn
  rw [← cut, List.length_take]
  omega

/-- The capture of a loop's upper endpoint is in scope only inside the loop, or
at its own statement past its first row. -/
theorem upper_scope {ph : Nat} (mem : hiddenName "upper" P ∈ pointScopeBy posInfo f q ph) :
    P.length < q.length ∨ (P = q ∧ ph ≠ 0 ∧ ph ≠ 5) := by
  have here : ∀ p i, posInfo f p = some i → hiddenName "upper" P ∈ i.here → P.length < p.length := by
    intro p i info mem
    obtain ⟨s, _, rfl⟩ := Option.map_eq_some_iff.1 info
    rcases upper_point reads hf (ph := 0) mem with short | ⟨_, no, _⟩
    · exact short
    · omega
  have header : ∀ p i, posInfo f p = some i → hiddenName "upper" P ∈ i.header → P.length < p.length ∨ P = p := by
    intro p i info mem
    obtain ⟨s, _, rfl⟩ := Option.map_eq_some_iff.1 info
    exact (upper_point reads hf (ph := 2) mem).imp_right (·.1)
  have nowhere : posInfo f q = none → ∀ k, hiddenName "upper" P ∈ scopeOfPoint f q k → P.length < q.length := by
    intro info k mem
    rcases upper_point reads hf mem with short | ⟨_, _, stands⟩
    · exact short
    · rw [Option.map_eq_none_iff.1 info] at stands
      cases stands
  unfold pointScopeBy at mem
  dsimp only at mem
  split at mem
  · rename_i late
    have late : 20 ≤ ph := late
    split at mem
    · rename_i i info
      split at mem
      · exact (header q i info mem).imp_right fun same => ⟨same, by omega, by omega⟩
      · rcases List.mem_append.1 mem with mem | mem
        · obtain ⟨s, stands, rfl⟩ := Option.map_eq_some_iff.1 info
          obtain ⟨e, he, is⟩ := List.mem_map.1 mem
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
          have bare := stmt_same (stmt_bare_at reads hf stands)
          have hx : x ∈ bindsIn s (ph - leavePhase 0) := by
            have hx := List.mem_reverse.1 hx
            unfold bindsIn at hx ⊢
            rwa [bare] at hx
          exact absurd is (word_upper (in_word reads hf stands x hx))
        · exact .inl (here q i info (List.mem_of_mem_drop mem))
    · exact .inl (nowhere (by assumption) _ mem)
  · split at mem
    · rename_i a around
      split at around
      · have short := around_short around
        split at mem
        · rename_i i info
          split at mem
          · rcases header a i info mem with less | same
            · exact .inl (Nat.lt_trans less short)
            · exact .inl (by rw [same]; exact short)
          · exact .inl (Nat.lt_trans (here a i info mem) short)
        · rcases upper_point reads hf mem with less | ⟨same, _⟩
          · exact .inl (Nat.lt_trans less short)
          · exact .inl (by rw [same]; exact short)
      · cases around
    · split at mem
      · rename_i i info
        split at mem
        · obtain ⟨s, stands, rfl⟩ := Option.map_eq_some_iff.1 info
          dsimp only at mem
          split at mem
          · refine .inl (upper_site reads hf ?_ mem)
            intro none_
            have odd := stmtAt_length _ _ _ stands
            rw [none_] at odd
            cases odd
          · cases mem
        · rename_i site
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at site
          split at mem
          · rename_i two
            have two : 2 ≤ ph := two
            exact (header q i info mem).imp_right fun same => ⟨same, by omega, site.1⟩
          · exact .inl (here q i info mem)
      · exact .inl (nowhere (by assumption) _ mem)

end Scope

/-! ## The edge past the loop -/

/-- **The edge that leaves a counted loop goes to the phase that ends the
loop's scope.** -/
theorem leaves_loop (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) {pos : SPos} {s0 : Tree}
    (stands : stmtAt f.body pos = some s0) (kind : s0.stmt.prod = "for_stmt") {t : Arrival}
    (found : testTarget posInfo f pos 2 [] s0.stmt 1
      (testEdge f.body pos s0.stmt (followingWith f.body pos) 1) = some t) :
    t = ((pos, leavePhase 1), []) := by
  have bare : s0.stmt.stmt = s0.stmt := stmt_same (stmt_bare_at reads hf stands)
  have form : valueForm? s0.stmt = none := by simp [valueForm?, kind]
  have blocks : (blocksOf s0.stmt).length = 1 := by simp [blocksOf, bare, form, formBlocks, kind]
  have binds : bindsAfter s0.stmt = [] := by simp [bindsAfter, bare, kind]
  obtain ⟨i, info, stmt⟩ : ∃ i, posInfo f pos = some i ∧ i.stmt = s0.stmt :=
    ⟨_, by unfold posInfo; rw [stands]; rfl, rfl⟩
  unfold testTarget at found
  obtain ⟨u, hu, eq⟩ := Option.map_eq_some_iff.1 found
  unfold testEdge at hu
  rw [blocks, ite_eq_right (by decide)] at hu
  dsimp only at eq
  rw [DescribeProof.Formed.stays stands (.inl hu)] at eq
  obtain ⟨short, own⟩ := next_past stands hu
  have there : hiddenName "upper" pos ∈ pointScopeBy posInfo f pos 2 := by
    have is : pointScopeBy posInfo f pos 2 = scopeOfPoint f pos 2 := by
      unfold pointScopeBy posInfo
      rw [stands]
      rfl
    rw [is]
    exact capture_scope stands kind List.mem_cons_self
  have gone : hiddenName "upper" pos ∈ leavingRootsBy posInfo f pos 2 u.1.1 u.1.2 [] := by
    unfold leavingRootsBy
    dsimp only
    refine List.mem_filter.2 ⟨?_, ?_⟩
    · rw [ite_eq_right (by simp), List.nil_append, info]
      dsimp only
      rw [ite_eq_right (by decide), stmt, binds]
      split
      · exact there
      · rw [ite_eq_right (by rw [kind]; decide)]
        exact there
    · rw [Bool.not_eq_true']
      refine Bool.eq_false_iff.2 fun has => ?_
      have has := List.contains_iff_mem.1 has
      have less : ¬pos.length < u.1.1.length := by omega
      split at has
      · split at has
        · rename_i j info'
          obtain ⟨s, _, rfl⟩ := Option.map_eq_some_iff.1 info'
          rcases upper_point reads hf (ph := 0) (List.mem_filter.1 has).1 with more | ⟨_, no, _⟩
          · exact less more
          · omega
        · exact less (upper_before reads hf has)
      · rcases upper_scope reads hf has with more | ⟨same, zero, five⟩
        · exact less more
        · exact (own same.symm).elim zero five
  have some_ : (leavingRootsBy posInfo f pos 2 u.1.1 u.1.2 []).isEmpty = false := by
    cases gone' : leavingRootsBy posInfo f pos 2 u.1.1 u.1.2 [] with
    | nil =>
      rw [gone'] at gone
      cases gone
    | cons _ _ => rfl
  rw [some_] at eq
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at eq
  exact eq.symm

end Kernel.FormsProof
