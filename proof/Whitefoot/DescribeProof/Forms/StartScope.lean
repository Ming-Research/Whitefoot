module

import all Init.Data.ToString.Extra
public import Whitefoot.ConcurrencyProof.OwedJoins
public import Whitefoot.DescribeProof.ClauseReads.RootsToward
public import Whitefoot.DescribeProof.RootTypes.Roots
public import Whitefoot.DescribeProof.SiteResume
public import Whitefoot.SourceStarts

/-!
# A binding that starts a call leaves no scope (part L8, #2123)

The result of a started call is bound at its join, which comes in the statement's
own block. So control goes on in that block, at a later statement or at a join
point (`started_next`), and each binding in scope at the statement is in scope
there (`started_quiet`). A statement's binding there is another one, since its key
has the statement's position (`position_inj`). Nor does a binding leave on the way
into an atomic statement's block, which goes to a statement of the block or to the
statement's own end (`entering_quiet`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.RootTypes L3

/-! ## A position and its text -/

private theorem fold_text : ∀ (l : List Nat) (a : String), (l.foldl (fun l r => l ++ ", " ++ toString r) a).toList =
    a.toList ++ l.flatMap fun r => ',' :: ' ' :: (toString r).toList
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, fold_text l, List.flatMap_cons, String.toList_append, String.toList_append,
      show ", ".toList = [',', ' '] by decide]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem position_text (x : Nat) (rest : List Nat) : (toString (x :: rest : SPos)).toList =
    '[' :: ((toString x).toList ++ ((rest.flatMap fun r => ',' :: ' ' :: (toString r).toList) ++ [']'])) := by
  show (List.toString (x :: rest)).toList = _
  cases rest with
  | nil =>
    rw [show List.toString [x] = "[" ++ toString x ++ "]" from rfl, String.toList_append, String.toList_append,
      show "[".toList = ['['] by decide, show "]".toList = [']'] by decide]
    simp only [List.flatMap_nil, List.cons_append, List.nil_append]
  | cons y rest =>
    have shape : (List.toString (x :: y :: rest)).toList =
        (List.foldl (fun l r => l ++ ", " ++ toString r) ("[" ++ toString x) (y :: rest)).toList ++ [']'] := by
      simp only [List.toString, String.toList_push]
    rw [shape, fold_text, String.toList_append, show "[".toList = ['['] by decide]
    simp only [List.cons_append, List.nil_append, List.append_assoc]

/-- Digits before what begins with none are told apart from it. -/
private theorem digits_split : ∀ {a b r s : List Char}, (∀ c ∈ a, c.isDigit = true) → (∀ c ∈ b, c.isDigit = true) →
    (∀ c, r.head? = some c → c.isDigit = false) → (∀ c, s.head? = some c → c.isDigit = false) → a ++ r = b ++ s →
    a = b ∧ r = s
  | [], [], _, _, _, _, _, _, eq => ⟨rfl, eq⟩
  | [], y :: b, r, s, _, digits, plain, _, eq => by
    have no := plain y (by rw [show r = y :: (b ++ s) from eq]; rfl)
    rw [digits y List.mem_cons_self] at no
    cases no
  | x :: a, [], r, s, digits, _, _, plain, eq => by
    have no := plain x (by rw [show s = x :: (a ++ r) from eq.symm]; rfl)
    rw [digits x List.mem_cons_self] at no
    cases no
  | x :: a, y :: b, r, s, left, right, plain, plain', eq => by
    have eq : x :: (a ++ r) = y :: (b ++ s) := eq
    obtain ⟨rfl, tail⟩ := List.cons.inj eq
    obtain ⟨rfl, rfl⟩ := digits_split (fun c h => left c (List.mem_cons_of_mem _ h))
      (fun c h => right c (List.mem_cons_of_mem _ h)) plain plain' tail
    exact ⟨rfl, rfl⟩

private theorem rest_plain (l : List Nat) : ∀ c, ((l.flatMap fun r => ',' :: ' ' :: (toString r).toList) ++
    [']']).head? = some c → c.isDigit = false := by
  intro c head
  cases l with
  | nil =>
    cases Option.some.inj head
    decide
  | cons x l =>
    cases Option.some.inj head
    decide

private theorem digits_same {x y : Nat} (h : (toString x).toList = (toString y).toList) : x = y :=
  Nat.repr_inj.mp (String.toList_injective h)

private theorem rest_inj : ∀ {l r : List Nat}, (l.flatMap fun r => ',' :: ' ' :: (toString r).toList) ++ [']'] =
    (r.flatMap fun r => ',' :: ' ' :: (toString r).toList) ++ [']'] → l = r
  | [], [], _ => rfl
  | [], y :: r, eq => by
    have eq := congrArg List.head? eq
    have eq : some ']' = some ',' := eq
    exact absurd (Option.some.inj eq) (by decide)
  | x :: l, [], eq => by
    have eq := congrArg List.head? eq
    have eq : some ',' = some ']' := eq
    exact absurd (Option.some.inj eq) (by decide)
  | x :: l, y :: r, eq => by
    simp only [List.flatMap_cons, List.cons_append, List.append_assoc] at eq
    have eq := (List.cons.inj (List.cons.inj eq).2).2
    obtain ⟨first, rest⟩ := digits_split (digits_toList x) (digits_toList y) (rest_plain l) (rest_plain r) eq
    rw [digits_same first, rest_inj rest]

/-- Two positions with the same text are the same. -/
theorem position_inj {x y : Nat} {l r : List Nat} (h : toString (x :: l : SPos) = toString (y :: r : SPos)) :
    x :: l = y :: r := by
  have h := congrArg String.toList h
  rw [position_text, position_text] at h
  obtain ⟨first, rest⟩ := digits_split (digits_toList x) (digits_toList y) (rest_plain l) (rest_plain r)
    (List.cons.inj h).2
  rw [digits_same first, rest_inj rest]

/-- Bindings with the same key are at the same position. -/
theorem binder_position {u v : String} {x y : Nat} {l r : List Nat}
    (h : binderName u (x :: l) = binderName v (y :: r)) : x :: l = y :: r := by
  obtain rfl := binder_name h
  have h := congrArg String.toList h
  rw [binder_chars, binder_chars] at h
  exact position_inj (String.toList_injective (List.cons.inj (List.append_cancel_left h)).2)

/-! ## The bindings in scope in a block -/

private theorem lets_bound : ∀ (ss : List Tree) (b : SPos) (j i : Nat) (env : List (String × String)),
    ∀ e ∈ letsBefore ss b j i env, e ∈ env ∨ ∃ n, n < i ∧ e.2 = binderName e.1 (b ++ [n])
  | [], _, _, _, _, _, h => .inl (by simpa only [letsBefore] using h)
  | s :: rest, b, j, i, env, e, h => by
    simp only [letsBefore] at h
    split at h
    · next lt =>
      rcases lets_bound rest b (j + 1) i _ e h with h | found
      · rcases List.mem_append.1 h with h | h
        · obtain ⟨x, _, rfl⟩ := List.mem_map.1 h
          exact .inr ⟨j, lt, rfl⟩
        · exact .inl h
      · exact .inr found
    · exact .inl h

/-- A name in scope before a statement is of the outer scope, or bound at a position
that is neither the statement's nor a later one's in its block. -/
private theorem scope_where {keeps : Tree → SPos → List (String × String)}
    (kept : ∀ s q, ∀ e ∈ keeps s q, ∃ x, e.2 = binderName x q) : ∀ (pre : SPos) (ss : List Tree) (b : SPos) (i : Nat)
    (env : List (String × String)), pre.length % 2 = 0 → ∀ e ∈ scopeIn keeps ss b (pre ++ [i]) env, e ∈ env ∨
      ∃ x h t, e.2 = binderName x (b ++ h :: t) ∧ ∀ j l, i ≤ j → h :: t ≠ pre ++ j :: l
  | [], ss, b, i, env, _, e, mem => by
    simp only [List.nil_append, scopeIn] at mem
    rcases lets_bound ss b 0 i env e mem with inside | ⟨n, lt, eq⟩
    · exact .inl inside
    · refine .inr ⟨e.1, n, [], eq, fun j l le same => ?_⟩
      have same : n = j := (List.cons.inj same).1
      omega
  | [_], _, _, _, _, even, _, _ => by simp at even
  | h :: k :: rest, ss, b, i, env, even, e, mem => by
    have even : rest.length % 2 = 0 := by
      simp only [List.length_cons] at even
      omega
    have long : ∀ (l : List Nat) j l', l.length < 3 → l ≠ h :: k :: rest ++ j :: l' := fun l j l' short same => by
      have len := congrArg List.length same
      simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil] at len
      omega
    have lets : e ∈ letsBefore ss b 0 h env → e ∈ env ∨
        ∃ x h' t, e.2 = binderName x (b ++ h' :: t) ∧ ∀ j l, i ≤ j → h' :: t ≠ h :: k :: rest ++ j :: l := fun mem => by
      rcases lets_bound ss b 0 h env e mem with inside | ⟨n, _, eq⟩
      · exact .inl inside
      · exact .inr ⟨e.1, n, [], eq, fun j l _ => long [n] j l (by simp)⟩
    simp only [List.cons_append, scopeIn] at mem
    cases there : ss[h]? with
    | none =>
      simp only [there] at mem
      exact lets mem
    | some s =>
      have outer : e ∈ boundIn s k (b ++ [h, k]) ++ (keeps s (b ++ [h]) ++ letsBefore ss b 0 h env) → e ∈ env ∨
          ∃ x h' t, e.2 = binderName x (b ++ h' :: t) ∧ ∀ j l, i ≤ j → h' :: t ≠ h :: k :: rest ++ j :: l := by
        intro mem
        rcases List.mem_append.1 mem with mem | mem
        · obtain ⟨x, _, rfl⟩ := List.mem_map.1 mem
          exact .inr ⟨x, h, [k], rfl, fun j l _ => long [h, k] j l (by simp)⟩
        rcases List.mem_append.1 mem with mem | mem
        · obtain ⟨x, eq⟩ := kept _ _ e mem
          exact .inr ⟨x, h, [], eq, fun j l _ => long [h] j l (by simp)⟩
        · exact lets mem
      cases block : (blocksOf s)[k]? with
      | none =>
        simp only [there, block] at mem
        exact outer mem
      | some ss' =>
        simp only [there, block] at mem
        rcases scope_where kept rest ss' (b ++ [h, k]) i _ even e mem with mem | ⟨x, h', t, eq, apart⟩
        · exact outer mem
        · refine .inr ⟨x, h, k :: h' :: t, by rw [eq, List.append_assoc]; rfl, fun j l le same => ?_⟩
          have same : h :: k :: h' :: t = h :: k :: (rest ++ j :: l) := same
          exact apart j l le (List.cons.inj (List.cons.inj same).2).2

private theorem lets_add : ∀ (ss : List Tree) (b : SPos) (j i n : Nat) (env : List (String × String)) {s : Tree},
    ss[n]? = some s → j + n < i → ∀ x ∈ bindsAfter s, (x, binderName x (b ++ [j + n])) ∈ letsBefore ss b j i env
  | [], _, _, _, _, _, _, at_, _, _, _ => by simp at at_
  | s' :: rest, b, j, i, n, env, s, at_, lt, x, mem => by
    have before : j < i := by omega
    simp only [letsBefore, before, ↓reduceIte]
    cases n with
    | zero =>
      have at_ : some s' = some s := at_
      cases at_
      exact SiteResume.lets_keep _ _ _ _ _ _ (List.mem_append_left _
        (List.mem_map.2 ⟨x, List.mem_reverse.2 mem, rfl⟩))
    | succ n =>
      have at_ : rest[n]? = some s := at_
      have := lets_add rest b (j + 1) i n ((bindsAfter s').reverse.map (fun x => (x, binderName x (b ++ [j]))) ++ env)
        at_ (by omega) x mem
      rw [show j + 1 + n = j + (n + 1) by omega] at this
      exact this

private theorem scope_add (keeps : Tree → SPos → List (String × String)) : ∀ (pre : SPos) (ss : List Tree) (b : SPos)
    (i : Nat) (env : List (String × String)) {s : Tree}, pre.length % 2 = 0 → stmtAt ss (pre ++ [i]) = some s →
      ∀ x ∈ bindsAfter s, (x, binderName x (b ++ (pre ++ [i]))) ∈ scopeIn keeps ss b (pre ++ [i + 1]) env
  | [], ss, b, i, env, s, _, at_, x, mem => by
    have at_ : ss[i]? = some s := at_
    simp only [List.nil_append, scopeIn]
    have := lets_add ss b 0 (i + 1) i env at_ (by omega) x mem
    rw [Nat.zero_add] at this
    exact this
  | [_], _, _, _, _, _, even, _, _, _ => by simp at even
  | h :: k :: rest, ss, b, i, env, s, even, at_, x, mem => by
    have even : rest.length % 2 = 0 := by
      simp only [List.length_cons] at even
      omega
    simp only [List.cons_append, scopeIn]
    cases there : ss[h]? with
    | none =>
      cases rest <;> simp [stmtAt, there] at at_
    | some s' =>
      cases block : (blocksOf s')[k]? with
      | none =>
        cases rest <;> simp [stmtAt, there, block] at at_
      | some ss' =>
        have at_ : stmtAt ss' (rest ++ [i]) = some s := by
          cases rest <;> simpa only [List.nil_append, List.cons_append, stmtAt, there, block] using at_
        have := scope_add keeps rest ss' (b ++ [h, k]) i (boundIn s' k (b ++ [h, k]) ++
          (keeps s' (b ++ [h]) ++ letsBefore ss b 0 h env)) even at_ x mem
        rw [List.append_assoc] at this
        simp only [block]
        exact this

section Scope

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {fn : SourceFn} {b : SPos} {i j : Nat} {s0 : Tree}

/-- The bindings in scope at a statement are in scope before each later one of its
block. -/
theorem roots_later (at_ : stmtAt fn.body (b ++ [i]) = some s0) (even : b.length % 2 = 0) (lt : i < j) :
    ∀ x ∈ scopeOfPoint fn (b ++ [i]) 0, x ∈ rootsBefore fn (b ++ [j]) := by
  intro x mem
  have next : x ∈ rootsBefore fn (b ++ [i + 1]) := by
    have mem : x ∈ (bindsAfter s0).reverse.map (binderName · (b ++ [i])) ++ rootsBefore fn (b ++ [i]) := by
      unfold scopeOfPoint at mem
      simpa [at_] using mem
    rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨y, own, rfl⟩ := List.mem_map.1 mem
      unfold rootsBefore
      exact List.mem_map.2 ⟨_, scope_add _ b fn.body [] i _ even at_ y (List.mem_reverse.1 own), rfl⟩
    · exact SiteResume.roots_more fn even i x mem
  have later : ∀ n, x ∈ rootsBefore fn (b ++ [i + 1 + n]) := by
    intro n
    induction n with
    | zero => exact next
    | succ n ih => exact SiteResume.roots_more fn even _ x ih
  rw [show j = i + 1 + (j - (i + 1)) by omega]
  exact later _

/-- What is in scope before a statement is bound neither by it or a later one of
its block, nor inside one of these. -/
theorem roots_short (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) (even : b.length % 2 = 0) (le : i ≤ j) :
    ∀ x ∈ rootsBefore fn (b ++ [i]), ∀ y l, x ≠ binderName y (b ++ j :: l) := by
  intro x mem y l same
  unfold rootsBefore at mem
  obtain ⟨e, inner, rfl⟩ := List.mem_map.1 mem
  have outer_or := scope_where (fun s q e mem => by
    split at mem
    · obtain ⟨x, one, eq⟩ := List.mem_map.1 mem
      rw [← eq]
      simp only [countedCaptures, List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with one | one <;> exact ⟨_, one⟩
    · cases mem) b fn.body [] i _ even e inner
  rcases outer_or with outer | ⟨z, h, t, eq, apart⟩
  · obtain ⟨p, param, rfl⟩ := List.mem_map.1 outer
    exact param_binder reads hf (List.mem_reverse.1 param) _ _ same
  · obtain ⟨a, l', shape⟩ : ∃ a l', b ++ j :: l = a :: l' := by cases b <;> exact ⟨_, _, rfl⟩
    have eq : e.2 = binderName z (h :: t) := eq
    rw [shape] at same
    have at_ := binder_position (eq.symm.trans same)
    rw [← shape] at at_
    exact apart j l le at_

/-- None is a binding of the later one. -/
theorem roots_apart (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) (even : b.length % 2 = 0) (lt : i < j) :
    ∀ x ∈ scopeOfPoint fn (b ++ [i]) 0, ∀ y, x ≠ binderName y (b ++ [j]) := by
  intro x mem y same
  obtain ⟨a, l, shape⟩ : ∃ a l, b ++ [j] = a :: l := by cases b <;> exact ⟨_, _, rfl⟩
  have other : ∀ z h t, x = binderName z (h :: t) → h :: t ≠ b ++ [j] → False := fun z h t eq apart => by
    rw [shape] at same apart
    exact apart (binder_position (eq.symm.trans same))
  unfold scopeOfPoint at mem
  rcases List.mem_append.1 mem with mem | mem
  · obtain ⟨a', l', shape'⟩ : ∃ a l, b ++ [i] = a :: l := by cases b <;> exact ⟨_, _, rfl⟩
    have own : ∃ z, x = binderName z (b ++ [i]) := by
      split at mem
      · simp only [ge_iff_le, show ¬ 2 ≤ 0 by decide, decide_false, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte] at mem
        obtain ⟨z, _, eq⟩ := List.mem_map.1 mem
        exact ⟨z, eq.symm⟩
      · cases mem
    obtain ⟨z, eq⟩ := own
    rw [shape'] at eq
    refine other z a' l' eq fun e => ?_
    rw [← shape'] at e
    have := (List.cons.inj (List.append_cancel_left e)).1
    omega
  · exact roots_short reads hf even (Nat.le_of_lt lt) x mem y [] same

/-! ## Where control goes on after a start -/

/-- After a binding that starts a call control goes on in its block: at a later
statement, or at the join point of a call joined at the first of these. -/
theorem started_next (at_ : stmtAt fn.body (b ++ [i]) = some s0) (even : b.length % 2 = 0) {x : String} {ck : List Tree}
    (start : spawnBinding? s0 = some (x, ck)) {a : Arrival} (next : followingWith fn.body (b ++ [i]) = some a) :
    ∃ ss, blockAt fn.body b = some ss ∧ i < ss.length ∧ ((∃ j, i < j ∧ a.1 = (b ++ [j], 0)) ∨
      ∃ k t y ck', a.1 = (b ++ [k], 5) ∧ ss[k]? = some t ∧ spawnBinding? t = some (y, ck') ∧
        siteKey ss (joinSiteOf fn.body b ss k y) = firstRunnable (ss.drop (i + 1)) (i + 1)) := by
  rw [Formed.stmtAt_snoc b fn.body i even] at at_
  obtain ⟨ss, block, there⟩ := Option.bind_eq_some_iff.1 at_
  refine ⟨ss, block, OwedJoins.index_lt there, ?_⟩
  unfold followingWith resumeAtWith at next
  rw [List.dropLast_concat, List.getLast?_concat, Option.getD_some] at next
  simp only [resumeCore, block, ↓reduceIte] at next
  have joining : ∀ {key : Option Nat} {k : Nat} {rest : List Nat}, joinsAt fn.body b ss key = k :: rest →
      ∃ t y ck', ss[k]? = some t ∧ spawnBinding? t = some (y, ck') ∧ siteKey ss (joinSiteOf fn.body b ss k y) = key :=
    fun joins => Formed.mem_joinsAt (by rw [joins]; exact List.mem_cons_self)
  cases key : firstRunnable (ss.drop (i + 1)) (i + 1) with
  | some j =>
    simp only [key] at next
    cases joins : joinsAt fn.body b ss (some j) with
    | nil =>
      simp only [joins] at next
      cases next
      exact .inl ⟨j, (OwedJoins.first_at key).1, rfl⟩
    | cons k rest =>
      simp only [joins] at next
      cases next
      obtain ⟨t, y, ck', at', spawn, site⟩ := joining joins
      exact .inr ⟨k, t, y, ck', rfl, at', spawn, site⟩
  | none =>
    simp only [key] at next
    cases joins : joinsAt fn.body b ss none with
    | nil =>
      exfalso
      have joined : OwedJoins.JoinedAt fn.body b i (siteIndex fn.body b ss i x) :=
        ⟨ss, s0, x, ck, block, there, start, rfl⟩
      have after := joined.lt
      have last : siteIndex fn.body b ss i x = ss.length := by
        rcases joined.site block with last | ⟨s, at', runs⟩
        · exact last
        · have le := OwedJoins.first_le (i := i + 1) after at' runs
          rw [key, Option.getD_none] at le
          have := OwedJoins.index_lt at'
          omega
      rw [last] at joined
      have mem := (OwedJoins.joins_iff (key := none) block (fun _ h => nomatch h)).2 joined
      rw [joins] at mem
      cases mem
    | cons k rest =>
      simp only [joins] at next
      cases next
      obtain ⟨t, y, ck', at', spawn, site⟩ := joining joins
      exact .inr ⟨k, t, y, ck', rfl, at', spawn, site⟩

/-- No root leaves scope on the way there. -/
theorem started_quiet (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) {pos : SPos}
    (at_ : stmtAt fn.body pos = some s0) {x : String} {ck : List Tree} (start : spawnBinding? s0 = some (x, ck))
    {a : Arrival} (next : followingWith fn.body pos = some a) :
    leavingRootsBy posInfo fn pos 0 a.1.1 a.1.2 [] = [] := by
  obtain ⟨split_, even⟩ := OwedJoins.snoc_of_statement at_
  generalize pos.dropLast = b at split_ even
  generalize pos.getLast?.getD 0 = i at split_
  subst split_
  obtain ⟨ss, block, inside, goes⟩ := started_next at_ even start next
  obtain ⟨info, known, here⟩ : ∃ info, posInfo fn (b ++ [i]) = some info ∧
      info.here = scopeOfPoint fn (b ++ [i]) 0 := by
    unfold posInfo
    rw [at_]
    exact ⟨_, rfl, rfl⟩
  unfold leavingRootsBy
  refine List.filter_eq_nil_iff.2 fun x mem => ?_
  have scope : x ∈ scopeOfPoint fn (b ++ [i]) 0 := by
    have own : pointScopeBy posInfo fn (b ++ [i]) 0 = scopeOfPoint fn (b ++ [i]) 0 := by
      simp [pointScopeBy, known, here, leavePhase]
    have ordinary : (s0.stmt.prod == "give_stmt") = false := by
      rw [Formed.spawnBinding_prod start]
      decide
    have stmt : info.stmt = s0.stmt := by
      unfold posInfo at known
      rw [at_] at known
      cases known
      rfl
    simp only [own, known, stmt, ordinary, show ¬ leavePhase 0 ≤ 0 by decide, ↓reduceIte, List.nil_append,
      Bool.false_eq_true] at mem
    split at mem
    · cases mem
    · split at mem
      · exact List.mem_of_mem_drop mem
      · exact mem
  suffices x ∈ (if a.1.2 == 0 then
      match posInfo fn a.1.1 with
      | some i => i.here.filter fun b => !((bindsAfter i.stmt).map (binderName · a.1.1)).contains b
      | none => rootsBefore fn a.1.1
    else pointScopeBy posInfo fn a.1.1 a.1.2) by
    have has := List.contains_iff_mem.2 this
    intro no
    rw [Bool.not_eq_true'] at no
    exact Bool.noConfusion (has.symm.trans no)
  rcases goes with ⟨j, lt, eq⟩ | ⟨k, t, y, ck', eq, there, spawn, site⟩
  · rw [eq]
    simp only [BEq.rfl, ↓reduceIte]
    have later := roots_later at_ even lt x scope
    split
    · next info' known' =>
      have here' : info'.here = scopeOfPoint fn (b ++ [j]) 0 := by
        unfold posInfo at known'
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 known'
        rfl
      refine List.mem_filter.2 ⟨by rw [here']; exact List.mem_append_right _ later, ?_⟩
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro mem
      obtain ⟨z, _, same⟩ := List.mem_map.1 (List.contains_iff_mem.1 mem)
      exact roots_apart reads hf even lt x scope z same.symm
    · exact later
  · rw [eq]
    have at' : stmtAt fn.body (b ++ [k]) = some t := by
      rw [Formed.stmtAt_snoc b fn.body k even, block]
      exact there
    have point : pointScopeBy posInfo fn (b ++ [k]) 5 = siteScope fn (b ++ [k]) y := by
      have again : spawnBinding? t.stmt = some (y, ck') := by
        obtain ⟨_, _, _, _, shape, _⟩ := SourceStarts.binding_shape spawn
        have same : t.stmt.stmt = t.stmt := by
          rw [shape]
          rfl
        rw [← spawn]
        unfold spawnBinding?
        rw [same]
      simp [pointScopeBy, posInfo, at', again, leavePhase]
    simp only [show ((5 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, point]
    unfold siteScope
    rw [List.dropLast_concat, List.getLast?_concat, Option.getD_some]
    simp only [block, site]
    cases key : firstRunnable (ss.drop (i + 1)) (i + 1) with
    | some j => exact roots_later at_ even (OwedJoins.first_at key).1 x scope
    | none =>
      by_cases last : ss.length - 1 = i
      · rw [last]
        exact scope
      · exact List.mem_append_right _ (roots_later at_ even (by omega) x scope)

/-! ## The scope of a block binding

The key of a block binding names an even-length position. Statement
bindings and counted-loop captures name odd-length positions instead. -/

theorem binder_snoc {x y : String} {b c : SPos} {i j : Nat}
    (eq : binderName x (b ++ [i]) = binderName y (c ++ [j])) : b ++ [i] = c ++ [j] := by
  cases b <;> cases c <;> exact binder_position eq

theorem scope_keeps (keeps : Tree → SPos → List (String × String)) :
    ∀ (pos : SPos) (ss : List Tree) (b : SPos) (env : List (String × String)),
      ∀ e ∈ env, e ∈ scopeIn keeps ss b pos env
  | [], _, _, _, _, mem => mem
  | [i], ss, b, env, e, mem => SiteResume.lets_keep ss b 0 i env e mem
  | i :: k :: rest, ss, b, env, e, mem => by
    have before := SiteResume.lets_keep ss b 0 i env e mem
    rw [scopeIn]
    split
    · split
      · exact scope_keeps keeps rest _ _ _ e (List.mem_append_right _ (List.mem_append_right _ before))
      · exact List.mem_append_right _ (List.mem_append_right _ before)
    · exact before

private theorem block_bound (keeps : Tree → SPos → List (String × String)) (tail : SPos) (x : String) :
    ∀ (c : SPos) (ss : List Tree) (b : SPos) (env : List (String × String)) {t : Tree},
      stmtAt ss c = some t → x ∈ bindsIn t 0 →
      (x, binderName x (b ++ (c ++ [0]))) ∈ scopeIn keeps ss b (c ++ 0 :: tail) env
  | [], _, _, _, _, at_, _ => by cases at_
  | [i], ss, b, env, t, at_, binds => by
    have found : ss[i]? = some t := at_
    have here : (x, binderName x (b ++ [i, 0])) ∈ boundIn t 0 (b ++ [i, 0]) :=
      List.mem_map.2 ⟨x, List.mem_reverse.2 binds, rfl⟩
    simp only [List.cons_append, List.nil_append, scopeIn, found]
    split
    · exact scope_keeps keeps tail _ _ _ _ (List.mem_append_left _ here)
    · exact List.mem_append_left _ here
  | i :: k :: rest, ss, b, env, t, at_, binds => by
    rw [stmtAt] at at_
    split at at_
    · next s there =>
      split at at_
      · next inner block =>
        simp only [List.cons_append, scopeIn, there, block]
        have recursed := block_bound keeps tail x rest inner (b ++ [i, k])
          (boundIn s k (b ++ [i, k]) ++ (keeps s (b ++ [i]) ++ letsBefore ss b 0 i env)) at_ binds
        rw [List.append_assoc] at recursed
        exact recursed
      · cases at_
    · cases at_

theorem block_in_roots {c pos : SPos} {x : String} (at_ : stmtAt fn.body c = some s0)
    (binds : x ∈ bindsIn s0 0) (under : (c ++ [0]) <+: pos) :
    binderName x (c ++ [0]) ∈ rootsBefore fn pos := by
  obtain ⟨tail, rfl⟩ := under
  rw [List.append_assoc]
  unfold rootsBefore
  exact List.mem_map.2 ⟨_, block_bound _ tail x c fn.body [] _ at_ binds, rfl⟩

private theorem block_where {c : SPos} {x : String} (odd : c.length % 2 = 1)
    {keeps : Tree → SPos → List (String × String)}
    (kept : ∀ s q, ∀ e ∈ keeps s q, ∃ y, e.2 = binderName y q) :
    ∀ (pos : SPos) (ss : List Tree) (b : SPos) (env : List (String × String)), b.length % 2 = 0 →
      ∀ e ∈ scopeIn keeps ss b pos env, e.2 = binderName x (c ++ [0]) →
        e ∈ env ∨ (c ++ [0]) <+: b ++ pos
  | [], _, _, _, _, _, mem, _ => .inl mem
  | [i], ss, b, env, even, e, mem, eq => by
    rcases lets_bound ss b 0 i env e mem with hit | ⟨j, _, key⟩
    · exact .inl hit
    · have len := congrArg List.length (binder_snoc (key.symm.trans eq))
      simp only [List.length_append, List.length_cons, List.length_nil] at len
      omega
  | i :: k :: rest, ss, b, env, even, e, mem, eq => by
    have before : e ∈ letsBefore ss b 0 i env → e ∈ env := by
      intro inside
      rcases lets_bound ss b 0 i env e inside with hit | ⟨j, _, key⟩
      · exact hit
      · have len := congrArg List.length (binder_snoc (key.symm.trans eq))
        simp only [List.length_append, List.length_cons, List.length_nil] at len
        omega
    rw [scopeIn] at mem
    split at mem
    · next s there =>
      have outer : e ∈ boundIn s k (b ++ [i, k]) ++ (keeps s (b ++ [i]) ++ letsBefore ss b 0 i env) →
          e ∈ env ∨ (c ++ [0]) <+: b ++ i :: k :: rest := by
        intro inside
        rcases List.mem_append.1 inside with bound | other
        · obtain ⟨y, _, rfl⟩ := List.mem_map.1 bound
          have key : binderName y ((b ++ [i]) ++ [k]) = binderName x (c ++ [0]) := by
            rw [List.append_assoc]
            exact eq
          exact .inr ⟨rest, by rw [← binder_snoc key, List.append_assoc, List.append_assoc]; rfl⟩
        rcases List.mem_append.1 other with extra | prev
        · obtain ⟨_, key⟩ := kept _ _ _ extra
          have len := congrArg List.length (binder_snoc (key.symm.trans eq))
          simp only [List.length_append, List.length_cons, List.length_nil] at len
          omega
        exact .inl (before prev)
      split at mem
      · next inner block =>
        have even' : (b ++ [i, k]).length % 2 = 0 := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rcases block_where odd kept rest inner (b ++ [i, k]) _ even' e mem eq with hit | under
        · exact outer hit
        · rw [List.append_assoc] at under
          exact .inr under
      · exact outer mem
    · exact .inl (before mem)

theorem block_of_roots (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns)
    {c pos : SPos} {x : String} (odd : c.length % 2 = 1)
    (mem : binderName x (c ++ [0]) ∈ rootsBefore fn pos) : (c ++ [0]) <+: pos := by
  unfold rootsBefore at mem
  obtain ⟨e, inside, eq⟩ := List.mem_map.1 mem
  rcases block_where odd (fun s q e h => by
    split at h
    · obtain ⟨v, one, key⟩ := List.mem_map.1 h
      rw [← key]
      simp only [countedCaptures, List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with one | one <;> exact ⟨_, one⟩
    · cases h) pos fn.body [] _ rfl e inside eq with param | under
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 param
    exact absurd eq (param_binder reads hf (List.mem_reverse.1 hp) _ _)
  · exact under

/-! ## Entering an atomic statement's block -/

private theorem scope_short {keeps : Tree → SPos → List (String × String)}
    (kept : ∀ s q, ∀ e ∈ keeps s q, ∃ y, e.2 = binderName y q) :
    ∀ (pos : SPos) (ss : List Tree) (b : SPos) (env : List (String × String)), ∀ e ∈ scopeIn keeps ss b pos env,
      e ∈ env ∨ ∃ y h t, e.2 = binderName y (h :: t) ∧ (h :: t).length ≤ b.length + pos.length
  | [], _, _, _, _, mem => .inl mem
  | [i], ss, b, env, e, mem => by
    rcases lets_bound ss b 0 i env e mem with hit | ⟨n, _, eq⟩
    · exact .inl hit
    · obtain ⟨h, t, shape⟩ : ∃ h t, b ++ [n] = h :: t := by cases b <;> exact ⟨_, _, rfl⟩
      refine .inr ⟨e.1, h, t, by rw [← shape]; exact eq, ?_⟩
      rw [← shape]
      simp
  | i :: k :: rest, ss, b, env, e, mem => by
    have named : ∀ y (q : SPos), e.2 = binderName y (b ++ q) → q ≠ [] → q.length ≤ rest.length + 2 →
        ∃ y h t, e.2 = binderName y (h :: t) ∧ (h :: t).length ≤ b.length + (i :: k :: rest).length := by
      intro y q eq some_ short
      obtain ⟨h, t, shape⟩ : ∃ h t, b ++ q = h :: t := by
        cases b with
        | nil => cases q with
          | nil => exact absurd rfl some_
          | cons h t => exact ⟨h, t, rfl⟩
        | cons h t => exact ⟨h, t ++ q, rfl⟩
      refine ⟨y, h, t, by rw [← shape]; exact eq, ?_⟩
      rw [← shape, List.length_append]
      simp only [List.length_cons]
      omega
    have before : e ∈ letsBefore ss b 0 i env → e ∈ env ∨
        ∃ y h t, e.2 = binderName y (h :: t) ∧ (h :: t).length ≤ b.length + (i :: k :: rest).length := by
      intro inside
      rcases lets_bound ss b 0 i env e inside with hit | ⟨n, _, eq⟩
      · exact .inl hit
      · exact .inr (named e.1 [n] eq (by simp) (by simp))
    rw [scopeIn] at mem
    split at mem
    · next s there =>
      have outer : e ∈ boundIn s k (b ++ [i, k]) ++ (keeps s (b ++ [i]) ++ letsBefore ss b 0 i env) → e ∈ env ∨
          ∃ y h t, e.2 = binderName y (h :: t) ∧ (h :: t).length ≤ b.length + (i :: k :: rest).length := by
        intro inside
        rcases List.mem_append.1 inside with bound | other
        · obtain ⟨y, _, rfl⟩ := List.mem_map.1 bound
          exact .inr (named y [i, k] rfl (by simp) (by simp))
        rcases List.mem_append.1 other with extra | prev
        · obtain ⟨y, eq⟩ := kept _ _ _ extra
          exact .inr (named y [i] eq (by simp) (by simp))
        · exact before prev
      split at mem
      · next inner block =>
        rcases scope_short kept rest inner (b ++ [i, k]) _ e mem with hit | ⟨y, h, t, eq, short⟩
        · exact outer hit
        · refine .inr ⟨y, h, t, eq, ?_⟩
          simp only [List.length_append, List.length_cons, List.length_nil] at short ⊢
          omega
      · exact outer mem
    · exact before mem

private theorem scope_inside (keeps : Tree → SPos → List (String × String)) (k : Nat) (tail : SPos) :
    ∀ (c : SPos) (ss : List Tree) (b : SPos) (env : List (String × String)) {t : Tree}, stmtAt ss c = some t →
      ∀ e ∈ scopeIn keeps ss b c env, e ∈ scopeIn keeps ss b (c ++ k :: tail) env
  | [], _, _, _, _, at_, _, _ => by cases at_
  | [i], ss, b, env, t, at_, e, mem => by
    have found : ss[i]? = some t := at_
    have mem : e ∈ letsBefore ss b 0 i env := mem
    simp only [List.cons_append, List.nil_append, scopeIn, found]
    split
    · exact scope_keeps keeps tail _ _ _ _ (List.mem_append_right _ (List.mem_append_right _ mem))
    · exact List.mem_append_right _ (List.mem_append_right _ mem)
  | i :: j :: rest, ss, b, env, t, at_, e, mem => by
    rw [stmtAt] at at_
    split at at_
    · next s there =>
      split at at_
      · next inner block =>
        simp only [scopeIn, there, block] at mem
        simp only [List.cons_append, scopeIn, there, block]
        exact scope_inside keeps k tail rest inner _ _ at_ e mem
      · cases at_
    · cases at_

/-- Control enters an atomic statement's block at its first statement that runs, or
at the statement's end. Where a call's join is reached first, the call was started
before, and so not in this block. -/
theorem atomic_entered {pos : SPos} (at_ : stmtAt fn.body pos = some s0) (kind : s0.stmt.prod = "atomic_stmt")
    {a : Arrival} (entered : enterWith fn.body pos 0 = some a) :
    (∃ j, a.1 = (pos ++ [0] ++ [j], 0)) ∨ a.1 = (pos, 7) := by
  unfold enterWith resumeAtWith at entered
  cases block : blockAt fn.body (pos ++ [0]) with
  | none =>
    simp only [resumeCore, block] at entered
    cases entered
  | some ss =>
    simp only [resumeCore, block, List.drop_zero, Formed.no_first_join, ↓reduceIte] at entered
    cases key : firstRunnable ss 0 with
    | some j =>
      simp only [key] at entered
      cases entered
      exact .inl ⟨j, rfl⟩
    | none =>
      simp only [key, List.getLast?_concat, List.dropLast_concat, at_, Option.map_some, kind] at entered
      cases entered
      exact .inr rfl

/-- No root leaves scope on the way into an atomic statement's block. -/
theorem entering_quiet (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns) {pos : SPos}
    (at_ : stmtAt fn.body pos = some s0) (kind : s0.stmt.prod = "atomic_stmt") {a : Arrival}
    (entered : enterWith fn.body pos 0 = some a) : leavingRootsBy posInfo fn pos 0 a.1.1 a.1.2 [] = [] := by
  obtain ⟨info, known, here, header, stmt⟩ : ∃ info, posInfo fn pos = some info ∧
      info.here = scopeOfPoint fn pos 0 ∧ info.header = scopeOfPoint fn pos 2 ∧ info.stmt = s0.stmt := by
    unfold posInfo
    rw [at_]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  unfold leavingRootsBy
  refine List.filter_eq_nil_iff.2 fun x mem => ?_
  have scope : x ∈ rootsBefore fn pos := by
    have own : pointScopeBy posInfo fn pos 0 = scopeOfPoint fn pos 0 := by
      simp [pointScopeBy, known, here, leavePhase]
    have ordinary : (s0.stmt.prod == "give_stmt") = false := by
      rw [kind]
      decide
    simp only [own, known, stmt, ordinary, show ¬ leavePhase 0 ≤ 0 by decide, ↓reduceIte, List.nil_append,
      Bool.false_eq_true] at mem
    have whole : x ∈ scopeOfPoint fn pos 0 := by
      split at mem
      · cases mem
      · split at mem
        · exact List.mem_of_mem_drop mem
        · exact mem
    have none_ : bindsAfter s0 = [] := by simp [bindsAfter, kind]
    unfold scopeOfPoint at whole
    simpa [at_, none_] using whole
  suffices x ∈ (if a.1.2 == 0 then
      match posInfo fn a.1.1 with
      | some i => i.here.filter fun b => !((bindsAfter i.stmt).map (binderName · a.1.1)).contains b
      | none => rootsBefore fn a.1.1
    else pointScopeBy posInfo fn a.1.1 a.1.2) by
    have has := List.contains_iff_mem.2 this
    intro no
    rw [Bool.not_eq_true'] at no
    exact Bool.noConfusion (has.symm.trans no)
  rcases atomic_entered at_ kind entered with ⟨j, eq⟩ | eq
  · rw [eq]
    simp only [BEq.rfl, ↓reduceIte]
    have later : x ∈ rootsBefore fn (pos ++ [0] ++ [j]) := by
      unfold rootsBefore at scope ⊢
      obtain ⟨e, inner, rfl⟩ := List.mem_map.1 scope
      rw [List.append_assoc]
      exact List.mem_map.2 ⟨e, scope_inside _ 0 [j] pos fn.body [] _ at_ e inner, rfl⟩
    split
    · next info' known' =>
      have here' : info'.here = scopeOfPoint fn (pos ++ [0] ++ [j]) 0 := by
        unfold posInfo at known'
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 known'
        rfl
      refine List.mem_filter.2 ⟨by rw [here']; exact List.mem_append_right _ later, ?_⟩
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro mem
      obtain ⟨z, _, same⟩ := List.mem_map.1 (List.contains_iff_mem.1 mem)
      unfold rootsBefore at scope
      obtain ⟨e, inner, rfl⟩ := List.mem_map.1 scope
      rcases scope_short (fun s q e h => by
          split at h
          · obtain ⟨v, one, key⟩ := List.mem_map.1 h
            rw [← key]
            simp only [countedCaptures, List.mem_cons, List.not_mem_nil, or_false] at one
            rcases one with one | one <;> exact ⟨_, one⟩
          · cases h) pos fn.body [] _ e inner with param | ⟨y, h, t, eq, short⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 param
        exact param_binder reads hf (List.mem_reverse.1 hp) _ _ same.symm
      · obtain ⟨h', t', shape⟩ : ∃ h t, pos ++ [0] ++ [j] = h :: t := by cases pos <;> exact ⟨_, _, rfl⟩
        have same : binderName y (h :: t) = binderName z (h' :: t') := by
          rw [← shape]
          exact eq.symm.trans same.symm
        have len := congrArg List.length (binder_position same)
        rw [← shape] at len
        simp only [List.length_append, List.length_cons, List.length_nil] at len short
        omega
    · exact later
  · rw [eq]
    have point : pointScopeBy posInfo fn pos 7 = info.header := by simp [pointScopeBy, known, leavePhase]
    simp only [show ((7 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, point, header]
    exact List.mem_append_right _ scope

end Scope

end FormsProof

end Kernel
