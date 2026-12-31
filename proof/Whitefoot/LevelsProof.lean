module

public import Whitefoot.Concurrency
public import Whitefoot.Levels
public import Whitefoot.ForgetProof
public import Whitefoot.WalkSafe

/-!
# What a true check of the levels proves

`levels_reaches`: where `levels` (`Levels.lean`) is true from the start of a
code under the environment that names no termination, every machine an
execution reaches, under every environment with every order open, passes the
test once its trace is reduced and its counts reset, or is one the host
terminated.

The proof follows the execution. The projection of each machine it reaches is
the machine `fix` gives of an entry of its level. The test there says that no
strand reads the environment, so the execution's step is one under the empty
environment (`stepBy_empty`), and the projection takes it too, up to
projection (`stepBy_forget_events`). The next level keeps, for each machine a
step leads to, an entry whose machine `same` finds alike, which `fix` makes
equal. The proof reads nothing of the numbers the entries carry.
-/

@[expose] public section


namespace Kernel

variable {C P : Type}

theorem addDistinct_keeps {fix : Machine P → Machine P} {same : Machine P → Machine P → Bool}
    (hsame : ∀ x y, same x y = true → fix x = fix y) :
    ∀ (xs S : List (LevelEntry P)) (x : LevelEntry P), x ∈ S ∨ x ∈ xs →
      ∃ y ∈ xs.foldl (addDistinct same) S, fix y.m = fix x.m
  | [], _, x, h => ⟨x, h.resolve_right List.not_mem_nil, rfl⟩
  | a :: xs, S, x, h => by
    rw [List.foldl_cons]
    rcases h with h | h
    · refine addDistinct_keeps hsame xs _ x (.inl ?_)
      unfold addDistinct
      split
      · exact h
      · exact List.mem_cons_of_mem _ h
    · rcases List.mem_cons.mp h with e | h
      · rw [e]
        by_cases hany : S.any (fun y => y.meets a && same y.m a.m) = true
        · obtain ⟨y, hy, hk⟩ := List.any_eq_true.mp hany
          obtain ⟨z, hz, he⟩ := addDistinct_keeps hsame xs (addDistinct same S a) y
            (.inl (by unfold addDistinct; rw [ite_eq_left hany]; exact hy))
          exact ⟨z, hz, he.trans (hsame _ _ (Bool.and_eq_true_iff.mp hk).2)⟩
        · exact addDistinct_keeps hsame xs _ a
            (.inl (by unfold addDistinct; rw [ite_eq_right hany]; exact List.mem_cons_self))
      · exact addDistinct_keeps hsame xs _ x (.inr h)

section

variable [Code C P] {c : C} {env : Env} {node : Machine P → Bool} {fix : Machine P → Machine P}
  {same : Machine P → Machine P → Bool}

/-- The level after one that holds `m` holds each machine a strand's step
leads to from `m`, up to projection. -/
theorem levelAfter_step (hsame : ∀ x y, same x y = true → fix x = fix y) {ls : List (LevelEntry P)}
    {l : LevelEntry P} (hl : l ∈ ls) {s : StrandId} {x : Machine P}
    (hs : stepBy c env (fix l.m) s = some x) :
    ∃ l' ∈ levelAfter c env fix same ls, fix l'.m = fix x.forget := by
  refine addDistinct_keeps hsame _ []
    (.of (if s.isEmpty then l.rootSteps + 1 else l.rootSteps) x.forget)
    (.inr (List.mem_flatMap.mpr ⟨l, hl, ?_⟩))
  exact List.mem_map.mpr ⟨(s, x), mem_strandSteps hs, rfl⟩

/-- The step from the projection records the events of the step itself. -/
theorem stepEvents_forget {m n : Machine P} {s : StrandId} (hx : ∀ x k, env.exhaust x k = false)
    (hs : stepBy c env m s = some n) :
    ∃ x, stepBy c env m.forget s = some x ∧ x.forget = n.forget ∧
      stepEvents m.forget x = stepEvents m n := by
  obtain ⟨x, h, hf, es, hxe, hne⟩ := stepBy_forget_events hx hs
  have he {a b : Machine P} (h : b.trace = a.trace ++ es) : stepEvents a b = es.toList := by
    unfold stepEvents
    rw [h, Array.toList_append, ← Array.length_toList, List.drop_left]
  exact ⟨x, h, hf, (he hxe).trans (he hne).symm⟩

/-- No strand of a machine reads the environment where none of its projection
does: reading it depends on neither the trace nor the counts of steps. -/
theorem envFree_forget (m : Machine P) : envFree c m.forget = envFree c m := by
  have hr (s : StrandId) : readsEnv c m.forget s = readsEnv c m s := by
    unfold readsEnv
    rw [Machine.forget_strand?]
    cases m.strand? s <;> rfl
  unfold envFree
  simp only [hr]
  show (m.strands.map Strand.unstep).all _ = _
  (rw [List.all_map]) <;> rfl

theorem levels_cons {n : Nat} {l : LevelEntry P} {ls : List (LevelEntry P)} :
    levels c env node fix same (n + 1) (l :: ls) =
      (((l :: ls).all fun l => node (fix l.m)) &&
        levels c env node fix same n (levelAfter c env fix same (l :: ls))) := rfl

theorem levels_zero {l : LevelEntry P} {ls : List (LevelEntry P)} :
    levels c env node fix same 0 (l :: ls) = false := rfl

/-- A level that holds an entry and passes the check has a level of fuel
left. -/
private theorem levels_parts {n : Nat} {ls : List (LevelEntry P)}
    (h : levels c env node fix same n ls = true) {l : LevelEntry P} (hl : l ∈ ls) :
    ∃ k, node (fix l.m) = true ∧ levels c env node fix same k (levelAfter c env fix same ls) = true := by
  cases ls with
  | nil => cases hl
  | cons a ls =>
    cases n with
    | zero =>
      rw [levels_zero] at h
      cases h
    | succ k =>
      rw [levels_cons, Bool.and_eq_true] at h
      exact ⟨k, List.all_eq_true.mp h.1 l hl, h.2⟩

/-- A true check of the levels from one that holds the projection of `m`
proves the test of the projection of every machine an execution reaches from
`m`, or of the one the host terminated to give it. -/
private theorem levels_from (hnode : ∀ x, node x = true → envFree c x = true)
    (hsame : ∀ x y, same x y = true → fix x = fix y)
    (hfix : ∀ x, Reaches c env.unordered (Machine.start c) x → fix x.forget = x.forget)
    {m m' : Machine P} (hr : Reaches c env.unordered m m') :
    ∀ (n : Nat) (ls : List (LevelEntry P)), levels c ({} : Env).unordered node fix same n ls = true →
      Reaches c env.unordered (Machine.start c) m → (∃ l ∈ ls, fix l.m = m.forget) →
      node m'.forget = true ∨
        ∃ x, node x.forget = true ∧ stepAt c env.unordered x .terminate = some m' := by
  induction hr with
  | refl m =>
    intro n ls hc _ ⟨l, hl, he⟩
    obtain ⟨_, h, _⟩ := levels_parts hc hl
    rw [he] at h
    exact .inl h
  | step m u m' src hs rest ih =>
    intro n ls hc hm ⟨l, hl, he⟩
    obtain ⟨k, hn, hnext⟩ := levels_parts hc hl
    rw [he] at hn
    have free : envFree c m = true := by
      rw [← envFree_forget]
      exact hnode _ hn
    cases src with
    | strand s =>
      have hu : Reaches c env.unordered (Machine.start c) u := hm.tail hs
      simp only [stepAt] at hs
      obtain ⟨x, hx, hxu, _⟩ :=
        stepBy_forget_events (fun _ _ => rfl) (stepBy_empty (readsEnv_free free s) hs)
      obtain ⟨l', hl', he'⟩ := levelAfter_step (env := ({} : Env).unordered) (x := x) (s := s)
        hsame hl (by rw [he]; exact hx)
      exact ih k _ hnext hu ⟨l', hl', by rw [he', hxu, hfix u hu]⟩
    | host s =>
      simp only [stepAt] at hs
      split at hs
      · rename_i hmay
        have hend : m.ended = none := by
          simp only [Machine.hostMay, Bool.and_eq_true, Option.isNone_iff_eq_none] at hmay
          exact hmay.1
        rw [produceStep_none (readsEnv_free free s) hend] at hs
        cases hs
      · cases hs
    | terminate =>
      obtain rfl : m' = u := reaches_from_ended rest (terminate_shape hs).1
      exact .inr ⟨m, hn, hs⟩

/-- A true check of the levels from the start of `c`, whose test gives
`envFree`, whose comparison finds alike only machines `fix` makes equal, and
whose `fix` leaves the projection of each machine an execution reaches as it
is, proves the test of the projection of every such machine under every
environment with every order open, or of the one the host terminated to give
it. -/
theorem levels_reaches {n : Nat}
    (hc : levels c ({} : Env).unordered node fix same n (startLevel c) = true)
    (hnode : ∀ x, node x = true → envFree c x = true)
    (hsame : ∀ x y, same x y = true → fix x = fix y)
    (hfix : ∀ x, Reaches c env.unordered (Machine.start c) x → fix x.forget = x.forget)
    {m : Machine P} (hr : Reaches c env.unordered (Machine.start c) m) :
    node m.forget = true ∨
      ∃ x, node x.forget = true ∧ stepAt c env.unordered x .terminate = some m :=
  levels_from hnode hsame hfix hr n _ hc (Reaches.refl _)
    ⟨_, List.mem_singleton.mpr rfl, hfix _ (Reaches.refl _)⟩

end

end Kernel
