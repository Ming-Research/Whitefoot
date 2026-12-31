module

public import Whitefoot.WalkChoice
public import Whitefoot.Concurrency

/-!
# Tests of machines a walk evaluates, and what they prove

A walk of every interleaving (`Walk.lean`) evaluates a test at each machine
and at each machine where no strand has a step. The tests here hold of any
code, each with the fact it proves:

- `sameStoreTest`: two stores hold the same value at every root
  (`SameStore`, `sameStore_of_test`);
- `membersCompleteTest`: every member of a taken site has completed
  (`MembersComplete`, `membersComplete_of_test`);
- `endsAlike`: a machine has the store, the end and the external history,
  as an execution that overlaps nothing shows it (`Event.proj`), of a
  reference machine (`endsAlike_sound`), so two machines alike one
  reference are alike each other (`endsAlike_alike`);
- `anyWithin`: some machine within a number of steps passes a test, so some
  execution reaches one (`anyWithin_reaches`);
- `hostAtEnd`: a machine has taken no host effect unless it has ended, and
  each strand's next step takes one host effect where it ends the execution
  and none elsewhere (`hostAtEnd_done`, `hostAtEnd_count`). Under every
  environment with every order open, such a step is in turn unless the host
  terminates at the first place of the order of host effects
  (`stepInTurn_of_hostAtEnd`), and one that ends the execution in turn says
  the host does not (`notTerminates_of_ending`); so a walk under an
  environment that names no termination, testing it at each machine, lifts
  to every environment that does not terminate there (`reaches_lift`), and
  any execution the host does not end, but that ends, shows that the
  environment does not (`notTerminates_of_end`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine, for part L14's cases.
-/

@[expose] public section


namespace Kernel

variable {C P : Type} [Code C P]

/-- Whether two stores hold the same value at every root (`SameStore`). -/
def sameStoreTest (s t : Store) : Bool :=
  (s.roots.all fun x => decide (t.root? x.1 = some x.2)) &&
    (t.roots.all fun x => decide (s.root? x.1 = some x.2))

/-- What a root of a store holds is an entry of its list of roots. -/
theorem mem_roots_of_root? {s : Store} {r : Root} {v : Held} (h : s.root? r = some v) :
    (r, v) ∈ s.roots := by
  unfold Store.root? at h
  cases hf : s.roots.find? (·.1 == r) with
  | none =>
    rw [hf] at h
    cases h
  | some p =>
    rw [hf] at h
    have e : p.1 = r := by simpa using List.find?_some hf
    have ev : p.2 = v := by simpa using h
    rw [← e, ← ev]
    exact List.mem_of_find?_eq_some hf

theorem sameStore_of_test {s t : Store} (h : sameStoreTest s t = true) : SameStore s t := by
  simp only [sameStoreTest, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hst, hts⟩ := h
  intro r
  cases hs : s.root? r with
  | some v =>
    have ht : t.root? r = some v := hst (r, v) (mem_roots_of_root? hs)
    exact ht.symm
  | none =>
    cases ht : t.root? r with
    | none => rfl
    | some v =>
      have hs' : s.root? r = some v := hts (r, v) (mem_roots_of_root? ht)
      rw [hs] at hs'
      cases hs'

/-- Whether every member of a taken site has completed (`MembersComplete`). -/
def membersCompleteTest (m : Machine P) : Bool :=
  m.members.all fun x => !x.2.taken || (m.strand? x.1).any (·.completed)

theorem membersComplete_of_test {m : Machine P} (h : membersCompleteTest m = true) :
    MembersComplete m := by
  intro y k hmem hk
  have hx := List.all_eq_true.mp h (y, k) hmem
  simp only [hk, Bool.not_true, Bool.false_or] at hx
  cases hs : m.strand? y with
  | none =>
    rw [hs] at hx
    simp at hx
  | some st =>
    rw [hs] at hx
    exact ⟨st, rfl, by simpa using hx⟩

/-- Whether a machine has the store, the end and the external history, as an
execution that overlaps nothing shows it, of the reference machine `ref`;
false where there is none. -/
def endsAlike (ref : Option (Machine P)) (m : Machine P) : Bool :=
  match ref with
  | some r =>
    sameStoreTest m.store r.store && decide (m.ended = r.ended) &&
      decide ((history m.trace).map Event.proj = (history r.trace).map Event.proj)
  | none => false

theorem endsAlike_sound {ref : Option (Machine P)} {m : Machine P} (h : endsAlike ref m = true) :
    ∃ r, ref = some r ∧ SameStore m.store r.store ∧ m.ended = r.ended ∧
      (history m.trace).map Event.proj = (history r.trace).map Event.proj := by
  cases ref with
  | none => simp [endsAlike] at h
  | some r =>
    simp only [endsAlike, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨r, rfl, sameStore_of_test h.1.1, h.1.2, h.2⟩

/-- Two machines alike one reference have the same store, end and external
history. -/
theorem endsAlike_alike {ref : Option (Machine P)} {m m' : Machine P}
    (h : endsAlike ref m = true) (h' : endsAlike ref m' = true) :
    SameStore m.store m'.store ∧ m.ended = m'.ended ∧
      (history m.trace).map Event.proj = (history m'.trace).map Event.proj := by
  obtain ⟨r, hr, hs, he, hh⟩ := endsAlike_sound h
  obtain ⟨r', hr', hs', he', hh'⟩ := endsAlike_sound h'
  obtain rfl : r = r' := Option.some.inj (hr.symm.trans hr')
  exact ⟨fun x => (hs x).trans (hs' x).symm, he.trans he'.symm, hh.trans hh'.symm⟩

/-- Whether some machine within `n` steps of `m` passes `p`. -/
def anyWithin (c : C) (env : Env) (p : Machine P → Bool) : Nat → Machine P → Bool
  | 0, m => p m
  | n + 1, m => p m || (nextMachines c env m).any (anyWithin c env p n)

/-- Where some machine within `n` steps of `m` passes `p`, an execution from
`m` reaches one. -/
theorem anyWithin_reaches {c : C} {env : Env} {p : Machine P → Bool} {n : Nat} {m : Machine P}
    (h : anyWithin c env p n m = true) : ∃ m', Reaches c env m m' ∧ p m' = true := by
  induction n generalizing m with
  | zero => exact ⟨m, Reaches.refl m, by simpa [anyWithin] using h⟩
  | succ k ih =>
    simp only [anyWithin, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨x, hx, hxa⟩
    · exact ⟨m, Reaches.refl m, h⟩
    · have hx' : x ∈ (stepSources m).filterMap (stepAt c env m) := hx
      obtain ⟨src, _, hs⟩ := List.mem_filterMap.mp hx'
      obtain ⟨m', hr, hp⟩ := ih hxa
      exact ⟨m', Reaches.step m x m' src hs hr, hp⟩

/-! ## A host effect only at the end -/

/-- Whether `m` has taken no host effect unless it has ended, and each
strand's next step under `env` takes one host effect where it ends the
execution and none where it does not. -/
def hostAtEnd (c : C) (env : Env) (m : Machine P) : Bool :=
  (m.ended.isSome || m.hostDone == 0) &&
    m.strands.all fun st =>
      match stepStrand c env m st.id with
      | .next n e => e.count .host == if n.ended.isSome then 1 else 0
      | _ => true

variable {c : C}

theorem hostAtEnd_done {env : Env} {m : Machine P} (h : hostAtEnd c env m = true)
    (he : m.ended = none) : m.hostDone = 0 := by
  unfold hostAtEnd at h
  rw [he] at h
  simp only [Option.isSome_none, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem hostAtEnd_count {env : Env} {m n : Machine P} {s : StrandId} {e : List Effect}
    (h : hostAtEnd c env m = true) (hst : stepStrand c env m s = .next n e) :
    e.count .host = if n.ended.isSome then 1 else 0 := by
  obtain ⟨_, ⟨st, hs, _⟩, _⟩ := stepStrand_next_shape hst
  have hf : m.strands.find? (·.id == s) = some st := hs
  have hid : st.id = s := by simpa using List.find?_some hf
  unfold hostAtEnd at h
  rw [Bool.and_eq_true] at h
  have hall := List.all_eq_true.mp h.2 st (List.mem_of_find?_eq_some hf)
  rw [hid, hst] at hall
  simpa using hall

/-- With every order open, a step from a machine that passes `hostAtEnd` is in
turn under every environment whose host does not terminate at the first place
of the order of host effects. -/
theorem stepInTurn_of_hostAtEnd {env₀ env : Env} {m n : Machine P} {s : StrandId} {e : List Effect}
    (h : hostAtEnd c env₀ m = true) (hst : stepStrand c env₀ m s = .next n e)
    (hterm : terminatesBy env 0 = false) : stepInTurn env.unordered m s e = true := by
  have he : m.ended = none := (stepStrand_next_shape hst).1
  have hdone := hostAtEnd_done h he
  have one : e.count .host ≤ 1 := by
    rw [hostAtEnd_count h hst]
    split <;> omega
  cases hb : stepInTurn env.unordered m s e with
  | true => rfl
  | false =>
    have ht := terminates_of_blocked hb one
    rw [hdone, hterm] at ht
    cases ht

/-- A step that ends the execution from a machine that passes `hostAtEnd`
takes its one host effect at the first place of the order of host effects,
so where it is in turn the host does not terminate there. -/
theorem notTerminates_of_ending {env₀ env : Env} {m n : Machine P} {s : StrandId} {e : List Effect}
    (h : hostAtEnd c env₀ m = true) (hst : stepStrand c env₀ m s = .next n e)
    (hend : n.ended.isSome = true) (hin : stepInTurn env.unordered m s e = true) :
    terminatesBy env 0 = false := by
  have he : m.ended = none := (stepStrand_next_shape hst).1
  have hdone := hostAtEnd_done h he
  have hcount : e.count .host = 1 := by simp [hostAtEnd_count h hst, hend]
  have hmem : Effect.host ∈ e := List.count_pos_iff.mp (by omega)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  have hlt : i < e.length := (List.getElem?_eq_some_iff.mp hi).1
  have h0 : (e.take i).count .host = 0 := by
    have := count_take_lt hi
    omega
  unfold stepInTurn at hin
  have hx := List.all_eq_true.mp hin i (List.mem_range.mpr hlt)
  simp only [hi, inTurn, h0, hdone, Nat.add_zero, Bool.and_eq_true, Bool.not_eq_true'] at hx
  exact hx.2

section Lift

variable {α : Type} {env e₀ : Env} {node : Machine P → Bool} {carry : α → Machine P → α}
  {leaf : α → Machine P → Bool} {n : Nat} {a : α} {m₀ : Machine P}

/-- Under an environment whose host does not terminate at the first place of
the order of host effects, with every order open, every execution from a
machine of a true walk under an environment `e₀` that names no termination is
one under it, where each walked machine passes `hostAtEnd` under `e₀`, its
strands step alike under both environments, and the host produces no outcome
at it. -/
theorem reaches_lift (h0 : e₀.inputs.termination = none)
    (hw : walk c e₀.unordered node carry leaf n a m₀ = true)
    (hsame : ∀ x, node x = true → ∀ s, stepStrand c env.unordered x s = stepStrand c e₀.unordered x s)
    (hhost : ∀ x, node x = true → hostAtEnd c e₀.unordered x = true)
    (hprod : ∀ x, node x = true → x.ended = none → ∀ (env' : Env) s, produceStep env' x s = none)
    (hterm : terminatesBy env 0 = false) {x y : Machine P}
    (hx : Reaches c e₀.unordered m₀ x) (hxy : Reaches c e₀.unordered x y) :
    Reaches c env.unordered x y := by
  have key : ∀ {x y : Machine P}, Reaches c e₀.unordered x y → Reaches c e₀.unordered m₀ x →
      Reaches c env.unordered x y := by
    intro x y hxy
    induction hxy with
    | refl x => exact fun _ => Reaches.refl x
    | step x x₁ y src hs rest ih =>
      intro hx
      have hn := walk_reaches hw hx
      have hx₁ : Reaches c e₀.unordered m₀ x₁ := hx.tail hs
      refine Reaches.step x x₁ y src ?_ (ih hx₁)
      cases src with
      | strand s =>
        have hs' : stepBy c e₀.unordered x s = some x₁ := hs
        obtain ⟨n', e, hst⟩ := stepBy_next hs'
        have hin := stepInTurn_of_hostAtEnd (hhost x hn) hst hterm
        have heq : x₁ = commit n' e := by
          unfold stepBy at hs'
          rw [hst] at hs'
          dsimp only at hs'
          split at hs'
          · exact (Option.some.inj hs').symm
          · cases hs'
        show stepBy c env.unordered x s = some x₁
        simp [stepBy, hsame x hn s, hst, hin, heq]
      | host s =>
        exfalso
        simp only [stepAt] at hs
        split at hs
        · rename_i hmay
          have he : x.ended = none := by
            simp only [Machine.hostMay, Bool.and_eq_true, Option.isNone_iff_eq_none] at hmay
            exact hmay.1
          rw [hprod x hn he _ s] at hs
          cases hs
        · cases hs
      | terminate =>
        exfalso
        simp only [stepAt] at hs
        split at hs
        · first
            | simp [terminateStep, show e₀.unordered.inputs.termination = none from h0] at hs
            | (unfold terminateStep at hs; rw [show e₀.unordered.inputs.termination = none from h0] at hs
               cases hs)
        · cases hs
  exact key hxy hx

/-- An execution from a machine of such a walk, under an environment with
every order open, that ends without the host ending it shows that the host
does not terminate at the first place of the order of host effects: the step
that ends it takes its host effect there. -/
theorem notTerminates_of_end (h0 : e₀.inputs.termination = none)
    (hw : walk c e₀.unordered node carry leaf n a m₀ = true)
    (hsame : ∀ x, node x = true → ∀ s, stepStrand c env.unordered x s = stepStrand c e₀.unordered x s)
    (hhost : ∀ x, node x = true → hostAtEnd c e₀.unordered x = true)
    (hprod : ∀ x, node x = true → x.ended = none → ∀ (env' : Env) s, produceStep env' x s = none)
    (hstart : m₀.ended = none) {m : Machine P} (hr : Reaches c env.unordered m₀ m)
    (hend : m.ended.isSome = true) (hb : m.endedByHost = false) : terminatesBy env 0 = false := by
  have key : ∀ {x y : Machine P}, Reaches c env.unordered x y → Reaches c e₀.unordered m₀ x →
      x.ended = none → y.ended.isSome = true → y.endedByHost = false → terminatesBy env 0 = false := by
    intro x y hxy
    induction hxy with
    | refl x =>
      intro _ hxe hye _
      simp [hxe] at hye
    | step x x₁ y src hs rest ih =>
      intro hx hxe hye hyb
      have hn := walk_reaches hw hx
      cases src with
      | strand s =>
        have hs' : stepBy c env.unordered x s = some x₁ := hs
        obtain ⟨n', e, hst'⟩ := stepBy_next hs'
        have hst : stepStrand c e₀.unordered x s = .next n' e := (hsame x hn s).symm.trans hst'
        have hin : stepInTurn env.unordered x s e = true ∧ x₁ = commit n' e := by
          unfold stepBy at hs'
          rw [hst'] at hs'
          dsimp only at hs'
          split at hs'
          · exact ⟨‹stepInTurn env.unordered x s e = true›, (Option.some.inj hs').symm⟩
          · cases hs'
        have hx₁ : Reaches c e₀.unordered m₀ x₁ :=
          hx.tail (s := .strand s) (show stepBy c e₀.unordered x s = some x₁ by
            simp [stepBy, hst, stepInTurn_free h0, hin.2])
        rcases Option.eq_none_or_eq_some x₁.ended with h₁ | ⟨v, h₁⟩
        · exact ih hx₁ h₁ hye hyb
        · have hne : n'.ended = some v := by
            rw [hin.2] at h₁
            exact h₁
          exact notTerminates_of_ending (hhost x hn) hst (by simp [hne]) hin.1
      | host s =>
        exfalso
        simp only [stepAt] at hs
        split at hs
        · rw [hprod x hn hxe _ s] at hs
          cases hs
        · cases hs
      | terminate =>
        have ht := terminate_shape hs
        have hy : y = x₁ := reaches_from_ended rest ht.1
        rw [hy, ht.2.1] at hyb
        cases hyb
  exact key hr (Reaches.refl m₀) hstart hend hb

end Lift

/-- The host's termination, under one environment, of two machines that have
not ended, have taken no host effect, record their traces alike and hold no
host event ends both alike: the same end and the same external history. -/
theorem terminateStep_alike {env : Env} {x y m : Machine P}
    (ht : terminateStep env x = some m) (hx : x.hostDone = 0) (hy : y.hostDone = 0)
    (hrec : x.record = y.record) (hhx : history x.trace = []) (hhy : history y.trace = []) :
    ∃ m', terminateStep env y = some m' ∧ m'.ended = m.ended ∧ history m'.trace = history m.trace := by
  unfold terminateStep at ht ⊢
  cases hterm : env.inputs.termination with
  | none =>
    rw [hterm] at ht
    cases ht
  | some kv =>
    obtain ⟨k, v⟩ := kv
    rw [hterm] at ht
    dsimp only at ht ⊢
    rw [hx] at ht
    rw [hy]
    by_cases hk : k ≤ 0
    · rw [ite_eq_left hk] at ht ⊢
      cases ht
      refine ⟨_, rfl, rfl, ?_⟩
      show history (if y.record then y.trace.push _ else y.trace) =
        history (if x.record then x.trace.push _ else x.trace)
      rw [hrec]
      simp only [history] at hhx hhy ⊢
      cases y.record
      · simp [hhx, hhy]
      · simp [Array.toList_push, List.filter_append, hhx, hhy]
    · rw [ite_eq_right hk] at ht
      cases ht

end Kernel
