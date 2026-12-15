import Whitefoot.Walk

/-!
# What a true walk proves of stuck strands, ends and every environment

`walk_safe` gathers the theorems of `Walk.lean` into the one form a proof of
a program's safety and progress takes from a walk. The kernel evaluates a
walk of one code under the empty environment with every order open; when
its test at each machine includes `envFree` and `noneStuck`, as `checked`
does, the walk proves, under every environment with every order open:

- no machine an execution reaches has a strand whose next step is stuck
  (`walk_reaches`, with `stepStrand_envFree` to carry `noneStuck` from the
  empty environment to every other);
- every sequence of steps that ends where no strand has a step passes the
  walk's `leaf` with the value carried along it (`walk_final`);
- from every machine an execution reaches, some execution ends where no
  strand has a step (`walk_ends`);

all three by `walk_unordered_envFree`, which makes the walk true under every
environment. It holds of any code and names no program.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine, for part L14's first case and its
variants.
-/

namespace Kernel

variable {C P α : Type} [Code C P]

/-- Whether no strand of `m` has a next step, under `env`, that is stuck. -/
def noneStuck (c : C) (env : Env) (m : Machine P) : Bool :=
  m.strands.all fun st =>
    match stepStrand c env m st.id with
    | .stop (.stuck _) => false
    | _ => true

/-- The test at each machine of a walk that `walk_safe` reads: no strand's
next step reads the environment, and none is stuck with every order open. -/
def checked (c : C) (m : Machine P) : Bool :=
  envFree c m && noneStuck c ({} : Env).unordered m

theorem checked_parts {c : C} :
    ∀ m : Machine P, checked c m = true →
      envFree c m = true ∧ noneStuck c ({} : Env).unordered m = true := by
  intro m h
  simpa only [checked, Bool.and_eq_true] using h

/-- A machine that passes `noneStuck` has no strand whose next step is
stuck; a strand the machine does not have takes no step at all. -/
theorem stepStrand_not_stuck {c : C} {env : Env} {m : Machine P}
    (h : noneStuck c env m = true) (s : StrandId) (why : String) :
    stepStrand c env m s ≠ .stop (.stuck why) := by
  intro hs
  cases hst : m.strand? s with
  | none =>
    unfold stepStrand at hs
    split at hs
    · simp at hs
    · simp [hst] at hs
  | some st =>
    have hf : m.strands.find? (·.id == s) = some st := hst
    have hid : st.id = s := by simpa using List.find?_some hf
    have hall := List.all_eq_true.mp h st (List.mem_of_find?_eq_some hf)
    rw [hid, hs] at hall
    simp at hall

/-- What a true walk under the empty environment with every order open
proves when its test at each machine includes `envFree` and `noneStuck`:
under every environment with every order open, no machine an execution
reaches has a stuck strand, every sequence of steps that ends where no
strand has a step passes `leaf` with the value carried along it, and from
every machine an execution reaches some execution ends. -/
theorem walk_safe {c : C} {node : Machine P → Bool} {carry : α → Machine P → α}
    {leaf : α → Machine P → Bool} {n : Nat} {a : α} {m₀ : Machine P}
    (hw : walk c ({} : Env).unordered node carry leaf n a m₀ = true)
    (hnode : ∀ x, node x = true → envFree c x = true ∧ noneStuck c ({} : Env).unordered x = true)
    (env : Env) :
    (∀ m, Reaches c env.unordered m₀ m → ∀ s why, stepStrand c env.unordered m s ≠ .stop (.stuck why)) ∧
      (∀ w m, Confluence.Path (stepBy c env.unordered) m₀ w m → Final c env.unordered m →
        leaf (carryAlong c env.unordered carry a m₀ w) m = true) ∧
      (∀ m, Reaches c env.unordered m₀ m →
        ∃ m', Reaches c env.unordered m m' ∧ Final c env.unordered m') := by
  have he : walk c env.unordered node carry leaf n a m₀ = true := by
    rw [walk_unordered_envFree (env₂ := ({} : Env)) fun x hx => (hnode x hx).1]
    exact hw
  refine ⟨?_, fun w m hp hf => walk_final he hp hf, fun m hr => walk_ends he hr⟩
  intro m hr s why
  have hn := hnode m (walk_reaches he hr)
  rw [stepStrand_envFree (env₂ := ({} : Env)) hn.1 s]
  exact stepStrand_not_stuck hn.2 s why

end Kernel
