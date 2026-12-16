import Whitefoot.WaitingChild
import Whitefoot.Walk
import Whitefoot.ConcurrencyProof.FrameStep
import Whitefoot.FirstCaseWalk
import Whitefoot.FirstCaseSchedules
import Whitefoot.RelayWalk

/-!
# A context waiting at its guard across the root context's steps

Proves `WaitingChildKept` of a program from a true walk of every interleaving
whose test at each machine includes `envFree` and `childKeptAt`
(`waitingChildKept_of_walk`), and `WaitingChildMet` from one schedule that
reaches a machine passing `metAt` (`waitingChildMet_of`); then both of the
first case.

The started context's record is kept by `FrameRecords`: the step of the root
context changes no other strand's record but those it starts, and the started
context exists before it. Its bindings are kept by `FrameWrites`: a binding
whose value the step changed is under its footprint, which the walk's test
excludes for every binding of the context's frames that either machine holds
(`bindingsApart`, through `inFootprintB_iff`); a binding neither holds has
no value in either. The guard is the walk's own test.
-/

namespace Kernel

variable {C P α : Type}

/-- A root a store holds a value for has an entry in its list of roots. -/
theorem root?_entry {s : Store} {r : Root} (h : (s.root? r).isSome = true) :
    ∃ v, (r, v) ∈ s.roots := by
  unfold Store.root? at h
  cases hf : s.roots.find? (·.1 == r) with
  | none =>
    rw [hf] at h
    cases h
  | some p =>
    have e : p.1 = r := by simpa using List.find?_some hf
    exact ⟨p.2, by rw [← e]; exact List.mem_of_find?_eq_some hf⟩

/-- A step from a machine an execution reaches that passes `bindingsApart`
for frames `fs` keeps the value of every binding of their activations. -/
theorem bindingsApart_keeps [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId}
    {fs : List (Frame P)} (reach : Reaches c env (Machine.start c) m)
    (step : stepBy c env m s = some m') (h : bindingsApart m m' fs = true) :
    ∀ f ∈ fs, ∀ name, m'.store.root? (.binding f.act name) = m.store.root? (.binding f.act name) := by
  intro f hf name
  apply Classical.byContradiction
  intro hne
  have foot : InFootprint m m' ⟨.binding f.act name, []⟩ :=
    frameWrites C P c env m m' (.strand s) ⟨.binding f.act name, []⟩ reach step hne
  have hb := (inFootprintB_iff m m' _).mpr foot
  have held : (m.store.root? (.binding f.act name)).isSome = true ∨
      (m'.store.root? (.binding f.act name)).isSome = true := by
    cases h1 : m.store.root? (.binding f.act name) with
    | some _ => exact .inl rfl
    | none =>
      cases h2 : m'.store.root? (.binding f.act name) with
      | some _ => exact .inr rfl
      | none => exact absurd (h2.trans h1.symm) hne
  obtain ⟨v, hv⟩ : ∃ v, (Root.binding f.act name, v) ∈ m.store.roots ++ m'.store.roots := by
    rcases held with h1 | h2
    · obtain ⟨v, hv⟩ := root?_entry h1
      exact ⟨v, List.mem_append_left _ hv⟩
    · obtain ⟨v, hv⟩ := root?_entry h2
      exact ⟨v, List.mem_append_right _ hv⟩
  have k : (!(fs.any (·.act == f.act)) || !inFootprintB m m' ⟨.binding f.act name, []⟩) = true :=
    List.all_eq_true.mp h _ hv
  have hany : fs.any (·.act == f.act) = true := List.any_eq_true.mpr ⟨f, hf, beq_self_eq_true _⟩
  rw [hany, hb] at k
  exact absurd k (by decide)

/-- A true walk of every interleaving of `c` whose test at each machine gives
`envFree` and `childKeptAt` proves `WaitingChildKept` of `c`: under every
environment with every order open, a machine an execution reaches is one the
walk reaches, or one the host terminated, at which no strand steps. -/
theorem waitingChildKept_of_walk [Code C P] {c : C} {node : Machine P → Bool}
    {carry : α → Machine P → α} {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hnode : ∀ x, node x = true → envFree c x = true ∧ childKeptAt c x = true) :
    WaitingChildKept c := by
  intro env m m' o reach hat step
  have hm : Reaches c ({} : Env).unordered (Machine.start c) m := by
    rcases reaches_empty (env := env) hw (fun x hx => (hnode x hx).1) reach with hm | ⟨x, _, ht⟩
    · exact hm
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (terminate_shape ht).1
      simp [stepBy, stepStrand, hv] at step
  obtain ⟨free, kept⟩ := hnode m (walk_reaches hw hm)
  obtain ⟨ch, hd, seen, next, hch, hmode⟩ := hat
  have step' : stepBy c ({} : Env).unordered m [] = some m' :=
    stepBy_empty (readsEnv_free free []) step
  simp only [childKeptAt, childKeptStep, hch, hmode, step', Bool.and_eq_true] at kept
  obtain ⟨apart, guard⟩ := kept
  refine ⟨?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hne
    have gone := ((frameRecords C P c env.unordered m m' (.strand []) reach step).1 [0] (by decide) hne).1
    rw [hch] at gone
    cases gone
  · intro ch' hch' f hf name
    rw [hch] at hch'
    cases hch'
    exact bindingsApart_keeps reach step apart f hf name
  · intro hw'
    rw [writesStateB_iff.mpr hw'] at guard
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at guard
    exact guard

/-- A schedule from the start of `c` under `env` that reaches a machine
passing `metAt` proves `WaitingChildMet` of `c`. -/
theorem waitingChildMet_of [Code C P] {c : C} {env : Env} {k : Nat} {pre : List StrandId}
    (h : (stepsAlong c env pre (Machine.start c)).any (metAt c env k) = true) :
    WaitingChildMet c env k := by
  cases hp : stepsAlong c env pre (Machine.start c) with
  | none =>
    rw [hp] at h
    cases h
  | some m =>
    rw [hp] at h
    have hm : metAt c env k m = true := h
    unfold metAt at hm
    split at hm
    · rename_i ch hch
      split at hm
      · rename_i o hd seen next hmode
        split at hm
        · rename_i m' hstep
          simp only [metStep, Bool.and_eq_true, beq_iff_eq] at hm
          obtain ⟨⟨⟨hlen, hw⟩, hg⟩, hg'⟩ := hm
          exact ⟨m, m', o, stepsAlong_reaches pre _ _ hp, ⟨ch, hd, seen, next, hch, hmode⟩, hstep,
            writesStateB_iff.mp hw, hg, hg', ch, hch, hlen⟩
        · cases hm
      · cases hm
    · cases hm

/-! ## The first case -/

/-- Every step of the first case's root context keeps the context it started
while that context waits at its guard, and its write of the shared state
makes the guard true. -/
theorem firstCaseWaitingChildKept : FirstCaseWaitingChildKept :=
  waitingChildKept_of_walk firstCase_walk firstCaseNode_kept

/-- The schedules that reach the root context's write while the started
context waits: the first schedule, the started context's step that begins
its atomic statement, then `k` steps of the root context. -/
def firstCaseMetSchedule (k : Nat) : List StrandId :=
  waitsAtZeroSchedule ++ [[0]] ++ List.replicate k []

/-- One of the first eight such schedules reaches it. -/
theorem firstCase_metSchedule :
    (List.range 8).any (fun k =>
      (stepsAlong firstCaseCode firstCaseEnv (firstCaseMetSchedule k) (Machine.start firstCaseCode)).any
        (metAt firstCaseCode firstCaseEnv 1)) = true := by
  decide +kernel

/-- One execution of the first case reaches the root context's write of the
shared state while the started context, in its one frame, waits at its
guard, which the write makes true. -/
theorem firstCaseWaitingChildMet : FirstCaseWaitingChildMet := by
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp firstCase_metSchedule
  exact waitingChildMet_of hk

/-! ## The relay case -/

/-- The relay case's walk, where true, proves `RelayWaitingChildKept`. The
kernel does not evaluate the walk, which passes 104 628 machines; a fixture
runs it natively (`Fixtures/WaitingChild.lean`). -/
theorem relayWaitingChildKept_of_walk (h : relayWalkB = true) : RelayWaitingChildKept :=
  waitingChildKept_of_walk (c := relayCode) (node := relayNode) h fun x hx => by
    simp only [relayNode, Bool.and_eq_true] at hx
    exact hx

/-- The schedule that reaches the root context's write while the started
context waits in `consume` above `relay`: six steps of the root context,
three of the started context, then two of the root context. -/
def relayMetSchedule : List StrandId :=
  List.replicate 6 [] ++ List.replicate 3 [0] ++ List.replicate 2 []

theorem relay_metSchedule :
    (stepsAlong relayCode firstCaseEnv relayMetSchedule (Machine.start relayCode)).any
      (metAt relayCode firstCaseEnv 2) = true := by
  decide +kernel

/-- One execution of the relay case reaches the root context's write of the
first object's state while the started context, in its two frames, waits at
its guard, which the write makes true. -/
theorem relayWaitingChildMet : RelayWaitingChildMet :=
  waitingChildMet_of relay_metSchedule

end Kernel
