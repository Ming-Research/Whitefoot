module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.WaitingChild
public import Whitefoot.Walk
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.FirstCaseWalk
public import Whitefoot.FirstCaseSchedules
public import Whitefoot.FirstCaseProof.Fixed
public import Whitefoot.LevelsProof
public import Whitefoot.RelayLevels

/-!
# A context waiting at its guard across the root context's steps

Proves `WaitingChildKept` of a program from a check of its machines whose
test includes `envFree` and `childKeptAt`: a true walk of every interleaving
(`waitingChildKept_of_walk`), or a true check of the distinct machines level
by level (`waitingChildKept_of_levels`). Proves `WaitingChildMet` from one
schedule that reaches a machine passing `metAt` (`waitingChildMet_of`). Then
both of the first case, by its walk, and of the relay case, by its levels.

The started context's record is kept by `FrameRecords`: the step of the root
context changes no other strand's record but those it starts, and the started
context exists before it. Its bindings are kept by `FrameWrites`: a binding
whose value the step changed is under its footprint, which the walk's test
excludes for every binding of the context's frames that either machine holds
(`bindingsApart`, through `inFootprintB_iff`); a binding neither holds has
no value in either. The guard is the walk's own test.
-/

@[expose] public section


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

/-- Where every machine an execution reaches and has not ended passes
`envFree` and `childKeptAt`, `WaitingChildKept` of `c` holds. -/
theorem waitingChildKept_of_tests [Code C P] {c : C}
    (h : ∀ (env : Env) (m : Machine P), Reaches c env.unordered (Machine.start c) m → m.ended = none →
      envFree c m = true ∧ childKeptAt c m = true) :
    WaitingChildKept c := by
  intro env m m' o reach hat step
  have live : m.ended = none := by
    cases hv : m.ended with
    | none => rfl
    | some v => simp [stepBy, stepStrand, hv] at step
  obtain ⟨free, kept⟩ := h env m reach live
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

/-- A true walk of every interleaving of `c` whose test at each machine gives
`envFree` and `childKeptAt` proves `WaitingChildKept` of `c`: under every
environment with every order open, a machine an execution reaches is one the
walk reaches, or one the host terminated, at which no strand steps. -/
theorem waitingChildKept_of_walk [Code C P] {c : C} {node : Machine P → Bool}
    {carry : α → Machine P → α} {leaf : α → Machine P → Bool} {n : Nat} {a : α}
    (hw : walk c ({} : Env).unordered node carry leaf n a (Machine.start c) = true)
    (hnode : ∀ x, node x = true → envFree c x = true ∧ childKeptAt c x = true) :
    WaitingChildKept c :=
  waitingChildKept_of_tests fun env m reach live => by
    rcases reaches_empty (env := env) hw (fun x hx => (hnode x hx).1) reach with hm | ⟨x, _, ht⟩
    · exact hnode m (walk_reaches hw hm)
    · have := (terminate_shape ht).1
      rw [live] at this
      cases this

/-! ## The test at a machine and at its projection -/

theorem guardValue_forget (m : Machine P) (s : StrandId) : guardValue m.forget s = guardValue m s := by
  unfold guardValue
  rw [Machine.forget_strand?]
  cases m.strand? s <;> rfl

/-- The test of a step reads the two stores, the step's events and the two
values of the guard. -/
theorem childKeptStep_congr {m m' n n' : Machine P} (hs : m.store = n.store) (hs' : m'.store = n'.store)
    (he : stepEvents m m' = stepEvents n n') (hg : guardValue m [0] = guardValue n [0])
    (hg' : guardValue m' [0] = guardValue n' [0]) (fs : List (Frame P)) (o : ObjId) :
    childKeptStep m m' fs o = childKeptStep n n' fs o := by
  simp only [childKeptStep, bindingsApart, inFootprintB, hs, hs', he, hg, hg']

/-- A machine whose projection passes the test passes it: the step from the
projection has the same events and gives the same store and guard. -/
theorem childKeptAt_of_forget [Code C P] {c : C} {m : Machine P}
    (h : childKeptAt c m.forget = true) : childKeptAt c m = true := by
  unfold childKeptAt at h ⊢
  rw [Machine.forget_strand?] at h
  cases hc : m.strand? [0] with
  | none => rfl
  | some ch =>
    rw [hc] at h
    dsimp only
    cases hm : ch.mode with
    | atomic o hd seen next =>
      have hm' : ch.unstep.mode = .atomic o hd seen next := hm
      simp only [Option.map_some, hm'] at h
      cases hs : stepBy c ({} : Env).unordered m [] with
      | none => rfl
      | some m' =>
        obtain ⟨x, hx, hf, he⟩ := stepEvents_forget (fun _ _ => rfl) hs
        simp only [hx] at h
        have hg : guardValue x [0] = guardValue m' [0] := by
          rw [← guardValue_forget x, hf, guardValue_forget]
        have hstore : x.store = m'.store :=
          (congrArg Machine.store hf : x.forget.store = m'.forget.store)
        have e := childKeptStep_congr (m := m.forget) (m' := x) (n := m) (n' := m') rfl hstore he
          (guardValue_forget m [0]) hg ch.frames o
        exact e.symm.trans h
    | _ => rfl

/-- A true check of the levels of `c` whose test at each machine gives
`envFree` and `childKeptAt` proves `WaitingChildKept` of `c`, where the
comparison and the functions put back are those of `MachineKey.lean` and the
code fixes them. -/
theorem waitingChildKept_of_levels [Code C P] [DecidableEq P] {c : C} {node : Machine P → Bool}
    {hdr : P → ActId → Atomic} {W : Owned → List ObjId} {n : Nat} (fixed : CodeFixed c hdr W)
    (hl : levels c ({} : Env).unordered node (Machine.fixUp hdr W) Machine.sameKeyB n (startLevel c) = true)
    (hnode : ∀ x, node x = true → envFree c x = true ∧ childKeptAt c x = true) :
    WaitingChildKept c :=
  waitingChildKept_of_tests fun env m reach live => by
    rcases levels_reaches hl (fun x hx => (hnode x hx).1) (fun _ _ h => fixUp_of_sameKeyB hdr W h)
      (fun x hx => by rw [fixUp_forget, fixed _ x hx]) reach with hm | ⟨x, _, ht⟩
    · obtain ⟨free, kept⟩ := hnode _ hm
      exact ⟨(envFree_forget m).symm.trans free, childKeptAt_of_forget kept⟩
    · have := (terminate_shape ht).1
      rw [live] at this
      cases this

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

private theorem relay_walks (src : Source) : relayParams.Walks src firstCaseWalk where
  create := (firstCase_walks src).create
  release := by
    intro pt act gone e he
    obtain ⟨b, _, some_⟩ := List.mem_filterMap.mp he
    obtain ⟨x, found, rfl⟩ := Option.map_eq_some_iff.mp some_
    have types : ∀ x ∈ relayLive, x.2 ≠ "std::process::ExitStatus" := by decide
    exact firstCaseWalk_of (types x (List.mem_of_find?_eq_some found))
  remaining := (firstCase_walks src).remaining
  resultRelease := (firstCase_walks src).resultRelease
  target := (firstCase_walks src).target
  displaced := (firstCase_walks src).displaced
  discarded := (firstCase_walks src).discarded
  handleWalk := (firstCase_walks src).handleWalk
  parts := (firstCase_walks src).parts

theorem relay_codeFixed :
    CodeFixed relayCode (atomicHeaderAt relayParams relaySource) firstCaseWalk :=
  codeFixed_of_rows (sourceRowsFixed relayCode (relay_walks _)) (fun _ h => absurd h List.not_mem_nil)

/-- Every step of the relay case's root context keeps the context it started
while that context waits at `consume`'s guard above `relay`'s frame, and its
write of the first object's state makes the guard true. -/
theorem relayWaitingChildKept : RelayWaitingChildKept :=
  waitingChildKept_of_levels relay_codeFixed relay_levels fun x hx => by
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
