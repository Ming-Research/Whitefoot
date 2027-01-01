module

public import Whitefoot.ReadyArrivals
public import Whitefoot.ConcurrencyProof.OwnStep

/-! # The arrivals of an execution are its ready strands (part L8)

Proves the three statements of `ReadyArrivals.lean` for any code. An
execution read from its start begins at the start machine, each machine a step
of some source from the one before it (`execution_steps`), so every machine it
passes through is reached (`execution_reaches`) and has strands of distinct
ids (`strandIds_nodup`). Each arrival is then a ready strand of the machine it
arrives in (`arrival_ready`), read off the tests `startArrivals` and
`stepArrivals` make. Each ready strand arrived at its frame at some step since
which its record is unchanged (`ready_since_arrival`): where the last step
changed its record, a step of another strand changes only a record that was
none (`frameRecords`), and a step of its own advances its count of steps and
keeps it framed (`ownStep`), so the step is an arrival of it; the host's
production of an outcome leaves the strand it produces for waiting at its
host call (`produce_mode`), and its termination leaves no strand ready
(`terminate_ended`). Where no strand waits for a host outcome, a step that
leaves the execution running is a strand's (`stepAt_strand_of`). And since
`arrivalsOf` and `readyArrivals` read an arrival from the same records,
`CoveredRuns` covers every arrival (`covered_arrivals`).

Nothing here formalizes a sentence of the specification: it is proof over
part L1's machine of what part L8's statements read.
-/

@[expose] public section


namespace Kernel
namespace ReadyArrivalsProof

variable {C P : Type}

/-! ## Guard returns and live arrival keys -/

/-- The scan for a retry finds exactly the returning strand's attempt.
A different strand that existed both before and after the step cannot
have changed its record, even if its own guard is also running. -/
theorem retry_found {m n : Machine P} {s : StrandId} {x y : Strand P} {g : GuardAttempt P}
    (nd : (m.strands.map (·.id)).Nodup) (records : StepRecords m n s)
    (before : m.strand? s = some x) (active : x.attempt = some g)
    (after : n.strand? s = some y) (clear : y.attempt = none)
    (wait : y.mode = .atomic g.target g.header [] g.entry) :
    retiredAttempt? m n = some g := by
  cases scan : retiredAttempt? m n with
  | none =>
    unfold retiredAttempt? at scan
    have miss := List.findSome?_eq_none_iff.mp scan x (List.mem_of_find?_eq_some before)
    simp only [active, StepWalk.found_id before, after, Option.bind_eq_bind, Option.bind_some, wait, clear] at miss
    cases miss
  | some a =>
    unfold retiredAttempt? at scan
    obtain ⟨z, hz, hit⟩ := List.exists_of_findSome?_eq_some scan
    have old := strand?_of_nodup nd hz
    by_cases same : z.id = s
    · rw [same, before] at old
      have xz := Option.some.inj old
      subst z
      simp only [active, same, after, Option.bind_eq_bind, Option.bind_some, wait, clear] at hit
      exact hit.symm
    · cases next : n.strand? z.id with
      | none =>
        simp only [next] at hit
        cases h : z.attempt <;> rw [h] at hit <;> cases hit
      | some t =>
        have eq : n.strand? z.id = m.strand? z.id := by
          refine Classical.byContradiction fun changed => ?_
          have missing := (records.started same changed next).1
          rw [old] at missing
          cases missing
        rw [eq, old] at next
        have zt := Option.some.inj next
        subst t
        cases h : z.attempt with
        | none => rw [h] at hit; cases hit
        | some a' =>
          simp only [eq, old, h, Option.bind_eq_bind, Option.bind_some] at hit
          cases mode : z.mode <;> simp only [mode] at hit <;> cases hit

/-- Before applying any new arrivals the retry drops records for private
activations and member strands, including members reading a caller's
activation. All records allocated at the saved wait survive unchanged. -/
theorem retry_lookup {Ty : Type} [Code C P] {R : SeqRun C P Ty}
    {m n : Machine P} {s : StrandId} {x y : Strand P} {g : GuardAttempt P}
    (here : R.At m) (goes : R.Goes m (.strand s) n)
    (before : m.strand? s = some x) (active : x.attempt = some g)
    (after : n.strand? s = some y) (clear : y.attempt = none)
    (wait : y.mode = .atomic g.target g.header [] g.entry) (w : ArrivalState P) :
    (∀ key, g.ownsRecord key = true → (w.surviving m n).get key = none) ∧
    ∃ u, R.StrictlyBefore m u ∧ g.base = u.counts g.origin ∧
      ∀ t ∈ u.strands, ∀ act, FrameStep.Allocated u act →
        (w.surviving m n).get (t.id, act) = w.get (t.id, act) := by
  have scan := retry_found here.strandIds_nodup ((here.steps goes).rel here.inv).records
    before active after clear wait
  obtain ⟨u, past, base, ids, acts⟩ := here.attemptFresh (y := x)
    (List.mem_of_find?_eq_some before) active
  refine ⟨fun key privateKey => ?_, u, past, base, fun t ht act allocated => ?_⟩
  · simp [ArrivalState.get_surviving, scan, Option.any, privateKey]
  · simp [ArrivalState.get_surviving, scan, Option.any, GuardAttempt.ownsRecord, ids t ht, acts act allocated]

/-! ## An execution from its start -/

theorem snoc_get {α : Type} (l : List α) (a : α) (i : Nat) :
    (l ++ [a])[i]? = if i < l.length then l[i]? else if i = l.length then some a else none := by
  rw [List.getElem?_append, List.getElem?_singleton]
  by_cases h1 : i < l.length
  · rw [ite_eq_left h1, ite_eq_left h1]
  · by_cases h2 : i = l.length
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left (show i - l.length = 0 by omega), ite_eq_left h2]
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right (show ¬ i - l.length = 0 by omega), ite_eq_right h2]

theorem prev_some {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i + 1]? = some x) :
    ∃ y, l[i]? = some y := by
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp h
  cases hy : l[i]? with
  | some y => exact ⟨y, rfl⟩
  | none =>
    have := List.getElem?_eq_none_iff.mp hy
    omega

theorem fromStart_cons (m' m : Machine P) (rest : List (Machine P)) :
    fromStart (m' :: m :: rest) = fromStart (m :: rest) ++ [m'] := by
  simp [fromStart]

theorem fromStart_last (m : Machine P) (rest : List (Machine P)) :
    (fromStart (m :: rest))[rest.length]? = some m := by
  have e : fromStart (m :: rest) = rest.reverse ++ [m] := by simp [fromStart]
  rw [e, snoc_get, List.length_reverse, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]

/-- An execution read from its start begins at the start machine, and each
machine after it is a step of some source from the one before it. -/
theorem execution_steps [Code C P] {c : C} {env : Env} :
    ∀ {ms : List (Machine P)}, Execution c env ms →
      (fromStart ms)[0]? = some (Machine.start c) ∧
      ∀ j x y, (fromStart ms)[j]? = some x → (fromStart ms)[j + 1]? = some y →
        ∃ src, stepAt c env x src = some y
  | [], h => (h : False).elim
  | [m], h => by
    have e : m = Machine.start c := h
    subst e
    refine ⟨by simp [fromStart], fun j x y _ hy => ?_⟩
    simp [fromStart] at hy
  | m' :: m :: rest, h => by
    have h' : (∃ src, stepAt c env m src = some m') ∧ Execution c env (m :: rest) := h
    obtain ⟨first, later⟩ := execution_steps h'.2
    have len : (fromStart (m :: rest)).length = rest.length + 1 := by simp [fromStart]
    rw [fromStart_cons]
    refine ⟨?_, fun j x y hx hy => ?_⟩
    · rw [snoc_get, len, ite_eq_left (show 0 < rest.length + 1 by omega)]
      exact first
    · rw [snoc_get, len] at hx hy
      by_cases hj : j + 1 < rest.length + 1
      · rw [ite_eq_left (show j < rest.length + 1 by omega)] at hx
        rw [ite_eq_left hj] at hy
        exact later j x y hx hy
      · by_cases hj' : j + 1 = rest.length + 1
        · have jr : j = rest.length := by omega
          rw [ite_eq_left (show j < rest.length + 1 by omega)] at hx
          rw [ite_eq_right hj, ite_eq_left hj'] at hy
          subst jr
          rw [fromStart_last] at hx
          cases hx
          cases hy
          exact h'.1
        · rw [ite_eq_right hj, ite_eq_right hj'] at hy
          cases hy

/-- Every machine of an execution is reached from the start. -/
theorem execution_reaches [Code C P] {c : C} {env : Env} {ms : List (Machine P)}
    (ex : Execution c env ms) :
    ∀ (i : Nat) (m : Machine P), (fromStart ms)[i]? = some m → Reaches c env (Machine.start c) m
  | 0, m, h => by
    rw [(execution_steps ex).1] at h
    cases h
    exact Reaches.refl _
  | i + 1, m', h => by
    obtain ⟨m, hm⟩ := prev_some h
    obtain ⟨src, hs⟩ := (execution_steps ex).2 i m m' hm h
    exact (execution_reaches ex i m hm).tail hs

/-- Every machine an execution reaches from the start is the newest of an
execution. -/
theorem execution_of_reaches [Code C P] {c : C} {env : Env} {m : Machine P}
    (hr : Reaches c env (Machine.start c) m) : ∃ prior, Execution c env (m :: prior) := by
  have key : ∀ {x y : Machine P}, Reaches c env x y → (∃ l, Execution c env (x :: l)) →
      ∃ l, Execution c env (y :: l) := by
    intro x y h
    induction h with
    | refl x => exact id
    | step x z y src hs _ ih =>
      intro ⟨l, hl⟩
      exact ih ⟨x :: l, show (∃ src, stepAt c env x src = some z) ∧ Execution c env (x :: l) from
        ⟨⟨src, hs⟩, hl⟩⟩
  exact key hr ⟨[], show Machine.start c = Machine.start c from rfl⟩

/-- A step from a machine whose execution has ended is none. -/
theorem running_of_stepAt [Code C P] {c : C} {env : Env} {m m' : Machine P} {src : StepSource}
    (step : stepAt c env m src = some m') : m.ended = none := by
  cases h : m.ended with
  | none => rfl
  | some v =>
    have hnone : stepAt c env m src = none := endedTakesNoStep C P c env m src (by simp [h])
    rw [hnone] at step
    cases step

theorem running_of_step [Code C P] {c : C} {env : Env} {m m' : Machine P} {t : StrandId}
    (step : stepBy c env m t = some m') : m.ended = none :=
  running_of_stepAt (src := .strand t) step

/-- The host's termination ends the execution. -/
theorem terminate_ended [Code C P] {c : C} {env : Env} {m m' : Machine P}
    (h : stepAt c env m .terminate = some m') : m'.ended.isSome = true := by
  simp only [stepAt] at h
  split at h
  · unfold terminateStep at h
    split at h
    · split at h
      · cases h
        rfl
      · cases h
    · cases h
  · cases h

/-- The record of a machine with one strand's record replaced, found by that
strand's identity, is the record set. -/
theorem setStrand_found {m : Machine P} {X y : Strand P} {t : StrandId}
    (h : (m.setStrand X).strand? t = some y) (ht : X.id = t) : y = X := by
  have hid : y.id = t := by simpa using List.find?_some h
  obtain ⟨x, _, hx⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  by_cases e : x.id = X.id
  · simpa [e] using hx.symm
  · have hx' : x = y := by simpa [e] using hx
    subst hx'
    exact absurd (hid.trans ht.symm) e

/-- The host's production of strand `s`'s outcome leaves `s` waiting at its
host call: its record does not execute a row. -/
theorem produce_mode {env : Env} {m m' : Machine P} {s : StrandId}
    (h : produceStep env m s = some m') {y : Strand P} (hy : m'.strand? s = some y) : y.mode ≠ .run := by
  cases hst : m.strand? s with
  | none => simp [produceStep, hst] at h
  | some st =>
    cases hm : st.mode with
    | host k dest writes next produced =>
      cases produced with
      | some _ => simp [produceStep, hst, hm] at h
      | none =>
        simp only [produceStep, hst, hm] at h
        split at h
        · split at h
          · rename_i m1 _
            cases h
            let X : Strand P :=
              { st with mode := .host k dest writes next (some (env.inputs.hostOutcome st.origin k)) }
            change (m1.setStrand X).strand? s = some y at hy
            have sid : st.id = s := StepWalk.found_id hst
            have xid : X.id = s := sid
            rw [setStrand_found hy xid]
            simp
          · cases h
        · cases h
    | _ => simp [produceStep, hst, hm] at h

/-- Where the host produces no outcome at `m`, a step of an execution from
`m` that leaves it running is a strand's. -/
theorem stepAt_strand_of [Code C P] {c : C} {env : Env} {m m' : Machine P} {src : StepSource}
    (hs : stepAt c env m src = some m') (live : m'.ended = none)
    (noHost : ∀ t, produceStep env m t = none) : ∃ s, stepBy c env m s = some m' := by
  cases src with
  | strand s => exact ⟨s, hs⟩
  | host t =>
    simp only [stepAt] at hs
    split at hs
    · rw [noHost t] at hs
      cases hs
    · cases hs
  | terminate =>
    have e := terminate_ended hs
    rw [live] at e
    cases e

/-! ## What the arrivals and ready strands of a step are -/

theorem arrivalsAt_zero {l : List (Machine P)} {m : Machine P} (h : l[0]? = some m) :
    arrivalsAt l 0 = startArrivals m := by
  simp only [arrivalsAt, h]

theorem arrivalsAt_succ {l : List (Machine P)} {j : Nat} {m m' : Machine P} (h : l[j]? = some m)
    (h' : l[j + 1]? = some m') : arrivalsAt l (j + 1) = stepArrivals m m' := by
  simp only [arrivalsAt, h, h']

theorem mem_arrivalSteps {l : List (Machine P)} {x : StepArrival P × Machine P}
    (h : x ∈ arrivalSteps l) : ∃ j, l[j]? = some x.2 ∧ x.1 ∈ arrivalsAt l j := by
  unfold arrivalSteps at h
  obtain ⟨j, _, hx⟩ := List.mem_flatMap.mp h
  revert hx
  cases hm : l[j]? with
  | none => intro hx; simp at hx
  | some m =>
    intro hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact ⟨j, hm, ha⟩

/-- A strand record that executes a row next has not completed and owes
nothing. -/
theorem owes_nothing {st : Strand P} (h : ¬ (st.completed || !st.pending.isEmpty) = true) :
    st.completed = false ∧ st.pending = [] := by
  cases hc : st.completed
  · cases hp : st.pending
    · exact ⟨rfl, rfl⟩
    · simp [hc, hp] at h
  · simp [hc] at h

theorem mem_startArrivals {m : Machine P} {a : StepArrival P} (h : a ∈ startArrivals m) :
    ∃ st ∈ m.strands, st.id = a.strand ∧ ∃ rest, st.frames = a.frame :: rest := by
  obtain ⟨st, hst, e⟩ := List.mem_filterMap.mp h
  cases hf : st.frames with
  | nil => simp [hf] at e
  | cons g rest =>
    simp [hf] at e
    subst e
    exact ⟨st, hst, rfl, rest, hf⟩

theorem startArrivals_of {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {rest : List (Frame P)} (hs : m.strand? s = some st) (hf : st.frames = f :: rest) :
    ∃ a ∈ startArrivals m, a.strand = s ∧ a.frame = f :=
  ⟨{ strand := st.id, frame := f, how := .enter, stepped := none },
    List.mem_filterMap.mpr ⟨st, List.mem_of_find?_eq_some hs, by simp [hf]⟩,
    StepWalk.found_id hs, rfl⟩

theorem mem_stepArrivals {m m' : Machine P} {a : StepArrival P} (h : a ∈ stepArrivals m m') :
    m'.ended = none ∧ ∃ st' ∈ m'.strands, st'.id = a.strand ∧ st'.completed = false ∧
      st'.pending = [] ∧ st'.mode = .run ∧ ∃ rest, st'.frames = a.frame :: rest := by
  unfold stepArrivals at h
  cases hend : m'.ended with
  | some v => simp [hend] at h
  | none =>
    have live : ¬ (m'.ended.isSome = true) := by simp [hend]
    rw [ite_eq_right live] at h
    obtain ⟨st', hst, e⟩ := List.mem_filterMap.mp h
    refine ⟨rfl, st', hst, ?_⟩
    repeat' split at e
    all_goals first
      | (cases e; done)
      | (cases e
         exact ⟨rfl, (owes_nothing (st := st') ‹_›).1, (owes_nothing (st := st') ‹_›).2, ‹_›, _, ‹_›⟩)

/-- A ready strand whose record the step into `m'` began or advanced, from a
record with a frame, arrives at its frame in that step. -/
theorem stepArrivals_of {m m' : Machine P} {st' : Strand P} {f : Frame P} {rest : List (Frame P)}
    (hend : m'.ended = none) (hst : st' ∈ m'.strands) (hc : st'.completed = false)
    (hp : st'.pending = []) (hmode : st'.mode = .run) (hf : st'.frames = f :: rest)
    (moved : m.strand? st'.id = none ∨
      ∃ x, m.strand? st'.id = some x ∧ x.steps ≠ st'.steps ∧ x.frames ≠ []) :
    ∃ a ∈ stepArrivals m m', a.strand = st'.id ∧ a.frame = f := by
  have live : ¬ (m'.ended.isSome = true) := by simp [hend]
  unfold stepArrivals
  rw [ite_eq_right live]
  rcases moved with hn | ⟨x, hx, hsteps, hfr⟩
  · exact ⟨{ strand := st'.id, frame := f, how := .enter, stepped := none },
      List.mem_filterMap.mpr ⟨st', hst, by simp [hc, hp, hmode, hf, hn]⟩, rfl, rfl⟩
  · obtain ⟨g, callers, hg⟩ : ∃ g callers, x.frames = g :: callers := by
      cases h : x.frames with
      | nil => exact absurd h hfr
      | cons g callers => exact ⟨g, callers, rfl⟩
    exact ⟨{ strand := st'.id, frame := f,
             how := if rest.length == callers.length then .transfer
               else if rest.length > callers.length then .enter else .back,
             stepped := some g },
      List.mem_filterMap.mpr ⟨st', hst, by simp [hc, hp, hmode, hf, hx, hsteps, hg]⟩, rfl, rfl⟩

/-- The strand a ready strand's id finds is ready where the ids are
distinct. -/
theorem ready_of_mem {m : Machine P} (nd : (m.strands.map (·.id)).Nodup) {st : Strand P}
    (hst : st ∈ m.strands) (hend : m.ended = none) (hc : st.completed = false) (hp : st.pending = [])
    (hmode : st.mode = .run) {f : Frame P} {rest : List (Frame P)} (hf : st.frames = f :: rest) :
    Ready m st.id f :=
  ⟨hend, st, strand?_of_nodup nd hst, hc, hp, hmode, rest, hf⟩

theorem ready_start [Code C P] (c : C) (env : Env) {a : StepArrival P}
    (h : a ∈ startArrivals (Machine.start c : Machine P)) : Ready (Machine.start c) a.strand a.frame := by
  obtain ⟨st, hst, hid, rest, hf⟩ := mem_startArrivals h
  have e := hst
  simp only [Machine.start, Machine.startAt, List.mem_singleton] at e
  rw [← hid]
  subst e
  exact ready_of_mem (strandIds_nodup (env := env) (Reaches.refl _)) hst rfl rfl rfl rfl hf

/-- The machine `m'` of a step from `m` keeps a ready strand's record ready at
`m` where the step left the record as it was. -/
theorem ready_of_same {m m' : Machine P} {s : StrandId} {f : Frame P} (hend : m.ended = none)
    (hr : Ready m' s f) (same : m'.strand? s = m.strand? s) : Ready m s f := by
  obtain ⟨_, st, hs, rest⟩ := hr
  exact ⟨hend, st, by rw [← same]; exact hs, rest⟩

/-- A step that changed a ready strand's record arrives at its frame. -/
theorem stepArrives [Code C P] {c : C} {env : Env} {m m' : Machine P} {src : StepSource} {s : StrandId}
    {f : Frame P} (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some m')
    (hr : Ready m' s f) (changed : ¬ m'.strand? s = m.strand? s) :
    ∃ a ∈ stepArrivals m m', a.strand = s ∧ a.frame = f := by
  obtain ⟨hend, st', hs', hc, hp, hmode, rest, hf⟩ := hr
  have hid : st'.id = s := StepWalk.found_id hs'
  have hst : st' ∈ m'.strands := List.mem_of_find?_eq_some hs'
  rw [← hid]
  apply stepArrivals_of hend hst hc hp hmode hf
  rw [hid]
  cases hx : m.strand? s with
  | none => exact .inl rfl
  | some x =>
    refine .inr ⟨x, rfl, ?_⟩
    by_cases ts : src.concerns = s
    · cases src with
      | strand t =>
        have ts' : t = s := ts
        subst ts'
        rcases ownStep reach step hx hs' with e | adv
        · subst e
          exact absurd (hs'.trans hx.symm) changed
        · refine ⟨fun e => ?_, fun e => ?_⟩
          · have := adv.1
            omega
          · have := adv.2 e
            rw [hf] at this
            cases this
      | host t =>
        have ts' : t = s := ts
        subst ts'
        simp only [stepAt] at step
        split at step
        · exact absurd hmode (produce_mode step hs')
        · cases step
      | terminate =>
        have e := terminate_ended step
        rw [hend] at e
        cases e
    · have := ((frameRecords C P c env m m' src reach step).started (Ne.symm ts) changed hs').1
      rw [hx] at this
      cases this

/-- Each arrival of step `j` of an execution is a ready strand of its machine. -/
theorem arrivalsAt_ready [Code C P] {c : C} {env : Env} {ms : List (Machine P)} (ex : Execution c env ms)
    {j : Nat} {m : Machine P} (hm : (fromStart ms)[j]? = some m) {a : StepArrival P}
    (ha : a ∈ arrivalsAt (fromStart ms) j) : Ready m a.strand a.frame := by
  cases j with
  | zero =>
    rw [arrivalsAt_zero hm] at ha
    rw [(execution_steps ex).1] at hm
    cases hm
    exact ready_start c env ha
  | succ i =>
    obtain ⟨m0, h0⟩ := prev_some hm
    rw [arrivalsAt_succ h0 hm] at ha
    obtain ⟨hend, st', hst, hid, hc, hp, hmode, rest, hf⟩ := mem_stepArrivals ha
    rw [← hid]
    exact ready_of_mem (strandIds_nodup (execution_reaches ex _ _ hm)) hst hend hc hp hmode hf

/-! ## The ready strands of a machine as a list -/

/-- `readyOf` lists exactly the ready strands of a machine whose strands have
distinct ids. -/
theorem readyOf_iff {m : Machine P} (nd : (m.strands.map (·.id)).Nodup) {s : StrandId} {f : Frame P} :
    (s, f) ∈ readyOf m ↔ Ready m s f := by
  constructor
  · intro h
    unfold readyOf at h
    cases hend : m.ended with
    | some v => simp [hend] at h
    | none =>
      have live : ¬ (m.ended.isSome = true) := by simp [hend]
      rw [ite_eq_right live] at h
      obtain ⟨st, hst, e⟩ := List.mem_filterMap.mp h
      refine ⟨hend, st, ?_⟩
      repeat' split at e
      all_goals first
        | (cases e; done)
        | (cases e
           exact ⟨strand?_of_nodup nd hst, (owes_nothing (st := st) ‹_›).1,
             (owes_nothing (st := st) ‹_›).2, ‹_›, _, ‹_›⟩)
  · rintro ⟨hend, st, hs, hc, hp, hmode, rest, hf⟩
    have hid : st.id = s := StepWalk.found_id hs
    have live : ¬ (m.ended.isSome = true) := by simp [hend]
    unfold readyOf
    rw [ite_eq_right live]
    refine List.mem_filterMap.mpr ⟨st, List.mem_of_find?_eq_some hs, ?_⟩
    simp [hc, hp, hmode, hf, hid]

/-! ## What `arrivalsOf` and `readyArrivals` read -/

section
variable {σ : StateSetting} [BEq P] [PointReading P] {hist : Array Event → σ.History} {joinOf : JoinMap P}
  {preds : P → List P} {opens : P → List (String × String)} {referent : String → Option String}

theorem mem_arrivalsOf {l : List (Machine P)} {x : P × ArrivalAt σ}
    (h : x ∈ arrivalsOf σ hist joinOf preds opens referent l) :
    ∃ j m a, l[j]? = some m ∧ a ∈ arrivalsAt l j ∧
      x = (a.frame.point, arrivalRead σ hist referent (arrivalRecords joinOf preds opens l)[j]? a.strand a.frame m) := by
  unfold arrivalsOf at h
  obtain ⟨j, _, hx⟩ := List.mem_flatMap.mp h
  revert hx
  cases hm : l[j]? with
  | none => intro hx; simp at hx
  | some m =>
    intro hx
    obtain ⟨a, ha, e⟩ := List.mem_map.mp hx
    exact ⟨j, m, a, hm, ha, e.symm⟩

theorem mem_readyArrivals {l : List (Machine P)} {j : Nat} {m : Machine P} {s : StrandId} {f : Frame P}
    (hm : l[j]? = some m) (hr : (s, f) ∈ readyOf m) :
    (f.point, arrivalRead σ hist referent (arrivalRecords joinOf preds opens l)[j]? s f m) ∈
      readyArrivals σ hist joinOf preds opens referent l := by
  unfold readyArrivals
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hm
  refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hlt, ?_⟩
  rw [hm]
  exact List.mem_map.mpr ⟨(s, f), hr, rfl⟩

end

end ReadyArrivalsProof

open ReadyArrivalsProof

/-- Each arrival of an execution is a ready strand of the machine it arrives
in. -/
theorem arrival_ready : ArrivalReady := by
  intro C P _ c env ms ex x hx
  obtain ⟨j, hj, ha⟩ := mem_arrivalSteps hx
  exact arrivalsAt_ready ex hj ha

/-- Each ready strand arrived at its frame, and its record has not changed
since. -/
theorem ready_since_arrival : ReadySinceArrival := by
  intro C P _ c env ms ex i
  induction i with
  | zero =>
    intro m s f hm hr
    obtain ⟨_, st, hs, _, _, _, rest, hf⟩ := hr
    refine ⟨0, Nat.le_refl _, ?_, fun k _ hk => ?_⟩
    · rw [arrivalsAt_zero hm]
      exact startArrivals_of hs hf
    · have : k = 0 := by omega
      subst this
      simp [hm]
  | succ i ih =>
    intro m' s f hm' hr
    obtain ⟨m, hm⟩ := prev_some hm'
    obtain ⟨src, step⟩ := (execution_steps ex).2 i m m' hm hm'
    by_cases same : m'.strand? s = m.strand? s
    · obtain ⟨j, hj, arr, keep⟩ := ih m s f hm (ready_of_same (running_of_stepAt step) hr same)
      refine ⟨j, by omega, arr, fun k hjk hk => ?_⟩
      by_cases hk' : k ≤ i
      · rw [keep k hjk hk', same]
      · have : k = i + 1 := by omega
        subst this
        simp [hm']
    · refine ⟨i + 1, Nat.le_refl _, ?_, fun k h1 h2 => ?_⟩
      · rw [arrivalsAt_succ hm hm']
        exact stepArrives (execution_reaches ex i m hm) step hr same
      · have : k = i + 1 := by omega
        subst this
        simp [hm']

/-- Where every ready strand of a list of machines is covered, so is every
arrival `arrivalsOf` reads of it, if the strands of each machine have distinct
ids and those the first begins with are ready. -/
theorem covered_arrivals_of {C P P' : Type} (σ : StateSetting) [BEq P] [SymCode C P σ] [BEq P'] [PointReading P']
    {sym : C} {derives : State σ → Obligation → Bool} {hist : Array Event → σ.History} {joinOf : JoinMap P'}
    {preds : P' → List P'} {opens : P' → List (String × String)} {referent : String → Option String}
    {pointOf : P' → P} {own : P' → Prop} {ms : List (Machine P')} (ids : ∀ m ∈ ms, (m.strands.map (·.id)).Nodup)
    (start : ∀ m, (fromStart ms)[0]? = some m → ∀ a ∈ startArrivals m, Ready m a.strand a.frame)
    (cov : ArrivalsCoveredIn σ sym derives hist joinOf preds opens referent pointOf own ms) :
    ∀ x ∈ arrivalsOf σ hist joinOf preds opens referent (fromStart ms), own x.1 →
      ∃ st, stateAt sym derives (pointOf x.1) = some st ∧ Covers σ st x.2 := by
  intro x hx here
  obtain ⟨j, m, a, hm, ha, rfl⟩ := mem_arrivalsOf hx
  have nd := ids m (List.mem_reverse.mp (List.mem_of_getElem? hm))
  refine cov _ (mem_readyArrivals hm ((readyOf_iff nd).mpr ?_)) here
  cases j with
  | zero =>
    rw [arrivalsAt_zero hm] at ha
    exact start m hm a ha
  | succ i =>
    obtain ⟨m0, h0⟩ := prev_some hm
    rw [arrivalsAt_succ h0 hm] at ha
    obtain ⟨hend, st', hst, hid, hc, hp, hmode, rest, hf⟩ := mem_stepArrivals ha
    rw [← hid]
    exact ready_of_mem nd hst hend hc hp hmode hf

/-- Where every ready strand of an execution is covered, so is every arrival
`arrivalsOf` reads of it. -/
theorem covered_arrivals : ArrivalsCovered := by
  intro C P C' P' σ _ _ _ _ _ sym code env derives hist joinOf preds opens referent pointOf own ms ex cov x hx here
  obtain ⟨j, m, a, hm, ha, rfl⟩ := mem_arrivalsOf hx
  have nd := strandIds_nodup (execution_reaches ex j m hm)
  exact cov _ (mem_readyArrivals hm ((readyOf_iff nd).mpr (arrivalsAt_ready ex hm ha))) here

end Kernel
