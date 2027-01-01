module

public import Whitefoot.Interpreter

/-! # Taking back the evaluation of a guard

An atomic statement whose guard calls functions runs those calls after the
step at which it takes effect, holding its objects. Where a call returns
false the statement has not taken effect [SHARE-3], and no step of `stepAt`
follows (`whyFalseGuard`). The strand waits at its statement again: the
execution takes the evaluation back (`Running.takeBack`).

An execution is the list of its steps. Taking an evaluation back leaves out of
it each step the strand and the contexts its guard started have taken since the
statement's point, and keeps every other step in its order. What remains is an
execution of `stepAt`, so its machine has every number, event, object and
order as if the evaluation had never begun, and each statement proved of the
machines `stepAt` reaches holds of it (`Running.Sound`). The machines of the
evaluation were reached by `stepAt` too, so the same statements held of each of
its steps when it was made.

The order of shared effects that an execution receives is the order its
statements took effect in. An evaluation that is taken back takes no place in
it, so the orders are read at the end, of the steps that remain.
-/

@[expose] public section


namespace Kernel

variable {C P : Type} [Code C P]

/-- An execution: its machine, and its steps, newest first, each with the
machine it was taken in. `waiting` gives each strand whose guard was false the
states it found: the strand evaluates the guard again once one of them has
changed. -/
structure Running (P : Type) where
  machine : Machine P
  past : List (StepSource × Machine P) := []
  waiting : List (StrandId × List (Option Held)) := []

/-- The execution one step of `stepAt` further. -/
def Running.advance (c : C) (env : Env) (w : Running P) (src : StepSource) : Option (Running P) :=
  (stepAt c env w.machine src).map fun m => { w with machine := m, past := (src, w.machine) :: w.past }

/-- Whether strand `s` waits at an atomic statement. -/
def Machine.atStatement (m : Machine P) (s : StrandId) : Bool :=
  (m.strand? s).any fun st => match st.mode with
    | .atomic .. => true
    | _ => false

/-- The states an atomic statement may read, in the order it names them. -/
def Machine.namedStates (m : Machine P) (s : StrandId) : List (Option Held) :=
  match (m.strand? s).map (·.mode) with
  | some (.atomic o h _ _) => (h.held o).map fun o => m.store.root? (.state o)
  | _ => []

/-- Whether a step belongs to the evaluation strand `s` began in machine `m`:
it is the strand's, or that of a context the evaluation started or of one below
it. The context the strand runs in numbers what it starts, so those are the
ones numbered from what it had started then. -/
def ofEvaluation (m : Machine P) (s : StrandId) : StepSource → Bool
  | .strand t =>
    let o := m.originOf s
    t == s || (o.isPrefixOf t && (t[o.length]?).any fun i => decide ((m.counts o).started ≤ i))
  | _ => false

/-- The steps before the newest one strand `s` took at an atomic statement,
which is its point, that step's machine, and the steps after it, oldest first. -/
def Running.sincePoint (w : Running P) (s : StrandId) :
    Option (List (StepSource × Machine P) × Machine P × List StepSource) := do
  let i ← w.past.findIdx? fun (src, m) => src == .strand s && m.atStatement s
  let (_, m) ← w.past[i]?
  return (w.past.drop (i + 1), m, (w.past.take i).reverse.map (·.1))

/-- The execution without strand `s`'s evaluation, the strand waiting at its
statement. -/
def Running.takeBack (c : C) (env : Env) (w : Running P) (s : StrandId) : Option (Running P) := do
  let (before, m, after) ← w.sincePoint s
  let kept := after.filter fun src => !ofEvaluation m s src
  let u ← kept.foldlM (Running.advance c env) { machine := m, past := before }
  return { u with waiting := (s, m.namedStates s) :: w.waiting.filter (·.1 != s) }

/-- Whether strand `s` waits for a change of the states its guard was false
of. -/
def Running.waits (w : Running P) (s : StrandId) : Bool :=
  w.machine.atStatement s && w.waiting.lookup s == some (w.machine.namedStates s)

/-- Whether strand `s` stands at a guard whose call returned false. -/
def Machine.atFalseGuard (c : C) (env : Env) (m : Machine P) (s : StrandId) : Bool :=
  match stepStrand c env m s with
  | .stop (.stuck why) => why == whyFalseGuard
  | _ => false

/-- The next step of an execution from a source: a strand at a false guard takes
its evaluation back, one that waits takes none, and every other step is one of
`stepAt`. -/
def Running.step (c : C) (env : Env) (w : Running P) (src : StepSource) : Option (Running P) :=
  match src with
  | .strand s =>
    if w.machine.atFalseGuard c env s then w.takeBack c env s
    else if w.waits s then none
    else w.advance c env src
  | _ => w.advance c env src

/-- What an execution with retried guards reaches. -/
inductive Running.Reaches (c : C) (env : Env) : Running P → Running P → Prop where
  | refl (w : Running P) : Reaches c env w w
  | tail {u v w : Running P} {src : StepSource} : Reaches c env u v → v.step c env src = some w → Reaches c env u w

/-! ## Each execution is one of `stepAt` -/

/-- `past` are steps of `stepAt` from `start` to `m`, newest first. -/
def StepsFrom (c : C) (env : Env) (start : Machine P) : List (StepSource × Machine P) → Machine P → Prop
  | [], m => m = start
  | (src, n) :: past, m => stepAt c env n src = some m ∧ StepsFrom c env start past n

/-- The steps of an execution are steps of `stepAt` from `start` to its
machine. -/
def Running.Sound (c : C) (env : Env) (start : Machine P) (w : Running P) : Prop :=
  StepsFrom c env start w.past w.machine

variable {c : C} {env : Env} {start m : Machine P} {u w : Running P} {src : StepSource}

theorem StepsFrom.reaches : ∀ {past : List (StepSource × Machine P)} {m : Machine P},
    StepsFrom c env start past m → Kernel.Reaches c env start m
  | [], _, h => by cases h; exact .refl _
  | (_, _) :: _, _, h => (StepsFrom.reaches h.2).tail h.1

theorem StepsFrom.cut : ∀ {past : List (StepSource × Machine P)} {m : Machine P} (i : Nat) {src : StepSource}
    {n : Machine P}, StepsFrom c env start past m → past[i]? = some (src, n) →
      StepsFrom c env start (past.drop (i + 1)) n
  | [], _, _, _, _, _, at_ => by simp at at_
  | (_, _) :: _, _, 0, _, _, h, at_ => by
    cases at_
    exact h.2
  | (_, _) :: _, _, i + 1, _, _, h, at_ => StepsFrom.cut i h.2 at_

theorem Running.Sound.advance (h : w.Sound c env start) (step : w.advance c env src = some u) :
    u.Sound c env start := by
  obtain ⟨m, took, rfl⟩ := Option.map_eq_some_iff.mp step
  show stepAt c env w.machine src = some m ∧ StepsFrom c env start w.past w.machine
  exact ⟨took, h⟩

theorem Running.Sound.all : ∀ {l : List StepSource} {w u : Running P}, w.Sound c env start →
    l.foldlM (Running.advance c env) w = some u → u.Sound c env start
  | [], _, _, h, run => by cases run; exact h
  | src :: l, w, u, h, run => by
    rw [List.foldlM_cons] at run
    cases first : w.advance c env src with
    | none => rw [first] at run; cases run
    | some v =>
      rw [first] at run
      exact Running.Sound.all (h.advance first) run

/-- What a strand's step at a false guard gives: the steps before its
statement's point, then every later one that is not the evaluation's. -/
theorem Running.takeBack_cases {s : StrandId} (back : w.takeBack c env s = some u) :
    ∃ i n v, w.past[i]? = some (.strand s, n) ∧ n.atStatement s = true ∧
      (((w.past.take i).reverse.map (·.1)).filter fun src => !ofEvaluation n s src).foldlM (Running.advance c env)
        { machine := n, past := w.past.drop (i + 1) } = some v ∧
      u.machine = v.machine ∧ u.past = v.past := by
  unfold Running.takeBack Running.sincePoint at back
  cases found : w.past.findIdx? fun (src, m) => src == .strand s && m.atStatement s with
  | none => simp [found] at back
  | some i =>
    obtain ⟨lt, yes, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    have at_ : w.past[i]? = some w.past[i] := List.getElem?_eq_getElem lt
    generalize w.past[i] = e at at_ yes
    obtain ⟨src, n⟩ := e
    simp only [Bool.and_eq_true, beq_iff_eq] at yes
    obtain ⟨rfl, stands⟩ := yes
    simp only [found, at_, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at back
    obtain ⟨v, run, rfl⟩ := Option.bind_eq_some_iff.mp back
    exact ⟨i, n, v, at_, stands, run, rfl, rfl⟩

theorem Running.Sound.step (h : w.Sound c env start) (step : w.step c env src = some u) :
    u.Sound c env start := by
  unfold Running.step at step
  split at step
  · split at step
    · obtain ⟨i, n, v, at_, _, run, same, steps⟩ := Running.takeBack_cases step
      have sound : v.Sound c env start := Running.Sound.all (w := { machine := n, past := w.past.drop (i + 1) })
        (StepsFrom.cut i h at_) run
      unfold Running.Sound at sound ⊢
      rw [same, steps]
      exact sound
    · split at step
      · cases step
      · exact h.advance step
  · exact h.advance step

/-- Every execution with retried guards has, at each of its moments, the
machine an execution of `stepAt` reaches, by the steps it lists. So what is
proved of every machine `stepAt` reaches is proved of it, inside an evaluation
and after one that was taken back alike. -/
theorem Running.sound (reach : Running.Reaches c env { machine := start } w) : w.Sound c env start := by
  generalize first : ({ machine := start } : Running P) = v at reach
  induction reach with
  | refl => subst first; exact rfl
  | tail _ step ih => exact (ih first).step step

theorem Running.machine_reached (reach : Running.Reaches c env { machine := start } w) :
    Kernel.Reaches c env start w.machine := (Running.sound reach).reaches

end Kernel
