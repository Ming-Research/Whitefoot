import Whitefoot.SafetyProof.PrefixInduction
import Whitefoot.SafetyProof.StatePath

/-! # The invariant of a machine and of one history that ends there

The premises that needed one another over a whole run are proved together, one
machine after the other. At a machine the stages come in the order of `Joint`'s
fields. Each takes what the stages before it gave there, and the whole
invariant only at strictly earlier machines (`Past`), on each history that ends
at one of them.

The theorem itself concludes that the machine has no race, from the facts of
the launches (`RaceInputs`), and that a state covers each arrival at one
valuation that types what its plain facts measure, from the edges the
activation took (`StatePath`). No premise states either. The other stages are
predicates of the instance, since a source program and a program whose code is a
lowering say them of different code. -/

namespace Kernel.JointInduction
open PrefixInduction ReadyArrivalsProof StateProof StateProof.Extend

variable {C P : Type} [Code C P]

/-- What the order of the uses of each object and the absence of a race at `m`
rest on, beside the machine before it and the handle counts. The judges, the
views and what the views denote may be those of this machine. -/
structure RaceInputs {Q : Type} (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (m : Machine P) : Prop where
  sound : SeparationSound J V den
  choice : PermittedChoice J V env
  values : StartArgsAreValues c
  covered : CoveredIn V den m
  positions : PositionReadsApart J V den
  sites : SitesFaithfulIn c J V den env m
  localRows : RowsStayLocalIn c env m
  tails : FirstFrameTailsIn c V env m
  names : CopiesUnnamedIn c env m

theorem RaceInputs.step {Q : Type} {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
    {u m : Machine P} {s : StepSource} (inputs : RaceInputs c env J V den m)
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u s = some m) (free : ¬ Race u.trace)
    (order : HandlesInOrder u) (past : Before c env HandlesCountedIn m) (now : HandlesCountedIn m) :
    ¬ Race m.trace ∧ HandlesInOrder m :=
  orderStep reach step free order inputs.sound inputs.choice inputs.values inputs.covered inputs.positions
    inputs.sites inputs.localRows inputs.tails inputs.names past now

/-- What an instance says of a machine and of a history that ends there. -/
structure Parts (P : Type) (σ : StateSetting) where
  code : SrcCode σ
  derive : State σ → Obligation → Bool
  /-- The effect row and the number of a running activation. -/
  row : StrandId → Nat → List RowEntry
  act : StrandId → Nat → ActId
  alive : StrandId → Nat → ArrivalAt σ → String → Prop
  /-- The arrival at a symbolic point of a running activation, named by its
  strand and its depth, with the condition on its valuation. -/
  stands : Machine P → List (Machine P) → StrandId → Nat → SPt → ArrivalAt σ → (SValuation → Prop) → Prop
  /-- The incoming node, the frames' targets and which objects live. -/
  frames : Machine P → List (Machine P) → Prop
  /-- The arguments' paths and ranges, and the row's own entries. -/
  separate : Machine P → List (Machine P) → Prop
  /-- What describes the arrival beside the states: the object states and the
  incoming description. It says nothing of the row that leaves the machine. -/
  incoming : Machine P → List (Machine P) → Prop
  /-- The truth of the answers the row there asks for. -/
  answers : Machine P → List (Machine P) → Prop
  /-- What the row that leaves the machine does, its calls and its launches. -/
  outgoing : Machine P → List (Machine P) → Prop

variable {σ : StateSetting} (D : Parts P σ)

/-- Each arrival of a running activation is described by a path of edges and
covered at one valuation, which types what the plain facts there measure. -/
def Parts.Arrived (m : Machine P) (xs : List (Machine P)) : Prop :=
  ∀ s d p a prior, D.stands m xs s d p a prior → ∃ inside t v,
    StatePath D.code D.derive (D.row s d) (D.act s d) (D.alive s d a) inside p a prior ∧
      StateProof.ArrivalRecord D.code D.derive (D.row s d) (D.alive s d a) inside p a prior t v

/-- The invariant, in the order in which it is proved. -/
structure Joint (m : Machine P) (xs : List (Machine P)) : Prop where
  frames : D.frames m xs
  counted : HandlesCountedIn m
  free : ¬ Race m.trace
  order : HandlesInOrder m
  separate : D.separate m xs
  incoming : D.incoming m xs
  arrived : D.Arrived m xs
  answers : D.answers m xs
  outgoing : D.outgoing m xs

/-- The invariant at every strictly earlier machine, on every history that ends
there. -/
abbrev Past (c : C) (env : Env) (m : Machine P) : Prop := Before c env (Histories c env (Joint D)) m

/-- The local premises, each with what is known where it is used. -/
structure JointSteps (c : C) (env : Env) : Prop where
  frames : ∀ m xs, Execution c env (m :: xs) → NoneTaken m → Past D c env m → D.frames m xs
  counted : ∀ m xs, Execution c env (m :: xs) → NoneTaken m → Past D c env m → D.frames m xs → HandlesCountedIn m
  race : ∀ m u src xs, Execution c env (m :: u :: xs) → stepAt c env u src = some m → NoneTaken m →
    Past D c env m → D.frames m (u :: xs) → HandlesCountedIn m →
    ∃ (Q : Type) (J : Judges Q) (V : Views Q) (den : Denotes Q), RaceInputs c env J V den m
  separate : ∀ m xs, Execution c env (m :: xs) → NoneTaken m → Past D c env m → D.frames m xs →
    HandlesCountedIn m → ¬ Race m.trace → HandlesInOrder m → D.separate m xs
  incoming : ∀ m xs, Execution c env (m :: xs) → NoneTaken m → Past D c env m → D.frames m xs →
    HandlesCountedIn m → ¬ Race m.trace → HandlesInOrder m → D.separate m xs → D.incoming m xs
  /-- The edges to each arrival at the machine. The path to a strictly earlier
  arrival of the activation is in `Past`, so only the edges since are new. -/
  path : ∀ m xs, Execution c env (m :: xs) → NoneTaken m → Past D c env m → D.frames m xs →
    HandlesCountedIn m → ¬ Race m.trace → HandlesInOrder m → D.separate m xs → D.incoming m xs →
    ∀ s d p a prior, D.stands m xs s d p a prior →
      ∃ inside, StatePath D.code D.derive (D.row s d) (D.act s d) (D.alive s d a) inside p a prior
  answers : ∀ m xs, Execution c env (m :: xs) → NoneTaken m → Past D c env m → D.frames m xs →
    HandlesCountedIn m → ¬ Race m.trace → HandlesInOrder m → D.separate m xs → D.incoming m xs →
    D.Arrived m xs → D.answers m xs
  outgoing : ∀ m xs, Execution c env (m :: xs) → NoneTaken m → Past D c env m → D.frames m xs →
    HandlesCountedIn m → ¬ Race m.trace → HandlesInOrder m → D.separate m xs → D.incoming m xs →
    D.Arrived m xs → D.answers m xs → D.outgoing m xs

variable {D} {c : C} {env : Env}

/-- **The joint induction.** In an execution that overlapped no member up to a
machine, the machine and the history that ends there have the invariant. The
machine may be the one about to launch the first member that overlaps. -/
theorem joint (steps : JointSteps D c env) (rules : CodeRules D.code D.derive) {m : Machine P}
    {xs : List (Machine P)} (ex : Execution c env (m :: xs)) (none : NoneTaken m) : Joint D m xs := by
  refine prefixes (Joint D) (fun m xs ex none past => ?_) ex none
  have frames := steps.frames m xs ex none past
  have counted := steps.counted m xs ex none past frames
  have race : ¬ Race m.trace ∧ HandlesInOrder m := by
    cases xs with
    | nil =>
      have eq : m = Machine.start c := ex
      rw [eq]
      exact ⟨start_raceFree c, handlesInOrder_start c⟩
    | cons u xs =>
      obtain ⟨⟨src, step⟩, run⟩ : (∃ src, stepAt c env u src = some m) ∧ Execution c env (u :: xs) := id ex
      have reach := execution_reaches run _ u (fromStart_last u xs)
      have old := past u m src reach step (.refl _) xs run
      obtain ⟨_, _, _, _, inputs⟩ := steps.race m u src xs ex step none past frames counted
      exact inputs.step reach step old.free old.order (past.project fun _ _ _ h => h.counted) counted
  obtain ⟨free, order⟩ := race
  have separate := steps.separate m xs ex none past frames counted free order
  have incoming := steps.incoming m xs ex none past frames counted free order separate
  have arrived : D.Arrived m xs := by
    intro s d p a prior here
    obtain ⟨inside, path⟩ := steps.path m xs ex none past frames counted free order separate incoming s d p a prior here
    obtain ⟨t, v, record⟩ := path.record rules
    exact ⟨inside, t, v, path, record⟩
  have answers := steps.answers m xs ex none past frames counted free order separate incoming arrived
  exact ⟨frames, counted, free, order, separate, incoming, arrived, answers,
    steps.outgoing m xs ex none past frames counted free order separate incoming arrived answers⟩

/-- The coverage the invariant gives, with the measures typed at the same
valuation. -/
theorem Joint.covered {m : Machine P} {xs : List (Machine P)} (h : Joint D m xs) {s : StrandId} {d : Nat}
    {p : SPt} {a : ArrivalAt σ} {prior : SValuation → Prop} (here : D.stands m xs s d p a prior) :
    ∃ t v, stateAt D.code D.derive p = some t ∧ prior v ∧ CoversUnder σ t a v ∧ MeasuresTyped σ t v := by
  obtain ⟨_, t, v, _, record⟩ := h.arrived s d p a prior here
  exact ⟨t, v, record.lookup, record.measured.input, record.measured.covered, record.measured.typed⟩

end Kernel.JointInduction
