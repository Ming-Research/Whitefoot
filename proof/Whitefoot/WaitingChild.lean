module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.FirstCase

/-!
# The tests a walk runs for a context that waits at its guard

`WaitingChildKept` and `WaitingChildMet` (`FirstCase.lean`) say of one
program that the root context's steps keep a started context waiting at its
atomic statement, and that its write of the state makes that guard true. The
tests here decide, at one machine, what a walk of every interleaving, or a
check of the distinct machines level by level, tests at each machine
(`childKeptAt`) and what one schedule checks at the
step it reaches (`metAt`), each through its test of one step
(`childKeptStep`, `metStep`), which the fixtures also run on steps changed to
fail it. `WaitingChildKept.lean` turns them into the statements: the started
context's record by `FrameRecords`, its bindings by `FrameWrites` with the
footprint test `inFootprintB`, which the walk decides for each binding either
store holds.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine, for part L14's programs.
-/

@[expose] public section


namespace Kernel

variable {C P : Type}

/-- Whether the step from `m` to `m'` leaves every binding of an activation of
the frames `fs` that either machine holds out of its footprint
(`inFootprintB`). -/
def bindingsApart (m m' : Machine P) (fs : List (Frame P)) : Bool :=
  (m.store.roots ++ m'.store.roots).all fun (r, _) =>
    match r with
    | .binding act name => !(fs.any (·.act == act)) || !inFootprintB m m' ⟨.binding act name, []⟩
    | _ => true

/-- Whether events write or consume a place under the state of `o`. -/
def writesStateB (es : List Event) (o : ObjId) : Bool :=
  es.any fun e =>
    match e.kind with
    | .access a => a.writes && a.place.root == .state o
    | _ => false

/-- The test of one step of the root context from `m` to `m'` while the
started context, with frames `fs`, waits at its atomic statement on `o`: the
step leaves the bindings of those frames' activations out of its footprint,
and where it writes the state of `o` the guard goes from false to true. -/
def childKeptStep (m m' : Machine P) (fs : List (Frame P)) (o : ObjId) : Bool :=
  bindingsApart m m' fs &&
    (!writesStateB (stepEvents m m') o ||
      (guardValue m [0] == some false && guardValue m' [0] == some true))

/-- The test of the step a schedule reaches: the started context has `k`
frames, and the root context's step from `m` to `m'` writes the state of `o`
and makes the guard true from false. -/
def metStep (m m' : Machine P) (fs : List (Frame P)) (o : ObjId) (k : Nat) : Bool :=
  fs.length == k && writesStateB (stepEvents m m') o &&
    guardValue m [0] == some false && guardValue m' [0] == some true

/-- The test at one machine of a walk: where the started context `[0]` waits
at its atomic statement on `o` and the root context `[]` steps, under the
empty environment with every order open, the step leaves the bindings of the
started context's frames out of its footprint, and where it writes the state
of `o` the guard goes from false to true. -/
def childKeptAt [Code C P] (c : C) (m : Machine P) : Bool :=
  match m.strand? [0] with
  | some ch =>
    match ch.mode with
    | .atomic o _ _ _ =>
      match stepBy c ({} : Env).unordered m [] with
      | some m' => childKeptStep m m' ch.frames o
      | none => true
    | _ => true
  | none => true

/-- The test at the machine a schedule reaches: the started context `[0]`,
with `k` frames, waits at its atomic statement on `o`, and the root context's
step under `env` writes the state of `o` and makes the guard true from
false. -/
def metAt [Code C P] (c : C) (env : Env) (k : Nat) (m : Machine P) : Bool :=
  match m.strand? [0] with
  | some ch =>
    match ch.mode with
    | .atomic o _ _ _ =>
      match stepBy c env m [] with
      | some m' => metStep m m' ch.frames o k
      | none => false
    | _ => false
  | none => false

theorem writesStateB_iff {es : List Event} {o : ObjId} :
    writesStateB es o = true ↔
      ∃ e ∈ es, ∃ a, e.kind = .access a ∧ a.writes = true ∧ a.place.root = .state o := by
  unfold writesStateB
  rw [List.any_eq_true]
  apply exists_congr
  intro e
  apply and_congr_right
  intro _
  cases e.kind <;> simp

end Kernel
