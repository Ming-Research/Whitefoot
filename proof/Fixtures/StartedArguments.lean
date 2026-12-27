import Fixtures.RowActsInstances

/-!
# What a started call was given, as long as its start is in reach

`Reader.StartedHold` says that the names of a started call's arguments stand
for the values the function was given, at each arrival in the reach of the
start (`Reader.InReach`). The programs here are run, and at each arrival of
`main` the check reads the names of every start it passed, under the valuation
of the arrival.

- An argument whose binding is assigned before the join: its name is another
  name of the value the binding had.
- A start in one arm of an `if` in a loop, whose second round takes the other
  arm. After the `if` the names stand for the values of the round, which no
  start of this round was given. So the statement speaks of a start only until
  the activation leaves its block.
- A start in each round of a loop. In the second round the names stand for what
  the second start was given, and the first start is out of reach.

`CallsTake.starts` says that a start gives its function what those names stand
for once the acts that evaluate them are taken. It speaks of each start, and of
one whose result no binding takes it is all that does: `Reader.StartRow` and
`Reader.StartGives` speak of the others alone.

The statement is of every valuation a run admits; the check takes one, that of
the arrival, under which the state covers it (`DeclaredPlaces.problems`).
-/

namespace StartedArguments

open Kernel Fixture DeclaredPlaces

/-- What is seen of a call `main` started before an arrival: whether the
arrival is in the start's reach, and whether each argument's name stands for
the value the call was given. -/
structure Found where
  inReach : Bool
  kept : Bool
  deriving BEq, Repr

/-- Where `main` executes a row next. -/
def ready (m : Machine SourcePt) : Option (Frame SourcePt) := (readyOf m).lookup []

/-- The values the row of `main` at a machine gives a call whose result a
binding takes. -/
def given (code : SourceCode) (k : FactsCarry) (g : Frame SourcePt) : Option (List (String × Held)) :=
  match k.prev.strand? [] with
  | none => none
  | some strand =>
    match execRow strand.reach (Code.rowAt code g.point g.act) k.prev.store [] with
    | .ok _ _ (.start _ args (some _) _ _) => some args
    | _ => none

/-- Whether the names of a call's arguments have the values `args`, as
`Reader.ArgumentsKept` asks under one valuation. -/
def argumentsKept {σ : StateSetting} (st : State σ) (v : SValuation) (values : List (String × String))
    (args : List (String × Held)) : Bool :=
  !values.isEmpty && values.all fun (y, x) => (args.any (·.1 == y)) && args.all fun (z, h) =>
    z != y || sameHeld (contentIn (evalAll σ v st) (st.canon x)) (some h)

theorem argumentsKept_sound {σ : StateSetting} {st : State σ} {v : SValuation} {values : List (String × String)}
    {args : List (String × Held)} (h : argumentsKept st v values args = true) :
    ∀ y x w, (y, x) ∈ values → (y, w) ∈ args → contentIn (evalAll σ v st) (st.canon x) = some w := by
  intro y x w hx hw
  unfold argumentsKept at h
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 (y, x) hx
  have same := List.all_eq_true.mp (Bool.and_eq_true_iff.mp one).2 (y, w) hw
  simp only [bne_self_eq_false, Bool.false_or] at same
  exact sameHeld_eq same

/-- The arrivals of `main` along its run, each with what is seen of the starts
before it, the first one first. `change` changes the values given. -/
def arrivals (text : String) (change : Held → Held := id) : List ((SPos × Nat) × List Found) :=
  (treeOf text).toList.flatMap fun tree =>
    let σ := sourceStateSettingOf (typeDeclsOf tree)
    let code : SourceCode := { source := readSource tree, params := DeclaredPlaces.params }
    let F : FactsSpec σ :=
      { src := readSource tree, sym := symOf tree, derives := srcDerives, hist := fun _ => ()
        referent := referentBinding }
    let ks := RowActsInstances.Destructuring.carried code F
    -- One machine for each row `main` executes: the one it steps from.
    let rows : List (FactsCarry × Frame SourcePt) := (ks.zip ks.tail).filterMap fun (k, k') => do
      let f ← ready k.prev
      guard ((k.prev.strand? []).map (·.steps) != (k'.prev.strand? []).map (·.steps))
      return (k, f)
    let starts := rows.zipIdx.filterMap fun ((k, g), i) => (given code k g).map (·, g, i)
    rows.zipIdx.map fun ((k, f), j) =>
      let a := arrivalRead σ F.hist F.referent (some k.records) [] f k.prev
      let v := witnessValuation F.src a f.act f.point ((k.wits.lookup f.act).getD { last := f.point })
      ((f.point.pos, f.point.phase), starts.filterMap fun (args, g, i) => do
        guard (i < j && g.act == f.act)
        let (_, _, info) ← F.sym.starts.find? (·.1 == SPt.of g.point)
        let st ← stateAt F.sym F.derives (SPt.of f.point)
        return {
          inReach := ((rows.drop (i + 1)).take (j - i)).all fun (_, h) =>
            h.act != g.act || Reader.startReach (SPt.of g.point) (SPt.of h.point)
          kept := argumentsKept st v info.values (args.map fun (y, h) => (y, change h)) })

/-- What is seen at each arrival at a point. -/
def seenAt (text : String) (pos : SPos) (phase : Nat) (change : Held → Held := id) : List (List Found) :=
  ((arrivals text change).filter (·.1 == (pos, phase))).map (·.2)

/-- `Reader.StartedHold` at every arrival, with `reach` in place of its
condition on the start's reach. -/
def startedHold (text : String) (reach : Bool → Bool := id) : Bool :=
  (arrivals text).all fun (_, starts) => starts.all fun s => !reach s.inReach || s.kept

/-- Whether the name of each argument of the start at a statement is, at a
point, another name of an older value. -/
def aliased (text : String) (start pos : SPos) (phase : Nat) : Bool :=
  (treeOf text).any fun tree =>
    let c := symOf tree
    (c.starts.find? (·.1 == { fn := "main", pos := start })).any fun (_, _, info) =>
      (stateAt c srcDerives { fn := "main", pos, phase }).any fun st =>
        !info.values.isEmpty && info.values.all fun (_, x) => st.canon x != x && st.has (st.canon x)

/-- A program whose `main` starts calls of `keep`. -/
def program (body : List String) : String :=
  "fn keep(x: u8) -> out: u8 pure waits contract {\n  ensures out == x;\n} {\n  return x;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure waits {\n" ++ "".intercalate (body.map (· ++ "\n")) ++
  "  return std::process::exit_status(code: 0_u8);\n}\n"

/-- Fails the build with what was found, where it is not what is expected. -/
def expect {α : Type} [BEq α] [Repr α] (what : String) (got want : α) : IO Unit :=
  unless got == want do throw (IO.userError s!"{what}: found {repr got}")

def other (_ : Held) : Held := .owned (.int 8 false 9)

/-! ## An argument assigned before the join -/

def assigned : String := program ["  let seed = 7_u8;", "  let a = spawn keep(x: seed);", "  set seed = 0_u8;",
  "  let t = a;"]

#eval expect "the run of `assigned`" (problems "assigned" assigned) []
#guard aliased assigned [1] [1] 5
-- At the join the name has the value given, not the one `seed` has by then.
#eval expect "the join" (seenAt assigned [1] 5) [[{ inReach := true, kept := true }]]
#guard startedHold assigned
-- Another value given is refused.
#eval expect "the join, another value given" (seenAt assigned [1] 5 other) [[{ inReach := true, kept := false }]]

/-! ## A start in one arm -/

def armed : String := program ["  let seed = 7_u8;", "  for (i in 0_u64..2_u64) {", "    if i == 0_u64 {",
  "      let a = spawn keep(x: seed);", "      let t = a;", "    }", "    set seed = 1_u8;", "  }"]

#eval expect "the run of `armed`" (problems "armed" armed) []
#eval expect "the join in the arm" (seenAt armed [1, 0, 0, 0, 0] 5) [[{ inReach := true, kept := true }]]
-- After the `if` the start is out of reach in both rounds. In the second the
-- name stands for what `seed` has in that round.
#eval expect "after the `if`" (seenAt armed [1, 0, 1] 0)
  [[{ inReach := false, kept := true }], [{ inReach := false, kept := false }]]
#guard startedHold armed
-- Without the condition on the reach the statement is false of this run.
#guard !startedHold armed (reach := fun _ => true)

/-! ## A start in each round -/

def rounds : String := program ["  let seed = 7_u8;", "  for (i in 0_u64..2_u64) {", "    let a = spawn keep(x: seed);",
  "    set seed = 1_u8;", "    let t = a;", "  }"]

#eval expect "the run of `rounds`" (problems "rounds" rounds) []
-- In the second round the name has the second start's value, and the value the
-- first was given is refused.
#eval expect "the joins of two rounds" (seenAt rounds [1, 0, 0] 5)
  [[{ inReach := true, kept := true }], [{ inReach := false, kept := false }, { inReach := true, kept := true }]]
#guard startedHold rounds
#guard !startedHold rounds (reach := fun _ => true)

/-! ## A start whose result no binding takes -/

/-- Each start of `main` along its run: whether a binding takes its result, and
whether the names of its arguments stand for the values it gives once the acts
before it are taken, as `CallsTake.starts` asks under the valuation of the
arrival. -/
def startsGive (text : String) (change : Held → Held := id) : List (Bool × Bool) :=
  (treeOf text).toList.flatMap fun tree =>
    let σ := sourceStateSettingOf (typeDeclsOf tree)
    let code : SourceCode := { source := readSource tree, params := DeclaredPlaces.params }
    let F : FactsSpec σ :=
      { src := readSource tree, sym := symOf tree, derives := srcDerives, hist := fun _ => ()
        referent := referentBinding }
    let ks := RowActsInstances.Destructuring.carried code F
    (ks.zip ks.tail).filterMap fun (k, k') => do
      let g ← ready k.prev
      let strand ← k.prev.strand? []
      guard (some strand.steps != (k'.prev.strand? []).map (·.steps))
      match execRow strand.reach (Code.rowAt code g.point g.act) k.prev.store [] with
      | .ok _ _ (.start _ args dest _ _) =>
        let a := arrivalRead σ F.hist F.referent (some k.records) [] g k.prev
        let v := witnessValuation F.src a g.act g.point ((k.wits.lookup g.act).getD { last := g.point })
        let (_, before, info) ← F.sym.starts.find? (·.1 == SPt.of g.point)
        let st ← stateAt F.sym F.derives (SPt.of g.point)
        return (dest.isSome, argumentsKept (st.applyAll before) v info.values (args.map fun (y, h) => (y, change h)))
      | _ => none

def discarded : String := program ["  let seed = 7_u8;", "  spawn keep(x: seed);", "  set seed = 0_u8;"]

#eval expect "the run of `discarded`" (problems "discarded" discarded) []
#eval expect "the start" (startsGive discarded) [(false, true)]
-- Another value given is refused.
#eval expect "the start, another value given" (startsGive discarded other) [(false, false)]
-- What is said of a start whose result a binding takes says nothing of it.
#guard (arrivals discarded).all (·.2.isEmpty)
#eval expect "a start whose result is bound" (startsGive assigned) [(true, true)]

end StartedArguments
