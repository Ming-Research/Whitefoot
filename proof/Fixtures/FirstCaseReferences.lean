import Fixtures.EventReads

/-!
# A run whose reference variables hold what they are declared to hold

`referencesKinded` proves `ReferencesKinded` of every program from a check of
its bodies (#1925). Here it is found of the first concurrent case with every
order open without that proof: a kernel walk of every interleaving finds, at
each machine and after each access of each running row, that the references of
`main` and of `wait_until_set` name one place (`plainEverywhere`), and neither
function declares a reference to a run of elements. `ReferenceRuns.lean`
compares the check with it.
-/

set_option Elab.async false

namespace Probe.EventReads

open Kernel Kernel.ReadsTyped

section
variable {C P T : Type} [Code C P] [DecidableEq T]

/-- Whether the reference variables of a strand's innermost frame are plain,
in the machine's store and, where the strand runs a row, after each access of
the row, of which it makes fewer than 16. -/
def strandPlain (R : Realized C P T) (m : Machine P) (st : Strand P) : Bool :=
  match st.frames with
  | [] => true
  | f :: _ =>
    match (R.nodeOf f.point).bind fun e => R.prog[e.1]? with
    | none => true
    | some b =>
      plainRefs b m.store f.act &&
        match st.mode with
        | .run => plainThroughout b f.act st.reach (Code.rowAt R.code f.point f.act) m.store 16
        | _ => true

/-- `strandPlain` of each strand that owes nothing, at a machine that has not
ended. -/
def plainEverywhere (R : Realized C P T) (m : Machine P) : Bool :=
  m.ended.isSome || m.strands.all fun st => !st.pending.isEmpty || strandPlain R m st

/-- A run every machine of which passes the test meets the premise. -/
theorem referencesKinded_of {R : Realized C P T}
    (all : ∀ m, Reaches R.code R.env (Machine.start R.code) m → plainEverywhere R m = true) :
    ReferencesKinded R fun _ _ => none := by
  intro m s st f callers fn j b reach live look none_ frames point body
  have test := all m reach
  unfold plainEverywhere at test
  rw [live] at test
  simp only [Option.isSome_none, Bool.false_or] at test
  have found : m.strands.find? (·.id == s) = some st := look
  have one := List.all_eq_true.mp test st (List.mem_of_find?_eq_some found)
  simp only [none_, List.isEmpty_nil, Bool.not_true, Bool.false_or] at one
  simp only [strandPlain, frames, point, Option.bind_some, body] at one
  obtain ⟨plain, along⟩ := Bool.and_eq_true_iff.mp one
  refine ⟨plainRefs_kinded plain, fun mode _ _ _ _ _ row u acc _ _ _ path _ x _ => ?_⟩
  rw [mode] at along
  exact plain_at along path x

end

/-- Every interleaving of the first case passes the test at each machine. -/
theorem first_plain :
    walk firstCaseCode ({} : Env).unordered (plainEverywhere firstRun) (fun _ _ => ()) (fun _ _ => true)
      firstCaseWalkSteps () (Machine.start firstCaseCode) = true := by
  decide +kernel

/-- `ReferencesKinded` of the first case's run. -/
theorem first_references : ReferencesKinded firstRun fun _ _ => none :=
  referencesKinded_of fun _ reach => walk_reaches first_plain reach

/-- `main`'s reference variable bound to a run of elements. -/
def runBound : Option Store :=
  (Machine.start firstCaseCode).store.put (Place.binding ([], 0) FirstCaseBody.value)
    (some (.range (Place.run ⟨.state ([], 0), []⟩) [] []))

-- The test is no formality: it refuses a run where one place is declared.
#guard runBound.any fun s => !plainRefs FirstCaseBody.main s ([], 0)

end Probe.EventReads
