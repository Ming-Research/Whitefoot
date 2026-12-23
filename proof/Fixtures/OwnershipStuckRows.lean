import Fixtures.OwnershipAtomicRealizes
import Whitefoot.SafetyPremises

/-!
# A stuck row realizes any node (#1878)

`stepRealizesAt` accepts every row that is not defined, whatever the row
attempted. So the premises `OwnershipPremises.stops` takes do not exclude a
stop for a reason of chapter 7: `loneReturn`'s one node returns a status and
reads nothing, and code whose row there reads a binding that was never
created (`readsMissing`), or gives chapter 7's reason itself
(`returnsReference`), meets each of them and is stuck at its first step.
-/

namespace OwnStuck

open Kernel OwnFixture

/-- One function whose one node returns a status, with the given row there. -/
def loneReturn (row : Row Pt) : Lowered :=
  { prog := [{ nodes := [nd [retStatus 0] []] }], patch := [((0, 0), fun _ => row)] }

/-- The row reads a binding no node declares. -/
def readsMissing : Lowered :=
  loneReturn (.read (Place.binding ([], 0) "missing") fun _ => .finish (.goto (0, 0)))

/-- The row gives the reason of a returned reference. -/
def returnsReference : Lowered := loneReturn (.outside whyReturnRef)

/-- Every frame's row is stuck. -/
def rowsStuck (L : Lowered) (m : Machine Pt) : Bool :=
  m.strands.all fun st =>
    match st.frames with
    | f :: _ =>
      match execRow st.reach (Code.rowAt L f.point f.act) m.store [] with
      | .stuck _ => true
      | .ok .. => false
    | [] => true

def stuckTest (L : Lowered) (m : Machine Pt) : Bool := realizedTest L m && rowsStuck L m

/-- What the kernel checks of a code: its program's decidable premises, and
that the machine it starts with is the only one, where every row is stuck
and realizes its node. -/
structure Checked (L : Lowered) : Prop where
  static : staticPremises cells L.pr L.prog = true
  rebound : noReboundHolders cells L.pr L.prog = true
  agree : L.insAgree = true
  answers : ∀ fn j q, L.pr fn j q = false
  consts : constantsHeld cells L.prog (Machine.start L : Machine Pt).store = true
  walked : walk L ({} : Env).unordered (stuckTest L) (fun _ _ => ()) raceFreeEnd 2 () (Machine.start L) = true

theorem Checked.no_row {L : Lowered} (h : Checked L) {env : Env} {m : Machine Pt} {s : StrandId}
    {st : Strand Pt} {f : Frame Pt} (run : RunningFrame L env m s st f) {store : Store}
    {evs : List RowEvent} {ctl : Control Pt} :
    execRow st.reach (Code.rowAt L f.point f.act) m.store [] ≠ .ok store evs ctl := by
  intro ok
  obtain ⟨reach, live, found, _, _, rest, frames⟩ := run
  have tests : ∀ x, stuckTest L x = true → envFree L x = true := fun x hx =>
    (realizedTest_parts L x (Bool.and_eq_true_iff.mp hx).1).1
  have here := walk_live_node h.walked tests (reaches_unordered reach) live
  have stuck := (Bool.and_eq_true_iff.mp here).2
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  have one := List.all_eq_true.mp stuck st mem
  simp only [frames, ok] at one
  cases one

theorem Checked.realizes {L : Lowered} (h : Checked L) (env : Env) :
    RealizesProgram L env cells L.pr L.prog (fun p => some p) (fun _ _ => Sym.own) := by
  refine realizes_of_walk (types := fun _ => L.prog.creationTypes) (node := stuckTest L) h.static rfl
    ?_ cells_lawful ?_ h.rebound (insOf_eq L h.agree) h.walked ?_ ?_ ?_ env
  · intro env m s st f store evs k w v d n run ok
    exact absurd ok (h.no_row run)
  · rintro env m o t ⟨before, next, s, st, f, store, es, k, w, v, d, n, fn, j, b, node, x, src, run, ok, _⟩
    exact absurd ok (h.no_row run)
  · intro x hx
    exact realizedTest_parts L x (Bool.and_eq_true_iff.mp hx).1
  · intro x hx
    exact realizedTest_live L x (Bool.and_eq_true_iff.mp hx).1
  · intro m _ _ _ _ _ _ fn j _ p q yes
    rw [h.answers] at yes
    cases yes

/-- The reason a strand's step is stuck for, if it is. -/
def stuckWhy : StrandStep Pt → Option String
  | .stop (.stuck why) => some why
  | _ => none

theorem stuck_of_why {r : StrandStep Pt} {why : String} (h : stuckWhy r = some why) :
    r = .stop (.stuck why) := by
  unfold stuckWhy at h
  split at h
  · cases h
    rfl
  · cases h

/-- The premises `OwnershipPremises.stops` takes, but that the execution has
no race, and a stop chapter 7 is to exclude. -/
theorem Checked.stops_false {L : Lowered} (h : Checked L) {why : String}
    (stuck : stuckWhy (stepStrand L ({} : Env) (Machine.start L) []) = some why)
    (owner : stuckOwner why = some .ownership) :
    RealizesProgram L ({} : Env) cells L.pr L.prog (fun p => some p) (fun _ _ => Sym.own) ∧
      ProvesHolds L ({} : Env) cells L.pr (fun p => some p) (fun _ _ => Sym.own) ∧
      constantsHeld cells L.prog (Machine.start L : Machine Pt).store = true ∧
      ¬ StopsExcluded L ({} : Env) .ownership := by
  refine ⟨h.realizes _, ?_, h.consts, fun excluded => ?_⟩
  · intro _ _ _ _ fn j _ _ _ _ q yes
    rw [h.answers] at yes
    cases yes
  · exact excluded _ _ why (.refl _) (stuck_of_why stuck) owner

theorem readsMissing_checked : Checked readsMissing where
  static := by decide +kernel
  rebound := by decide +kernel
  agree := by decide +kernel
  answers := fun _ _ _ => rfl
  consts := by decide +kernel
  walked := by decide +kernel

theorem returnsReference_checked : Checked returnsReference where
  static := by decide +kernel
  rebound := by decide +kernel
  agree := by decide +kernel
  answers := fun _ _ _ => rfl
  consts := by decide +kernel
  walked := by decide +kernel

/-- A read of a binding that was never created. -/
theorem readsMissing_stops :
    RealizesProgram readsMissing ({} : Env) cells readsMissing.pr readsMissing.prog (fun p => some p)
        (fun _ _ => Sym.own) ∧
      ProvesHolds readsMissing ({} : Env) cells readsMissing.pr (fun p => some p) (fun _ _ => Sym.own) ∧
      constantsHeld cells readsMissing.prog (Machine.start readsMissing : Machine Pt).store = true ∧
      ¬ StopsExcluded readsMissing ({} : Env) .ownership :=
  readsMissing_checked.stops_false
    (why := "a read of a place that does not exist, holds no value or does not admit it")
    (by decide +kernel) (by decide +kernel)

/-- A row that gives chapter 7's reason itself. -/
theorem returnsReference_stops :
    RealizesProgram returnsReference ({} : Env) cells returnsReference.pr returnsReference.prog
        (fun p => some p) (fun _ _ => Sym.own) ∧
      ProvesHolds returnsReference ({} : Env) cells returnsReference.pr (fun p => some p) (fun _ _ => Sym.own) ∧
      constantsHeld cells returnsReference.prog (Machine.start returnsReference : Machine Pt).store = true ∧
      ¬ StopsExcluded returnsReference ({} : Env) .ownership :=
  returnsReference_checked.stops_false (why := whyReturnRef) (by decide +kernel) (by decide +kernel)

end OwnStuck
