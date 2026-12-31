import Fixtures.EventReadCases
import Fixtures.OwnershipAtomicRealizes
import Fixtures.LoweringWalks
import Fixtures.OwnershipCases
import Whitefoot.FirstCaseRealizes

/-!
# `EventReadsTyped` at reads of two programs

The conditions of `EventReadsTyped` and its conclusion hold
together (`RowRead`, `GuardRead`) at reads that runs reach:

- the read of the `u64` upper endpoint by the header of the first concurrent
  case's counted loop;
- the read of the handle that case's `main` begins its atomic statement on,
  which `EventReads.handle_read` says gives a handle;
- the two reads of the guard of that case's atomic statement, of the binding
  and of the state;
- in `taken`, the read of a `u64` subscript after the same event has consumed
  another operand: the store is no longer the one the event began with, and
  the fit of the consumed binding no longer holds there.
-/

namespace Probe.EventReads

open Kernel Kernel.ReadsTyped

/-! ## The first concurrent case -/

/-- The first case's run with every order open. -/
def firstRun : Realized SourceCodeK SourcePt String := firstCaseRun ({} : Env).unordered

theorem first_named : programPlacesNamed firstCaseCells firstCaseNoFacts firstCaseBodies = true := by decide +kernel

/-- The header reads the loop's binder, then its upper endpoint. -/
theorem header_reads_endpoint :
    ∃ m, Reaches firstCaseCode ({} : Env).unordered (Machine.start firstCaseCode) m ∧
      ∃ d : RowSite SourcePt String, d.entry = m.store ∧ (d.fn, d.j) = (0, 2) ∧ RowRead d (.value "u64") false := by
  have found : anyWithin firstCaseCode ({} : Env).unordered
      (rowReadAt firstRun (0, 2) [] 1 4 (.value "u64") false) 8 (Machine.start firstCaseCode) = true := by
    decide +kernel
  obtain ⟨m, reach, test⟩ := anyWithin_reaches found
  exact ⟨m, reach, row_read (R := firstRun) (SeqRun.reached_of_premises (R := firstRun.run)
    (Realized.run_premises (firstCase_memberFree _) (firstCase_premises _ m reach))) first_named test⟩

/-- `main` begins its atomic statement on the handle its binding `cell`
holds. -/
theorem begin_reads_handle :
    ∃ m, Reaches firstCaseCode ({} : Env).unordered (Machine.start firstCaseCode) m ∧
      ∃ d : RowSite SourcePt String, d.entry = m.store ∧ (d.fn, d.j) = (0, 5) ∧ RowRead d (.value "Shared<u64>") false := by
  have found : anyWithin firstCaseCode ({} : Env).unordered
      (rowReadAt firstRun (0, 5) [] 0 4 (.value "Shared<u64>") false) 16 (Machine.start firstCaseCode) = true := by
    decide +kernel
  obtain ⟨m, reach, test⟩ := anyWithin_reaches found
  exact ⟨m, reach, row_read (R := firstRun) (SeqRun.reached_of_premises (R := firstRun.run)
    (Realized.run_premises (firstCase_memberFree _) (firstCase_premises _ m reach)))
    first_named test⟩

/-- The guard reads the statement's binding, then the state. -/
theorem guard_reads_state :
    ∃ m, Reaches firstCaseCode ({} : Env).unordered (Machine.start firstCaseCode) m ∧
      (∃ d : RowSite SourcePt String, d.entry = m.store ∧ (d.fn, d.j) = (1, 0) ∧ GuardRead d .ref) ∧
      ∃ d : RowSite SourcePt String, d.entry = m.store ∧ (d.fn, d.j) = (1, 0) ∧ GuardRead d (.value "u64") := by
  have found : anyWithin firstCaseCode ({} : Env).unordered
      (fun m => guardReadAt firstRun (1, 0) [0] 0 .ref m && guardReadAt firstRun (1, 0) [0] 1 (.value "u64") m) 16
      (Machine.start firstCaseCode) = true := by
    decide +kernel
  obtain ⟨m, reach, test⟩ := anyWithin_reaches found
  obtain ⟨binding, state⟩ := Bool.and_eq_true_iff.mp test
  have reached := SeqRun.reached_of_premises (R := firstRun.run) (Realized.run_premises (firstCase_memberFree _) (firstCase_premises _ m reach))
  exact ⟨m, reach, guard_read reached first_named binding,
    guard_read reached first_named state⟩

/-! ## A read after a consumption in the same event -/

section
open OwnFixture

/-- `let c = Outer { inner: move a, count: s[i] }`: node 3 consumes `a`, then
reads the subscript `i` and the element. -/
def takenBody : Body T where
  locals := [("a", "Inner", .own), ("i", "u64", .own), ("s", "Array<u64>", .own), ("c", "Outer", .own)]
  syms := [(1, "i")]
  nodes := [
    nd [.init "a" (.leaf (lit (strct [u 1])))] [1],
    nd [.init "i" (.leaf (lit (u 1)))] [2],
    nd [.init "s" (.leaf (lit (full [u 1, u 2])))] [3],
    nd [.init "c" (.agg false 0 [mv (B "a"), bare (at_ "s" [.index "Array<u64>" 1])])] [4],
    nd [.scopeExit [["c"], ["s"], ["i"], ["a"]]] [5],
    nd [retStatus 0] []]

def taken : Lowered :=
  { prog := [takenBody], ins := [(0, lit% (analyzeBody cells (fun _ _ => false) takenBody).pass.ins)] }

theorem taken_agree : taken.insAgree = true := by decide +kernel

theorem taken_walk :
    walk taken ({} : Env).unordered (realizedTest taken) (createdAlong taken) typedEnd 12 (createdStart taken)
      (Machine.start taken) = true := by
  decide +kernel

theorem taken_realizes (env : Env) :
    RealizesProgram taken env cells taken.pr taken.prog { node := some } (fun _ _ => Sym.own) := by
  refine realizes_of_walk (by decide +kernel) rfl (.empty rfl (fun _ => rfl) (by decide +kernel) (by decide +kernel))
    (lowering_creationsWalkTheirType taken rfl) cells_lawful
    (by decide +kernel) (insOf_eq taken taken_agree) taken_walk (realizedTest_parts taken) ?_ env
  -- The program asks for no separation, so no answer needs a ground.
  intro m _ _ _ _ _ _ fn j _ p q yes
  change false = true at yes
  cases yes

/-- The run of `taken` with every order open. -/
def takenRun : Realized Lowered Pt T :=
  ⟨taken, ({} : Env).unordered, cells, taken.pr, taken.prog, { node := some }, fun _ _ => Sym.own⟩

theorem taken_reached {m : Machine Pt} (reach : Reaches taken ({} : Env).unordered (Machine.start taken) m) :
    takenRun.run.Reached m :=
  SeqRun.reached_of_premises (R := takenRun.run) (Realized.run_premises
    (Realized.memberFree_of_walk (R := takenRun) taken_walk (fun x h => (realizedTest_parts taken x h).1)
      fun _ _ _ _ _ _ => rfl) <|
    (runPremises_of_walk taken_realizes (insOf_eq taken taken_agree) taken_walk (realizedTest_parts taken)
      (realizedTest_live taken) typedEnd_ok typedEnd_raceFree (fun _ _ _ => rfl) (by decide +kernel)
      (realizedTest_frozen taken) (realizedTest_words taken) _ m reach))

/-- The event has consumed `a` when it reads the subscript. -/
theorem subscript_after_consumption :
    ∃ m, Reaches taken ({} : Env).unordered (Machine.start taken) m ∧
      ∃ d : RowSite Pt T, d.entry = m.store ∧ (d.fn, d.j) = (0, 3) ∧ RowRead d (.value "u64") true := by
  have found : anyWithin taken ({} : Env).unordered (rowReadAt takenRun (0, 3) [] 1 8 (.value "u64") true) 8
      (Machine.start taken) = true := by
    decide +kernel
  obtain ⟨m, reach, test⟩ := anyWithin_reaches found
  exact ⟨m, reach, row_read (R := takenRun) (taken_reached reach) (by decide +kernel) test⟩

end

end Probe.EventReads
