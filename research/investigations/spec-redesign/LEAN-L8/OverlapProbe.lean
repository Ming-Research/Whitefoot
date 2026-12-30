import Fixtures.AppendBirth
import Whitefoot.Walk
import Whitefoot.OwnProofs.RowPart
import Whitefoot.SafetyProof.MemberEntry
import Whitefoot.ConcurrencyProof.JoinReplay
import Whitefoot.ConcurrencyProof.ReplayEntry
import Whitefoot.ConcurrencyProof.ReplayAccess
import Whitefoot.ConcurrencyProof.ReplayAdvance
import Whitefoot.ConcurrencyProof.ReplayRelease
import Whitefoot.ConcurrencyProof.ReplayStorage
import Whitefoot.ConcurrencyProof.JoinInputs
import Whitefoot.ConcurrencyProof.JoinChildSources
import Whitefoot.ConcurrencyProof.JoinChildLocal
import Whitefoot.ConcurrencyProof.JoinLaunchInputs
import Whitefoot.ConcurrencyProof.JoinSiblingsApart
import Whitefoot.ConcurrencyProof.JoinObjects
import Whitefoot.ConcurrencyProof.ObjectRoots
import Whitefoot.ConcurrencyProof.JoinObjectInputs
import Whitefoot.ConcurrencyProof.JoinFrozen
import Whitefoot.ConcurrencyProof.JoinWords
import Whitefoot.ConcurrencyProof.JoinOrder
import Whitefoot.ConcurrencyProof.JoinStart
import Whitefoot.ConcurrencyProof.JoinPaths
import Whitefoot.ConcurrencyProof.JoinSegments
import Whitefoot.ConcurrencyProof.JoinStorage
import Whitefoot.ConcurrencyProof.MemberJoin
import Whitefoot.ConcurrencyProof.JoinAvailable
import Whitefoot.ConcurrencyProof.JoinReduce
import Whitefoot.ConcurrencyProof.MemberRowRun

namespace OverlapProbe
open Kernel

-- Apply the join implications to their actual leaves.
theorem replay : MemberJoinReplay :=
  memberJoinReplay_of memberReplayEntry memberReplayAccess memberReplayControl
    memberReplayCleanup memberReplayStorage

theorem inputs : MemberJoinInputs :=
  memberJoinInputs_of memberChildSources memberChildLocal memberJoinLaunchInputs memberJoinSiblingsApart

theorem objects : MemberJoinObjects :=
  memberJoinObjects_of objectRootSteps absentRootsEmpty joinChildrenFresh joinObjectInputsHold
    joinFrozenAgree joinWordsAgree

theorem ordered : MemberJoinOrder :=
  memberJoinOrder_of memberJoinStart memberJoinPaths inputs objects memberJoinSegments
    memberJoinStorage memberChildSources

theorem joins : MemberJoinTransfers :=
  memberJoinTransfers_of memberJoinLaunch memberJoinAvailable memberJoinReduce replay ordered

theorem taken : TakenMemberStepsDefined := MemberEntry.actual joins

-- Host termination can preclude an input even with no exhaustion.
-- This checks the quantifiers on the machine, with no source reader.
namespace Boundary
open Probe
open Probe.MemberEntryCase (go go_ok)

def program : Script := ⟨[
  [fun _ => .finish (.overlap [((1, 0), []), ((1, 0), [])] [] (0, 1)),
   fun _ => .finish (.ret [statusOwned 0])],
  [fun a => .finish (.host "k" [] false (v a "h") [] (1, 1)),
   fun a => .finish (.input (v a "x") (1, 2)),
   fun _ => .finish (.ret [])]
]⟩

def env : Env :=
  { overlap := fun _ _ => true
    inputs := { termination := some (0, .owned (statusOwned 0))
                inputValue := fun _ _ => .ref (v ([], 0) "unused") } }

def start := Machine.start program
def launched := go program env [] start
def later := go program env.solo [0] launched
def key : MemberKey := ⟨[], 0, 0, true⟩

theorem birth : MemberStart program env launched [0] key launched :=
  ⟨start, [], .refl _, go_ok (by decide +kernel), .refl _, by decide +kernel, by decide +kernel, rfl⟩

def beforeInput (m : Machine Pt) : Bool :=
  m.strands.all fun t => t.frames.all fun f => f.point != (1, 1)

theorem actual {m : Machine Pt} (reach : Reaches program env start m) : beforeInput m = true := by
  have h : walk program env beforeInput (fun u _ => u) (fun _ _ => true) 4 () start = true := by
    decide +kernel
  exact walk_reaches h reach

theorem alone : StepsAlone program env.solo [0] (fun _ => True) launched later :=
  .step _ later _ trivial (go_ok (by decide +kernel)) (.refl _)

theorem turn :
    launched.exhausted env = false ∧
    (stepBy program env launched [0]).isSome = false ∧
    (stepBy program { env with inputs := { env.inputs with termination := none } }
      launched [0]).isSome = true := by decide +kernel

theorem missing : ¬ Reaches program env start later := by
  intro reach
  exact Bool.noConfusion ((show beforeInput later = false by decide +kernel).symm.trans (actual reach))

theorem notSoloRow : ¬ SoloRow program env later [0] := by
  intro h
  let f : Frame Pt := { point := (1, 1), act := ([0], 0), origin := [0] }
  let st : Strand Pt := { id := [0], member := true, frames := [f], steps := 1 }
  have row := h st f [] later.store [] (.input (v f.act "x") (1, 2)) rfl rfl rfl rfl rfl
  have invalid : false = true := row.2.1.1
  contradiction

theorem insufficient {Q : Type} (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (proved : J.obligations ((V [] 0).member 0) = .proved) :
    ¬ ObligationsSound program J V den env launched :=
  fun h => notSoloRow (h [0] key launched birth proved later alone).2.1

end Boundary

-- An attempted row need not have a result or a committed event.
open MemberEdits (Edited)
open MemberRowRun (definedSame readSame)
open ReplayRows (defined_exists)

section
variable {P : Type} {r : StrandReach} {row next : Row P} {s t u : Store}
  {x : Access} {added : List RowEvent}

theorem advance (a : RowAdvance r row s x added next t)
    (agree : StorePut.Agrees u s x.place) :
    ∃ w, RowAdvance r row u x added next w ∧ Edited u s w t := by
  cases a with
  | read ha hd hg =>
    exact ⟨_, .read ha ((definedSame agree.1).trans hd) ((readSame agree.1).trans hg), .refl _ _⟩
  | consume ha hd hg hp =>
    have d := (definedSame (hs := r.writeHolding) agree.1).trans hd
    obtain ⟨w, put⟩ := agree.putDefined (defined_exists hd) hp
    exact ⟨w, .consume ha d ((readSame agree.1).trans hg) put,
      .put put hp (defined_exists d) (defined_exists hd)⟩
  | write ha hd hp =>
    have d := (definedSame (hs := r.writeHolding) agree.1).trans hd
    obtain ⟨w, put⟩ := agree.putDefined (defined_exists hd) hp
    exact ⟨w, .write ha d put, .put put hp (defined_exists d) (defined_exists hd)⟩
  | @claim p update k _ _ old value _ ha hd hg hu hp =>
    have d := (definedSame (hs := r.writeHolding) agree.1).trans hd
    have g := (readSame agree.1).trans hg
    cases value with
    | none =>
      change some s = some t at hp
      cases hp
      exact ⟨u, .claim ha d g hu rfl, .refl _ _⟩
    | some v =>
      change s.put x.place (some v) = some t at hp
      obtain ⟨w, put⟩ := agree.putDefined (defined_exists hd) hp
      exact ⟨w, .claim ha d g hu put, .put put hp (defined_exists d) (defined_exists hd)⟩

theorem prefixMatch {first : Row P} {acc : List RowEvent}
    (matchAt : ∀ a b es z more n b', RowPrefix r first s a b es →
      RowAdvance r a b z more n b' → StorePut.Agrees u s z.place)
    (path : RowPrefix r first s row t acc) :
    ∃ w, RowPrefix r first u row w acc ∧ Edited u s w t := by
  induction path with
  | entry => exact ⟨u, .entry, .refl _ _⟩
  | step prev one ih =>
    obtain ⟨_, pre, edits⟩ := ih
    obtain ⟨w, moved, edit⟩ := advance one (edits.entry _ (matchAt _ _ _ _ _ _ _ prev one))
    exact ⟨w, .step pre moved, edits.trans edit⟩

theorem atCut {first : Row P} {acc : List RowEvent} (path : RowPrefix r first s row t acc) :
    execRow r first s [] = execRow r row t acc := by
  induction path with
  | entry => rfl
  | step _ one ih => exact ih.trans (one.runs _)

theorem transfer {first : Row P} {acc : List RowEvent} {why : String}
    (matchAt : ∀ a b es z more n b', RowPrefix r first s a b es →
      RowAdvance r a b z more n b' → StorePut.Agrees u s z.place)
    (path : RowPrefix r first s (.outside why) t acc) :
    execRow r first u [] = .stuck why := by
  obtain ⟨_, moved, _⟩ := prefixMatch matchAt path
  exact (atCut moved).trans rfl

end

-- Compare the original and a neighbouring binding with the same contents.
namespace Targets
open Probe
def x := v ([], 0) "x"
def y := v ([], 0) "y"
def store : Store :=
  { acts := [([], 0)], roots := [(x.root, .owned (u8 7)), (y.root, .owned (u8 7))] }
def why := "a run whose lower endpoint is past its upper one"
def readAt (p : Place) : Row Pt := .read p fun _ => .outside why
def event (p : Place) : RowEvent := .access { kind := .read, place := p } none

theorem hit : RowPrefix {} (readAt x) store (.outside why) store [event x] :=
  .step (a := { kind := .read, place := x }) (added := [event x]) .entry
    (.read (p := x) (k := fun _ => .outside why) (v := .owned (u8 7)) rfl rfl rfl)

theorem sameFailure :
    execRow {} (readAt x) store [] = .stuck why ∧
    execRow {} (readAt y) store [] = .stuck why ∧
    stuckOwner why = some .operations := ⟨rfl, rfl, by decide +kernel⟩

def checked : Row Pt → Store → List RowEvent → Bool
  | .outside _, _, es => decide (RowEvent.accesses es = [{ kind := .read, place := x }])
  | _, _, _ => true

theorem needsAccess {es : List RowEvent}
    (path : RowPrefix {} (readAt x) store (.outside why) store es) :
    checked (.outside why) store es = true :=
  Row.attempts_here (path.attemptsAll (check := checked) rfl)

theorem controls :
    ¬ RowPrefix {} (readAt x) store (.outside why) store [] ∧
    ¬ RowPrefix {} (readAt x) store (.outside why) store [event y] :=
  ⟨fun h => Bool.noConfusion (needsAccess h), fun h => Bool.noConfusion (needsAccess h)⟩
end Targets

#print axioms taken
#print axioms Boundary.missing
#print axioms Boundary.turn
#print axioms Boundary.insufficient
#print axioms transfer
#print axioms Targets.controls
end OverlapProbe
