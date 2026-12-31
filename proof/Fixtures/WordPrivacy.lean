import Whitefoot.ConcurrencyProof.WordPrivacy
import Fixtures.WordCalls

/-! # The premises of the word calls on concrete types and runs [PAR-1, SHARE-3] -/

namespace WordPrivacy

open Kernel Kernel.WordOrigins Kernel.RootChanges Kernel.HandleTypes

/-- A struct whose one field is a shared handle, the handle, the cell that is
the shared object's state, and a scalar. -/
inductive Ty where
  | parcel | shared | cell | scalar
  deriving DecidableEq

def cells : TypeCells Ty where
  copy := fun _ => false
  dropStatus := fun _ => .unavailable
  fields := fun | .parcel => [.shared] | _ => []
  variants := fun _ => []
  elem := fun _ => none
  window := fun _ => false
  subscript := fun _ => siteCells.subscript "u64"
  rangeKind := fun _ => none
  pageSize := fun _ => 0
  segmentExtent := fun _ _ _ => none
  segmented := fun _ => false
  handle := fun | .shared | .cell => true | _ => false
  primitive := fun | .scalar => true | _ => false
  scalar := fun _ v => v.isInt 64 false
  releaseAction := fun _ => false
  word := .scalar
  size := fun _ => none
  noValue := fun _ => false
  object := fun | .shared => some (.shared, .cell) | .cell => some (.word, .scalar) | _ => none

def follow : BNode → List BNode
  | .callable 0 => [.type 0]
  | .callable 1 => [.type 3]
  | .type 0 => [.type 1]
  | .type 1 => [.type 2]
  | _ => []

def judges : Judges Probe.Path' :=
  { Probe.Concurrency.pathJudges with
    nodes := [.callable 0, .callable 1, .type 0, .type 1], next := follow, oneWord := fun t => t == 2 }

def number : Ty → Nat
  | .parcel => 0 | .shared => 1 | .cell => 2 | .scalar => 3

theorem carries : CarriesWord cells .parcel :=
  ⟨.cell, .scalar, .state (.step rfl (show Ty.shared ∈ [Ty.shared] from .head _) (.refl _)) rfl (by decide) (.part (.refl _)), rfl⟩

theorem scalar_carries : ¬ CarriesWord cells .scalar := by
  rintro ⟨u, s, path, object⟩
  cases path with
  | part path =>
    cases path with
    | refl => cases object
    | step _ mem _ => exact absurd mem List.not_mem_nil
  | state path holds _ _ =>
    cases path with
    | refl => cases holds
    | step _ mem _ => exact absurd mem List.not_mem_nil

theorem nodes : TypeNodes cells judges (fun t i => i = number t) := by
  constructor
  · intro x y mem
    change y ∈ follow x at mem
    unfold follow at mem
    split at mem
    · exact .head _
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
    · exact .tail _ (.tail _ (.tail _ (.head _)))
    · cases mem
  · rintro t i v rfl _ mem
    cases t with
    | parcel =>
      change v ∈ [Ty.shared] at mem
      cases mem with
      | head => exact ⟨1, rfl, .head _⟩
      | tail _ mem => cases mem
    | shared => exact absurd mem (List.not_mem_nil (a := v))
    | cell => exact absurd mem (List.not_mem_nil (a := v))
    | scalar => exact absurd mem (List.not_mem_nil (a := v))
  · rintro t i k s rfl object ne
    cases t with
    | shared =>
      cases object
      exact ⟨2, rfl, .head _⟩
    | cell =>
      cases object
      exact absurd rfl ne
    | parcel => cases object
    | scalar => cases object
  · rintro t i s rfl object
    cases t with
    | cell => rfl
    | parcel => cases object
    | shared => cases object
    | scalar => cases object

/-- A call that returns the struct reaches the cell in the state of the
shared object behind its field. -/
theorem parcel_reaches : judges.reachesWord [.callable 0] = true :=
  nodes.reaches carries 0 rfl ⟨.callable 0, .head _, .inr (.single (.head _))⟩

#guard judges.reachesWord [.callable 0]
#guard !judges.reachesWord [.callable 1]

/-- A graph that stops at the handle type, as a walk of the owned parts
does, is no `TypeNodes`. -/
example {J : Judges Probe.Path'} {node : Ty → Nat → Prop} {i : Nat} (at_ : node .shared i)
    (stops : J.next (.type i) = []) : ¬ TypeNodes cells J node := by
  intro nodes
  obtain ⟨_, _, edge⟩ := nodes.state .shared i .shared .cell at_ rfl (by decide)
  rw [stops] at edge
  cases edge

/-- On a run whose check fails, as those of `WordCalls.publication` and
`WordCalls.checkEscape`, some member lets a handle out that no declared
boundary of its calls leads to. -/
example {C P Q T : Type} [Code C P] {c : C} {env : Env} {last m : Machine P} {tc : TypeCells T}
    {rootTy : Machine P → Root → Option T} {track : Machine P → CreationList T → Prop}
    {initial : CreationList T} {J : Judges Q} {V : Views Q} {node : T → Nat → Prop}
    (history : History c env last tc rootTy) (regions : Regions c env J V last tc rootTy)
    (R : Registry c env last tc rootTy track initial) (nodes : TypeNodes tc J node)
    (rows : WaitingRowsIn c V env last) (path : PassesThrough c env last m)
    (untold : wordCallsIn J V m = false) : ¬ MembersExport c env last tc track J V node := by
  intro exports
  exact Bool.false_ne_true (untold.symm.trans (wordCalls history regions R nodes rows exports path))

end WordPrivacy
