import Whitefoot.OwnProofs.MemberMachines

/-!
# Scheduled effects at a boundary

Orders name the origin of the top frame. Reading a member with the
starter's activation keeps the member's origin, so the same strand has
the turn for each effect, including a host production.
-/

namespace Kernel.InOrder

variable {C P Ty : Type} [PointReading P] (clock : Numbering) (n : NodeMap P Ty)

local notation "projected" => project clock n
local notation "mapped" => strand Point.own (stack n) clock.number

theorem strand_origin (st : Strand P) : (mapped st).origin = st.origin := by
  simp only [Strand.origin, strand]
  cases st.frames with
  | nil => rfl
  | cons f rest =>
    rw [show stack n (f :: rest) = push n f (stack n rest) from rfl]
    cases stack n rest with
    | nil => rfl
    | cons g gs => rw [push]; split <;> rfl

theorem project_origin (m : Machine P) (s : StrandId) :
    (projected m).originOf s = m.originOf s := by
  unfold Machine.originOf project
  rw [lookup]
  cases m.strand? s with
  | none => rfl
  | some st => exact strand_origin clock n st

theorem project_set (m : Machine P) (st : Strand P) :
    projected (m.setStrand st) = (projected m).setStrand (mapped st) := by
  have eq : (mapped) ∘ (fun x : Strand P => if x.id == st.id then st else x) =
      (fun x : Strand (Point P) => if x.id == (mapped st).id then mapped st else x) ∘ (mapped) := by
    funext x
    change mapped (if x.id == st.id then st else x) =
      if x.id == st.id then mapped st else mapped x
    split <;> rfl
  simp only [Machine.setStrand, project, machine, List.map_map, eq]

theorem project_turn (env : Env) (m : Machine P) (s : StrandId) (k : Nat) (e : Effect) :
    inTurn (environment clock env) (projected m) s k e = inTurn env m s k e := by
  cases e <;> simp only [inTurn, project_origin] <;> rfl

theorem project_turns (env : Env) (m : Machine P) (s : StrandId) (es : List Effect) :
    stepInTurn (environment clock env) (projected m) s es = stepInTurn env m s es := by
  simp only [stepInTurn, project_turn] <;> rfl

theorem project_commit (m : Machine P) (es : List Effect) :
    projected (commit m es) = commit (projected m) es := rfl

theorem project_hostMay (env : Env) (m : Machine P) :
    (projected m).hostMay (environment clock env) = m.hostMay env := by
  unfold Machine.hostMay
  rw [exhausted_project]
  rfl

theorem project_terminate [Code C P] (c : C) (env : Env) (m : Machine P) :
    stepAt (Program.mk c) (environment clock env) (projected m) .terminate =
      (stepAt c env m .terminate).map (projected) := by
  rw [stepAt, stepAt, project_hostMay]
  split
  · unfold terminateStep
    cases h : env.inputs.termination with
    | none =>
      rw [show (environment clock env).inputs.termination = none from h]
      rfl
    | some pair =>
      rw [show (environment clock env).inputs.termination = some pair from h]
      rcases pair with ⟨k, status⟩
      by_cases le : k ≤ m.hostDone
      · simp only [show (projected m).hostDone = m.hostDone from rfl, if_pos le]
        rfl
      · simp only [show (projected m).hostDone = m.hostDone from rfl, if_neg le]
        rfl
  · rfl

end Kernel.InOrder
