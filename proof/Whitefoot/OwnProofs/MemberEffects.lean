module

public import Whitefoot.OwnProofs.MemberMachines

/-!
# Scheduled effects at a boundary

Orders name the origin of the top frame. Reading a member with the
starter's activation keeps the member's origin, so the same strand has
the turn for each effect, including a host production.
-/

@[expose] public section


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
    | cons g gs =>
      rw [push]
      by_cases h : (f.act != f.readAct && f.readAct == g.act && f.dests.isEmpty && f.children.isEmpty) = true
      · rw [ite_eq_left h]; rfl
      · rw [ite_eq_right h]; rfl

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
      · simp only [show (projected m).hostDone = m.hostDone from rfl, ite_eq_left le]
        rfl
      · simp only [show (projected m).hostDone = m.hostDone from rfl, ite_eq_right le]
        rfl
  · rfl

theorem project_emit (m : Machine P) (s : StrandId) (events : List EvKind) :
    (projected m).emit s events = projected (m.emit s events) := by
  unfold Machine.emit
  rw [show (projected m).record = m.record from rfl]
  split
  · simp only [project_origin]
    rfl
  · rfl

theorem project_write (m : Machine P) (s : StrandId) (holding : List ObjId) (p : Place) (v : Held) :
    lifecycleWrite (projected m) s holding p v =
      (lifecycleWrite m s holding p v).map (projected) := by
  simp only [lifecycleWrite, show (projected m).store = m.store from rfl]
  cases (Access.mk .write p false false []).defined m.store holding <;> cases m.store.put p (some v) <;> try rfl
  rename_i store
  exact congrArg (Except.ok (ε := String)) (project_emit clock n { m with store } s
    (EvKind.ofWrite { kind := .write, place := p } p v))

theorem project_pairs (m : Machine P) (s : StrandId) (holding : List ObjId)
    (writes : List (Place × Held)) :
    writePairs (projected m) s holding writes = (writePairs m s holding writes).map (projected) := by
  induction writes generalizing m with
  | nil => rfl
  | cons h rest ih =>
    obtain ⟨p, v⟩ := h
    rw [writePairs, writePairs, project_write]
    cases lifecycleWrite m s holding p v with
    | error => rfl
    | ok u => exact ih u

theorem project_produce (m : Machine P) (s : StrandId) (holding : List ObjId) (k : Nat)
    (v : Held) (writes : List (Place × Held)) :
    produce (projected m) s holding k v writes =
      (produce m s holding k v writes).map (projected) := by
  unfold produce
  rw [project_emit, project_pairs]
  cases writePairs (m.emit s [.hostProduce k v (writes.map Prod.snd)]) s holding writes <;> rfl

theorem project_produceStep (env : Env) (m : Machine P) (s : StrandId) :
    produceStep (environment clock env) (projected m) s =
      (produceStep env m s).map (projected) := by
  have look : (projected m).strand? s = (m.strand? s).map (mapped) := lookup _ _ _ _ _
  unfold produceStep
  rw [look]
  cases m.strand? s with
  | none => rfl
  | some st =>
    have md : (mapped st).mode = mode Point.own st.mode := rfl
    cases h : st.mode with
    | run | joining | atomic => simp only [Option.map_some, Option.map_none, md, h, mode]
    | host k dest writes next produced =>
      cases produced with
      | some => simp only [Option.map_some, Option.map_none, md, h, mode]
      | none =>
        simp only [Option.map_some, md, h, mode, project_turns, strand_origin,
          show (mapped st).completed = st.completed from rfl,
          show (mapped st).writes = st.writes from rfl,
          show (mapped st).reached = st.reached from rfl,
          show (environment clock env).inputs = env.inputs from rfl, project_produce]
        split
        · cases produce m s st.writes k (env.inputs.hostOutcome st.origin k)
            ((writes.map st.reached).zip (env.inputs.hostWrites st.origin k)) with
          | error => rfl
          | ok u =>
            simp only [Except.map, Option.map_some, project_commit, project_set]
            rfl
        · rfl

theorem project_host [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId) :
    stepAt (Program.mk c) (environment clock env) (projected m) (.host s) =
      (stepAt c env m (.host s)).map (projected) := by
  rw [stepAt, stepAt, project_hostMay]
  split
  · exact project_produceStep clock n env m s
  · rfl

end Kernel.InOrder
