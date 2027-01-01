module

public import Whitefoot.OwnProofs.MemberStack

/-!
# The machines of the in-order reading

A launch and an empty return can take several steps of the induction.
The numbering recovers each strand's original step count at the boundaries.
At those boundaries the valuation sees the entire original machine, even
if it consults another strand's stack or the record of earlier launches.
-/

@[expose] public section


namespace Kernel.InOrder

variable {C P Q Ty : Type}

/-- The steps of a strand in the execution and their numbers in the
induction. Intermediate numbers need no inverse law. -/
structure Numbering where
  number : StrandId → Nat → Nat
  recover : StrandId → Nat → Nat
  start : ∀ s, number s 0 = 0
  back : ∀ s i, recover s (number s i) = i

def point : Point P → P
  | .own p | .launching p _ | .moving p _ _ | .member p .. | .returning p .. => p

def mode (p : P → Q) : Mode P → Mode Q
  | .run => .run
  | .joining ids cells next => .joining ids cells (p next)
  | .host k dest writes next produced => .host k dest writes (p next) produced
  | .atomic o h seen next => .atomic o h seen (p next)

/-- The waiting caller has a saved stack as well as the running one.
Project both through the same member representation. -/
def guardAttempt (p : P → Q) (frames : List (Frame P) → List (Frame Q))
    (a : GuardAttempt P) : GuardAttempt Q where
  target := a.target
  header := a.header
  entry := p a.entry
  frames := frames a.frames
  receiver := a.receiver
  name := a.name
  origin := a.origin
  base := a.base

def strand (p : P → Q) (frames : List (Frame P) → List (Frame Q)) (steps : StrandId → Nat → Nat)
    (st : Strand P) : Strand Q where
  id := st.id
  frames := frames st.frames
  mode := mode p st.mode
  pending := st.pending
  attempt := st.attempt.map (guardAttempt p frames)
  waitStates := st.waitStates
  waitTurn := st.waitTurn
  holding := st.holding
  readOnly := st.readOnly
  completed := st.completed
  member := st.member
  starter := st.starter
  redirect := st.redirect
  within := st.within
  withinReadOnly := st.withinReadOnly
  resultTo := st.resultTo
  result := st.result
  resultRelease := st.resultRelease
  steps := steps st.id st.steps
  windows := st.windows

def machine (p : P → Q) (frames : List (Frame P) → List (Frame Q)) (steps : StrandId → Nat → Nat)
    (m : Machine P) : Machine Q where
  store := m.store
  objects := m.objects
  strands := m.strands.map (strand p frames steps)
  trace := m.trace
  record := m.record
  ended := m.ended
  endedByHost := m.endedByHost
  shared := m.shared
  hostDone := m.hostDone
  ends := m.ends
  walks := m.walks
  origins := m.origins
  members := m.members
  retiredOverlap := m.retiredOverlap
  retiredTaken := m.retiredTaken
  endedBindings := m.endedBindings
  memberWindows := m.memberWindows
  launches := m.launches.map fun x => (x.1, p x.2)

def recover (clock : Numbering) : Machine (Point P) → Machine P :=
  machine point restore clock.recover

/-- Only the extra steps of the induction may run between boundaries.
At a boundary, the original environment decides exhaustion. -/
def environment (clock : Numbering) (env : Env) : Env :=
  { env with exhaust := fun s k =>
    let i := clock.recover s k
    clock.number s i != k || env.exhaust s i }

theorem exhaust_number (clock : Numbering) (env : Env) (s : StrandId) (i : Nat) :
    (environment clock env).exhaust s (clock.number s i) = env.exhaust s i := by
  simp [environment, clock.back]

theorem strand_reach (p : P → Q) (frames : List (Frame P) → List (Frame Q)) (steps : StrandId → Nat → Nat)
    (st : Strand P) : (strand p frames steps st).reach = st.reach := rfl

theorem lookup (p : P → Q) (frames : List (Frame P) → List (Frame Q)) (steps : StrandId → Nat → Nat)
    (m : Machine P) (s : StrandId) :
    (machine p frames steps m).strand? s = (m.strand? s).map (strand p frames steps) := by
  change (m.strands.map (strand p frames steps)).find? (·.id == s) =
    (m.strands.find? (·.id == s)).map (strand p frames steps)
  induction m.strands with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons, show (strand p frames steps x).id = x.id from rfl]
    split <;> first | rfl | exact ih

section
variable [PointReading P]

def project (clock : Numbering) (n : NodeMap P Ty) : Machine P → Machine (Point P) :=
  machine Point.own (stack n) clock.number

theorem recover_strand (clock : Numbering) (n : NodeMap P Ty) (st : Strand P) :
    strand point restore clock.recover (strand Point.own (stack n) clock.number st) = st := by
  have mode_eq : mode point (mode Point.own st.mode) = st.mode := by cases st.mode <;> rfl
  have saved : (st.attempt.map (guardAttempt Point.own (stack n))).map
      (guardAttempt point restore) = st.attempt := by
    cases st.attempt with
    | none => rfl
    | some a => simp only [Option.map_some, guardAttempt, point, restore_stack]
  simp only [strand, restore_stack, mode_eq, clock.back, saved]

theorem recover_project (clock : Numbering) (n : NodeMap P Ty) (m : Machine P) :
    recover clock (project clock n m) = m := by
  have restored : (strand point restore clock.recover) ∘ (strand Point.own (stack n) clock.number) = id :=
    funext (recover_strand clock n)
  have launches : (fun x : (StrandId × Nat) × Point P => (x.1, point x.2)) ∘
      (fun x : (StrandId × Nat) × P => (x.1, Point.own x.2)) = id := rfl
  simp only [recover, project, machine, List.map_map, restored, launches, List.map_id]

theorem project_start [Code C P] (clock : Numbering) (n : NodeMap P Ty) (c : C) :
    project clock n (Machine.start c) = Machine.start (Program.mk c) := by
  simp only [Machine.start, Machine.startAt, project, machine, List.map_cons, List.map_nil, strand, clock.start] <;> rfl

/-- The machine a strand between two boundaries started from. -/
def startOf (st : Strand (Point P)) : Option (Machine P) :=
  match st.frames with
  | f :: _ => match f.point with
    | .moving _ u _ => some u
    | _ => none
  | [] => none

/-- The machine of the execution whose values a machine of the induction
has. Between two boundaries it is the earlier one. -/
def base (clock : Numbering) (m : Machine (Point P)) : Machine P :=
  (m.strands.findSome? startOf).getD (recover clock m)

/-- Reading an ordinary frame preserves the values assigned to captured
symbols. A represented member uses the corresponding member of the
execution, recovered by `original`. A frame between two boundaries keeps
the values it had at the earlier one. -/
def valuation (clock : Numbering) (v : Machine P → Frame P → Valuation)
    (m : Machine (Point P)) (f : Frame (Point P)) : Valuation :=
  match f.point with
  | .moving _ _ w => w
  | _ => v (base clock m) (original f)

omit [PointReading P] in
theorem valuation_still (clock : Numbering) (v : Machine P → Frame P → Valuation)
    (m : Machine (Point P)) {f : Frame (Point P)} (still : ∀ p u w, f.point ≠ .moving p u w) :
    valuation clock v m f = v (base clock m) (original f) := by
  unfold valuation
  split
  · rename_i p u w eq
    exact (still p u w eq).elim
  · rfl

theorem start_stack (n : NodeMap P Ty) {steps : StrandId → Nat → Nat} (st : Strand P) :
    startOf (strand Point.own (stack n) steps st) = none := by
  unfold startOf
  split
  · rename_i f rest frames
    change stack n st.frames = f :: rest at frames
    split
    · rename_i p u w eq
      exact (stack_still n st.frames f (by rw [frames]; exact List.mem_cons_self) p u w eq).elim
    · rfl
  · rfl

theorem base_project (clock : Numbering) (n : NodeMap P Ty) (m : Machine P) :
    base clock (project clock n m) = m := by
  have none_ : (project clock n m).strands.findSome? startOf = none := by
    rw [List.findSome?_eq_none_iff]
    intro x mem
    obtain ⟨st, _, rfl⟩ := List.mem_map.mp mem
    exact start_stack n st
  unfold base
  rw [none_, recover_project]
  rfl

theorem valuation_project (clock : Numbering) (n : NodeMap P Ty) (v : Machine P → Frame P → Valuation)
    (m : Machine P) {f : Frame (Point P)} (still : ∀ p u w, f.point ≠ .moving p u w) :
    valuation clock v (project clock n m) f = v m (original f) := by
  rw [valuation_still clock v _ still, base_project]

theorem exhausted_project (clock : Numbering) (n : NodeMap P Ty) (env : Env) (m : Machine P) :
    (project clock n m).exhausted (environment clock env) = m.exhausted env := by
  simp only [Machine.exhausted, project, machine, List.any_map, Function.comp_def, strand, exhaust_number]

end

/-- Only points that name an actual state of the program can be idle. -/
def hasNode (R : Realized C P Ty) (p : Point P) : Bool :=
  (nodes R.nodeOf p).any fun (fn, j) => R.prog[fn]?.any fun b => decide (j < b.nodes.length)

def idle (R : Realized C P Ty) : Point P → Bool
  | .returning p a fs => hasNode R (.returning p a fs)
  | .launching p e => hasNode R (.launching p e)
  | .moving p u w => hasNode R (.moving p u w)
  | _ => false

def moving (R : Realized C P Ty) : Point P → Bool
  | .launching p e => hasNode R (.launching p e)
  | .moving p u w => hasNode R (.moving p u w)
  | _ => false

/-- A run of the induction over the steps of a single execution. The
order and the numbering, like the steps, are chosen for that execution. -/
def run (R : Realized C P Ty) (clock : Numbering) (order : ActOrder)
    (goes : Machine (Point P) → StepSource → Machine (Point P) → Prop) :
    SeqRun (Program C) (Point P) Ty where
  code := ⟨R.code⟩
  env := environment clock R.env
  tc := R.tc
  pr := R.pr
  prog := R.prog
  nodeOf := nodes R.nodeOf
  val := valuation clock R.val
  order := order
  idle := idle R
  moving := moving R
  Goes := goes

theorem idles [Code C P] (R : Realized C P Ty) (clock : Numbering) (order : ActOrder)
    (goes : Machine (Point P) → StepSource → Machine (Point P) → Prop) :
    (run R clock order goes).Idles := by
  constructor
  · intro p a
    change idle R p = true → _
    cases p <;> intro h <;> first | rfl | cases h
  · intro p h
    have exists_ : hasNode R p = true := by
      change idle R p = true at h
      cases p <;> first | exact h | cases h
    unfold hasNode at exists_
    obtain ⟨⟨fn, j⟩, node, body⟩ := (Option.any_eq_true _ _).mp exists_
    obtain ⟨b, found, lt⟩ := (Option.any_eq_true _ _).mp body
    exact ⟨fn, j, b, node, found, of_decide_eq_true lt⟩
  · rfl
  · intro p
    change moving R p = true → idle R p = true
    cases p <;> intro h <;> first | exact h | cases h

end Kernel.InOrder
