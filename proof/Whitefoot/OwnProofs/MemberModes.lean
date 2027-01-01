module

public import Whitefoot.OwnProofs.MemberSchedule

/-!
# Resuming a waiting statement

Only ordinary frames can be waiting on a host call or evaluating an
atomic guard. Their continuation still belongs to the same activation.
A member can have such a frame above it in a function it calls.
-/

@[expose] public section


namespace Kernel.InOrder

variable {C P Ty : Type} [PointReading P] (clock : Numbering) (n : NodeMap P Ty)

local notation "mapped" => strand Point.own (stack n) clock.number
local notation "projected" => project clock n

def Continues (st : Strand P) (next : P) : Prop :=
  ∀ f rest, st.frames = f :: rest →
    f.readAct = f.act ∧ ({ f with point := next } : Frame P).readAct = f.act

theorem project_goto (st : Strand P) (next : P) (plain : Continues st next) :
    mapped (st.goto next) = (mapped st).goto (.own next) := by
  cases frames : st.frames with
  | nil => simp only [Strand.goto, strand, frames, show stack n [] = [] from rfl]
  | cons f rest =>
    obtain ⟨here, there⟩ := plain f rest frames
    have old : stack n (f :: rest) = own f :: stack n rest := own_push n _ _ here
    have new : stack n ({ f with point := next } :: rest) =
        own { f with point := next } :: stack n rest :=
      own_push n { f with point := next } _ there
    simp only [Strand.goto, strand, frames, old, new]
    rfl

theorem project_atomic (m : Machine P) (st : Strand P) (o : ObjId) (h : Atomic)
    (seen : List (Held × Nat)) (next : P) (plain : Continues st next) :
    atomicStep (projected m) (mapped st) o h seen (.own next) =
      projectStep clock n (atomicStep m st o h seen next) := by
  have busy : ∀ i, (projected m).strands.any (fun x => x.id != st.id && x.holding.contains i) =
      m.strands.any (fun x => x.id != st.id && x.holding.contains i) := by
    intro i
    change (m.strands.map (mapped)).any _ = _
    rw [List.any_map]
    rfl
  have after := project_goto clock n
    { st with mode := .run, holding := h.held o, readOnly := h.readOnly } next plain
  simp only [atomicStep, show (mapped st).id = st.id from rfl, busy,
    show (projected m).store = m.store from rfl, show (projected m).obj? = m.obj? from rfl, project_emit]
  cases h.words[seen.length]? with
  | some p =>
    dsimp only
    cases p.root <;> cases (Access.mk .read p false false []).defined m.store [] <;>
      cases m.store.get? p <;> try rfl
    simp only [projectStep, project_set]
    rfl
  | none =>
    dsimp only
    split
    · rfl
    cases evalTest (h.held o) (h.test (seen.map (·.1))) m.store [] with
    | error => rfl
    | ok pair =>
      obtain ⟨passed, reads⟩ := pair
      cases passed with
      | true =>
        simp only [projectStep, project_set, after]
        rfl
      | false =>
        dsimp only
        split
        · simp only [projectStep, project_set]
          rfl
        · rfl

open Numbering

variable [Code C P] {c : C} {env : Env} {extra : Extra} {m w : Machine P}
  {s : StrandId} {st : Strand P}

local notation "view" => project (ofExtra extra) n
local notation "readSt" => strand Point.own (stack n) (boundary extra) st

/-- A non-running mode uses exactly one tick. -/
theorem mode_tick (timed : Timed c env extra m (.strand s) w) (found : m.strand? s = some st)
    (empty : st.pending = []) (waits : st.mode ≠ .run) :
    { readSt with steps := (readSt).steps + 1 } =
      strand Point.own (stack n) (ofExtra extra).number { st with steps := st.steps + 1 } := by
  have idEq : st.id = s := by simpa using List.find?_some found
  have size := timed.2 s rfl st found
  have zero : extra s st.steps = 0 := by
    rw [size]
    cases h : st.mode <;> first | exact False.elim (waits h) | simp [extraSteps, empty, h]
  simp only [strand, ofExtra, boundary, idEq, zero, Nat.add_zero]

theorem atomic_at {Q D : Type} [Code D Q] {code : D} {u : Machine Q} {t : Strand Q}
    (live : u.ended = none) (found : u.strand? s = some t) (active : t.completed = false)
    (ready : u.exhausted env = false) (empty : t.pending = [])
    {o h seen next} (md : t.mode = .atomic o h seen next) :
    stepStrand code env u s = atomicStep u { t with steps := t.steps + 1 } o h seen next := by
  simp [stepStrand, live, found, active, ready, empty, md]

def resumeAt {Q : Type} (u : Machine Q) (s : StrandId) (t : Strand Q)
    (k : Nat) (dest : Place) (next : Q) (produced : Option Held) : StrandStep Q :=
  match produced with
  | none => .stop (.waits .host)
  | some v =>
    match lifecycleWrite (u.emit s [.hostResume k]) s t.writes (t.reached dest) v with
    | .ok u' => .next (u'.setStrand (Strand.goto { t with mode := .run } next)) [.host]
    | .error e => .stop (.stuck e)

theorem host_at {Q D : Type} [Code D Q] {code : D} {u : Machine Q} {t : Strand Q}
    (live : u.ended = none) (found : u.strand? s = some t) (active : t.completed = false)
    (ready : u.exhausted env = false) (empty : t.pending = [])
    {k dest writes next produced} (md : t.mode = .host k dest writes next produced) :
    stepStrand code env u s = resumeAt u s { t with steps := t.steps + 1 } k dest next produced := by
  simp [stepStrand, resumeAt, live, found, active, ready, empty, md]
  cases produced <;> first | rfl | split <;> rfl

theorem project_resume (u : Machine P) (t : Strand P) (k : Nat) (dest : Place)
    (next : P) (produced : Option Held) (plain : Continues t next) :
    resumeAt (projected u) s (mapped t) k dest (.own next) produced =
      projectStep clock n (resumeAt u s t k dest next produced) := by
  cases produced with
  | none => rfl
  | some value =>
    have resume := project_goto clock n { t with mode := .run } next plain
    simp only [resumeAt, project_emit, project_write, show (mapped t).writes = t.writes from rfl,
      show (mapped t).reached = t.reached from rfl]
    cases lifecycleWrite (u.emit s [.hostResume k]) s t.writes (t.reached dest) value with
    | error => rfl
    | ok w =>
      simp only [Except.map, projectStep, project_set, resume]
      rfl

theorem atomic_scheduled (timed : Timed c env extra m (.strand s) w)
    (live : m.ended = none) (found : m.strand? s = some st) (active : st.completed = false)
    (ready : m.exhausted env = false) (empty : st.pending = [])
    {o h seen next} (md : st.mode = .atomic o h seen next) (plain : Continues st next) :
    stepAt (Program.mk c) (environment (ofExtra extra) env) (view m)
      (.strand s) = some (view w) := by
  have look : (view m).strand? s = some (readSt) := by
    unfold project
    rw [lookup, found]
    rfl
  have tick := mode_tick n timed found empty (by rw [md]; intro eq; cases eq)
  have step : stepBy c env m s = some w := timed.1
  rw [stepAt, project_scheduled (ofExtra extra) n, step]
  · rfl
  · have mappedMode : (readSt).mode = .atomic o h seen (.own next) := by
      change mode Point.own st.mode = _
      rw [md]; rfl
    rw [atomic_at live found active ready empty md,
      atomic_at (show (view m).ended = none from live) look
        (show (readSt).completed = false from active) ((exhausted_project _ _ _ _).trans ready)
        (show (readSt).pending = [] from empty) mappedMode, tick]
    exact project_atomic (ofExtra extra) n m { st with steps := st.steps + 1 } o h seen next plain

theorem resume_scheduled (timed : Timed c env extra m (.strand s) w)
    (live : m.ended = none) (found : m.strand? s = some st) (active : st.completed = false)
    (ready : m.exhausted env = false) (empty : st.pending = [])
    {k dest writes next produced} (md : st.mode = .host k dest writes next produced)
    (plain : Continues st next) :
    stepAt (Program.mk c) (environment (ofExtra extra) env) (view m)
      (.strand s) = some (view w) := by
  have look : (view m).strand? s = some (readSt) := by
    unfold project
    rw [lookup, found]
    rfl
  have tick := mode_tick n timed found empty (by rw [md]; intro eq; cases eq)
  have step : stepBy c env m s = some w := timed.1
  rw [stepAt, project_scheduled (ofExtra extra) n, step]
  · rfl
  · have mappedMode : (readSt).mode = .host k dest writes (.own next) produced := by
      change mode Point.own st.mode = _
      rw [md]; rfl
    rw [host_at live found active ready empty md,
      host_at (show (view m).ended = none from live) look
        (show (readSt).completed = false from active) ((exhausted_project _ _ _ _).trans ready)
        (show (readSt).pending = [] from empty) mappedMode, tick]
    exact project_resume (ofExtra extra) n m { st with steps := st.steps + 1 } k dest next produced plain

end Kernel.InOrder
