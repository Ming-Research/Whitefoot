module

public import Whitefoot.CallStatements
public import Whitefoot.ConcurrencyProof.FrameReach
public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.ConcurrencyProof.ReplayEffects
public import Whitefoot.ConcurrencyProof.StepCounts
public import Whitefoot.SafetyMachine

/-! # The shape of an execution's external history (HOST-2)

While an execution runs, its history reads as the calls started, the
outcomes produced and the resumes taken so far. A call's number is below its
origin's count of host calls, so the next call is new; a strand waiting for
an outcome has started the call and no outcome is produced for it; a strand
that holds one has the outcome produced and has not resumed; and two strands
at host calls of one origin and number are one (`Live`). A step that makes no
host event leaves the counts of host calls and brings no strand to a host
call (`Calm`), and each of the others adds the one or two events its case
names.
-/

@[expose] public section


namespace Kernel
namespace HostHistory

open StepCounts

variable {P : Type} {m n u : Machine P} {s y : StrandId} {es : List Effect}

theorem emit_ended (m : Machine P) (y : StrandId) (ks : List EvKind) : (m.emit y ks).ended = m.ended := by
  unfold Machine.emit
  split <;> rfl

/-! ## Steps that make no host event -/

/-- A strand stopped at a host call. -/
def Waits : Mode P → Prop
  | .host _ _ _ _ _ => True
  | _ => False

/-- From `m` to `n` no origin makes a host call and each strand stopped at
one was there. -/
structure Calm (m n : Machine P) : Prop where
  calls : ∀ o, (n.counts o).hostCalls = (m.counts o).hostCalls
  waits : ∀ z ∈ n.strands, Waits z.mode → ∃ z' ∈ m.strands, z'.id = z.id ∧ z'.mode = z.mode ∧ z'.origin = z.origin

namespace Calm

theorem refl (m : Machine P) : Calm m m := ⟨fun _ => rfl, fun z hz _ => ⟨z, hz, rfl, rfl, rfl⟩⟩

theorem same (h : Calm m n) (strands : u.strands = n.strands)
    (counts : ∀ o, (u.counts o).hostCalls = (n.counts o).hostCalls) : Calm m u :=
  ⟨fun o => (counts o).trans (h.calls o), fun z hz => h.waits z (strands ▸ hz)⟩

theorem set (h : Calm m n) {st : Strand P} (still : ¬ Waits st.mode) : Calm m (n.setStrand st) := by
  refine ⟨h.calls, fun z hz at_ => ?_⟩
  rcases FrameStep.setStrand_mem hz with rfl | old
  · exact absurd at_ still
  · exact h.waits z old at_

/-- A further strand that is at no host call. -/
theorem append (h : Calm m n) {z : Strand P} (strands : u.strands = n.strands ++ [z]) (still : ¬ Waits z.mode)
    (counts : ∀ o, (u.counts o).hostCalls = (n.counts o).hostCalls) : Calm m u := by
  refine ⟨fun o => (counts o).trans (h.calls o), fun z' hz at_ => ?_⟩
  rw [strands] at hz
  rcases List.mem_append.mp hz with old | new
  · exact h.waits z' old at_
  · rw [List.mem_singleton.mp new] at at_
    exact absurd at_ still

theorem setCounts (h : Calm m n) {o : StrandId} {k : Counts} (kept : k.hostCalls = (m.counts o).hostCalls) :
    Calm m (n.setCounts o k) := by
  refine ⟨fun o' => ?_, h.waits⟩
  by_cases e : o' = o
  · subst e
    rw [StepWalk.counts_setCounts]
    exact kept
  · rw [StepWalk.counts_setCounts_other _ _ e]
    exact h.calls o'

theorem store (h : Calm m n) (t : Store) : Calm m { n with store := t } := h.same rfl fun _ => rfl

theorem noteLaunch (h : Calm m n) (o : StrandId) (site : Nat) (pt : P) : Calm m (n.noteLaunch o site pt) :=
  h.same rfl fun _ => rfl

theorem emit (h : Calm m n) (y : StrandId) (ks : List EvKind) : Calm m (n.emit y ks) :=
  h.same (Machine.emit_strands _ _ _) fun _ => by rw [StepWalk.counts_emit]

theorem setObj (h : Calm m n) (o : ObjId) (ob : Obj) : Calm m (n.setObj o ob) := h.same rfl fun _ => rfl

theorem drop (h : Calm m n) (act : ActId) : Calm m (n.dropActivation act) := h.same rfl fun _ => rfl

theorem drops (h : Calm m n) (acts : List ActId) : Calm m (n.dropActivations acts) := h.same rfl fun _ => rfl

theorem lastReturn (h : Calm m n) (y : StrandId) (act : ActId) : Calm m (n.lastReturn y act) :=
  h.same (Machine.lastReturn_strands _ _ _) fun _ => by rw [ReplayEffects.lastReturn_counts]

theorem write (h : Calm m n) {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite n y hs p v = .ok u) : Calm m u :=
  h.same (lifecycleWrite_strands ok) fun _ => by rw [StepWalk.lifecycleWrite_counts ok]

theorem writes (h : Calm m n) {hs : List ObjId} {ps : List (Place × Held)}
    (ok : writePairs n y hs ps = .ok u) : Calm m u :=
  h.same (writePairs_strands ok) fun o => by rw [(ReplayEffects.writePairs_moves ok).2 o]

theorem create (h : Calm m n) {hs : List ObjId} {i : ObjId} {k : ObjKind} {w : Owned → List ObjId} {v : Owned}
    {p : Place} (ok : Kernel.create n y hs i k w v p = .ok u) : Calm m u :=
  h.same (create_strands ok) fun _ => by rw [StepWalk.create_counts ok]

theorem share (h : Calm m n) {hs : List ObjId} {i : ObjId} {p : Place}
    (ok : Kernel.share n y hs i p = .ok u) : Calm m u :=
  h.same (OwnStep.share_strands ok) fun o => by rw [(ReplayEffects.share_moves ok).2 o]

theorem begin (h : Calm m n) {i : ObjId} (ok : beginStatement n y i = .ok u) : Calm m u := by
  simp only [beginStatement] at ok
  split at ok
  · split at ok
    · cases ok
      exact (h.setObj _ _).emit _ _
    · cases ok
  · cases ok

theorem begins (h : Calm m n) {os : List ObjId} (ok : beginStatements n y os = .ok u) : Calm m u :=
  beginStatements_keeps (R := fun u => Calm m u) (fun _ kept one => kept.begin one) h ok

theorem ofOrigins (h : Calm m n) (strands : u.strands = n.strands) (origins : u.origins = n.origins) : Calm m u :=
  h.same strands fun _ => by unfold Machine.counts; rw [origins]

theorem endOne (h : Calm m n) {i : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endHandle n y i r = .ok (u, ps)) : Calm m u :=
  h.ofOrigins (endHandle_strands ok) (ReplaySteps.endHandleMoves ok).1

theorem complete {is : List ObjId} : ∀ {n : Machine P} {ps : List Pending}, Calm m n →
    completeStatement n y is = .ok (u, ps) → Calm m u := by
  induction is with
  | nil =>
    intro n ps h ok
    simp only [completeStatement] at ok
    cases ok
    exact h
  | cons i is ih =>
    intro n ps h ok
    rw [completeStatement] at ok
    split at ok
    · cases ok
    · rename_i first
      split at ok
      · cases ok
      · rename_i rest
        cases ok
        exact ih ((h.emit _ _).endOne first) rest

theorem close (h : Calm m n) {hs : List ObjId} {a d : Place} {ps : List Pending}
    (ok : Kernel.close n y hs a d = .ok (u, ps)) : Calm m u := by
  simp only [Kernel.close] at ok
  split at ok
  · exact ((h.store _).emit _ _).endOne ok
  · cases ok
  · cases ok

theorem reduceOne (h : Calm m n) {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (ok : reduceCell n y r acts cl = .ok u) : Calm m u := by
  simp only [reduceCell] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | exact Calm.write (h.emit _ _) ok
    | (cases ok; exact h.emit _ _)

theorem reduceAll {r : StrandReach} {acts : List ActId} {cells : List Cell} {n : Machine P} {i : Nat}
    (h : Calm m n) (ok : reduceCells n y r acts i cells = .ok u) : Calm m u :=
  reduceCells_keeps (R := Calm m) ok (fun _ _ => h.emit _ _) (fun _ _ _ _ g first => g.reduceOne first)

theorem results {r : StrandReach} {ids : List StrandId} : ∀ {n : Machine P}, Calm m n →
    joinResults n y r ids = .ok u → Calm m u := by
  induction ids with
  | nil =>
    intro n h ok
    simp only [joinResults] at ok
    cases ok
    exact h
  | cons i is ih =>
    intro n h ok
    simp only [joinResults] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | exact ih h ok
      | (rename_i hw; exact ih (h.write hw) ok)

theorem launch {o : StrandId} {site : Nat} {cells : List Cell} {r : StrandReach}
    {entries : List (P × List (String × Held))} : ∀ {n : Machine P} {i : Nat}, Calm m n →
      Calm m (startMembers n y o site cells r i entries).1 := by
  induction entries with
  | nil => exact fun h => h
  | cons e rest ih =>
    intro n i h
    obtain ⟨pt, args⟩ := e
    rw [startMembers_cons]
    apply ih
    have added : ∃ z : Strand P, (startNext n y o site cells r i pt args).strands = n.strands ++ [z] ∧
        z.mode = .run := by
      unfold startNext
      rw [Machine.emit_strands]
      exact ⟨_, rfl, rfl⟩
    obtain ⟨z, strands, mode⟩ := added
    refine h.append strands (by rw [mode]; exact id) fun o' => ?_
    rw [FrameReach.startNext_counts]
    split
    · rename_i e
      rw [e]
    · rfl

theorem inOrder {o : StrandId} {site : Nat} {entries : List (P × List (String × Held))} : ∀ {n : Machine P} {i : Nat},
    Calm m n → Calm m (inOrderMembers n o site i entries).1 := by
  induction entries with
  | nil => exact fun h => h
  | cons e rest ih =>
    intro n i h
    obtain ⟨pt, args⟩ := e
    rw [inOrderMembers_cons]
    apply ih
    refine h.same rfl fun o' => ?_
    rw [FrameReach.inOrderNext_counts]
    split
    · rename_i e
      rw [e]
    · rfl

end Calm

/-- An event of a strand's step that is a host event is one the effects of
the step name. -/
theorem hostNamed {e : Event} (h : e.host = true) : Effect.host ∈ effectsOf e.kind ∨ Effect.inner ∈ effectsOf e.kind := by
  obtain ⟨_, k, _, _⟩ := e
  cases k <;> simp_all [Event.host, effectsOf]

/-- Steps that take no host effect add no host event. -/
theorem silent (t : Tally y m n es) (no : Effect.host ∉ es) : ∃ new : List Event,
    n.trace.toList = m.trace.toList ++ new ∧ new.filter Event.host = [] := by
  obtain ⟨new, tr, f, _⟩ := t.events
  refine ⟨new, tr, List.filter_eq_nil_iff.mpr fun e he h => ?_⟩
  rcases hostNamed h with h | h
  · exact no (f ▸ List.mem_flatMap.mpr ⟨e, he, h⟩)
  · exact t.own (f ▸ List.mem_flatMap.mpr ⟨e, he, h⟩)

theorem history_same (t : Tally y m n es) (no : Effect.host ∉ es) : history n.trace = history m.trace := by
  obtain ⟨new, tr, none⟩ := silent t no
  unfold history
  rw [tr, List.filter_append, none, List.append_nil]

theorem history_emit (record : m.record = true) (y : StrandId) (ks : List EvKind) :
    history (m.emit y ks).trace = history m.trace ++ (FrameStep.emitted m y ks).filter Event.host := by
  unfold history
  rw [FrameStep.emit_eq m y ks record]
  show (m.trace ++ (FrameStep.emitted m y ks).toArray).toList.filter Event.host = _
  rw [FrameStep.trace_toList_append, List.filter_append]

/-- A control that is no host call and no end event makes no host call, or
it is the root context's return, whose one event is the end. -/
theorem quietControl {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)} (run : st.mode = .run)
    {ctl : Control P} {accs : List Access} {eff : List Effect}
    (ok : applyControl env m st f callers ctl accs eff = .next n es)
    (noCall : ∀ fn args w d ws p, ctl ≠ .host fn args w d ws p)
    (noEnd : ∀ fn args v d, ctl ≠ .endExecution fn args v d) :
    (Calm m n ∧ (Effect.host ∉ eff → Effect.host ∉ es)) ∨
      ∃ v, n = ({ m with ended := some v } : Machine P).emit st.id [.ended] := by
  have h : Calm m m := .refl m
  have still : ¬ Waits st.mode := by rw [run]; exact id
  cases ctl <;> simp only [applyControl] at ok
  case goto =>
    cases ok
    exact .inl ⟨h.set still, id⟩
  case call =>
    cases ok
    exact .inl ⟨Calm.set (Calm.setCounts ((h.store _).emit _ _) (by exact rfl)) still, id⟩
  case ret results =>
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | (rename_i hw
         cases ok
         exact .inl ⟨(h.write hw).set still, id⟩)
      | (cases ok
         exact .inl ⟨(h.lastReturn _ _).set still, id⟩)
      | (rename_i hw
         cases ok
         exact .inl ⟨(((h.emit _ _).drop _).writes hw).set still, id⟩)
      | (cases ok
         exact .inr ⟨_, rfl⟩)
  case tail =>
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · cases ok
        exact .inl ⟨Calm.set (Calm.setCounts ((h.store _).emit _ _) (by exact rfl)) still, id⟩
  case start entry args dest next walk =>
    cases ok
    refine .inl ⟨Calm.set (Calm.emit (Calm.setCounts ?_ (by exact rfl)) _ _) still, id⟩
    exact Calm.append h (by exact rfl) (by exact id) fun _ => rfl
  case join =>
    cases ok
    exact .inl ⟨h.set (by exact id), id⟩
  case joinOne =>
    split at ok
    · cases ok
      exact .inl ⟨h.set (by exact id), id⟩
    · cases ok
  case overlap entries cells next =>
    have g : Calm m (m.setCounts f.origin { m.counts f.origin with sites := (m.counts f.origin).sites + 1 }) :=
      h.setCounts rfl
    split at ok
    · cases ok
      exact .inl ⟨(g.launch.noteLaunch _ _ _).set (by exact id), id⟩
    · cases ok
      exact .inl ⟨((g.inOrder.emit _ _).noteLaunch _ _ _).set still, id⟩
  case create =>
    split at ok
    · rename_i hc
      cases ok
      exact .inl ⟨Calm.set (Calm.setCounts (h.create hc) (by exact rfl)) still, id⟩
    · cases ok
  case share =>
    split at ok
    · rename_i hc
      cases ok
      exact .inl ⟨(h.share hc).set still, id⟩
    · cases ok
  case close handle dest next =>
    split at ok
    · rename_i hc
      cases ok
      refine .inl ⟨(h.close hc).set still, fun no mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact no mem
      · split at mem <;> simp at mem
    · cases ok
  case scopeExit ends rel next =>
    split at ok
    · cases ok
      refine .inl ⟨Calm.set ?_ still, id⟩
      split
      · exact h
      · exact h.emit _ _
    · cases ok
  case atomicBegin =>
    split at ok
    · cases ok
    · split at ok
      · rename_i hc
        cases ok
        exact .inl ⟨(h.begins hc).set (by exact id), id⟩
      · cases ok
  case atomicEnd =>
    split at ok
    · rename_i hc
      cases ok
      refine .inl ⟨(h.complete hc).set still, fun no mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact no mem
      · obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
        cases eq
    · cases ok
  case host => exact absurd rfl (noCall _ _ _ _ _ _)
  case input =>
    split at ok
    · rename_i hw
      cases ok
      exact .inl ⟨Calm.set (Calm.setCounts (h.write hw) (by exact rfl)) still, id⟩
    · cases ok
  case endExecution => exact absurd rfl (noEnd _ _ _ _)

/-- A step a strand owes makes no host call. -/
theorem quietPending {st x : Strand P} {p : Pending} (ok : pendingStep m st p = .next n es) (mem : x ∈ m.strands)
    (id_ : st.id = x.id) (mode : st.mode = x.mode) (frames : st.frames = x.frames) :
    Calm m n ∧ Effect.host ∉ es := by
  have origin : st.origin = x.origin := by unfold Strand.origin; rw [frames, id_]
  have calls : ∀ o, (n.counts o).hostCalls = (m.counts o).hostCalls := fun o => by
    rw [ReplaySteps.pendingCounts ok]
  have back : ∀ {t : Strand P}, n.strands = Strands.setL m.strands t → t.id = x.id → t.mode = x.mode →
      t.origin = x.origin → Calm m n := by
    intro t eq hid hmode horigin
    refine ⟨calls, fun z hz _ => ?_⟩
    rw [eq] at hz
    rcases FrameStep.setStrand_mem (m := m) (st := t) hz with rfl | old
    · exact ⟨x, mem, hid.symm, hmode.symm, horigin.symm⟩
    · exact ⟨z, old, rfl, rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · rcases ReplaySteps.pending_strands ok with ⟨pend, _, _, eq⟩ | ⟨act, _, eq⟩
    · exact back eq id_ mode origin
    · exact back eq id_ mode origin
  · cases p with
    | release q w =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
        split
        · intro mem
          obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
          cases eq
        · exact fun mem => by cases mem
      · cases ok
    | endOfLife i r =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
        exact fun mem => by cases mem
      · cases ok
    | drop act =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
      · cases ok
        exact fun mem => by cases mem

/-- A step at an atomic statement makes no host call. -/
theorem quietAtomic {st : Strand P} {o : ObjId} {header : Atomic} {seen : List (Held × Nat)} {next : P}
    (ok : atomicStep m st o header seen next = .next n es) : Calm m n ∧ Effect.host ∉ es := by
  have h : Calm m m := .refl m
  simp only [atomicStep] at ok
  split at ok
  · split at ok <;> try contradiction
    cases ok
    exact ⟨(h.emit _ _).set (by exact id), by simp⟩
  · split at ok
    · cases ok
    · split at ok
      · cases ok
      · cases ok
        exact ⟨(h.emit _ _).set (by rw [HeldLive.goto_mode]; exact id), by simp⟩
      · split at ok
        · cases ok
          exact ⟨h.set (by exact id), by simp⟩
        · cases ok

/-! ## What the history of a running execution reads as -/

/-- The history of `m`, which has not ended, reads as the calls `C`, the
outcomes `O` and the resumes `D`. -/
structure Live (m : Machine P) (C O D : List (StrandId × Nat)) : Prop where
  reads : ∀ l, wellFormedFrom [] [] [] false (history m.trace ++ l) = wellFormedFrom C O D false l
  used : ∀ o k, (o, k) ∈ C → k < (m.counts o).hostCalls
  made : ∀ x ∈ O, x ∈ C
  taken : ∀ x ∈ D, x ∈ O
  waits : ∀ z ∈ m.strands, ∀ k d ws p, z.mode = .host k d ws p none → (z.origin, k) ∈ C ∧ (z.origin, k) ∉ O
  holds : ∀ z ∈ m.strands, ∀ k d ws p v, z.mode = .host k d ws p (some v) → (z.origin, k) ∈ O ∧ (z.origin, k) ∉ D
  one : ∀ z ∈ m.strands, ∀ z' ∈ m.strands, ∀ k d ws p v d' ws' p' v', z.mode = .host k d ws p v →
    z'.mode = .host k d' ws' p' v' → z.origin = z'.origin → z.id = z'.id

/-- The history is well formed, and while the execution runs it reads as
such lists. -/
def Good (m : Machine P) : Prop :=
  WellFormedHistory (history m.trace) ∧ (m.ended = none → ∃ C O D, Live m C O D)

variable {K : Type} {C O D : List (StrandId × Nat)}

theorem Live.good (h : Live m C O D) : Good m := by
  refine ⟨?_, fun _ => ⟨C, O, D, h⟩⟩
  have all := h.reads []
  rw [List.append_nil] at all
  exact all.trans (by simp [wellFormedFrom])

/-- An end after a history that reads as such lists. -/
theorem Live.over (h : Live m C O D) {l : List Event} (events : history n.trace = history m.trace ++ l)
    (formed : wellFormedFrom C O D false l = true) (ended : n.ended ≠ none) : Good n :=
  ⟨by unfold WellFormedHistory; rw [events, h.reads]; exact formed, fun h => absurd h ended⟩

/-- A step that makes no host call and no host event. -/
theorem Live.calm (h : Live m C O D) (calm : Calm m n) (events : history n.trace = history m.trace) :
    Live n C O D := by
  refine ⟨fun l => by rw [events]; exact h.reads l, fun o k mem => ?_, h.made, h.taken, ?_, ?_, ?_⟩
  · rw [calm.calls]
    exact h.used o k mem
  · intro z hz k d ws p mode
    obtain ⟨z', hz', _, mode', origin⟩ := calm.waits z hz (by rw [mode]; exact trivial)
    rw [← origin]
    exact h.waits z' hz' k d ws p (mode'.trans mode)
  · intro z hz k d ws p v mode
    obtain ⟨z', hz', _, mode', origin⟩ := calm.waits z hz (by rw [mode]; exact trivial)
    rw [← origin]
    exact h.holds z' hz' k d ws p v (mode'.trans mode)
  · intro z hz y hy k d ws p v d' ws' p' v' mz my origin
    obtain ⟨z', hz', idz, mz', oz⟩ := calm.waits z hz (by rw [mz]; exact trivial)
    obtain ⟨y', hy', idy, my', oy⟩ := calm.waits y hy (by rw [my]; exact trivial)
    rw [← idz, ← idy]
    exact h.one z' hz' y' hy' k d ws p v d' ws' p' v' (mz'.trans mz) (my'.trans my) (oz.trans (origin.trans oy.symm))

/-- The strands after one record is set: that record, and the others. -/
theorem set_mem {L : List (Strand P)} {st z : Strand P} (h : z ∈ Strands.setL L st) :
    z = st ∨ (z ∈ L ∧ z.id ≠ st.id) := by
  obtain ⟨w, hw, eq⟩ := List.mem_map.mp h
  split at eq
  · exact .inl eq.symm
  · rename_i ne
    subst eq
    exact .inr ⟨hw, fun e => ne (beq_iff_eq.mpr e)⟩

/-- A new call: its number is the origin's count, which no call has. The
strand of the calling record waits for it, or has completed it. -/
theorem Live.call (h : Live m C O D) {o : StrandId} {e : Event} {st : Strand P}
    (events : history n.trace = history m.trace ++ [e])
    (reads : ∀ l, wellFormedFrom C O D false (e :: l) =
      (!C.contains (o, (m.counts o).hostCalls) && wellFormedFrom ((o, (m.counts o).hostCalls) :: C) O D false l))
    (calls : ∀ o', (n.counts o').hostCalls = if o' = o then (m.counts o).hostCalls + 1 else (m.counts o').hostCalls)
    (strands : n.strands = Strands.setL m.strands st) (origin : Waits st.mode → st.origin = o)
    (mode : ∀ k d ws p v, st.mode = .host k d ws p v → k = (m.counts o).hostCalls ∧ v = none) :
    Live n ((o, (m.counts o).hostCalls) :: C) O D := by
  have new : (o, (m.counts o).hostCalls) ∉ C := fun mem => Nat.lt_irrefl _ (h.used _ _ mem)
  have old : ∀ z ∈ m.strands, ∀ k d ws p v, z.mode = .host k d ws p v → (z.origin, k) ∈ C := by
    intro z hz k d ws p v mz
    cases v with
    | none => exact (h.waits z hz k d ws p mz).1
    | some v => exact h.made _ (h.holds z hz k d ws p v mz).1
  refine ⟨fun l => ?_, fun o' k mem => ?_, fun x hx => List.mem_cons_of_mem _ (h.made x hx), h.taken, ?_, ?_, ?_⟩
  · rw [events, List.append_assoc, h.reads]
    show wellFormedFrom C O D false (e :: l) = _
    rw [reads]
    have no : C.contains (o, (m.counts o).hostCalls) = false := by simpa using new
    rw [no]
    rfl
  · rw [calls]
    rcases List.mem_cons.mp mem with eq | mem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      rw [ite_eq_left rfl]
      exact Nat.lt_succ_self _
    · have lt := h.used o' k mem
      split
      · rename_i e
        rw [e] at lt
        exact Nat.lt_succ_of_lt lt
      · exact lt
  · intro z hz k d ws p mz
    rw [strands] at hz
    rcases set_mem hz with rfl | ⟨hz, _⟩
    · have at_ := origin (by rw [mz]; exact trivial)
      obtain ⟨rfl, _⟩ := mode _ _ _ _ _ mz
      rw [at_]
      exact ⟨List.mem_cons_self, fun mem => new (h.made _ mem)⟩
    · obtain ⟨a, b⟩ := h.waits z hz k d ws p mz
      exact ⟨List.mem_cons_of_mem _ a, b⟩
  · intro z hz k d ws p v mz
    rw [strands] at hz
    rcases set_mem hz with rfl | ⟨hz, _⟩
    · cases (mode _ _ _ _ _ mz).2
    · exact h.holds z hz k d ws p v mz
  · intro z hz y hy k d ws p v d' ws' p' v' mz my same
    rw [strands] at hz hy
    rcases set_mem hz with rfl | ⟨hz', _⟩
    · rcases set_mem hy with rfl | ⟨hy', _⟩
      · rfl
      · have at_ := origin (by rw [mz]; exact trivial)
        obtain ⟨rfl, _⟩ := mode _ _ _ _ _ mz
        have was := old y hy' _ _ _ _ _ my
        rw [← same, at_] at was
        exact absurd was new
    · rcases set_mem hy with rfl | ⟨hy', _⟩
      · have at_ := origin (by rw [my]; exact trivial)
        obtain ⟨rfl, _⟩ := mode _ _ _ _ _ my
        have was := old z hz' _ _ _ _ _ mz
        rw [same, at_] at was
        exact absurd was new
      · exact h.one z hz' y hy' k d ws p v d' ws' p' v' mz my same

/-- The production of the outcome strand `x` waits for. -/
theorem Live.produce (h : Live m C O D) {x st : Strand P} {k : Nat} {d : Place} {ws : List Place} {p : P} {v : Held}
    {e : Event} (mem : x ∈ m.strands) (at_ : x.mode = .host k d ws p none)
    (events : history n.trace = history m.trace ++ [e])
    (reads : ∀ l, wellFormedFrom C O D false (e :: l) =
      (C.contains (x.origin, k) && !O.contains (x.origin, k) && wellFormedFrom C ((x.origin, k) :: O) D false l))
    (calls : ∀ o, (n.counts o).hostCalls = (m.counts o).hostCalls)
    (strands : n.strands = Strands.setL m.strands st) (id_ : st.id = x.id) (origin : st.origin = x.origin)
    (mode : st.mode = .host k d ws p (some v)) : Live n C ((x.origin, k) :: O) D := by
  obtain ⟨called, open_⟩ := h.waits x mem k d ws p at_
  refine ⟨fun l => ?_, fun o' k' mem => ?_, fun y hy => ?_, fun y hy => List.mem_cons_of_mem _ (h.taken y hy), ?_, ?_, ?_⟩
  · rw [events, List.append_assoc, h.reads]
    show wellFormedFrom C O D false (e :: l) = _
    rw [reads]
    have a : C.contains (x.origin, k) = true := by simpa using called
    have b : O.contains (x.origin, k) = false := by simpa using open_
    rw [a, b]
    rfl
  · rw [calls]
    exact h.used o' k' mem
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact called
    · exact h.made y hy
  · intro z hz k' d' ws' p' mz
    rw [strands] at hz
    rcases set_mem hz with rfl | ⟨hz, ne⟩
    · rw [mode] at mz
      cases mz
    · obtain ⟨a, b⟩ := h.waits z hz k' d' ws' p' mz
      refine ⟨a, fun mem' => ?_⟩
      rcases List.mem_cons.mp mem' with eq | mem'
      · obtain ⟨same, rfl⟩ := Prod.mk.inj eq
        exact ne ((h.one z hz x mem _ _ _ _ _ _ _ _ _ mz at_ same).trans id_.symm)
      · exact b mem'
  · intro z hz k' d' ws' p' v' mz
    rw [strands] at hz
    rcases set_mem hz with rfl | ⟨hz, _⟩
    · rw [mode] at mz
      cases mz
      rw [origin]
      exact ⟨List.mem_cons_self, fun mem' => open_ (h.taken _ mem')⟩
    · obtain ⟨a, b⟩ := h.holds z hz k' d' ws' p' v' mz
      exact ⟨List.mem_cons_of_mem _ a, b⟩
  · intro z hz y hy k' d₁ ws₁ p₁ v₁ d₂ ws₂ p₂ v₂ mz my same
    rw [strands] at hz hy
    rcases set_mem hz with rfl | ⟨hz', _⟩
    · rcases set_mem hy with rfl | ⟨hy', _⟩
      · rfl
      · rw [mode] at mz
        cases mz
        exact id_.trans (h.one x mem y hy' _ _ _ _ _ _ _ _ _ at_ my (origin.symm.trans same))
    · rcases set_mem hy with rfl | ⟨hy', _⟩
      · rw [mode] at my
        cases my
        exact (h.one z hz' x mem _ _ _ _ _ _ _ _ _ mz at_ (same.trans origin)).trans id_.symm
      · exact h.one z hz' y hy' _ _ _ _ _ _ _ _ _ mz my same

/-- The resume of strand `x`, which takes the outcome it holds. -/
theorem Live.resume (h : Live m C O D) {x st : Strand P} {k : Nat} {d : Place} {ws : List Place} {p : P} {v : Held}
    {e : Event} (mem : x ∈ m.strands) (at_ : x.mode = .host k d ws p (some v))
    (events : history n.trace = history m.trace ++ [e])
    (reads : ∀ l, wellFormedFrom C O D false (e :: l) =
      (O.contains (x.origin, k) && !D.contains (x.origin, k) && wellFormedFrom C O ((x.origin, k) :: D) false l))
    (calls : ∀ o, (n.counts o).hostCalls = (m.counts o).hostCalls)
    (strands : n.strands = Strands.setL m.strands st) (id_ : st.id = x.id) (still : ¬ Waits st.mode) :
    Live n C O ((x.origin, k) :: D) := by
  obtain ⟨produced, open_⟩ := h.holds x mem k d ws p v at_
  refine ⟨fun l => ?_, fun o' k' mem => ?_, h.made, fun y hy => ?_, ?_, ?_, ?_⟩
  · rw [events, List.append_assoc, h.reads]
    show wellFormedFrom C O D false (e :: l) = _
    rw [reads]
    have a : O.contains (x.origin, k) = true := by simpa using produced
    have b : D.contains (x.origin, k) = false := by simpa using open_
    rw [a, b]
    rfl
  · rw [calls]
    exact h.used o' k' mem
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact produced
    · exact h.taken y hy
  · intro z hz k' d' ws' p' mz
    rw [strands] at hz
    rcases set_mem hz with rfl | ⟨hz, _⟩
    · exact absurd (by rw [mz]; exact trivial) still
    · exact h.waits z hz k' d' ws' p' mz
  · intro z hz k' d' ws' p' v' mz
    rw [strands] at hz
    rcases set_mem hz with rfl | ⟨hz, ne⟩
    · exact absurd (by rw [mz]; exact trivial) still
    · obtain ⟨a, b⟩ := h.holds z hz k' d' ws' p' v' mz
      refine ⟨a, fun mem' => ?_⟩
      rcases List.mem_cons.mp mem' with eq | mem'
      · obtain ⟨same, rfl⟩ := Prod.mk.inj eq
        exact ne ((h.one z hz x mem _ _ _ _ _ _ _ _ _ mz at_ same).trans id_.symm)
      · exact b mem'
  · intro z hz y hy k' d₁ ws₁ p₁ v₁ d₂ ws₂ p₂ v₂ mz my same
    rw [strands] at hz hy
    rcases set_mem hz with rfl | ⟨hz', _⟩
    · exact absurd (by rw [mz]; exact trivial) still
    · rcases set_mem hy with rfl | ⟨hy', _⟩
      · exact absurd (by rw [my]; exact trivial) still
      · exact h.one z hz' y hy' _ _ _ _ _ _ _ _ _ mz my same

/-! ## Each step -/

theorem originOf_found {x : Strand P} (look : m.strand? s = some x) : m.originOf s = x.origin := by
  unfold Machine.originOf
  rw [look]

/-- The control of a row: a host call, an end or a control that makes no host
call. -/
theorem control {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff : List Effect} (record : m.record = true) (h : Live m C O D) (run : st.mode = .run)
    (origin : m.originOf st.id = f.origin) (none : Effect.host ∉ eff)
    (ok : applyControl env m st f callers ctl accs eff = .next n es) : Good n := by
  have quiet (noCall : ∀ fn args w d ws p, ctl ≠ .host fn args w d ws p)
      (noEnd : ∀ fn args v d, ctl ≠ .endExecution fn args v d) : Good n := by
    rcases quietControl run ok noCall noEnd with ⟨calm, silent⟩ | ⟨v, rfl⟩
    · obtain ⟨more, rfl, t⟩ := controls record ok
      have no : Effect.host ∉ more := fun mem => silent none (List.mem_append_right _ mem)
      exact (h.calm calm (history_same t no)).good
    · refine h.over (l := [{ strand := st.id, kind := .ended, origin := m.originOf st.id }])
        (history_emit (m := { m with ended := some v }) record _ _) (by simp [wellFormedFrom]) ?_
      rw [emit_ended]
      simp
  cases ctl with
  | host fn args waits dest ws next =>
    simp only [applyControl] at ok
    have counted : ∀ {k : Machine P}, (∀ o, k.counts o =
        (m.setCounts f.origin { m.counts f.origin with hostCalls := (m.counts f.origin).hostCalls + 1 }).counts o) →
        ∀ o, (k.counts o).hostCalls =
          if o = f.origin then (m.counts f.origin).hostCalls + 1 else (m.counts o).hostCalls := by
      intro k eq o
      rw [eq, FrameStep.counts_ite]
      split <;> rfl
    have called : (m.setCounts f.origin
        { m.counts f.origin with hostCalls := (m.counts f.origin).hostCalls + 1 }).originOf st.id = f.origin := origin
    split at ok
    · split at ok
      · cases ok
      · cases ok
        refine (h.call (o := f.origin)
          (e := { strand := st.id, kind := .hostCall fn args (m.counts f.origin).hostCalls, origin := f.origin })
          (st := { st with
            frames := { f with point := next } :: callers
            mode := .host (m.counts f.origin).hostCalls dest ws next Option.none }) ?_ ?_
          (counted fun o => ?_) ?_ (fun _ => ?_) ?_).good
        · refine (history_emit (m := m.setCounts _ _) record _ _).trans ?_
          rw [FrameStep.emitted, called]
          rfl
        · intro l
          simp [wellFormedFrom]
        · exact StepWalk.counts_emit _ _ _ _
        · show Strands.setL (Machine.emit _ _ _).strands _ = _
          rw [Machine.emit_strands]
          rfl
        · rfl
        · intro k d ws p v mode
          cases mode
          exact ⟨rfl, rfl⟩
    · split at ok
      · cases ok
      · rename_i hw
        split at ok
        · rename_i hd
          cases ok
          have written := (Tally.writes (.refl _) hw).write hd
          refine (h.call (o := f.origin)
            (e := {
              strand := st.id
              kind := .hostNow fn args (m.counts f.origin).hostCalls
                (env.inputs.hostOutcome f.origin (m.counts f.origin).hostCalls)
                (((ws.map st.reached).zip (env.inputs.hostWrites f.origin (m.counts f.origin).hostCalls)).map Prod.snd)
                accs
              origin := f.origin })
            (st := { st with frames := { f with point := next } :: callers }) ?_ ?_
            (counted fun o => ?_) ?_ (fun at_ => ?_) ?_).good
          · refine (history_same written (by simp)).trans ?_
            refine (history_emit (m := m.setCounts _ _) record _ _).trans ?_
            rw [FrameStep.emitted, called]
            rfl
          · intro l
            simp [wellFormedFrom]
          · exact (StepWalk.lifecycleWrite_counts hd o).trans
              (((ReplayEffects.writePairs_moves hw).2 o).trans (StepWalk.counts_emit _ _ _ _))
          · show Strands.setL _ _ = _
            rw [lifecycleWrite_strands hd, writePairs_strands hw, Machine.emit_strands]
            rfl
          · have at_ : Waits st.mode := at_
            rw [run] at at_
            exact at_.elim
          · intro k d ws p v mode
            have mode : st.mode = _ := mode
            rw [run] at mode
            cases mode
        · cases ok
  | endExecution fn args status dest =>
    simp only [applyControl] at ok
    split at ok
    · cases ok
    · cases ok
      have new : (f.origin, (m.counts f.origin).hostCalls) ∉ C := fun mem => Nat.lt_irrefl _ (h.used _ _ mem)
      have called : ({ m with ended := some [status] } : Machine P).originOf st.id = f.origin := origin
      refine h.over (l := [
          { strand := st.id, kind := .hostCall fn args (m.counts f.origin).hostCalls, origin := f.origin },
          { strand := st.id, kind := .ended, origin := f.origin }]) ?_ ?_ ?_
      · refine (history_emit (m := { m with ended := some [status] }) record _ _).trans ?_
        rw [FrameStep.emitted, called]
        rfl
      · simp [wellFormedFrom, new]
      · show (Machine.emit _ _ _).ended ≠ _
        rw [emit_ended]
        simp
  | _ => exact quiet (by simp) (by simp)

/-- A step of a strand. -/
theorem strand [Code K P] {c : K} {env : Env} (record : m.record = true) (h : Live m C O D)
    (ok : stepStrand c env m s = .next n es) : Good n := by
  obtain ⟨going, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape ok
  have id_ : x.id = s := ReplaySteps.foundId look
  have mem : x ∈ m.strands := List.mem_of_find?_eq_some look
  have tally := strandTally record ok
  simp only [stepStrand, going, look, active, room, Bool.false_eq_true, ↓reduceIte] at ok
  cases owes : x.pending with
  | cons p rest =>
    simp only [owes] at ok
    obtain ⟨calm, none⟩ := quietPending ok mem rfl rfl rfl
    exact (h.calm calm (history_same tally none)).good
  | nil =>
    cases mode : x.mode with
    | run =>
      simp only [owes, mode] at ok
      unfold rowStep at ok
      split at ok
      · cases ok
      · rename_i f callers frames
        split at ok
        · cases ok
        · rename_i store evs ctl exec
          have frames : x.frames = f :: callers := frames
          obtain ⟨stamp, windows, ok⟩ := Machine.stamped ok
          have row : StepCounts.Tally x.id m (m.afterStampedRow x.id store evs stamp)
              (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
            rw [Machine.afterStampedRow_eq]
            exact StepCounts.rowTally record store x.id evs stamp
          have none : Effect.host ∉ ((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared := by
            intro mem
            obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
            cases eq
          have calm : Calm m (m.afterStampedRow x.id store evs stamp) :=
            (Calm.refl m).same (ReplaySteps.stamped_strands m x.id store evs stamp)
              fun o => congrArg Counts.hostCalls (ReplaySteps.stamped_counts m x.id store evs stamp o)
          refine control (row.record.trans record) (h.calm calm (history_same row none)) (by rfl) ?_ none ok
          have look' : (m.afterStampedRow x.id store evs stamp).strand? x.id = some x := by
            have look : m.strand? x.id = some x := by rw [id_]; exact look
            exact (congrArg (List.find? fun y : Strand P => y.id == x.id) (ReplaySteps.stamped_strands m x.id store evs stamp)).trans look
          show Machine.originOf _ x.id = f.origin
          rw [originOf_found look']
          unfold Strand.origin
          rw [frames]
    | joining ids cells next =>
      simp only [owes, mode] at ok
      split at ok
      · cases ok
      · split at ok
        · rename_i hr
          split at ok
          · rename_i hj
            cases ok
            refine (h.calm (Calm.set (Calm.drops (Calm.emit
              ((((Calm.refl m).emit _ _).reduceAll hr).results hj) _ _) _) ?_) (history_same tally (by simp))).good
            rw [HeldLive.goto_mode]
            exact id
          · cases ok
        · cases ok
    | host k dest ws next produced =>
      simp only [owes, mode] at ok
      split at ok
      · cases ok
      · rename_i v
        split at ok
        · rename_i hw
          cases ok
          refine (h.resume (e := { strand := s, kind := .hostResume k, origin := x.origin }) mem mode ?_ ?_ ?_ ?_
            (st := Strand.goto { x with steps := x.steps + 1, mode := .run } next) ?_ ?_).good
          · refine (history_same (Tally.write (.refl _) hw) (by simp)).trans ?_
            refine (history_emit record _ _).trans ?_
            rw [FrameStep.emitted, originOf_found look]
            rfl
          · intro l
            simp [wellFormedFrom]
          · intro o
            show (Machine.counts _ o).hostCalls = _
            exact congrArg Counts.hostCalls ((StepWalk.lifecycleWrite_counts hw o).trans (StepWalk.counts_emit _ _ _ _))
          · show Strands.setL _ _ = _
            rw [lifecycleWrite_strands hw, Machine.emit_strands, owes, active]
          · rw [StepWalk.goto_id]
          · rw [HeldLive.goto_mode]
            exact id
        · cases ok
    | atomic o header seen next =>
      simp only [owes, mode] at ok
      obtain ⟨calm, none⟩ := quietAtomic ok
      exact (h.calm calm (history_same tally none)).good

/-- The host's production of an outcome. -/
theorem production {env : Env} (record : m.record = true) (h : Live m C O D)
    (ok : produceStep env m s = some n) : Good n := by
  unfold produceStep at ok
  split at ok
  · cases ok
  rename_i x look
  have mem : x ∈ m.strands := List.mem_of_find?_eq_some look
  split at ok
  · rename_i k dest ws next mode
    split at ok
    · dsimp only at ok
      split at ok
      · rename_i b made
        unfold Kernel.produce at made
        generalize hpairs : writePairs _ _ _ _ = result at made
        cases result with
        | error => contradiction
        | ok u =>
          change (Except.ok (u.markHost m.trace.size) : Except String (Machine P)) = .ok b at made
          cases made
          cases ok
          obtain ⟨more, tr, quiet⟩ := silent (Tally.writes (.refl _) hpairs) (by simp)
          refine (h.produce (v := env.inputs.hostOutcome x.origin k)
            (e := {
              strand := s
              kind := .hostProduce k (env.inputs.hostOutcome x.origin k)
                (((ws.map x.reached).zip (env.inputs.hostWrites x.origin k)).map Prod.snd)
              origin := x.origin
              byHost := true })
            (st := { x with mode := .host k dest ws next (some (env.inputs.hostOutcome x.origin k)) })
            mem mode ?_ ?_ ?_ ?_ rfl rfl rfl).good
          · have first := FrameStep.emit_eq m s [.hostProduce k (env.inputs.hostOutcome x.origin k)
                (((ws.map x.reached).zip (env.inputs.hostWrites x.origin k)).map Prod.snd)] record
            rw [first] at tr
            have tr := tr.trans (congrArg (· ++ more) (FrameStep.trace_toList_append _ _))
            have all := Machine.markHost_append (m := m) (tr.trans (List.append_assoc _ _ _))
            show (u.markHost m.trace.size).trace.toList.filter Event.host = m.trace.toList.filter Event.host ++ _
            rw [all, List.filter_append, List.map_append, List.filter_append, List.filter_map (l := more)]
            have same : (Event.host ∘ fun e : Event => { e with byHost := true }) = Event.host := rfl
            rw [same, quiet, FrameStep.emitted, originOf_found look]
            rfl
          · intro l
            simp [wellFormedFrom]
          · intro o
            show (Machine.counts u o).hostCalls = _
            exact congrArg Counts.hostCalls
              (((ReplayEffects.writePairs_moves hpairs).2 o).trans (StepWalk.counts_emit _ _ _ _))
          · show Strands.setL u.strands _ = _
            rw [writePairs_strands hpairs, Machine.emit_strands]
      · cases ok
    · cases ok
  · cases ok

/-- The host's termination of the execution. -/
theorem termination {env : Env} (record : m.record = true) (h : Live m C O D)
    (ok : terminateStep env m = some n) : Good n := by
  obtain ⟨status, tr, _, _, _, _, _, ended⟩ := terminated record ok
  refine h.over (l := [{ strand := [], kind := .hostTermination status, origin := [], byHost := true }]) ?_
    (by simp [wellFormedFrom]) (by rw [ended]; simp)
  unfold history
  rw [tr, List.filter_append]
  rfl

/-- What the start does for the entry's arguments, creating the objects they
reach and binding its references, is nothing a host does. -/
theorem start_history [Code K P] (c : K) : history (Machine.start c : Machine P).trace = [] := by
  show (((startEvents (Code.entryStart (P := P) c)).map
    fun k => ({ strand := [], kind := k, origin := [] } : Event)).toArray.toList).filter Event.host = []
  refine List.filter_eq_nil_iff.mpr fun e mem => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
  rcases List.mem_append.mp hk with hk | hk
  · obtain ⟨_, _, hk⟩ := List.mem_flatMap.mp hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact Bool.false_ne_true
    · obtain rfl := List.eq_of_mem_replicate hk
      exact Bool.false_ne_true
  · obtain ⟨⟨_, v⟩, _, bound⟩ := List.mem_filterMap.mp hk
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp bound
    exact Bool.false_ne_true

theorem start [Code K P] (c : K) : Live (Machine.start c : Machine P) [] [] [] := by
  have run : ∀ z ∈ (Machine.start c : Machine P).strands, z.mode = .run := by
    intro z hz
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hz
    rw [hz]
  refine ⟨fun _ => by rw [start_history, List.nil_append], fun _ _ h => (by cases h), fun _ h => h, fun _ h => h,
    ?_, ?_, ?_⟩
  · intro z hz k d ws p mode
    rw [run z hz] at mode
    cases mode
  · intro z hz k d ws p v mode
    rw [run z hz] at mode
    cases mode
  · intro z hz _ _ k d ws p v _ _ _ _ mode
    rw [run z hz] at mode
    cases mode

end HostHistory

open HostHistory in
theorem hostHistoryWellFormed : HostHistoryWellFormed := by
  intro C P _ c env m reach
  suffices all : HostHistory.Good m from all.1
  refine reaches_invariant HostHistory.Good (HostHistory.start c).good ?_ reach
  intro m n src reached good step
  have record := (FrameStep.inv_reaches reached (FrameStep.inv_start c)).record
  have running : m.ended = none := by
    cases h : m.ended with
    | none => rfl
    | some v =>
      have ended : m.ended.isSome = true := by rw [h]; rfl
      cases src <;> simp [stepAt, stepBy, stepStrand, Machine.hostMay, h] at step
  obtain ⟨_, _, _, live⟩ := good.2 running
  cases src with
  | strand s =>
    simp only [stepAt] at step
    obtain ⟨b, es, raw⟩ := stepBy_next step
    rw [ReplaySteps.commitOf step raw]
    obtain ⟨formed, more⟩ := strand record live raw
    refine ⟨formed, fun h => ?_⟩
    obtain ⟨C₁, O₁, D₁, l⟩ := more h
    exact ⟨C₁, O₁, D₁, l.reads, l.used, l.made, l.taken, l.waits, l.holds, l.one⟩
  | host s =>
    simp only [stepAt] at step
    split at step
    · exact production record live step
    · cases step
  | terminate =>
    simp only [stepAt] at step
    split at step
    · exact termination record live step
    · cases step

end Kernel
