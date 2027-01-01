module

public import Whitefoot.ConcurrencyProof.JoinWrites
public import Whitefoot.ConcurrencyProof.MemberRowControl
public import Whitefoot.ConcurrencyProof.ReplayControl

/-!
# What a member's step accesses in the two runs

A step of a member in the actual run and the step the run alone takes beside it
access the same places. `MemberTakes` states the two steps with that: each
access of either step is one of the other's (`Follows`), and the stores
after the two steps agree at every place the run alone accessed (`Leaves`). The
run alone then does the cleanup of objects it owes.

A row has the same events in both runs, so only its control is compared here.
`written` lists the places a control writes; both runs write those
(`control_log`), and each shows an event of each of them (`control_shown`).
A creation writes the new object's root with no agreement before it, so the
agreement after it is shown apart (`created_same`).
-/

@[expose] public section


namespace Kernel.MemberTakes

open MemberEdits (Edited)
open MemberRowControl (Logs Shown Sides)
open JoinWrites (Log Checks quiet bindQuiet flatQuiet endQuiet)


/-! ## The two steps -/

section
variable {P : Type}

/-- Each access of the step from `m` is at a place the step from `n` accesses,
and that one writes where this one does. -/
def Follows (m m' n n' : Machine P) : Prop :=
  ∀ e ∈ stepEvents m m', ∀ a, e.kind = .access a →
    ∃ e' ∈ stepEvents n n', ∃ a', e'.kind = .access a' ∧ a'.place = a.place ∧
      (a.writes = true → a'.writes = true)

/-- `m'` holds what `n'` holds at every place the step from `n` accesses. -/
def Leaves (m' n n' : Machine P) : Prop :=
  ∀ e ∈ stepEvents n n', ∀ a, e.kind = .access a → PlaceAgrees m'.store n'.store a.place

variable {C : Type} [Code C P]

/-- The step the run alone takes beside the actual one. -/
def Matches (c : C) (env : Env) (y : StrandId) (m m' n n' : Machine P) : Prop :=
  stepBy c env.solo n y = some n' ∧ Follows m m' n n' ∧ Leaves m' n n' ∧ Follows n n' m m'

/-- The member's step to `next` leads to a position. Beside a step of an
object's cleanup the run alone stays at `n`, and beside any other it takes one
step. Then it does the cleanup it owes. -/
def MemberTakes (c : C) (env : Env) (m : Machine P) (y : StrandId) (k : MemberKey) (start n next : Machine P)
    (t : Strand P) : Prop :=
  ∃ n₁ n₂, MemberPosition c env next y k t start n₂ ∧ StepsAlone c env.solo y (·.OwesCleanup y) n₁ n₂ ∧
    ((m.OwesCleanup y ∧ n₁ = n) ∨ (¬ m.OwesCleanup y ∧ Matches c env y m next n n₁))

/-- `MemberAdvance` with the steps the run alone takes. -/
def MemberTransfer (c : C) (env : Env) (m : Machine P) (y : StrandId) (k : MemberKey)
    (st : Strand P) (start n next : Machine P) : Prop :=
  ∃ t, MemberTakes c env m y k start n next t ∨
    ∃ b ids, MemberWaiting c env next y k t b ids n ∧ t.completed = false ∧
      b.before = m ∧ b.starter = st ∧ b.start = next

theorem MemberTransfer.advance {c : C} {env : Env} {m : Machine P} {y : StrandId} {k : MemberKey}
    {st : Strand P} {start n next : Machine P} (h : MemberTransfer c env m y k st start n next) :
    MemberAdvance c env m y k st start n next := by
  obtain ⟨t, ⟨n₁, n₂, pos, path, how⟩ | waits⟩ := h
  · refine ⟨t, .inl ⟨n₂, pos, ?_⟩⟩
    have rest := ReplayControl.weaken path
    rcases how with ⟨_, rfl⟩ | ⟨_, step, _⟩
    · exact rest
    · exact .step _ _ _ trivial step rest
  · exact ⟨t, .inr waits⟩

end

/-! ## The places a control writes -/

section
variable {P : Type} {u v w : Machine P} {y : StrandId} {s t : Strand P} {f : Frame P} {fs : List (Frame P)}
  {ctl : Control P} {accs : List Access} {eff out : List Effect} {env : Env} {hs : List ObjId} {p : Place}

/-- The places a member's control writes, as the strand reaches them. -/
def written (env : Env) (f : Frame P) (fs : List (Frame P)) (at' : Place → Place) (k : Counts) :
    Control P → List Place
  | .ret results =>
    match fs with
    | [] => []
    | _ :: _ => (if !f.dests.isEmpty then (f.dests.map at').zip (results.map Held.owned) else []).map (·.1)
  | .create kind _ _ dest _ => [⟨kind.root (f.origin, k.creations), []⟩, at' dest]
  | .share _ dest _ => [at' dest]
  | .host _ _ _ dest writes _ =>
    ((writes.map at').zip (env.inputs.hostWrites f.origin k.hostCalls)).map (·.1) ++ [at' dest]
  | .input dest _ => [at' dest]
  | _ => []

/-- An event `n` has over `m` is a write of the place. -/
def Seen (m n : Machine P) (p : Place) : Prop :=
  ∃ es, n.trace.toList = m.trace.toList ++ es ∧
    ∃ e ∈ es, e.kind = .access { kind := .write, place := p }

/-- The accesses of a member's control are at the places `written` lists. -/
theorem control_log {W : Place → Prop} (order : ∀ o i, env.overlap o i = false) (now : ctl.waits = false)
    (notEnd : ∀ k, ctl ≠ .atomicEnd k) (member : s.member = true) (to : s.resultTo = none)
    (named : s.id.isEmpty = false)
    (fits : ∀ p ∈ written env f fs s.reached (u.counts f.origin) ctl, W p)
    (step : applyControl env u s f fs ctl accs eff = .next w out) : Log W u.trace w.trace := by
  cases ctl
  case atomicEnd k => exact absurd rfl (notEnd k)
  case start => simp [Control.waits] at now
  case join => simp [Control.waits] at now
  case joinOne => simp [Control.waits] at now
  case close => simp [Control.waits] at now
  case atomicBegin => simp [Control.waits] at now
  case endExecution => simp [Control.waits] at now
  case goto next =>
    simp only [applyControl] at step
    cases step
    exact Log.refl
  case call entry args dests resume =>
    simp only [applyControl] at step
    cases step
    apply Log.setStrand
    apply Log.setCounts
    exact Log.emit (by rfl) _ _ (quiet (bindQuiet _ _))
  case ret results =>
    cases fs with
    | nil =>
      have joins : (s.member = true) = True := eq_true member
      simp only [applyControl, to, named, joins, Option.toList_none, List.isEmpty_nil, Bool.not_true,
        Bool.false_and, Bool.and_true, Bool.true_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at step
      split at step
      · cases step
      split at step
      · cases step
      split at step
      · cases step
      cases step
      apply Log.setStrand
      rcases Machine.lastReturn_cases u s.id f.act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
      · exact Log.refl
      · apply Log.drop
        exact Log.emit (by rfl) _ _ (quiet (endQuiet _ _))
    | cons g gs =>
      simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at step
      split at step
      · cases step
      split at step
      · cases step
      split at step
      · cases step
      split at step
      · cases step
      split at step
      case h_2 => cases step
      rename_i pairs
      cases step
      obtain ⟨l, _⟩ := JoinWrites.pairsLog (W := W) pairs fun x hx => fits x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)
      apply Log.setStrand
      refine Log.trans ?_ l
      apply Log.drop
      exact Log.emit (by rfl) _ _ (quiet (endQuiet _ _))
  case tail entry args rel =>
    simp only [applyControl] at step
    split at step
    · cases step
    split at step
    · cases step
    cases step
    apply Log.setStrand
    apply Log.setCounts
    exact Log.emit (by rfl) _ _ (quiet (bindQuiet _ _))
  case overlap members cells next =>
    simp only [applyControl, order, Bool.false_eq_true, ↓reduceIte] at step
    cases step
    obtain ⟨tr, _, _⟩ := JoinWrites.inOrderSame (u.setCounts f.origin
      { u.counts f.origin with sites := (u.counts f.origin).sites + 1 }) f.origin
      (u.counts f.origin).sites 0 members
    apply Log.setStrand
    exact Log.emit tr _ _ (quiet (flatQuiet fun x => by
      obtain ⟨g, _, args⟩ := x
      exact bindQuiet _ _))
  case create kind walk value dest next =>
    have root : W ⟨kind.root (f.origin, (u.counts f.origin).creations), []⟩ := fits _ (by simp [written])
    have dest' : W (s.reached dest) := fits _ (by simp [written])
    simp only [applyControl] at step
    split at step
    case h_2 => cases step
    rename_i made
    cases step
    obtain ⟨l, _⟩ := JoinWrites.createLog (W := W) made root dest'
    exact (l.setCounts _ _).setStrand _
  case share o dest next =>
    have dest' : W (s.reached dest) := fits _ (by simp [written])
    simp only [applyControl] at step
    split at step
    case h_2 => cases step
    rename_i made
    cases step
    exact (JoinWrites.shareLog (W := W) made dest').1.setStrand _
  case scopeExit ends rel next =>
    simp only [applyControl] at step
    split at step
    case isFalse => cases step
    cases step
    apply Log.setStrand
    split
    · exact Log.refl
    · exact Log.emit (by rfl) _ _ (quiet (by simp))
  case host fn args waits dest writes next =>
    cases waits
    case true => simp [Control.waits] at now
    have dest' : W (s.reached dest) := fits _ (by simp [written])
    simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at step
    split at step
    · cases step
    rename_i pairs
    split at step
    case h_2 => cases step
    rename_i last
    cases step
    obtain ⟨l1, _⟩ := JoinWrites.pairsLog (W := W) pairs fun x hx =>
      fits x.1 (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
    obtain ⟨l2, _⟩ := JoinWrites.writeLog (W := W) last dest'
    apply Log.setStrand
    exact ((Log.emit (by rfl) _ _ (quiet (by simp))).trans l1).trans l2
  case input dest next =>
    have dest' : W (s.reached dest) := fits _ (by simp [written])
    simp only [applyControl] at step
    split at step
    case h_2 => cases step
    rename_i made
    cases step
    exact ((JoinWrites.writeLog (W := W) made dest').1.setCounts _ _).setStrand _

/-- A creation shows the write of the new object's root, then the handle's. -/
theorem create_shown {o : ObjId} {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned}
    (record : v.record = true) (ok : create v y hs o kind walk value p = .ok w) :
    Seen v w ⟨kind.root o, []⟩ ∧ Shown v w hs p := by
  unfold create at ok
  dsimp only at ok
  obtain ⟨⟨_, es, rest⟩, shown⟩ := MemberRowControl.writeShown (by rw [Machine.emit_record]; exact record) ok
  exact ⟨⟨_, (rest.trans (congrArg (· ++ es) (PlaceFrame.emit_trace _ _ _ record))).trans
      (List.append_assoc _ _ _), _, List.mem_append_left _ (List.mem_map.mpr
        ⟨.access { kind := .write, place := ⟨kind.root o, []⟩ },
          List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩), rfl⟩,
    by refine Shown.after ?_ ?_ shown <;> rfl⟩

/-- The run alone shows a write of each place `written` lists. -/
theorem control_shown (record : v.record = true) (now : ctl.waits = false)
    (step : applyControl env v t f fs ctl accs eff = .next w out) :
    ∀ p ∈ written env f fs t.reached (v.counts f.origin) ctl, Shown v w t.writes p ∨
      (Seen v w p ∧ ∃ kind walk value dest next, ctl = .create kind walk value dest next ∧
        p = ⟨kind.root (f.origin, (v.counts f.origin).creations), []⟩) := by
  intro p mem
  cases ctl
  case ret results =>
    cases fs with
    | nil => simp [written] at mem
    | cons g gs =>
      simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at step
      split at step
      · cases step
      split at step
      · cases step
      split at step
      · cases step
      split at step
      · cases step
      split at step
      case h_2 => cases step
      rename_i pairs
      cases step
      have recordV : ((v.emit t.id (activationEnd v f.act)).dropActivation f.act).record = true :=
        (Machine.emit_record _ _ _).trans record
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp mem
      exact .inl (Shown.within (Logs.emit v t.id (activationEnd v f.act))
        ((MemberRowControl.pairsShown _ recordV pairs).2 pr hpr) (.refl _))
  case create kind walk value dest next =>
    simp only [applyControl] at step
    split at step
    case h_2 => cases step
    rename_i made
    cases step
    obtain ⟨root, handle⟩ := create_shown record made
    simp only [written, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .inr ⟨root, kind, walk, value, dest, next, rfl, rfl⟩
    · exact .inl handle
  case share o dest next =>
    simp only [applyControl] at step
    split at step
    case h_2 => cases step
    rename_i made
    cases step
    simp only [written, List.mem_singleton] at mem
    subst mem
    unfold share at made
    split at made
    case h_2 => cases made
    split at made
    case isFalse => cases made
    have shown := (MemberRowControl.writeShown (by rw [Machine.emit_record]; exact record) made).2
    have here := Shown.after (m := v) (by rfl) (by rfl) shown
    exact .inl here
  case host fn args waits dest writes next =>
    cases waits
    case true => simp [Control.waits] at now
    simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at step
    split at step
    · cases step
    rename_i pairs
    split at step
    case h_2 => cases step
    rename_i last
    cases step
    have recordE := fun ks => (Machine.emit_record (v.setCounts f.origin
      { v.counts f.origin with hostCalls := (v.counts f.origin).hostCalls + 1 }) t.id ks).trans record
    obtain ⟨logs, shown⟩ := MemberRowControl.pairsShown _ (recordE _) pairs
    obtain ⟨logs', shown'⟩ := MemberRowControl.writeShown (logs.1.trans (recordE _)) last
    rcases List.mem_append.mp mem with first | after
    · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp first
      have inner := Shown.within (.refl _) (shown pr hpr) logs'
      have here := Shown.after (m := v) (by rfl) (by rfl) inner
      exact .inl here
    · rw [List.mem_singleton.mp after]
      have inner := Shown.within logs shown' (.refl _)
      have here := Shown.after (m := v) (by rfl) (by rfl) inner
      exact .inl here
  case input dest next =>
    simp only [applyControl] at step
    split at step
    case h_2 => cases step
    rename_i made
    cases step
    simp only [written, List.mem_singleton] at mem
    subst mem
    exact .inl (MemberRowControl.writeShown record made).2
  all_goals simp [written] at mem

/-- The root of a new object holds the same after its creation in both runs,
its handle's place included. -/
theorem created_same {x : Machine P} {o : ObjId} {kind : ObjKind} {walk : Owned → List ObjId} {value : Owned}
    (left : create u y hs o kind walk value p = .ok x) (right : create v y hs o kind walk value p = .ok w) :
    PlaceAgrees x.store w.store ⟨kind.root o, []⟩ := by
  unfold create at left right
  dsimp only at left right
  obtain ⟨d, sx, put, rfl⟩ := MemberRowControl.writeParts left
  obtain ⟨d', sw, put', rfl⟩ := MemberRowControl.writeParts right
  rw [Machine.emit_store, Machine.emit_store]
  rw [Machine.emit_store] at d put d' put'
  refine (Edited.put put put' (ReplayRows.defined_exists d) (ReplayRows.defined_exists d')).place _ ?_
  refine ReplayEdits.agrees_of_root ?_ ?_
  · show (u.store.setRoot (kind.root o) (some (.owned value))).root? (kind.root o) =
      (v.store.setRoot (kind.root o) (some (.owned value))).root? (kind.root o)
    rw [Store.root?_setRoot_self, Store.root?_setRoot_self]
  · show (u.store.setRoot (kind.root o) (some (.owned value))).rootExists (kind.root o) =
      (v.store.setRoot (kind.root o) (some (.owned value))).rootExists (kind.root o)
    cases kind <;> rfl

/-- A control run in both machines writes the same places in both, and leaves
the two stores agreeing there. -/
theorem control_follows {a b u₂ v₂ : Machine P} {e e₂ : List Effect} (S : Sides a b u v y s t f)
    (order : ∀ o i, env.overlap o i = false) (now : ctl.waits = false) (notEnd : ∀ k, ctl ≠ .atomicEnd k)
    (agree : ∀ p, Shown v v₂ t.writes p → StorePut.Agrees u.store v.store p)
    (left : applyControl env u s f fs ctl accs eff = .next u₂ e)
    (right : applyControl env v t f fs ctl accs eff = .next v₂ e₂)
    (edited : Edited u.store v.store u₂.store v₂.store) :
    Log (Seen v v₂) u.trace u₂.trace ∧
      Log (fun p => PlaceAgrees u₂.store v₂.store p ∧ Seen u u₂ p) v.trace v₂.trace := by
  have shown := control_shown S.relV.now.record now right
  have shownU := control_shown S.relU.now.record now left
  refine ⟨control_log order now notEnd S.memberS S.toS (by rw [S.id]; exact S.named) (fun p mem => ?_) left,
    control_log order now notEnd S.memberT S.toT S.named (fun p mem => ⟨?_, ?_⟩) right⟩
  · rw [S.reached, S.counts] at mem
    rcases shown p mem with ⟨_, seen⟩ | ⟨seen, _⟩ <;> exact seen
  · rcases shown p mem with plain | ⟨_, kind, walk, value, dest, next, rfl, rfl⟩
    · exact edited.place p (agree p plain).1
    · simp only [applyControl] at left right
      rw [S.counts, S.reached, S.writes, S.id] at left
      split at left
      case h_2 => cases left
      rename_i madeL
      cases left
      split at right
      case h_2 => cases right
      rename_i madeR
      cases right
      have same := created_same madeL madeR
      exact same
  · rcases shownU p (by rw [S.reached, S.counts]; exact mem) with ⟨_, seen⟩ | ⟨seen, _⟩ <;> exact seen

end

/-! ## The events of a step that is a row -/

section
variable {P : Type} {m n u₂ v₂ : Machine P} {s s' : StrandId} {a b : Store} {evs : List RowEvent}
  {e e₂ : List Effect}

theorem row_trace (stamp : WindowStamp) (record : m.record = true) :
    ∃ es : List Event, (m.afterStampedRow s a evs stamp).trace.toList = m.trace.toList ++ es ∧
      es.map Event.kind = stamp.kinds evs := by
  rw [Machine.afterStampedRow_eq]
  refine ⟨_, (congrArg Array.toList (PlaceFrame.trace_note _ _)).trans
    (PlaceFrame.emit_trace { m with store := a } s _ record), ?_⟩
  rw [List.map_map]
  exact List.map_id _

theorem mem_accesses {x : Access} (h : EvKind.access x ∈ evs.map RowEvent.toEvKind) :
    x ∈ RowEvent.accesses evs := by
  obtain ⟨ev, mem, eq⟩ := List.mem_map.mp h
  cases ev with
  | access y v =>
    cases eq
    exact List.mem_filterMap.mpr ⟨_, mem, rfl⟩
  | refBind => cases eq

theorem step_events {w : Machine P} {xs ys : List Event} (row : w.trace.toList = m.trace.toList ++ xs)
    (ctl : u₂.trace.toList = w.trace.toList ++ ys) : stepEvents m (commit u₂ e) = xs ++ ys := by
  show u₂.trace.toList.drop m.trace.size = _
  rw [ctl, row, List.append_assoc, show m.trace.size = m.trace.toList.length by simp, List.drop_left]

/-- Of two steps of a row with the same events, one whose control accesses only
places the other's control writes accesses only places the other accesses. -/
theorem one_follows {stamp other : WindowStamp} (recordM : m.record = true) (recordN : n.record = true)
    (left : Log (Seen (n.afterStampedRow s' b evs other) v₂) (m.afterStampedRow s a evs stamp).trace u₂.trace)
    (right : (n.afterStampedRow s' b evs other).trace.toList <+: v₂.trace.toList) :
    Follows m (commit u₂ e) n (commit v₂ e₂) := by
  obtain ⟨xs, eqM, kM⟩ := row_trace (s := s) (a := a) (evs := evs) stamp recordM
  obtain ⟨xs', eqN, kN⟩ := row_trace (s := s') (a := b) (evs := evs) other recordN
  obtain ⟨ys, eqL, okL⟩ := left
  obtain ⟨ys', eqR⟩ := right
  have inM := step_events (e := e) eqM eqL
  have inN := step_events (e := e₂) eqN eqR.symm
  intro ev he x kind
  rw [inM] at he
  rcases List.mem_append.mp he with old | new
  · have here : EvKind.access x ∈ stamp.kinds evs := by
      rw [← kM]
      exact List.mem_map.mpr ⟨ev, old, kind⟩
    obtain ⟨raw, mem, rfl⟩ := stamp.mem.mp here
    have there : EvKind.access (other.access raw) ∈ other.kinds evs :=
      other.mem.mpr ⟨raw, mem, rfl⟩
    rw [← kN] at there
    obtain ⟨ev', inRow, kind'⟩ := List.mem_map.mp there
    exact ⟨ev', by rw [inN]; exact List.mem_append_left _ inRow, other.access raw, kind', rfl, id⟩
  · have ok := okL ev new
    rw [kind] at ok
    obtain ⟨zs, eq, ev', mem, kind'⟩ : Seen (n.afterStampedRow s' b evs other) v₂ x.place := ok
    obtain rfl : zs = ys' := List.append_cancel_left (eq.symm.trans eqR.symm)
    exact ⟨ev', by rw [inN]; exact List.mem_append_right _ mem, _, kind', rfl, fun _ => rfl⟩

/-- The two steps of a row with the same events, whose controls are related by
`control_follows`. -/
theorem row_follows {stamp other : WindowStamp} (recordM : m.record = true) (recordN : n.record = true)
    (row : ∀ x ∈ RowEvent.accesses evs, PlaceAgrees u₂.store v₂.store x.place)
    (left : Log (Seen (n.afterStampedRow s' b evs other) v₂) (m.afterStampedRow s a evs stamp).trace u₂.trace)
    (right : Log (fun p => PlaceAgrees u₂.store v₂.store p ∧ Seen (m.afterStampedRow s a evs stamp) u₂ p)
      (n.afterStampedRow s' b evs other).trace v₂.trace) :
    Follows m (commit u₂ e) n (commit v₂ e₂) ∧ Leaves (commit u₂ e) n (commit v₂ e₂) ∧
      Follows n (commit v₂ e₂) m (commit u₂ e) := by
  have grownL : (m.afterStampedRow s a evs stamp).trace.toList <+: u₂.trace.toList := by
    obtain ⟨ys, eq, _⟩ := left
    exact ⟨ys, eq.symm⟩
  have grownR : (n.afterStampedRow s' b evs other).trace.toList <+: v₂.trace.toList := by
    obtain ⟨ys, eq, _⟩ := right
    exact ⟨ys, eq.symm⟩
  have back : Log (Seen (m.afterStampedRow s a evs stamp) u₂) (n.afterStampedRow s' b evs other).trace v₂.trace := by
    obtain ⟨ys, eq, ok⟩ := right
    exact ⟨ys, eq, fun ev he => (ok ev he).mono fun _ h => h.2⟩
  refine ⟨one_follows recordM recordN left grownR, ?_, one_follows recordN recordM back grownL⟩
  obtain ⟨xs', eqN, kN⟩ := row_trace (s := s') (a := b) (evs := evs) other recordN
  obtain ⟨ys', eqR, okR⟩ := right
  have inN := step_events (e := e₂) eqN eqR
  intro ev he x kind
  rw [inN] at he
  rcases List.mem_append.mp he with old | new
  · have here : EvKind.access x ∈ other.kinds evs := by
      rw [← kN]
      exact List.mem_map.mpr ⟨ev, old, kind⟩
    obtain ⟨raw, mem, rfl⟩ := other.mem.mp here
    exact row raw mem
  · have ok := okR ev new
    rw [kind] at ok
    exact ok.1

end

end Kernel.MemberTakes
