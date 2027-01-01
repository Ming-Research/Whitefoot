module

public import Whitefoot.StepCongr
public import Whitefoot.StampedRow

/-!
# A step without window records

A window record says what a completed application of a window operation, or a
return after one, tells its callers' references. A step makes such records and
carries them on, and reads them for nothing else. So a code that names no
window operation takes, from a machine whose records are left out
(`Machine.unrecorded`), the step the code with the same rows takes from the
machine itself, to the machine it reaches with the records left out
(`stepAt_unrecorded`).

`Recordless` is a code with its window operations left out, and `RecordFree`
says that a code names none. An execution of such a code holds no record
(`reached_bare`), and its rows step as rows did before there were records
(`rowStep_bare`). A statement that compares two orders of steps and leaves the
records out therefore follows from its case for codes that name no window
operation (`Reaches.unrecorded`, `Reaches.of_unrecorded`).
-/

@[expose] public section


namespace Kernel

variable {C D P : Type}

/-- A code that names no window operation. -/
class RecordFree (C P : Type) [Code C P] : Prop where
  none : ∀ (c : C) (at_ resume : P), Code.windowEntry c at_ resume = Option.none

/-- A code with its window operations left out. Its points and rows are the
code's. -/
structure Recordless (C : Type) where
  code : C

instance [Code C P] : Code (Recordless C) P where
  entry c := Code.entry c.code
  rowAt c := Code.rowAt c.code
  windowEntry _ _ _ := none
  consts c := Code.consts c.code
  consts_static c := Code.consts_static c.code
  consts_names c := Code.consts_names c.code
  entryStart c := Code.entryStart (P := P) c.code
  entryStart_formed c := Code.entryStart_formed (P := P) c.code

instance [Code C P] : RecordFree (Recordless C) P := ⟨fun _ _ _ => rfl⟩

/-- A code started another way names the window operations it names. -/
instance [Code C P] [RecordFree C P] : RecordFree (Started C) P := ⟨fun c => RecordFree.none c.code⟩

/-! ## A row that records nothing -/

theorem appliesNoWindow_free [Code C P] [RecordFree C P] (c : C) (f : Frame P) (callers : List (Frame P)) :
    appliesNoWindow c f callers = true := by
  cases callers with
  | nil => rfl
  | cons g rest =>
    show (Code.windowEntry c f.point g.point).isNone = true
    rw [RecordFree.none]
    rfl

theorem windowBoundary_unapplied [Code C P] (c : C) (before after : Store) {st : Strand P}
    (bare : st.windows = []) {f : Frame P} {callers : List (Frame P)} (named : appliesNoWindow c f callers = true)
    (ctl : Control P) : windowBoundary c before after st f callers ctl = none := by
  cases callers with
  | nil => cases ctl <;> rfl
  | cons g rest =>
    have app : windowApplication c before st f g = none := by
      have entry : Code.windowEntry c f.point g.point = none := Option.isNone_iff_eq_none.mp named
      simp [windowApplication, entry]
    cases ctl with
    | ret results =>
      unfold windowBoundary
      dsimp only
      rw [app, bare]
      cases f.origin == g.origin <;> cases st.attempt.all (fun a => a.localAct g.act) <;> rfl
    | scopeExit ends rel next =>
      unfold windowBoundary
      dsimp only
      rw [app, bare]
      cases f.origin == g.origin <;> cases st.attempt.all (fun a => a.localAct g.act) <;> rfl
    | _ => rfl

theorem windowBoundary_bare [Code C P] [RecordFree C P] (c : C) (before after : Store) {st : Strand P}
    (bare : st.windows = []) (f : Frame P) (callers : List (Frame P)) (ctl : Control P) :
    windowBoundary c before after st f callers ctl = none :=
  windowBoundary_unapplied c before after bare (appliesNoWindow_free c f callers) ctl

theorem publishedWindow_bare (member : StrandId → Bool) (live : StrandId → List ActId)
    (holders : ActId → List Root) (extent : Place → Option WindowExtent) (origin : StrandId)
    (fs : List (Frame P)) (ctl : Control P) :
    publishedWindow member live holders [] extent origin fs ctl none = ⟨none, [], none⟩ := by
  cases fs with
  | nil => simp [publishedWindow]
  | cons g rest => cases returns : ctl.returnsWindow <;> simp [publishedWindow, returns]

theorem rowStamp_unapplied [Code C P] (c : C) {m : Machine P} (none_ : m.memberWindows = [])
    (after : Store) {st : Strand P} (bare : st.windows = []) {f : Frame P} {callers : List (Frame P)}
    (named : appliesNoWindow c f callers = true) (ctl : Control P) :
    rowStamp c m after st f callers ctl = ⟨none, [], none⟩ := by
  unfold rowStamp
  simp only [windowBoundary_unapplied c m.store after bare named ctl, none_, publishedWindow_bare]

theorem rowStamp_bare [Code C P] [RecordFree C P] (c : C) {m : Machine P} (none_ : m.memberWindows = [])
    (after : Store) {st : Strand P} (bare : st.windows = []) (f : Frame P) (callers : List (Frame P))
    (ctl : Control P) : rowStamp c m after st f callers ctl = ⟨none, [], none⟩ :=
  rowStamp_unapplied c none_ after bare (appliesNoWindow_free c f callers) ctl

theorem windowStrand_none (st : Strand P) (callers : List (Frame P)) (ctl : Control P) :
    windowStrand st callers ctl none = st := by
  cases ctl <;> cases callers <;> rfl

/-- A row in no call of a supplied window operation, from a machine that holds
no record: its accesses, then its control. -/
theorem rowStep_unapplied [Code C P] (c : C) (env : Env) {m : Machine P} (none_ : m.memberWindows = [])
    {st : Strand P} (bare : st.windows = []) {f : Frame P} {callers : List (Frame P)}
    (named : appliesNoWindow c f callers = true) (frames : st.frames = f :: callers) {store : Store} {evs : List RowEvent} {ctl : Control P}
    (run : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl) :
    rowStep c env m st = applyControl env (m.afterRow st.id store evs) st f callers ctl (RowEvent.accesses evs)
      (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
  unfold rowStep
  simp only [frames, run, rowStamp_unapplied c none_ store bare named, WindowStamp.kinds_none,
    windowBoundary_unapplied c m.store store bare named, windowStrand_none]
  rfl

/-- A machine and a strand that hold no window record, at a frame that is in no
call of a supplied window operation: its row leaves none either. -/
def RowUnapplied [Code C P] (c : C) (m : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) : Prop :=
  m.memberWindows = [] ∧ st.windows = [] ∧ appliesNoWindow c f callers = true

/-- `rowStep_unapplied` of a code that names no window operation. -/
theorem rowStep_bare [Code C P] [RecordFree C P] (c : C) (env : Env) {m : Machine P} (none_ : m.memberWindows = [])
    {st : Strand P} (bare : st.windows = []) {f : Frame P} {callers : List (Frame P)}
    (frames : st.frames = f :: callers) {store : Store} {evs : List RowEvent} {ctl : Control P}
    (run : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl) :
    rowStep c env m st = applyControl env (m.afterRow st.id store evs) st f callers ctl (RowEvent.accesses evs)
      (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) :=
  rowStep_unapplied c env none_ bare (appliesNoWindow_free c f callers) frames run

/-- The accesses of a row defer nothing: a stamp says which do. -/
theorem execRow_plain {r : StrandReach} (row : Row P) {s s' : Store} {acc evs : List RowEvent} {ctl : Control P}
    (h : execRow r row s acc = .ok s' evs ctl) (old : ∀ e ∈ acc, e.toEvKind.plain = true) :
    ∀ e ∈ evs, e.toEvKind.plain = true := by
  have more : ∀ {l : List RowEvent} {a : Access} {v : Option Held}, (∀ e ∈ l, e.toEvKind.plain = true) →
      a.deferred = [] → ∀ e ∈ l ++ [.access a v], e.toEvKind.plain = true := by
    intro l a v hl ha e mem
    rcases List.mem_append.mp mem with mem | mem
    · exact hl e mem
    · rw [List.mem_singleton.mp mem]
      show a.deferred.isEmpty = true
      rw [ha]
      rfl
  induction row generalizing s acc with
  | read p k ih =>
    simp only [execRow] at h
    split at h
    · exact ih _ h (more old rfl)
    · cases h
  | consume p k mark ih =>
    simp only [execRow] at h
    split at h
    · exact ih _ h (more old rfl)
    · cases h
  | write p v next ih =>
    simp only [execRow] at h
    split at h
    · refine ih h fun e mem => ?_
      rcases List.mem_append.mp mem with mem | mem
      · exact old e mem
      · exact StepCongr.Plain.ofWrite (p := p.redirectBy r.redirect) (v := v)
          (a := { kind := .write, place := p.redirectBy r.redirect }) rfl _ (List.mem_map_of_mem mem)
    · cases h
  | claim p update k ih =>
    simp only [execRow] at h
    split at h
    · split at h
      · exact ih _ h (more old rfl)
      · split at h
        · exact ih _ h (more old rfl)
        · cases h
    · cases h
  | outside why => simp [execRow] at h
  | finish c =>
    simp only [execRow, RowResult.ok.injEq] at h
    exact h.2.1 ▸ old

/-! ## Events and strands with the records left out -/

/-- The kinds of a list with the window records left out. -/
def clearKinds (ks : List EvKind) : List EvKind := (ks.filter fun k => !k.records).map EvKind.clear

theorem clearKinds_window {k : EvKind} (h : k.records = true) (ks : List EvKind) :
    clearKinds (k :: ks) = clearKinds ks := by
  simp [clearKinds, h]

theorem clearKinds_cons {k : EvKind} (h : k.records = false) (ks : List EvKind) :
    clearKinds (k :: ks) = k.clear :: clearKinds ks := by
  simp [clearKinds, h]

theorem clearKinds_plain {ks : List EvKind} (h : StepCongr.Plain ks) : clearKinds ks = ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hk := h k List.mem_cons_self
    rw [clearKinds_cons (EvKind.records_of_plain hk), ih fun x hx => h x (List.mem_cons_of_mem _ hx),
      EvKind.clear_of_plain hk]

theorem clearKinds_append (ks ks' : List EvKind) : clearKinds (ks ++ ks') = clearKinds ks ++ clearKinds ks' := by
  unfold clearKinds
  rw [List.filter_append, List.map_append]

/-- A stamp changes a row's events by window records alone. -/
theorem clearKinds_stamp (w : WindowStamp) {evs : List RowEvent} (plain : ∀ e ∈ evs, e.toEvKind.plain = true) :
    clearKinds (w.kinds evs) = evs.map RowEvent.toEvKind := by
  unfold WindowStamp.kinds
  rw [clearKinds_append]
  have none_ : clearKinds (w.boundary.toList.map EvKind.window) = [] := by cases w.boundary <;> rfl
  rw [none_, List.append_nil]
  induction evs with
  | nil => rfl
  | cons e evs ih =>
    have rest := ih fun x hx => plain x (List.mem_cons_of_mem _ hx)
    have he := EvKind.clear_of_plain (plain e List.mem_cons_self)
    cases e with
    | refBind r ts b => exact congrArg (List.cons _) rest
    | access a v =>
      show (EvKind.access a).clear :: clearKinds (evs.map w.kind) = _
      rw [rest]
      exact congrArg (· :: _) he

theorem noteBindings_clear (ks : List EvKind) : ∀ l : List Root,
    (clearKinds ks).foldl Machine.noteBindingEvent l = ks.foldl Machine.noteBindingEvent l := by
  induction ks with
  | nil => exact fun _ => rfl
  | cons k ks ih =>
    intro l
    cases hr : k.records with
    | true =>
      have same : Machine.noteBindingEvent l k = l := by cases k <;> first | rfl | cases hr
      rw [clearKinds_window hr, List.foldl_cons, same, ih]
    | false =>
      have same : Machine.noteBindingEvent l k.clear = Machine.noteBindingEvent l k := by cases k <;> rfl
      rw [clearKinds_cons hr, List.foldl_cons, List.foldl_cons, same, ih]

theorem noteMembers_clear (ks : List EvKind) : ∀ l : List (ActId × Place),
    (clearKinds ks).foldl Machine.noteMemberWindow l = l := by
  induction ks with
  | nil => exact fun _ => rfl
  | cons k ks ih =>
    intro l
    cases hr : k.records with
    | true => rw [clearKinds_window hr, ih]
    | false =>
      have same : Machine.noteMemberWindow l k.clear = l := by cases k <;> first | rfl | cases hr
      rw [clearKinds_cons hr, List.foldl_cons, same, ih]

theorem unrecorded_events (s o : StrandId) (ks : List EvKind) :
    unrecorded (ks.map fun k => ({ strand := s, kind := k, origin := o } : Event)) =
      (clearKinds ks).map fun k => ({ strand := s, kind := k, origin := o } : Event) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases hr : k.records with
    | true =>
      exact (unrecorded_window (e := { strand := s, kind := k, origin := o }) hr _).trans
        (ih.trans (congrArg (List.map (fun k => ({ strand := s, kind := k, origin := o } : Event))) (clearKinds_window hr ks)).symm)
    | false =>
      exact (unrecorded_cons (e := { strand := s, kind := k, origin := o }) hr _).trans
        ((congrArg (List.cons _) ih).trans (congrArg (List.map (fun k => ({ strand := s, kind := k, origin := o } : Event)))
          (clearKinds_cons hr ks)).symm)

theorem unrecorded_mark (l : List Event) :
    unrecorded (l.map fun e => { e with byHost := true }) =
      (unrecorded l).map fun e => { e with byHost := true } := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases hr : e.kind.records with
    | true =>
      exact (unrecorded_window (e := { e with byHost := true }) hr _).trans
        (ih.trans (congrArg (List.map (fun e : Event => { e with byHost := true })) (unrecorded_window hr l)).symm)
    | false =>
      rw [unrecorded_cons hr l]
      exact (unrecorded_cons (e := { e with byHost := true }) hr _).trans (congrArg (List.cons _) ih)

theorem Strand.unrecorded_of_bare {st : Strand P} (h : st.windows = []) : st.unrecorded = st := by
  show ({ st with windows := [] } : Strand P) = st
  rw [← h]

theorem Machine.unrecorded_setStrand (m : Machine P) (st : Strand P) :
    (m.setStrand st).unrecorded = m.unrecorded.setStrand st.unrecorded := by
  have he : Strand.unrecorded ∘ (fun x : Strand P => if x.id == st.id then st else x) =
      (fun x : Strand P => if x.id == st.unrecorded.id then st.unrecorded else x) ∘ Strand.unrecorded := by
    funext x
    simp only [Function.comp_apply, Strand.unrecorded]
    by_cases h : (x.id == st.id) = true <;> simp [h]
  simp only [Machine.setStrand, Machine.unrecorded, List.map_map, he]

/-- The machine without records, with what an emission changes. -/
def Machine.withEvents (m : Machine P) (t : Array Event) (ended : List Root) (changed : List (ActId × Place)) :
    Machine P :=
  { m.unrecorded with trace := t, endedBindings := ended, memberWindows := changed }

theorem Machine.unrecorded_emit (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).unrecorded = m.unrecorded.emit s (clearKinds ks) := by
  by_cases yes : m.record = true
  · have right : m.unrecorded.emit s (clearKinds ks) = m.withEvents
        ((Kernel.unrecorded m.trace.toList).toArray ++ ((clearKinds ks).map fun k =>
          ({ strand := s, kind := k, origin := m.unrecorded.originOf s } : Event)).toArray)
        ((clearKinds ks).foldl Machine.noteBindingEvent m.endedBindings)
        ((clearKinds ks).foldl Machine.noteMemberWindow []) := ite_eq_left yes
    have emitted : m.emit s ks = { m with
        trace := m.trace ++ (ks.map fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event)).toArray
        endedBindings := ks.foldl Machine.noteBindingEvent m.endedBindings
        memberWindows := ks.foldl Machine.noteMemberWindow m.memberWindows } := ite_eq_left yes
    have left : (m.emit s ks).unrecorded = m.withEvents
        (Kernel.unrecorded (m.trace ++ (ks.map fun k =>
          ({ strand := s, kind := k, origin := m.originOf s } : Event)).toArray).toList).toArray
        (ks.foldl Machine.noteBindingEvent m.endedBindings) [] := congrArg Machine.unrecorded emitted
    have trace : (Kernel.unrecorded (m.trace ++ (ks.map fun k =>
          ({ strand := s, kind := k, origin := m.originOf s } : Event)).toArray).toList).toArray =
        (Kernel.unrecorded m.trace.toList).toArray ++ ((clearKinds ks).map fun k =>
          ({ strand := s, kind := k, origin := m.originOf s } : Event)).toArray := by
      apply Array.toList_inj.mp
      simp only [Array.toList_append, unrecorded_append, unrecorded_events]
    rw [left, right, trace, noteBindings_clear, noteMembers_clear, m.unrecorded_originOf]
  · have right : m.unrecorded.emit s (clearKinds ks) = m.withEvents (Kernel.unrecorded m.trace.toList).toArray
        ((clearKinds ks).foldl Machine.noteBindingEvent m.endedBindings)
        ((clearKinds ks).foldl Machine.noteMemberWindow []) := ite_eq_right yes
    have emitted : m.emit s ks = m.noteBindings ks := ite_eq_right yes
    have left : (m.emit s ks).unrecorded = m.withEvents (Kernel.unrecorded m.trace.toList).toArray
        (ks.foldl Machine.noteBindingEvent m.endedBindings) [] := congrArg Machine.unrecorded emitted
    rw [left, right, noteBindings_clear, noteMembers_clear]

theorem Machine.emit_trace (m : Machine P) (s : StrandId) (ks : List EvKind) :
    ∃ es, (m.emit s ks).trace.toList = m.trace.toList ++ es := by
  by_cases yes : m.record = true
  · refine ⟨ks.map fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event), ?_⟩
    have emitted : (m.emit s ks).trace =
        m.trace ++ (ks.map fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event)).toArray :=
      congrArg Machine.trace (ite_eq_left yes)
    simp only [emitted, Array.toList_append]
  · have same : m.emit s ks = m.noteBindings ks := ite_eq_right yes
    have emitted : (m.emit s ks).trace = m.trace := by rw [same]; rfl
    exact ⟨[], by rw [emitted, List.append_nil]⟩

/-! ## The step -/

namespace Unrecorded

open StepCongr

/-- The first machine is the second with its window records left out; the
second's trace goes on from `t`. -/
structure Left (t : List Event) (a b : Machine P) : Prop where
  same : a = b.unrecorded
  trace : ∃ es, b.trace.toList = t ++ es

variable {a b : Machine P} {t : List Event} {s : StrandId}

theorem Left.view {α : Type} (h : Left t a b) (f : Machine P → α) : f a = f b.unrecorded := congrArg f h.same

theorem Left.emit (h : Left t a b) (s : StrandId) {ks ks' : List EvKind} (same : ks = clearKinds ks') :
    Left t (a.emit s ks) (b.emit s ks') where
  same := by rw [h.same, same, b.unrecorded_emit]
  trace := by
    obtain ⟨es, he⟩ := h.trace
    obtain ⟨more, hm⟩ := b.emit_trace s ks'
    exact ⟨es ++ more, by rw [hm, he, List.append_assoc]⟩

theorem leftCongr (t : List Event) (s : StrandId) :
    Congr (P := P) s (Left t) (fun s t => s = t) (fun j k => j = k) (fun ws _ => ws = []) where
  stores := equalStores
  next h := congrArg (· + 1) h
  store h := h.view Machine.store
  obj h o := h.view fun m : Machine P => m.obj? o
  walk h o := h.view fun m : Machine P => m.walk? o
  counts h x := h.view fun m : Machine P => m.counts x
  lookup {_ b} h x := by
    rw [h.same, b.unrecorded_strand?]
    cases b.strand? x with
    | none => exact .absent
    | some st => exact .found st st.steps [] rfl rfl
  privateUses h g := by
    have he := h.view (fun m : Machine P => m.strands.any g.usesPrivate)
    simp only [Machine.unrecorded, List.any_map] at he
    exact he
  busy h x o := by
    have he := h.view fun m : Machine P => m.strands.any fun y => y.id != x && y.holding.contains o
    simp only [Machine.unrecorded, List.any_map] at he
    exact he
  ended h := h.view Machine.ended
  shared h := h.view Machine.shared
  hostDone h := h.view Machine.hostDone
  ends h := h.view Machine.ends
  withStore {_ _ s _} h e := by
    subst e
    exact ⟨h.view fun m => ({ m with store := s } : Machine P), h.trace⟩
  finish h v := ⟨h.view fun m => ({ m with ended := some v } : Machine P), h.trace⟩
  setObj {_ _} h {o _} _ v _ := ⟨h.view fun m : Machine P => m.setObj o v, h.trace⟩
  newObj h o v w := ⟨h.view fun m => ({ m with objects := m.objects ++ [(o, v)],
                                                walks := m.walks ++ [(o, w)] } : Machine P), h.trace⟩
  setCounts h x c := ⟨h.view fun m : Machine P => m.setCounts x c, h.trace⟩
  note h o site pt := ⟨h.view fun m : Machine P => m.noteLaunch o site pt, h.trace⟩
  push h st bare := by
    have he := h.view fun m => ({ m with strands := m.strands ++ [st.unrecorded] } : Machine P)
    refine ⟨?_, h.trace⟩
    rw [Strand.unrecorded_of_bare bare] at he
    simpa only [Machine.unrecorded, List.map_append, List.map_cons, List.map_nil,
      Strand.unrecorded_of_bare bare] using he
  key h x := ⟨h.view fun m => ({ m with members := m.members ++ [x] } : Machine P), h.trace⟩
  set {_ b} h {_ y} hs _ := by
    obtain ⟨_, _, rfl, rfl, rfl⟩ := hs
    exact ⟨(congrArg (fun m : Machine P => m.setStrand _) h.same).trans (b.unrecorded_setStrand _).symm, h.trace⟩
  emit h _ plain := h.emit s (clearKinds_plain plain).symm
  emitEnds {_ b} h acts := by
    have ends : activationEnd b.unrecorded = activationEnd b := rfl
    refine h.emit s ?_
    rw [h.same, ends]
    refine (clearKinds_plain (.flatMap fun act k mem => ?_)).symm
    obtain ⟨_, rfl⟩ := activationEnd_scope mem
    rfl
  drops h acts := ⟨h.view (·.dropActivations acts), h.trace⟩
  retryWindows _ {_ _} h := by cases h; rfl
  retire h g := by
    refine ⟨?_, h.trace⟩
    have eq := h.view (fun m => g.retire m)
    simp only [GuardAttempt.retire, List.any_map, Machine.setCounts, Machine.unrecorded, List.filter_map, List.map_map] at eq ⊢
    exact eq
  commits h es := ⟨h.view fun m : Machine P => commit m es, h.trace⟩

theorem leftRows [Code C P] [Code D P] [RecordFree D P] {d : D} {c : C}
    (same : Code.rowAt (P := P) d = Code.rowAt c) (t : List Event) (s : StrandId) :
    Rows (P := P) s (Left t) (fun s t => s = t) (fun j k => j = k) (fun ws _ => ws = []) d c where
  rowAt := same
  records {a b u v} h hT st _ k ws _ hw f callers ctl evs run := by
    obtain rfl : ws = [] := hw
    have none_ : a.memberWindows = [] := h.view Machine.memberWindows
    rw [rowStamp_bare d none_ u (st := { st with steps := k, windows := [] }) rfl, WindowStamp.kinds_none,
      windowBoundary_bare d a.store u (st := { st with steps := k, windows := [] }) rfl, windowStrand_none]
    exact ⟨((leftCongr t s).withStore h hT).emit s
      (clearKinds_stamp _ (execRow_plain _ run fun _ mem => by cases mem)).symm, rfl⟩

theorem exhausted (m : Machine P) (env : Env) : m.unrecorded.exhausted env = m.exhausted env := by
  unfold Machine.exhausted Machine.unrecorded
  rw [List.any_map]
  rfl

theorem markHost {m n : Machine P} {es : List Event} (tr : n.trace.toList = m.trace.toList ++ es) :
    (n.markHost m.trace.size).unrecorded = n.unrecorded.markHost m.unrecorded.trace.size := by
  have left := Machine.markHost_append tr
  have there : n.unrecorded.trace.toList = m.unrecorded.trace.toList ++ unrecorded es := by
    show (unrecorded n.trace.toList).toArray.toList = (unrecorded m.trace.toList).toArray.toList ++ _
    simp only [tr, unrecorded_append]
  have right := Machine.markHost_append there
  have traces : (unrecorded (n.markHost m.trace.size).trace.toList).toArray =
      (n.unrecorded.markHost m.unrecorded.trace.size).trace := by
    apply Array.toList_inj.mp
    rw [right, List.toList_toArray, left, unrecorded_append, unrecorded_mark]
    rfl
  exact congrArg (fun t => ({ n.unrecorded with trace := t } : Machine P)) traces

end Unrecorded

open Unrecorded

/-- A step from a machine with its window records left out, of a code that
names no window operation, is the step of a code with the same rows from the
machine itself, to the machine that step reaches with its records left
out. -/
theorem stepAt_unrecorded_of [Code C P] [Code D P] [RecordFree D P] {d : D} {c : C}
    (same : Code.rowAt (P := P) d = Code.rowAt c) (env : Env) (m : Machine P) (src : StepSource) :
    stepAt d env m.unrecorded src = (stepAt c env m src).map Machine.unrecorded := by
  have start : Left m.trace.toList m.unrecorded m := ⟨rfl, [], (List.append_nil _).symm⟩
  have hx := Unrecorded.exhausted m env
  have may : m.unrecorded.hostMay env = m.hostMay env := by
    unfold Machine.hostMay
    rw [hx]
    rfl
  cases src with
  | strand s =>
    rcases (leftCongr m.trace.toList s).by (leftRows same _ s) start env hx with ⟨left, right⟩ | ⟨_, _, h, left, right⟩
    · show stepBy d env m.unrecorded s = (stepBy c env m s).map _
      simp only [left, right, Option.map_none]
    · show stepBy d env m.unrecorded s = (stepBy c env m s).map _
      simp only [left, right, Option.map_some, h.same]
  | host s =>
    simp only [stepAt, may]
    split
    · rcases (leftCongr m.trace.toList s).production start env with
        ⟨left, right⟩ | ⟨u, v, st, k, ws, md, h, ⟨hk, hw⟩, _, left, right⟩
      · simp only [left, right, Option.map_none]
      · obtain rfl : k = st.steps := hk
        obtain rfl : ws = [] := hw
        obtain ⟨es, tr⟩ := h.trace
        rw [left, right, h.same, ← Unrecorded.markHost tr]
        exact congrArg (fun x : Machine P => some (commit x [.host]))
          (Machine.unrecorded_setStrand (v.markHost m.trace.size) { st with mode := md }).symm
    · rfl
  | terminate =>
    simp only [stepAt, may]
    split
    · unfold terminateStep
      cases env.inputs.termination with
      | none => rfl
      | some at_ =>
        obtain ⟨k, status⟩ := at_
        by_cases le : k ≤ m.hostDone
        · have there : k ≤ m.unrecorded.hostDone := le
          simp only [ite_eq_left le, ite_eq_left there, Option.map_some]
          have traces : (if m.unrecorded.record then m.unrecorded.trace.push
                { strand := [], kind := .hostTermination status, origin := [], byHost := true }
              else m.unrecorded.trace) =
              (unrecorded (if m.record then m.trace.push
                { strand := [], kind := .hostTermination status, origin := [], byHost := true }
              else m.trace).toList).toArray := by
            show (if m.record then _ else _) = _
            cases m.record with
            | false => rfl
            | true =>
              apply Array.toList_inj.mp
              show (m.unrecorded.trace.push _).toList = unrecorded (m.trace.push _).toList
              rw [Array.toList_push, Array.toList_push, unrecorded_append]
              rfl
          exact congrArg (fun t => some (commit ({ m.unrecorded with
            ended := some [status]
            endedByHost := true
            trace := t } : Machine P) [.host, .ending])) traces
        · have there : ¬ k ≤ m.unrecorded.hostDone := le
          simp only [ite_eq_right le, ite_eq_right there, Option.map_none]
    · rfl

theorem stepAt_unrecorded [Code C P] (c : C) (env : Env) (m : Machine P) (src : StepSource) :
    stepAt (Recordless.mk c) env m.unrecorded src = (stepAt c env m src).map Machine.unrecorded :=
  stepAt_unrecorded_of (d := Recordless.mk c) (c := c) rfl env m src

/-- An execution starts with no window record. -/
theorem Machine.start_unrecorded [Code C P] (c : C) :
    (Machine.start c : Machine P).unrecorded = Machine.start c := by
  have plain : ∀ e ∈ (Machine.start c : Machine P).trace.toList, e.kind.plain = true := by
    intro e mem
    have mem : e ∈ (startEvents (Code.entryStart (P := P) c)).map fun k =>
      ({ strand := [], kind := k, origin := [] } : Event) := mem
    obtain ⟨k, here, rfl⟩ := List.mem_map.mp mem
    rcases List.mem_append.mp here with mem | mem
    · obtain ⟨_, _, mem⟩ := List.mem_flatMap.mp mem
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · rw [(List.mem_replicate.mp mem).2]
        rfl
    · exact StepCongr.Plain.binds _ _ _ mem
  exact congrArg (fun t => ({ (Machine.start c : Machine P) with trace := t } : Machine P))
    (congrArg List.toArray (unrecorded_of_plain plain))

theorem Machine.start_recordless [Code C P] (c : C) :
    (Machine.start (Recordless.mk c) : Machine P) = Machine.start c := rfl

/-- What the code with its window operations left out reaches from a machine
without records. -/
theorem Reaches.unrecorded [Code C P] {c : C} {env : Env} {m n : Machine P} (h : Reaches c env m n) :
    Reaches (Recordless.mk c) env m.unrecorded n.unrecorded := by
  induction h with
  | refl m => exact .refl _
  | step m m' m'' src one _ ih =>
    exact .step _ m'.unrecorded _ src ((stepAt_unrecorded c env m src).trans (congrArg (Option.map _) one)) ih

theorem Reaches.start_unrecorded [Code C P] {c : C} {env : Env} {m : Machine P}
    (h : Reaches c env (Machine.start c) m) :
    Reaches (Recordless.mk c) env (Machine.start (Recordless.mk c)) m.unrecorded := by
  have h := h.unrecorded
  rw [Machine.start_unrecorded] at h
  exact h

/-- Each step of a code without its window operations, from a machine with
the records left out, is one of the code. -/
theorem stepAt_of_unrecorded [Code C P] {c : C} {env : Env} {m x : Machine P} {src : StepSource}
    (h : stepAt (Recordless.mk c) env m.unrecorded src = some x) :
    ∃ n, stepAt c env m src = some n ∧ n.unrecorded = x := by
  rw [stepAt_unrecorded] at h
  exact Option.map_eq_some_iff.mp h

/-- An execution of a code that names no window operation holds no window
record. -/
theorem reached_bare [Code C P] [RecordFree C P] {c : C} {env : Env} {m : Machine P}
    (h : Reaches c env (Machine.start c) m) : m.unrecorded = m := by
  have keeps : ∀ {m n : Machine P}, Reaches c env m n → m.unrecorded = m → n.unrecorded = n := by
    intro m n h
    induction h with
    | refl m => exact id
    | step m m' m'' src one _ ih =>
      intro bare
      refine ih ?_
      have there := stepAt_unrecorded_of (d := c) (c := c) rfl env m src
      rw [bare, one] at there
      exact (Option.some.inj there).symm
  exact keeps h (Machine.start_unrecorded c)

theorem Machine.bare_members {m : Machine P} (h : m.unrecorded = m) : m.memberWindows = [] :=
  (congrArg Machine.memberWindows h).symm

theorem Machine.bare_strand {m : Machine P} (h : m.unrecorded = m) {s : StrandId} {st : Strand P}
    (found : m.strand? s = some st) : st.windows = [] := by
  have there := m.unrecorded_strand? s
  rw [h, found] at there
  exact congrArg Strand.windows (Option.some.inj there)

theorem Machine.bare_event {m : Machine P} (h : m.unrecorded = m) {e : Event} (mem : e ∈ m.trace.toList) :
    e.kind.plain = true := by
  have there : Kernel.unrecorded m.trace.toList = m.trace.toList := congrArg (fun x : Machine P => x.trace.toList) h
  rw [← there] at mem
  obtain ⟨d, inside, rfl⟩ := List.mem_map.mp mem
  have kept := (List.mem_filter.mp inside).2
  obtain ⟨s, k, o, host⟩ := d
  cases k <;> first | rfl | exact (Bool.false_ne_true kept).elim

/-- From a machine that holds no record, a row in no call of a supplied window
operation is the row of the code with its window operations left out. -/
theorem rowStep_recordless [Code C P] (c : C) (env : Env) {m : Machine P} (none_ : m.memberWindows = [])
    {st : Strand P} (bare : st.windows = [])
    (named : ∀ f callers, st.frames = f :: callers → appliesNoWindow c f callers = true) :
    rowStep c env m st = rowStep (Recordless.mk c) env m st := by
  cases frames : st.frames with
  | nil =>
    unfold rowStep
    simp only [frames]
  | cons f callers =>
    cases run : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
    | stuck why =>
      have run' : execRow st.reach (Code.rowAt (Recordless.mk c) f.point f.act) m.store [] = .stuck why := run
      unfold rowStep
      simp only [frames, run, run']
    | ok store evs ctl =>
      rw [rowStep_unapplied c env none_ bare (named f callers frames) frames run]
      exact (rowStep_bare (Recordless.mk c) env none_ bare frames run).symm

/-- A machine that holds no record keeps holding none across a step of a
strand whose row, where it runs one, is in no call of a supplied window
operation. -/
theorem stepBy_holds_none [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId}
    (bare : m.unrecorded = m)
    (named : ∀ st, m.ended = none → m.strand? s = some st → st.pending = [] → st.mode = .run →
      ∀ f callers, st.frames = f :: callers → appliesNoWindow c f callers = true)
    (step : stepBy c env m s = some m') : m'.unrecorded = m' := by
  have strand : stepStrand c env m s = stepStrand (Recordless.mk c) env m s := by
    unfold stepStrand
    cases live : m.ended with
    | some _ => rfl
    | none =>
      cases found : m.strand? s with
      | none => rfl
      | some st =>
        dsimp only
        split
        · rfl
        · split
          · rfl
          · cases pending : st.pending with
            | cons => rfl
            | nil =>
              cases mode : st.mode with
              | run =>
                have same := rowStep_recordless c env (Machine.bare_members bare)
                  (st := { st with steps := st.steps + 1 }) (Machine.bare_strand (st := st) bare found)
                  (named st live found pending mode)
                rw [pending, mode] at same
                exact same
              | _ => rfl
  have same : stepBy (Recordless.mk c) env m s = some m' := by
    rw [← step]
    unfold stepBy
    rw [strand]
  have there : stepBy (Recordless.mk c) env m.unrecorded s = (stepBy c env m s).map Machine.unrecorded :=
    stepAt_unrecorded c env m (.strand s)
  rw [bare, same, step] at there
  exact (Option.some.inj there).symm

/-- The host's steps keep a machine without records so. -/
theorem stepAt_holds_none [Code C P] {c : C} {env : Env} {m m' : Machine P} {src : StepSource}
    (bare : m.unrecorded = m) (host : ∀ s, src ≠ .strand s) (step : stepAt c env m src = some m') :
    m'.unrecorded = m' := by
  have same : stepAt (Recordless.mk c) env m src = some m' := by
    cases src with
    | strand s => exact absurd rfl (host s)
    | host | terminate => exact step
  have there := stepAt_unrecorded c env m src
  rw [bare, same, step] at there
  exact (Option.some.inj there).symm

/-- An emission of events that are no records keeps a machine without records so. -/
theorem Machine.emit_holds_none {m : Machine P} (bare : m.unrecorded = m) (s : StrandId) {ks : List EvKind}
    (plain : StepCongr.Plain ks) : (m.emit s ks).unrecorded = m.emit s ks := by
  rw [m.unrecorded_emit, clearKinds_plain plain, bare]

end Kernel
