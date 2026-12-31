module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.ConcurrencyProof.ChildQueue
public import Whitefoot.ConcurrencyProof.HeldApart
public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.ConcurrencyProof.Invariants
public import Whitefoot.ConcurrencyProof.JoinWrites
public import Whitefoot.ConcurrencyProof.MemberOtherSteps
public import Whitefoot.ConcurrencyProof.ObjectRoots
public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.OwnProofs.RowSteps

/-!
# What a strand's holding admits and excludes (block G2 of part L12, #829)

`readOnlyNeverWrites` proves `ReadOnlyNeverWrites` [SHARE-1, SHARE-2]. Every
write a step of a strand makes has a source the machine before the step shows
(`Source`): the strand's own write holdings admit it, it is the root of an
object the step creates, it is the release the strand owes first, or it is of
the end of life the strand owes first, which consumes the object's root and
gives its state to a place the strand's write holdings admit. A read-only
statement and the members within it have no write holding, so none of these
is a live held object's state. The sources come from one instance of the walk
over every kind of step (`writesWalk`, `writesHost`).

`atomicExclusive` proves `AtomicExclusive` [SHARE-3]. Its first half is
`heldApart` (`ConcurrencyProof/HeldApart.lean`). For its second half,
`holderPrefixesMembers` (`ConcurrencyProof/Invariants.lean`) gives each of the
two strands a holder whose id prefixes its own, and the first half makes the
two holders one strand.

`FrozenNeverChanges` is proved in `MemberObjectPlaces.lean` (#1130), as an
instance of `FrozenRootKept`.
-/

@[expose] public section


namespace Kernel
namespace Holding

open JoinWrites

variable {C P : Type}

/-! ## The sources of a step's writes -/

/-- Where `p` is in an object's state, that object is one of `hs`. -/
def Allowed (hs : List ObjId) (p : Place) : Prop := ∀ o, p.root = .state o → o ∈ hs

theorem Allowed.of_admitted {a : Access} {hs : List ObjId} (h : a.admitted hs = true) :
    Allowed hs a.place := by
  intro o e
  simpa [Access.admitted, e] using h

/-- Why a step of strand `s` from `a` may write place `p`. -/
inductive Source (s : StrandId) (a : Machine P) : Place → Prop
  /-- The strand's write holdings admit it. -/
  | held {x : Strand P} {p : Place} : a.strand? s = some x → Allowed x.writes p → Source s a p
  /-- It is the root of an object numbered past those its origin created. -/
  | created {kind : ObjKind} {o : ObjId} : (a.counts o.1).creations ≤ o.2 →
      Source s a ⟨kind.root o, []⟩
  /-- The strand owes its release first. -/
  | released {x : Strand P} {p : Place} {walk : Owned → List ObjId} {rest : List Pending} :
      a.strand? s = some x → x.pending = .release p walk :: rest → Source s a p
  /-- It is the root of the object whose end of life the strand owes first. -/
  | ended {x : Strand P} {o : ObjId} {ob : Obj} {r : Option Place} {rest : List Pending} :
      a.strand? s = some x → x.pending = .endOfLife o r :: rest → a.obj? o = some ob →
      Source s a ⟨ob.kind.root o, []⟩
  /-- It receives the state of the object whose end of life the strand owes
  first. -/
  | received {x : Strand P} {o : ObjId} {p : Place} {rest : List Pending} :
      a.strand? s = some x → x.pending = .endOfLife o (some p) :: rest → Source s a p

/-- Each place that a strand's owed end of life gives a state to is one the
strand's write holdings admit. -/
def Receives (t : Strand P) : Prop :=
  ∀ o d, Pending.endOfLife o (some d) ∈ t.pending → Allowed t.writes d

/-- An event that writes only places where `W` holds. -/
def WritesTo (W : Place → Prop) (k : EvKind) : Prop :=
  ∀ a, k = .access a → a.writes = true → W a.place

/-- The trace grows by events that write only places where `W` holds. A
`Log` says as much of the places they read. -/
def Wrote (W : Place → Prop) (l r : Array Event) : Prop :=
  ∃ more, r.toList = l.toList ++ more ∧ ∀ e ∈ more, WritesTo W e.kind

namespace Wrote

variable {W : Place → Prop} {l r t : Array Event}

theorem of_log (h : Log W l r) : Wrote W l r := by
  obtain ⟨more, eq, ok⟩ := h
  refine ⟨more, eq, fun e he a ka _ => ?_⟩
  have checked := ok e he
  rw [ka] at checked
  exact checked

theorem trans (h : Wrote W l r) (g : Wrote W r t) : Wrote W l t := by
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, hb, eb⟩ := g
  exact ⟨a ++ b, by rw [hb, ha, List.append_assoc],
    fun e he => (List.mem_append.mp he).elim (ea e) (eb e)⟩

theorem emit (m : Machine P) (s : StrandId) (ks : List EvKind) (ok : ∀ k ∈ ks, WritesTo W k) :
    Wrote W m.trace (m.emit s ks).trace := by
  unfold Machine.emit
  split
  · refine ⟨ks.map (fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event)),
      by simp, ?_⟩
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact ok k hk
  · exact ⟨[], (List.append_nil _).symm, by simp⟩

end Wrote

/-! ## The operations that give a place or queue an end of life -/

section Operations

variable {W : Place → Prop} {m n : Machine P} {s : StrandId} {hs : List ObjId} {qs : List Pending}

/-- Each write of a row is admitted under the write holdings of its reach. -/
theorem rowWrites {r : StrandReach} {row : Row P} {a b : Store} {evs : List RowEvent}
    {ctl : Control P} (h : execRow r row a [] = .ok b evs ctl) :
    ∀ x ∈ RowEvent.accesses evs, x.writes = true → Allowed r.writeHolding x.place := by
  intro x hx w
  exact .of_admitted (row_admitted h x hx fun read => by simp [Access.writes, read] at w)

theorem rowWritesTo {r : StrandReach} {row : Row P} {a b : Store} {evs : List RowEvent}
    {ctl : Control P} (h : execRow r row a [] = .ok b evs ctl)
    (fits : ∀ p, Allowed r.writeHolding p → W p) :
    ∀ k ∈ evs.map RowEvent.toEvKind, WritesTo W k := by
  intro k hk x kx w
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  cases e with
  | access y v =>
    have same : y = x := EvKind.access.inj kx
    subst same
    exact fits _ (rowWrites h _ (List.mem_filterMap.mpr ⟨_, he, rfl⟩) w)
  | refBind => simp [RowEvent.toEvKind] at kx

theorem stampedWritesTo {es : List RowEvent} {w : WindowStamp}
    (h : ∀ k ∈ es.map RowEvent.toEvKind, WritesTo W k) :
    ∀ k ∈ w.kinds es, WritesTo W k := by
  intro k hk a eq writes
  subst k
  obtain ⟨x, mem, rfl⟩ := w.mem.mp hk
  obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp mem
  cases e <;> cases eq
  exact h _ (List.mem_map_of_mem he) _ rfl writes

theorem stillWritesTo {ks : List EvKind} (h : ∀ k ∈ ks, k.writes = false) :
    ∀ k ∈ ks, WritesTo W k := by
  intro k hk a ka w
  have still := h k hk
  rw [ka] at still
  have no : a.writes = false := still
  rw [no] at w
  cases w

theorem createAdmitted {o : ObjId} {kind : ObjKind} {walk : Owned → List ObjId} {v : Owned}
    {p : Place} (h : Kernel.create m s hs o kind walk v p = .ok n) : Allowed hs p := by
  unfold Kernel.create at h
  dsimp only at h
  exact .of_admitted (writeAdmitted h)

theorem shareAdmitted {o : ObjId} {p : Place} (h : Kernel.share m s hs o p = .ok n) :
    Allowed hs p := by
  unfold Kernel.share at h
  split at h
  · split at h
    · exact .of_admitted (writeAdmitted h)
    · cases h
  · cases h

theorem beginLog {o : ObjId} (h : beginStatement m s o = .ok n) : Log W m.trace n.trace := by
  unfold beginStatement at h
  split at h
  · split at h
    · cases h
      exact Log.emit (by rfl) _ _ (quiet (by simp))
    · cases h
  · cases h

/-- The end of life the last end of a handle queues gives the state to the
receiver that end was given. -/
theorem endHandle_receiver {o : ObjId} {r : Option Place} (h : endHandle m s o r = .ok (n, qs)) :
    ∀ i d, Pending.endOfLife i (some d) ∈ qs → r = some d := by
  unfold endHandle at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        intro i d hq
        have e := List.mem_singleton.mp hq
        injection e with _ e
        split at e
        · exact e.symm
        · cases e
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        intro i d hq
        cases hq

theorem completeLog {os : List ObjId} (h : completeStatement m s os = .ok (n, qs)) :
    Log W m.trace n.trace ∧ ∀ i d, Pending.endOfLife i (some d) ∉ qs := by
  induction os generalizing m n qs with
  | nil =>
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Log.refl, fun _ _ hq => by cases hq⟩
  | cons o os ih =>
    rw [completeStatement] at h
    split at h
    · cases h
    · next u p first =>
      split at h
      · cases h
      · next v q rest =>
        cases h
        obtain ⟨l1, _, _⟩ := endHandleLog (W := W) first
        obtain ⟨l2, none⟩ := ih rest
        refine ⟨((Log.emit (by rfl) _ _ (quiet (by simp))).trans l1).trans l2, fun i d hq => ?_⟩
        rcases List.mem_append.mp hq with hq | hq
        · cases endHandle_receiver first i d hq
        · exact none i d hq

theorem closeLog {handle dest : Place} (h : Kernel.close m s hs handle dest = .ok (n, qs))
    (fits : ∀ p, Allowed hs p → W p) :
    Log W m.trace n.trace ∧ ∀ i d, Pending.endOfLife i (some d) ∈ qs → Allowed hs d := by
  unfold Kernel.close at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i o store defined admitted _ _
  obtain ⟨l, _, _⟩ := endHandleLog (W := W) h
  have own : Allowed hs handle := .of_admitted (Bool.and_eq_true_iff.mp defined).2
  refine ⟨(Log.emit (by rfl) _ _ ?_).trans l, fun i d hq => ?_⟩
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact fits _ own
    · trivial
  · cases endHandle_receiver h i d hq
    exact .of_admitted admitted

/-- What an end of life does: the object's life ends, the release it queues
receives nothing, and it writes only the object's root and its receiver. -/
theorem lifeStep {o : ObjId} {r : Option Place} (h : endOfLife m s o r = .ok (n, qs)) :
    ∃ ob, m.obj? o = some ob ∧ n.obj? o = some { ob with live := false } ∧
      (∀ i d, Pending.endOfLife i (some d) ∉ qs) ∧
      ∀ W : Place → Prop, W ⟨ob.kind.root o, []⟩ → (∀ d, r = some d → W d) →
        Log W m.trace n.trace := by
  have kept : ∀ (u : Machine P) (t : Store), ({ u with store := t } : Machine P).obj? o = u.obj? o :=
    fun _ _ => rfl
  have dead : ∀ (ob : Obj) (ks : List EvKind), m.obj? o = some ob →
      ((m.setObj o { ob with live := false }).emit s ks).obj? o = some { ob with live := false } := by
    intro ob ks found
    rw [HeldLive.obj?_emit, HeldLive.obj?_setObj_self, found]
    rfl
  unfold endOfLife at h
  split at h
  · cases h
  · next ob found =>
    refine ⟨ob, found, ?_⟩
    split at h
    · cases h
    · dsimp only at h
      cases r with
      | none =>
        dsimp only at h
        split at h
        · cases h
          exact ⟨dead ob _ found, by simp, fun W _ _ => Log.emit (by rfl) _ _ (quiet (by simp))⟩
        · cases h
      | some d =>
        dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h
              refine ⟨?_, by simp, fun W root receiver => ?_⟩
              · rw [HeldLive.obj?_emit, kept]
                exact dead ob _ found
              · refine Log.trans (Log.emit (m := m.setObj o { ob with live := false }) (by rfl) s
                  [.endOfLife o true] (quiet (by simp))) (Log.emit (by rfl) _ _ ?_)
                intro k hk
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                rcases hk with rfl | rfl
                · exact root
                · exact receiver d rfl

end Operations

/-! ## The walk -/

/-- What a step of strand `s` from `a` has written so far: each write has a
source at `a`, and the strands' owed ends of life still give states only to
places their strands' write holdings admit. -/
structure Writes (s : StrandId) (a m : Machine P) : Prop where
  receives : (∀ t ∈ a.strands, Receives t) → ∀ t ∈ m.strands, Receives t
  log : Wrote (Source s a) a.trace m.trace

namespace Writes

variable {s : StrandId} {a m n : Machine P}

theorem refl (s : StrandId) (a : Machine P) : Writes s a a := ⟨fun h => h, .of_log Log.refl⟩

/-- Every strand is an earlier one or owes nothing. -/
theorem grow (h : Writes s a m) (new : ∀ t ∈ n.strands, t ∈ m.strands ∨ t.pending = [])
    (l : Log (Source s a) m.trace n.trace) : Writes s a n := by
  refine ⟨fun good t ht => ?_, h.log.trans (.of_log l)⟩
  rcases new t ht with old | none
  · exact h.receives good t old
  · intro o d hq
    rw [none] at hq
    cases hq

theorem wrote (h : Writes s a m) (e : n.strands = m.strands)
    (l : Wrote (Source s a) m.trace n.trace) : Writes s a n :=
  ⟨fun good t ht => h.receives good t (by rw [← e]; exact ht), h.log.trans l⟩

theorem keep (h : Writes s a m) (e : n.strands = m.strands)
    (l : Log (Source s a) m.trace n.trace) : Writes s a n :=
  h.wrote e (.of_log l)

theorem set (h : Writes s a m) {st : Strand P}
    (new : (∀ t ∈ a.strands, Receives t) → Receives st) : Writes s a (m.setStrand st) := by
  refine ⟨fun good t ht => ?_, h.log⟩
  rcases FrameStep.setStrand_mem ht with rfl | old
  · exact new good
  · exact h.receives good t old

end Writes

theorem writes_reach {x st : Strand P} (e : st.reach = x.reach) : st.writes = x.writes := by
  unfold Strand.writes
  rw [e]

theorem writesWalk [Code C P] (c : C) (env : Env) (s : StrandId) :
    StepWalk c env s (Writes (P := P) s) where
  pending := by
    intro a n x st p es h hs ok hid hp hfr hsteps hm same
    have mem : x ∈ a.strands := List.mem_of_find?_eq_some hs
    have own : st.writes = x.writes := writes_reach same.reach
    -- What the strand still owes, it owed at `a`.
    have rest : (∀ t ∈ a.strands, Receives t) → ∀ o d,
        Pending.endOfLife o (some d) ∈ st.pending → Allowed st.writes d := by
      intro good o d hq
      rw [own]
      exact good x mem o d (by rw [hp]; exact List.mem_cons_of_mem _ hq)
    cases p with
    | release q w =>
      cases hr : Kernel.release w a st.id q with
      | error _ => simp [pendingStep, hr] at ok
      | ok res =>
        obtain ⟨b, more⟩ := res
        simp only [pendingStep, hr] at ok
        cases ok
        refine (h.keep (release_strands hr) (releaseLog (W := Source s a) hr (.released hs hp)).1).set
          fun good o d hq => ?_
        change _ ∈ more ++ st.pending at hq
        rcases List.mem_append.mp hq with new | old
        · obtain ⟨_, e⟩ := ChildEvents.release_pending hr _ new
          cases e
        · exact rest good o d old
    | endOfLife o rcv =>
      cases hr : endOfLife a st.id o rcv with
      | error _ => simp [pendingStep, hr] at ok
      | ok res =>
        obtain ⟨b, more⟩ := res
        simp only [pendingStep, hr] at ok
        cases ok
        obtain ⟨ob, found, _, none, log⟩ := lifeStep hr
        refine (h.keep (endOfLife_strands hr)
          (log (Source s a) (.ended hs hp found) fun d e =>
            .received (rest := st.pending) hs (by rw [hp, e]))).set
          fun good i d hq => ?_
        change _ ∈ more ++ st.pending at hq
        rcases List.mem_append.mp hq with new | old
        · exact (none i d new).elim
        · exact rest good i d old
    | drop act =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
      · cases ok
        refine (h.keep (by rw [Machine.dropActivation_strands, Machine.emit_strands]) ?_).set
          fun good o d hq => rest good o d hq
        exact Log.drop (Log.emit (by rfl) _ _ (quiet (endQuiet _ _))) _
  row := by
    intro a r code t evs ctl y stamp h run own _
    obtain ⟨x, hs, rfl⟩ := own
    refine h.wrote (by rw [Machine.noteClaims_strands, Machine.emit_strands]) ?_
    rw [PlaceFrame.trace_note]
    exact Wrote.emit { a with store := t } y _ (stampedWritesTo (rowWritesTo run fun p al => .held hs al))
  set := fun h _ _ owes _ _ _ _ _ => h.set fun _ o d hq => (owes o _ hq).elim
  emit := fun h _ still _ => h.wrote (Machine.emit_strands _ _ _)
    (Wrote.emit _ _ _ (stillWritesTo still))
  ended := fun h => h.keep rfl Log.refl
  drop := fun h _ _ => h.keep rfl Log.refl
  write := by
    intro a m n y hs p v h ok own
    obtain ⟨x, hsx, rfl⟩ := own
    exact h.keep (lifecycleWrite_strands ok)
      (writeLog (W := Source s a) ok (.held hsx (.of_admitted (writeAdmitted ok)))).1
  counts := fun h _ _ _ _ => h.keep rfl Log.refl
  call := fun h _ _ => h.keep (by rw [OwnStep.setCounts_strands, Machine.emit_strands] <;> rfl)
    (Log.setCounts (Log.emit (by rfl) _ _ (quiet (bindQuiet _ _))) _ _)
  start := by
    intro a m y o entry args dest walk h ho hx source
    refine h.grow (fun t ht => ?_) (Log.emit (by rfl) _ _ (quiet fun b hb => ?_))
    · rw [Machine.emit_strands] at ht
      change t ∈ m.strands ++ _ at ht
      rcases List.mem_append.mp ht with old | new
      · exact .inl old
      · obtain rfl := List.mem_singleton.mp new
        exact .inr rfl
    · rcases List.mem_cons.mp hb with hb | hb
      · cases hb
      · exact bindQuiet _ _ b hb
  launch := by
    intro a m y o site cells r i entries h ho hx
    obtain ⟨l, new⟩ := startLog (W := Source s a) m y o site cells r i entries
    refine h.grow (fun t ht => ?_) l
    rcases new t ht with old | ⟨⟨_, _, none, _⟩, _⟩
    · exact .inl old
    · exact .inr none
  inOrder := by
    intro a m o site i entries h ho hx
    obtain ⟨tr, st, _⟩ := inOrderSame m o site i entries
    exact h.keep st (by rw [tr]; exact Log.refl)
  create := by
    intro a m n y hs o k w v p h ho ok source own first
    obtain ⟨x, hsx, rfl⟩ := own
    refine h.keep (by rw [OwnStep.setCounts_strands, create_strands ok])
      (Log.setCounts (createLog (W := Source s a) ok (.created ?_) (.held hsx (createAdmitted ok))).1 _ _)
    show (a.counts o).creations ≤ (m.counts o).creations
    rw [first]
    exact Nat.le_refl _
  share := by
    intro a m n y hs i p h ok own _
    obtain ⟨x, hsx, rfl⟩ := own
    exact h.keep (OwnStep.share_strands ok) (shareLog (W := Source s a) ok (.held hsx (shareAdmitted ok))).1
  close := by
    intro a m n y hs hd d pend x st h ok hsx hid hp fr adv mode same own reach take
    rw [own] at ok
    obtain ⟨l, admits⟩ := closeLog (W := Source s a) ok fun p al => .held hsx al
    refine (h.keep (OwnStep.close_strands ok) l).set fun _ o r hq => ?_
    rw [writes_reach reach]
    exact admits o r (by rw [← hp]; exact hq)
  begin := fun h ok _ => h.keep (OwnStep.begin_strands ok) (beginLog ok)
  complete := by
    intro a m n y os pend x st h ok hsx hid hp fr adv mode same take
    obtain ⟨l, none⟩ := completeLog (W := Source s a) ok
    exact (h.keep (OwnStep.complete_strands _ ok) l).set
      fun _ o d hq => (none o d (by rw [← hp]; exact hq)).elim
  reduce := by
    intro a m n y r acts i cells h ok own
    obtain ⟨x, hsx, rfl⟩ := own
    exact h.keep (OwnStep.reduceCells_strands _ ok)
      (reducesLog (W := Source s a) ok (fun _ _ _ _ _ admitted => .held hsx (.of_admitted admitted))
        fun act _ j path => .held hsx fun o e => by simp [copyPlace, Place.binding] at e).1
  results := by
    intro a m n y r ids h ok own
    obtain ⟨x, hsx, rfl⟩ := own
    exact h.keep (OwnStep.joinResults_strands _ ok)
      (resultsLog ok fun p admitted => .held hsx (.of_admitted admitted))
  commit := fun h => h.keep rfl Log.refl
  note := fun h => h.keep rfl Log.refl

theorem writesHost (s : StrandId) : HostWalk s (Writes (P := P) s) where
  mark := by
    intro a m h
    refine ⟨h.receives, ?_⟩
    obtain ⟨more, eq, ok⟩ := h.log
    refine ⟨_, Machine.markHost_append eq, fun e he => ?_⟩
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp he
    exact ok old hold
  produced := fun {_ _ x _} _ h get _ _ => h.set fun good =>
    (good x (List.mem_of_find?_eq_some get) : Receives x)
  hostEnded := by
    intro a m v h
    refine h.keep rfl ?_
    show Log (Source s a) m.trace (if m.record then _ else _)
    split
    · refine ⟨[{ strand := [], kind := .hostTermination v, origin := [], byHost := true }],
        by simp, fun e he => ?_⟩
      obtain rfl := List.mem_singleton.mp he
      trivial
    · exact Log.refl

/-- At every machine an execution reaches, a strand's owed ends of life give
states only to places the strand's write holdings admit. -/
theorem receives_reached [Code C P] {c : C} {env : Env} {m : Machine P}
    (reach : Reaches c env (Machine.start c) m) : ∀ t ∈ m.strands, Receives t := by
  refine reaches_invariant (fun m : Machine P => ∀ t ∈ m.strands, Receives t) ?_
    (fun a b src _ good step => ?_) reach
  · intro t ht o d hq
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at ht
    subst ht
    cases hq
  · exact (StepWalk.source (writesWalk c env src.concerns) (writesHost src.concerns)
      (.refl _ _) step).receives good

/-- Every write of a strand's step has a source at the machine it is taken
from. -/
theorem write_source [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId}
    (step : stepBy c env m s = some m') {e : Event} (he : e ∈ stepEvents m m') {a : Access}
    (ka : e.kind = .access a) (w : a.writes = true) : Source s m a.place := by
  obtain ⟨more, eq, ok⟩ := ((writesWalk c env s).step (.refl s m) step).log
  refine ok e ?_ a ka w
  unfold stepEvents at he
  rw [eq, show m.trace.size = m.trace.toList.length by simp, List.drop_left] at he
  exact he

theorem head_mem {α : Type} {l t : List α} {a : α} (h : l = a :: t) : a ∈ l := by
  rw [h]
  exact List.mem_cons_self

theorem root_state {kind : ObjKind} {i o : ObjId} (h : kind.root i = .state o) : i = o := by
  cases kind <;> simp [ObjKind.root] at h
  exact h

/-- After the end of life a strand owes first, the object's life has ended. -/
theorem ended_after [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId} {x : Strand P}
    {o : ObjId} {r : Option Place} {rest : List Pending} (step : stepBy c env m s = some m')
    (hs : m.strand? s = some x) (hp : x.pending = .endOfLife o r :: rest) :
    ∃ ob, m'.obj? o = some ob ∧ ob.live = false := by
  obtain ⟨n, eff, raw⟩ := stepBy_next step
  have eq := ReplaySteps.commitOf step raw
  obtain ⟨live, ⟨y, hy, active⟩, room⟩ := stepStrand_next_shape raw
  rw [hs] at hy
  cases hy
  rw [stepStrand_pending live hs active room hp] at raw
  cases hr : endOfLife m x.id o r with
  | error _ => simp [pendingStep, hr] at raw
  | ok res =>
    obtain ⟨b, more⟩ := res
    simp only [pendingStep, hr] at raw
    cases raw
    obtain ⟨ob, _, dead, _⟩ := lifeStep hr
    rw [eq]
    exact ⟨_, dead, rfl⟩

end Holding

open Holding in
/-- [SHARE-1, SHARE-2]: a strand whose statement is on a read-only handle, or
a member within such a statement, writes no part of its object's state while
the object lives. -/
theorem readOnlyNeverWrites : ReadOnlyNeverWrites := by
  intro C P _ c env m m' s st o reach get ro holds step live e he a ka w root
  obtain ⟨last, found, alive⟩ := live
  have source := write_source step he ka w
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some get
  have unwritten : o ∉ st.writes := by
    intro h
    simp only [Strand.writes, StrandReach.writeHolding] at h
    rcases holds with readOnly | other
    · rw [readOnly] at h
      exact absurd h List.not_mem_nil
    · split at h
      · exact absurd h List.not_mem_nil
      · cases held : st.reach.holding with
        | nil =>
          rw [held] at h
          exact absurd h List.not_mem_nil
        | cons i is =>
          rw [held] at h other
          exact other (congrArg some (List.mem_singleton.mp h).symm)
  have refused : ∀ {p : Place}, Allowed st.writes p → p.root = .state o → False := by
    intro p al e
    exact unwritten (al o e)
  have dies : ∀ {ob : Obj}, m'.obj? o = some ob → ob.live = false → False := by
    intro ob h dead
    rw [found] at h
    cases h
    rw [alive] at dead
    cases dead
  generalize a.place = q at source root
  cases source with
  | held hs al =>
    rw [get] at hs
    cases hs
    exact refused al root
  | created fresh =>
    rw [root_state root] at fresh
    -- The object has no record, so no strand holds it.
    have state := ObjectPlaces.reachedState (o := o) (ObjectPlaces.stepLaw c) reach
    have absent : ObjectPlaces.life m o = Option.none :=
      Classical.byContradiction fun h => Nat.not_lt.mpr fresh (state.1.bound h)
    obtain ⟨notHeld, notWithin, _⟩ := ((state.2 absent).1.threads st mem).2.2 o rfl absent
    have inReach := ro
    unfold Strand.reach at inReach
    split at inReach
    · exact notWithin inReach
    · exact notHeld inReach
  | released hs hp =>
    rw [get] at hs
    cases hs
    rcases (OtherStep.Inv.path reach (OtherStep.Inv.start c)).owes st mem _ (head_mem hp) with
      ⟨i, b, hb, dead, _, eq⟩ | ⟨_, admitted⟩
    · rw [eq] at root
      rw [root_state root] at hb
      obtain ⟨b', hb', dead'⟩ := OtherStep.deadStays_step (src := .strand s) reach step o b hb dead
      exact dies hb' dead'
    · exact refused (.of_admitted admitted) root
  | ended hs hp _ =>
    rw [root_state root] at hp
    obtain ⟨b, hb, dead⟩ := ended_after step hs hp
    exact dies hb dead
  | received hs hp =>
    rw [get] at hs
    cases hs
    exact refused (receives_reached reach st mem _ _ (head_mem hp)) root

/-- [SHARE-3]: no two strands hold one object at once (`heldApart`), and two
strands that have not completed reach one held object's state only within the
statement of one strand, whose id prefixes both. -/
theorem atomicExclusive : AtomicExclusive := by
  intro C P _ c env m o x y reach hx hy
  refine ⟨fun ne hox => heldApart reach x hx y hy ne o hox, fun ax ay ox oy => ?_⟩
  obtain ⟨z, hz, held, below⟩ := holderPrefixesMembers C P c env m reach x hx ax o ox
  obtain ⟨z', hz', held', below'⟩ := holderPrefixesMembers C P c env m reach y hy ay o oy
  have one : z.id = z'.id :=
    Classical.byContradiction fun ne => heldApart reach z hz z' hz' ne o held held'
  exact ⟨z, hz, held, below, by rw [one]; exact below'⟩

end Kernel
