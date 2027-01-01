module

public import Whitefoot.ConcurrencyProof.ChildEventsControl

/-! # What a member owes between its steps (#1600)

A member run alone owes the release of an object's root only just after the
end of life that queued it: the end of life is the strand's last event, and
the release stands at the head of its queue. `Shape` states that and that no
end of life owes the state to a close. Each step of the strand keeps it: a
step it owes takes the head, and a row queues only releases of ordinary roots
and the retirement of an activation (`controlQueue`, from `controlOwes`, the
one case split over what a control queues).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay proofs.
-/

@[expose] public section


namespace Kernel
namespace ChildEvents

open ReplaySides

variable {C P Q : Type}

/-- The strand's latest event in the trace. -/
def lastOf (x : Machine P) (s : StrandId) : Option Event :=
  x.trace.toList.reverse.find? (fun e => e.strand == s)

/-- A step a row queues. -/
def Plain : Pending → Prop
  | .release p _ => OrdinaryRoot p.root
  | .endOfLife _ _ => False
  | .drop _ => True

/-- What a member's queue keeps between its steps. -/
structure Shape (x : Machine P) (t : Strand P) : Prop where
  noRecv : ∀ o r, Pending.endOfLife o (some r) ∉ t.pending
  later : ∀ it ∈ t.pending.drop 1, ∀ p w, it = Pending.release p w → OrdinaryRoot p.root
  linked : ∀ p w rest, t.pending = Pending.release p w :: rest → ¬ OrdinaryRoot p.root →
    ∃ o, (p.root = Root.frozen o ∨ p.root = Root.word o) ∧
      lastOf x t.id = some ⟨t.id, EvKind.endOfLife o false, t.origin, false⟩

theorem Shape.of_empty {x : Machine P} {t : Strand P} (h : t.pending = []) : Shape x t := by
  refine ⟨?_, ?_, ?_⟩
  · intro o r hm
    rw [h] at hm
    cases hm
  · intro it hm
    rw [h] at hm
    simp at hm
  · intro p w rest e
    rw [h] at e
    cases e

theorem admitted_ordinary {p : Place} {hs : List ObjId}
    (h : ({ kind := .consume, place := p } : Access).admitted hs = true) : OrdinaryRoot p.root := by
  unfold Access.admitted at h
  cases hr : p.root <;> simp [OrdinaryRoot]
  all_goals simp [hr] at h

theorem strand?_setStrand {m : Machine P} {st t' : Strand P} {s : StrandId} (hid : st.id = s)
    (h : (m.setStrand st).strand? s = some t') : t' = st := by
  have h' : (m.strands.map fun y => if y.id == st.id then st else y).find?
      (fun y => y.id == s) = some t' := h
  have mem := List.mem_of_find?_eq_some h'
  have pred : (t'.id == s) = true := by simpa using List.find?_some h'
  obtain ⟨y, _, e⟩ := List.mem_map.mp mem
  by_cases hid' : (y.id == st.id) = true
  · rw [ite_eq_left hid'] at e
    exact e.symm
  · rw [ite_eq_right hid'] at e
    subst e
    rw [hid] at hid'
    exact absurd pred hid'

theorem strand?_emit (M : Machine P) (s : StrandId) (ks : List EvKind) (y : StrandId) :
    (M.emit s ks).strand? y = M.strand? y := by
  unfold Machine.strand?
  rw [Machine.emit_strands]

theorem afterRow_strand? (m : Machine P) (s : StrandId) (store : Store) (evs : List RowEvent) :
    (m.afterRow s store evs).strand? = m.strand? := by
  funext y
  unfold Machine.strand? Machine.afterRow
  rw [Machine.noteClaims_strands, Machine.emit_strands]

theorem emit_trace (m : Machine P) (s : StrandId) (ks : List EvKind) (rec : m.record = true) :
    (m.emit s ks).trace.toList =
      m.trace.toList ++ ks.map (fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event)) := by
  unfold Machine.emit
  rw [ite_eq_left rec]
  simp

theorem lastOf_set {m : Machine P} {st : Strand P} {e : List Effect} (s : StrandId) :
    lastOf (commit (m.setStrand st) e) s = lastOf m s := rfl

theorem lastOf_endOfLife {x m' : Machine P} {s : StrandId} {o : ObjId} {origin : StrandId}
    (htr : m'.trace.toList = x.trace.toList ++ [⟨s, EvKind.endOfLife o false, origin, false⟩]) :
    lastOf m' s = some ⟨s, EvKind.endOfLife o false, origin, false⟩ := by
  unfold lastOf
  rw [htr, List.reverse_append]
  simp

/-! ## The pending steps' queues -/

theorem endHandle_pending {m u : Machine P} {s : StrandId} {o : ObjId} {ps : List Pending}
    (ok : endHandle m s o none = .ok (u, ps)) : ∀ it ∈ ps, ∃ o', it = Pending.endOfLife o' none := by
  simp only [endHandle] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; intro it hit; simp at hit; done)
    | (cases ok; intro it hit; simp at hit; exact ⟨o, hit⟩)

theorem endHandles_pending {m u : Machine P} {s : StrandId} {xs : List ObjId} {ps : List Pending}
    (ok : endHandles m s xs = .ok (u, ps)) : ∀ it ∈ ps, ∃ o', it = Pending.endOfLife o' none := by
  induction xs generalizing m ps with
  | nil =>
    simp only [endHandles] at ok
    cases ok
    intro it hit
    simp at hit
  | cons y ys ih =>
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i w a first
    split at ok <;> try contradiction
    rename_i w' b rest
    cases ok
    intro it hit
    rcases List.mem_append.mp hit with h | h
    · exact endHandle_pending first it h
    · exact ih rest it h

theorem release_pending {walk : Owned → List ObjId} {m u : Machine P} {s : StrandId} {p : Place}
    {ps : List Pending} (ok : release walk m s p = .ok (u, ps)) :
    ∀ it ∈ ps, ∃ o', it = Pending.endOfLife o' none := by
  unfold release at ok
  split at ok <;> try contradiction
  rename_i w store _ _
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; intro it hit; simp at hit; done)
    | exact endHandles_pending ok

/-- The end of life of an object no close receives queues the release of its
root, ends in its own record, leaves the strands as they were and makes the
object dead. -/
theorem endOfLife_shape {m u : Machine P} {s : StrandId} {o : ObjId} {ps : List Pending}
    (rec : m.record = true) (ok : endOfLife m s o none = .ok (u, ps)) :
    ∃ (ob : Obj) (w : Owned → List ObjId), ps = [Pending.release ⟨ob.kind.root o, []⟩ w] ∧
      u.trace.toList = m.trace.toList ++ [⟨s, EvKind.endOfLife o false, m.originOf s, false⟩] ∧
      u.strands = m.strands ∧ m.obj? o = some ob ∧ u.obj? o = some { ob with live := false } := by
  simp only [endOfLife] at ok
  split at ok <;> try contradiction
  rename_i ob look
  split at ok <;> try contradiction
  try simp only at ok
  split at ok <;> try contradiction
  rename_i walk _
  cases ok
  refine ⟨ob, walk, rfl, ?_, Machine.emit_strands _ _ _, look,
    by simp [HeldLive.obj?_emit, HeldLive.obj?_setObj_self, look]⟩
  have rec' : (m.setObj o { ob with live := false }).record = true := rec
  have tr := emit_trace _ s [EvKind.endOfLife o false] rec'
  exact tr

/-- The release of a root consumes it with the strand's own event first and
appends no other access. -/
theorem release_shape {walk : Owned → List ObjId} {m u : Machine P} {s : StrandId} {p : Place}
    {ps : List Pending} (rec : m.record = true) (ok : release walk m s p = .ok (u, ps)) :
    ∃ es : List Event, u.trace.toList = m.trace.toList ++
      (⟨s, EvKind.access ⟨.consume, p, false, false, []⟩, m.originOf s, false⟩ :: es) ∧
      ∀ e ∈ es, NonAcc e.kind := by
  unfold release at ok
  split at ok <;> try contradiction
  rename_i w store _ _
  have rec' : (({ m with store } : Machine P).emit s
      [EvKind.access { kind := .consume, place := p }]).record = true := by
    unfold Machine.emit
    split <;> simp [rec]
  have first := emit_trace ({ m with store } : Machine P) s
    [EvKind.access { kind := .consume, place := p }] rec
  have changed : Adds NonAcc
      (({ m with store } : Machine P).emit s [EvKind.access { kind := .consume, place := p }])
      (({ m with store } : Machine P).emit s [EvKind.access { kind := .consume, place := p }]) :=
    Adds.refl _
  have nonacc : ∀ k, NonAcc k → NonAcc k := fun _ h => h
  suffices tail : Adds NonAcc
      (({ m with store } : Machine P).emit s [EvKind.access { kind := .consume, place := p }]) u by
    obtain ⟨es, tr, each⟩ := tail
    refine ⟨es, ?_, each⟩
    rw [tr, first]
    simp
    all_goals rfl
  repeat' split at ok
  all_goals first
    | (cases ok; exact changed)
    | exact addsEndMany nonacc changed ok
    | (refine addsEndMany nonacc (Adds.emit changed ?_) ok
       intro k hk
       obtain rfl := List.mem_singleton.mp hk
       exact fun _ e => nomatch e)

/-- What a step the strand `t` owes makes of the machine `m`: the step's own
machine with the strand's record set. -/
inductive PendingRun (m : Machine P) (t : Strand P) (u : Machine P) : Pending → Prop
  /-- A release consumes the root with the strand's own event first, appends
  no other access and queues only ends of life that no close receives. -/
  | release (p : Place) (w : Owned → List ObjId) (n : Machine P) (qs : List Pending)
      (es : List Event) (out : u = n.setStrand { t with pending := qs ++ t.pending })
      (trace : n.trace.toList = m.trace.toList ++
        (⟨t.id, EvKind.access ⟨.consume, p, false, false, []⟩, m.originOf t.id, false⟩ :: es))
      (still : ∀ e ∈ es, NonAcc e.kind) (ends : ∀ it ∈ qs, ∃ o, it = Pending.endOfLife o none) :
      PendingRun m t u (.release p w)
  /-- An end of life that no close receives makes its object dead, in its own
  event, and queues the release of the object's root. -/
  | endOfLife (o : ObjId) (n : Machine P) (ob : Obj) (w : Owned → List ObjId)
      (out : u = n.setStrand
        { t with pending := Pending.release ⟨ob.kind.root o, []⟩ w :: t.pending })
      (trace : n.trace.toList = m.trace.toList ++
        [⟨t.id, EvKind.endOfLife o false, m.originOf t.id, false⟩])
      (strands : n.strands = m.strands) (was : m.obj? o = some ob)
      (dead : n.obj? o = some { ob with live := false }) :
      PendingRun m t u (.endOfLife o none)
  /-- The retirement of an activation makes no access and queues nothing. -/
  | drop (act : ActId) (n : Machine P) (completed : Bool)
      (out : u = n.setStrand { t with completed := completed }) (events : Adds NonAcc m n) :
      PendingRun m t u (.drop act)

/-- The one case split over a step a strand owes, for a strand that owes no
end of life to a close. The walks over a member's run alone (`shape_step`,
`stepClass`, `ChildWalk.walkStep`) read a step's events and queue here. -/
theorem pendingRun {m u : Machine P} {t : Strand P} {p : Pending} {e : List Effect}
    (rec : m.record = true) (noRecv : ∀ o r, p = Pending.endOfLife o r → r = none)
    (step : pendingStep m t p = .next u e) : PendingRun m t u p := by
  cases p with
  | release p w =>
    simp only [pendingStep] at step
    split at step <;> try contradiction
    rename_i n qs run
    cases step
    obtain ⟨es, trace, still⟩ := release_shape rec run
    exact .release p w n qs es rfl trace still (release_pending run)
  | endOfLife o r =>
    obtain rfl := noRecv o r rfl
    simp only [pendingStep] at step
    split at step <;> try contradiction
    rename_i n qs run
    cases step
    obtain ⟨ob, w, rfl, trace, strands, was, dead⟩ := endOfLife_shape rec run
    exact .endOfLife o n ob w rfl trace strands was dead
  | drop act =>
    simp only [pendingStep] at step
    split at step
    · cases step
    · cases step
      exact .drop act _ _ rfl (((Adds.refl m).emit (activationEnd_nonAcc _ _)).dropOne _)

/-! ## A row queues only plain steps -/

/-- A step a control queues that does not wait and ends no atomic statement,
run by the strand record `st` in frame `f`. -/
inductive ControlOwed (st : Strand P) (f : Frame P) : Pending → Prop
  /-- The release of a place the strand's reach redirects, admitted as a
  consumption under its writes. -/
  | release (q : Place) (walk : Owned → List ObjId)
      (adm : ({ kind := .consume, place := st.reached q } : Access).admitted st.writes = true) :
      ControlOwed st f (.release (st.reached q) walk)
  | drop (act : ActId) : ControlOwed st f (.drop act)
  /-- The release of the result a context's last return discards. -/
  | discarded (alone : st.member = false) (walk : Owned → List ObjId) :
      ControlOwed st f (.release (discardedResultPlace f.act) walk)

/-- What the record `t` of the strand keeps of `st` over such a control. -/
structure Owing (st : Strand P) (f : Frame P) (t : Strand P) : Prop where
  reach : t.reach = st.reach
  member : t.member = st.member
  owed : ∀ q ∈ t.pending, ControlOwed st f q

theorem releases_owed {st : Strand P} {f : Frame P} {rel : List (Place × (Owned → List ObjId))}
    (adm : ((rel.map fun (p, w) => (st.reached p, w)).all fun (p, _) =>
      ({ kind := .consume, place := p } : Access).admitted st.writes) = true) :
    ∀ q ∈ (rel.map fun (p, w) => (st.reached p, w)).map (fun (p, w) => Pending.release p w),
      ControlOwed st f q := by
  intro q hq
  obtain ⟨⟨p, w⟩, hp, he⟩ := List.mem_map.mp hq
  subst he
  have ok := List.all_eq_true.mp adm _ hp
  obtain ⟨⟨p0, w0⟩, _, he0⟩ := List.mem_map.mp hp
  simp only [Prod.mk.injEq] at he0
  obtain ⟨h1, _⟩ := he0
  subst h1
  exact .release p0 w ok

/-- What a control leaves its strand owing that does not wait and ends no
atomic statement, for a strand that owes nothing: the strand's record is as
it was, at the end of the execution, or keeps its reach and member flag and
owes what the control queued. Each fact about the queue of such a control
reads this one case split, as `ReplaySides.controlEvents` serves its events. -/
theorem controlOwes {env' : Env} {m u : Machine P} {st : Strand P} {f : Frame P}
    {fs : List (Frame P)} {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (calm : ctl.waits = false) (notEnd : ∀ next, ctl ≠ .atomicEnd next)
    (empty : st.pending = [])
    (step : applyControl env' m st f fs ctl accs eff = .next u e) :
    ∀ t, u.strand? st.id = some t → m.strand? st.id = some t ∨ Owing st f t := by
  have viaSet : ∀ (M : Machine P) (st' : Strand P), st'.id = st.id → Owing st f st' →
      ∀ t, (M.setStrand st').strand? st.id = some t → m.strand? st.id = some t ∨ Owing st f t := by
    intro M st' hid owing t found
    rw [strand?_setStrand hid found]
    exact .inr owing
  have same : ∀ (M : Machine P) (st' : Strand P), st'.id = st.id → st'.reach = st.reach →
      st'.member = st.member → st'.pending = st.pending →
      ∀ t, (M.setStrand st').strand? st.id = some t → m.strand? st.id = some t ∨ Owing st f t := by
    intro M st' hid hr hm hp
    refine viaSet M st' hid ⟨hr, hm, fun q hq => ?_⟩
    rw [hp, empty] at hq
    cases hq
  cases ctl with
  | goto next =>
    simp only [applyControl] at step
    cases step
    exact same _ _ rfl rfl rfl rfl
  | call entry args dests resume =>
    simp only [applyControl] at step
    cases step
    exact same _ _ rfl rfl rfl rfl
  | ret results =>
    simp only [applyControl] at step
    split at step
    · cases step
    split at step
    · cases step
      intro t found
      rw [strand?_emit] at found
      exact .inl found
    cases fs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte] at step
      repeat' (split at step <;> try (rename_i hc; simp at hc; done))
      all_goals first
        | (cases step; done)
        | (cases step; exact same _ _ rfl rfl rfl rfl)
        | (cases step
           refine viaSet _ _ rfl ⟨rfl, rfl, fun q hq => ?_⟩
           simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
           rcases hq with rfl | rfl
           · exact .discarded (by simpa using ‹¬ st.member = true›) _
           · exact .drop _)
    | cons g gs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at step
      repeat' (split at step <;> try (rename_i hc; simp at hc; done))
      all_goals first
        | (cases step; done)
        | (cases step; exact same _ _ rfl rfl rfl rfl)
  | tail entry args rel =>
    simp only [applyControl] at step
    split at step
    · cases step
    split at step
    · cases step
    · rename_i allowed
      cases step
      simp only [Bool.not_eq_true, Bool.not_eq_false'] at allowed
      refine viaSet _ _ rfl ⟨rfl, rfl, fun q hq => ?_⟩
      simp only [empty, List.nil_append] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact releases_owed allowed q hq
      · obtain rfl := List.mem_singleton.mp hq
        exact .drop _
  | start => simp [Control.waits] at calm
  | join => simp [Control.waits] at calm
  | joinOne => simp [Control.waits] at calm
  | overlap entries cells next =>
    simp only [applyControl] at step
    split at step
    · cases step
      exact same _ _ rfl rfl rfl rfl
    · cases step
      exact same _ _ rfl rfl rfl rfl
  | create kind walk value dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    cases step
    exact same _ _ rfl rfl rfl rfl
  | share obj dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    cases step
    exact same _ _ rfl rfl rfl rfl
  | close => simp [Control.waits] at calm
  | scopeExit ends rel next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    rename_i allowed
    cases step
    refine viaSet _ _ rfl ⟨rfl, rfl, fun q hq => ?_⟩
    simp only [empty, List.nil_append] at hq
    exact releases_owed allowed q hq
  | atomicBegin => simp [Control.waits] at calm
  | atomicEnd next => exact (notEnd next rfl).elim
  | host fn args waits dest writes next =>
    simp only [applyControl] at step
    repeat' split at step
    all_goals first
      | contradiction
      | (cases step; exact same _ _ rfl rfl rfl rfl)
  | input dest next =>
    simp only [applyControl] at step
    split at step <;> try contradiction
    cases step
    exact same _ _ rfl rfl rfl rfl
  | endExecution => simp [Control.waits] at calm

variable [Code C P] {c : C}

/-- A control that does not wait and ends no atomic statement, run by a strand
that owes nothing, leaves it owing only plain steps. -/
theorem controlQueue {env' : Env} {m u : Machine P} {t : Strand P} {f : Frame P}
    {fs : List (Frame P)} {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (calm : ctl.waits = false) (notEnd : ∀ next, ctl ≠ .atomicEnd next)
    (empty : t.pending = []) (kept : ∀ t', m.strand? t.id = some t' → t'.pending = [])
    (step : applyControl env' m t f fs ctl accs eff = .next u e) :
    ∀ t', u.strand? t.id = some t' → ∀ it ∈ t'.pending, Plain it := by
  intro t' found it hit
  rcases controlOwes calm notEnd empty step t' found with old | new
  · rw [kept t' old] at hit
    cases hit
  · cases new.owed it hit with
    | release q w adm => exact admitted_ordinary adm
    | drop => trivial
    | discarded => simp [Plain, OrdinaryRoot, discardedResultPlace, Place.binding]

/-! ## A step keeps the shape of the queue -/

/-- Every release in a queue is of an ordinary root. -/
def Tail (qs : List Pending) : Prop :=
  ∀ it ∈ qs, ∀ p w, it = Pending.release p w → OrdinaryRoot p.root

/-- No end of life in a queue owes its state to a close. -/
def NoRecvQ (qs : List Pending) : Prop :=
  ∀ o r, Pending.endOfLife o (some r) ∉ qs

theorem Shape.of_tail {x : Machine P} {t : Strand P} (h : Tail t.pending)
    (hn : NoRecvQ t.pending) : Shape x t := by
  refine ⟨hn, fun it hit => h it (List.mem_of_mem_drop hit), ?_⟩
  intro p w rest e hord
  exact absurd (h _ (by rw [e]; exact List.mem_cons_self) p w rfl) hord

theorem Shape.rest {x : Machine P} {t : Strand P} (sh : Shape x t) {q : Pending} {rest : List Pending}
    (hp : t.pending = q :: rest) : Tail rest ∧ NoRecvQ rest := by
  refine ⟨?_, ?_⟩
  · intro it hit p w e
    exact sh.later it (by rw [hp]; simpa using hit) p w e
  · intro o r hm
    exact sh.noRecv o r (by rw [hp]; exact List.mem_cons_of_mem _ hm)

theorem Shape.noReceiver {x : Machine P} {t : Strand P} (sh : Shape x t) {q : Pending}
    {rest : List Pending} (hp : t.pending = q :: rest) :
    ∀ o r, q = Pending.endOfLife o r → r = none := by
  intro o r e
  cases r with
  | none => rfl
  | some r' => exact absurd (by rw [hp, e]; exact List.mem_cons_self) (sh.noRecv o r')

theorem tail_append {qs rs : List Pending} (hq : ∀ it ∈ qs, ∃ o', it = Pending.endOfLife o' none)
    (hr : Tail rs) (hn : NoRecvQ rs) : Tail (qs ++ rs) ∧ NoRecvQ (qs ++ rs) := by
  refine ⟨?_, ?_⟩
  · intro it hit p w e
    rcases List.mem_append.mp hit with h | h
    · obtain ⟨o', e'⟩ := hq it h
      rw [e'] at e
      cases e
    · exact hr it h p w e
  · intro o r hm
    rcases List.mem_append.mp hm with h | h
    · obtain ⟨o', e'⟩ := hq _ h
      cases e'
    · exact hn o r h

/-- A step of a member run alone keeps the shape of its queue. -/
theorem shape_step {env env' : Env} {x x' : Machine P} {s : StrandId} (rec : x.record = true)
    (rows : SoloRow c env x s) (mode : ∀ t, x.strand? s = some t → t.mode = .run)
    (sh : ∀ t, x.strand? s = some t → Shape x t) (step : stepBy c env' x s = some x') :
    ∀ t', x'.strand? s = some t' → Shape x' t' := by
  obtain ⟨t, u, e, found, _, _, _, rfl, branch⟩ := stepSplit (c := c) mode step
  have shx := sh t found
  have tid : t.id = s := StepWalk.found_id found
  rcases branch with ⟨p, rest, hp, raw⟩ | ⟨hp, raw⟩
  · obtain ⟨restTail, restNo⟩ := shx.rest hp
    rcases pendingRun rec (shx.noReceiver hp) raw with
      ⟨q, w, n, qs, es, rfl, _, _, ends⟩ | ⟨o, n, ob, wk, rfl, htr, _, _, _⟩ |
      ⟨act, n, completed, rfl, _⟩
    · intro t' ht'
      have eq := strand?_setStrand (by rw [← tid]) ht'
      subst eq
      obtain ⟨hT, hN⟩ := tail_append ends restTail restNo
      exact Shape.of_tail hT hN
    · intro t' ht'
      have eq := strand?_setStrand (by rw [← tid]) ht'
      subst eq
      refine ⟨?_, ?_, ?_⟩
      · intro o' r' hm
        rcases List.mem_cons.mp hm with h | h
        · cases h
        · exact restNo o' r' h
      · intro it hit p' w' e'
        have hit' : it ∈ rest := by simpa using hit
        exact restTail it hit' p' w' e'
      · intro p' w' rest' hhead hord
        change Pending.release ⟨ob.kind.root o, []⟩ wk :: rest =
          Pending.release p' w' :: rest' at hhead
        obtain ⟨hpl, _⟩ := List.cons.inj hhead
        obtain ⟨hpl, _⟩ := Pending.release.inj hpl
        subst hpl
        have org : x.originOf t.id = t.origin := by
          simp [Machine.originOf, found, tid]
        try dsimp only at htr
        rw [org] at htr
        have lastE := lastOf_endOfLife (s := t.id) htr
        cases hk : ob.kind with
        | shared => simp [hk, ObjKind.root, OrdinaryRoot] at hord
        | frozen =>
          refine ⟨o, Or.inl (by simp [ObjKind.root]), ?_⟩
          exact (lastOf_set _).trans lastE
        | word =>
          refine ⟨o, Or.inr (by simp [ObjKind.root]), ?_⟩
          exact (lastOf_set _).trans lastE
    · intro t' ht'
      have eq := strand?_setStrand (by rw [← tid]) ht'
      subst eq
      exact Shape.of_tail restTail restNo
  · obtain ⟨f, fs, store, evs, ctl, frames, row, control⟩ := rowSplit (c := c) raw
    generalize rowStamp c _ _ _ _ _ _ = stamp at control
    generalize windowBoundary c _ _ _ _ _ _ = boundary at control
    obtain ⟨calm, _, _, notEnd⟩ := rows t f fs store evs ctl found (mode t found) hp frames row
    have kept : ∀ t', (x.afterStampedRow t.id store evs stamp).strand? t.id = some t' → t'.pending = [] := by
      intro t' ht'
      rw [show (x.afterStampedRow t.id store evs stamp).strand? t.id = x.strand? t.id from by
        unfold Machine.strand?
        rw [ReplaySteps.stamped_strands], tid, found] at ht'
      cases ht'
      exact hp
    have plain := controlQueue calm notEnd
      (t := windowStrand { t with steps := t.steps + 1 } fs ctl boundary) hp kept control
    intro t' ht'
    have ht'' : u.strand? t.id = some t' := by
      rw [tid]
      exact ht'
    refine Shape.of_tail ?_ ?_
    · intro it hit p w e'
      have := plain t' ht'' it hit
      rw [e'] at this
      exact this
    · intro o r hm
      exact plain t' ht'' _ hm

end ChildEvents
end Kernel
