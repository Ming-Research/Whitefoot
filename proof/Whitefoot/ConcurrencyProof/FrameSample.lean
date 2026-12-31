module

public import Whitefoot.ConcurrencyProof.FrameReads
public import Whitefoot.ConcurrencyProof.JoinChildWalk
public import Whitefoot.OpenOrders
public import Whitefoot.Unrecorded

/-!
# Two steps built side by side, and the frame of reads at two kinds of step (#1873)

`FrameRepeats` (`ConcurrencyLemmas.lean`) says that a step is taken alike
from every machine that agrees on what it reads. `FrameRows.lean`,
`FrameObjects.lean` and `FrameSites.lean` each prove it of one class of step,
and `FrameRepeated.lean` of every step. The proofs read of the two machines
only `Framed`, in which no count of handles enters, so they hold of machines
no execution reaches.

`Pair` holds two steps built side by side: what `Agree` compares, and the
events each has made so far. A step's own kinds of events come from the same
derivation with the machine beside itself (`Pair.self`), so that no step's
events are computed twice. `Pair.repeats` gives the whole conclusion
(`Repeats`) of a step of any source. `FrameRows.lean` builds the steps of the
class of rows on `Pair` and on the operations here, a call's (`Pair.called`)
among them.

`FrameSites.lean` uses `Pair`, the lemmas on it, `freshStrand` and
`repeats_start`, the whole conclusion for a start. `FrameObjects.lean` uses
`Pair` and `repeats_share`, that for a share.
-/

@[expose] public section


namespace Kernel
namespace FrameSample

open FrameStep FrameReads StorePut

variable {C P : Type} {m n m' a b : Machine P} {s y : StrandId}

/-! ## What is proved of a step -/

/-- The conclusion of `FrameRepeats` of one step. -/
def Repeats [Code C P] (c : C) (env : Env) (m m' n : Machine P) (s : StepSource) : Prop :=
  ∃ n', stepAt c env.unordered n s = some n' ∧ EventsAlike (stepEvents n n') (stepEvents m m') ∧
    n'.strand? s.concerns = m'.strand? s.concerns ∧
    n'.counts (m.originOf s.concerns) = m'.counts (m.originOf s.concerns) ∧
    n'.ended = m'.ended ∧
    (∀ q, (∃ e ∈ stepEvents m m', ∃ a, e.kind = .access a ∧ a.writes = true ∧ a.place.covers q = true) →
      n'.store.get? q = m'.store.get? q) ∧
    (∀ act ∈ m.stepActs m' s.concerns, (act ∈ n'.store.acts ↔ act ∈ m'.store.acts) ∧
      ∀ name, n'.store.root? (.binding act name) = m'.store.root? (.binding act name) ∧
        (Root.binding act name ∈ n'.endedBindings ↔ Root.binding act name ∈ m'.endedBindings)) ∧
    (∀ e ∈ stepEvents m m', ∀ o, e.kind = .create o → n'.obj? o = m'.obj? o ∧ n'.walk? o = m'.walk? o) ∧
    (∀ y, (y ∈ m'.members → y ∈ m.members ∨ y ∈ n'.members) ∧
      (y ∈ n'.members → y ∈ n.members ∨ y ∈ m'.members)) ∧
    ∀ e ∈ stepEvents m m', ∀ t, e.kind = .start t → n'.strand? t = m'.strand? t

/-- What the frame of reads asks of each of the two machines: what a step
keeps of the trace, the store and the counts (`FrameStep.Inv`), that no root
and no activation is listed twice, that the number of each object is below its
origin's count of creations, so that an object a step creates is new, and that
it holds no window record. A code that names no window operation keeps the last
(`reached_bare`), and `FrameRepeated.lean` takes the frame from such codes to
every code. -/
structure Framed (m : Machine P) : Prop where
  inv : Inv m
  roots : (m.store.roots.map (·.1)).Nodup
  acts : m.store.acts.Nodup
  numbered : ReleaseTrace.bounded m
  bare : m.unrecorded = m

/-- Every machine an execution reaches is one. -/
theorem Framed.reached [Code C P] [RecordFree C P] {c : C} {env : Env} (path : Reaches c env (Machine.start c) m) : Framed m where
  inv := inv_reaches path (inv_start c)
  roots := roots_nodup path
  acts := activationIds_nodup path
  numbered := (Reachability.reached path).bound
  bare := reached_bare path

/-- Two machines without window records that have the same for a strand but for
such records have the same. -/
theorem sameBare (bm : m.unrecorded = m) (bn : n.unrecorded = n) {t : StrandId}
    (h : SameStrand (n.strand? t) (m.strand? t)) : n.strand? t = m.strand? t := by
  have l := n.unrecorded_strand? t
  have r := m.unrecorded_strand? t
  rw [bn] at l
  rw [bm] at r
  exact Eq.trans l (Eq.trans h r.symm)

theorem _root_.Kernel.ReadsAgree.same {env : Env} (ag : ReadsAgree env m n m' s) (bm : m.unrecorded = m)
    (bn : n.unrecorded = n) : n.strand? s = m.strand? s := sameBare bm bn ag.strand

/-! ## A step's turn -/

/-- With every order open, a step's turn reads nothing of the machine but
whether the host's termination has come at each place of the order of host
effects the step takes [HOST-2]. -/
theorem turnAlike {env : Env} {e : List Effect}
    (same : ∀ i, i < e.count .host →
      terminatesBy env.unordered (n.hostDone + i) = terminatesBy env.unordered (m.hostDone + i))
    (turn : stepInTurn env.unordered m s e = true) : stepInTurn env.unordered n s e = true := by
  unfold stepInTurn at turn ⊢
  rw [List.all_eq_true] at turn ⊢
  intro i hi
  have here := turn i hi
  cases hx : e[i]? with
  | none => rfl
  | some x =>
    simp only [hx] at here ⊢
    refine inTurn_unordered env n s _ x fun host => ?_
    subst host
    have more : (e.take i).count .host < e.count .host := by
      obtain ⟨bound, at_i⟩ := List.getElem?_eq_some_iff.mp hx
      have split : (e.take i ++ e.drop i).count .host = e.count .host := by rw [List.take_append_drop]
      rw [List.count_append, List.drop_eq_getElem_cons bound, at_i, List.count_cons_self] at split
      omega
    simp only [inTurn, Bool.and_eq_true, Bool.not_eq_true'] at here
    exact (same _ more).trans here.2

/-- The shared effects of a row take no place in the order of host effects. -/
theorem noHost (xs : List Access) : (xs.map fun _ => Effect.shared).count .host = 0 :=
  List.count_eq_zero.mpr fun h => by
    obtain ⟨_, _, e⟩ := List.mem_map.mp h
    cases e

/-! ## The step of a strand that runs a row -/

/-- The machine after a row's accesses, before its control. -/
def afterRow (m : Machine P) (y : StrandId) (t : Store) (evs : List RowEvent) : Machine P :=
  (({ m with store := t } : Machine P).emit y (evs.map RowEvent.toEvKind)).noteClaims (RowEvent.accesses evs)

theorem afterRow_strands (m : Machine P) (y : StrandId) (t : Store) (evs : List RowEvent) :
    (afterRow m y t evs).strands = m.strands := by
  unfold afterRow
  rw [Machine.noteClaims_strands, Machine.emit_strands]

theorem afterRow_strand (m : Machine P) (y : StrandId) (t : Store) (evs : List RowEvent) (x : StrandId) :
    (afterRow m y t evs).strand? x = m.strand? x := by
  unfold Machine.strand?
  rw [afterRow_strands]

theorem afterRow_counts (m : Machine P) (y : StrandId) (t : Store) (evs : List RowEvent) (o : StrandId) :
    (afterRow m y t evs).counts o = m.counts o := by
  unfold afterRow
  rw [Strands.noteClaims_counts, StepWalk.counts_emit]
  rfl

theorem emit_members (m : Machine P) (y : StrandId) (ks : List EvKind) : (m.emit y ks).members = m.members := by
  unfold Machine.emit
  split <;> rfl

theorem afterRow_members (m : Machine P) (y : StrandId) (t : Store) (evs : List RowEvent) :
    (afterRow m y t evs).members = m.members := by
  unfold afterRow
  obtain ⟨os, e⟩ := noteClaims_objects (RowEvent.accesses evs)
    (({ m with store := t } : Machine P).emit y (evs.map RowEvent.toEvKind))
  rw [e]
  exact emit_members _ _ _

theorem afterStampedRow_members (m : Machine P) (y : StrandId) (t : Store) (evs : List RowEvent)
    (stamp : WindowStamp) : (m.afterStampedRow y t evs stamp).members = m.members := by
  rw [Machine.afterStampedRow_eq]
  obtain ⟨os, e⟩ := noteClaims_objects (RowEvent.accesses evs)
    (({ m with store := t } : Machine P).emit y (stamp.kinds evs))
  rw [e]
  exact emit_members _ _ _

/-- Counting the claims of accesses makes no event. -/
theorem claims_trace (xs : List Access) (m : Machine P) : (m.noteClaims xs).trace = m.trace := by
  obtain ⟨os, e⟩ := noteClaims_objects xs m
  rw [e]

/-- A claim of a one-word cell's word changes nothing of a record but its
count of claims. -/
theorem noteClaims_keeps {β : Type} (f : Obj → β) (hf : ∀ (ob : Obj) (k : Nat), f { ob with claims := k } = f ob) :
    ∀ (xs : List Access) (m : Machine P) (o : ObjId), ((m.noteClaims xs).obj? o).map f = (m.obj? o).map f
  | [], _, _ => rfl
  | x :: xs, m, o => by
    rw [noteClaims_cons, noteClaims_keeps f hf xs]
    simp only [Machine.noteClaims, List.foldl]
    cases x.claim <;> cases x.place.root <;> dsimp only
    all_goals first
      | rfl
      | (rename_i w
         cases ho : m.obj? w with
         | none => rfl
         | some ob =>
           by_cases e : o = w
           · subst e
             simp [HeldLive.obj?_setObj_self, ho, hf]
           · simp only [obj?_setObj_other m _ e])

/-- So it changes no count of handles. -/
theorem noteClaims_handles (xs : List Access) (m : Machine P) (o : ObjId) :
    ((m.noteClaims xs).obj? o).map (·.handles == 0) = (m.obj? o).map (·.handles == 0) :=
  noteClaims_keeps _ (fun _ _ => rfl) xs m o

theorem afterRow_handles (m : Machine P) (y : StrandId) (t : Store) (evs : List RowEvent) (o : ObjId) :
    ((afterRow m y t evs).obj? o).map (·.handles == 0) = (m.obj? o).map (·.handles == 0) := by
  unfold afterRow
  rw [noteClaims_handles, HeldLive.obj?_emit]
  rfl

section Row

variable [Code C P] {c : C} {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
  {t : Store} {evs : List RowEvent} {ctl : Control P}

/-- A running strand that owes nothing executes its row, then the row's
control. -/
theorem stepRow [RecordFree C P] (bare : m.unrecorded = m) (going : m.ended = none) (hs : m.strand? st.id = some st) (active : st.completed = false)
    (owes : st.pending = []) (mode : st.mode = .run) (top : st.frames = f :: callers)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs ctl) :
    stepStrand c env.unordered m st.id =
      applyControl env.unordered (afterRow m st.id t evs) { st with steps := st.steps + 1 } f callers ctl
        (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
  refine Eq.trans ?_ (rowStep_bare c env.unordered (Machine.bare_members bare)
    (st := { st with steps := st.steps + 1 }) (Machine.bare_strand (st := st) bare hs) top row)
  cases st
  dsimp only at hs active owes mode
  subst active owes mode
  unfold stepStrand
  simp only [going, hs, exhausted_unordered, Bool.false_eq_true, ↓reduceIte]

theorem stepAt_next {env : Env} (h : stepAt c env m (.strand s) = some m') :
    ∃ m₁ e, stepStrand c env m s = .next m₁ e ∧ stepInTurn env m s e = true ∧ m' = commit m₁ e := by
  change stepBy c env m s = some m' at h
  unfold stepBy at h
  split at h
  · rename_i m₁ e hn
    split at h
    · rename_i turn
      exact ⟨m₁, e, hn, turn, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem stepAt_of {env : Env} {n₁ : Machine P} {e : List Effect} (h : stepStrand c env n s = .next n₁ e)
    (turn : stepInTurn env n s e = true) : stepAt c env n (.strand s) = some (commit n₁ e) := by
  show stepBy c env n s = _
  simp only [stepBy, h, turn, ↓reduceIte]

end Row

/-! ## Two steps side by side -/

/-- The place is one an access of the step from `m` to `m'` names. -/
def Named (m m' : Machine P) (q : Place) : Prop :=
  ∃ e ∈ stepEvents m m', ∃ x, e.kind = .access x ∧ x.place = q

theorem named_of {ks : List EvKind} (h : (stepEvents m m').map (·.kind) = ks) {x : Access}
    (mem : EvKind.access x ∈ ks) : Named m m' x.place := by
  rw [← h] at mem
  obtain ⟨e, he, k⟩ := List.mem_map.mp mem
  exact ⟨e, he, x, k, rfl⟩

/-- Machines `m` and `n`, built by one step from `a` and from `b`, agree as
`Agree` says, and the two steps have made alike events so far, those of `m`
of the kinds `ks`. -/
structure Pair (Z : Place → Prop) (A : ActId → Prop) (T : StrandId → Prop) (o : StrandId)
    (a b : Machine P) (ks : List EvKind) (m n : Machine P) : Prop where
  agree : Agree Z A T o m n
  preL : a.trace.toList <+: m.trace.toList
  preR : b.trace.toList <+: n.trace.toList
  events : EventsAlike (stepEvents a m) (stepEvents b n)
  kinds : (stepEvents a m).map (·.kind) = ks

theorem stepEvents_self (m : Machine P) : stepEvents m m = [] :=
  List.drop_eq_nil_of_le (by simp)

theorem emit_grows (hr : m.record = true) (y : StrandId) (ks : List EvKind) :
    m.trace.toList <+: (m.emit y ks).trace.toList :=
  ⟨emitted m y ks, by rw [emit_eq m y ks hr]; exact (trace_toList_append _ _).symm⟩

/-- Binding the parameters of an activation gives a root the same in two
stores that held the same there. -/
theorem bindArgs_same {t u : Store} (act : ActId) (args : List (String × Held)) {r : Root}
    (h : t.root? r = u.root? r) : (bindArgs t act args).root? r = (bindArgs u act args).root? r := by
  suffices ∀ (xs : List (String × Held)) (v w : Store), v.root? r = w.root? r →
      (xs.foldl (fun s (n, x) => s.setRoot (.binding act n) (some x)) v).root? r =
        (xs.foldl (fun s (n, x) => s.setRoot (.binding act n) (some x)) w).root? r from
    this args (t.beginActivation act) (u.beginActivation act) h
  intro xs
  induction xs with
  | nil => exact fun _ _ h => h
  | cons x xs ih =>
    obtain ⟨name, held⟩ := x
    intro v w h
    have next : (v.setRoot (.binding act name) (some held)).root? r =
        (w.setRoot (.binding act name) (some held)).root? r := by
      by_cases e : r = .binding act name
      · rw [e, Store.root?_setRoot_self, Store.root?_setRoot_self]
      · rw [Store.root?_setRoot_other _ _ e, Store.root?_setRoot_other _ _ e]
        exact h
    exact ih _ _ next

/-- A new activation with one list of arguments: it is one of those the two
compare, so neither had it, or both. -/
theorem bind_agree {Z : Place → Prop} {A : ActId → Prop} {T : StrandId → Prop} {o : StrandId}
    (h : Agree Z A T o m n) {act : ActId} (ha : A act) (args : List (String × Held)) :
    Agree Z A T o { m with store := bindArgs m.store act args } { n with store := bindArgs n.store act args } := by
  refine ⟨h.recordL, h.recordR, h.ended, h.counts, h.strands, fun q hq => ?_, fun act' ha' => ?_⟩
  · show Reads (bindArgs m.store act args) (bindArgs n.store act args) q
    by_cases mine : ∃ name, q.root = .binding act name
    · obtain ⟨name, e⟩ := mine
      apply reads_of_root
      · rw [e]
        exact bindArgs_same act args ((h.acts act ha).roots name)
      · rw [e]
        simp [Store.rootExists, (bindArgs_roots _ act args).1]
    · have old : ∀ t : Store, Reads (bindArgs t act args) t q := by
        intro t
        apply reads_of_root ((bindArgs_roots t act args).2 _ fun name e => mine ⟨name, e⟩)
        cases hr : q.root with
        | binding a name =>
          have ne : a ≠ act := fun e => mine ⟨name, by rw [hr, e]⟩
          apply Bool.eq_iff_iff.mpr
          simp only [Store.rootExists, List.contains_iff_mem, (bindArgs_roots t act args).1, List.mem_cons]
          exact ⟨fun h => h.resolve_left ne, .inr⟩
        | _ => rfl
      exact ((old _).trans (h.places q hq)).trans (old _).symm
  · have g := h.acts act' ha'
    refine ⟨?_, fun name => bindArgs_same act args (g.roots name), g.ended⟩
    show act' ∈ (bindArgs m.store act args).acts ↔ act' ∈ (bindArgs n.store act args).acts
    rw [(bindArgs_roots _ _ _).1, (bindArgs_roots _ _ _).1, List.mem_cons, List.mem_cons, g.live]

/-- New strands beside those the two compare. -/
theorem append_agree {Z : Place → Prop} {A : ActId → Prop} {T : StrandId → Prop} {o : StrandId}
    (h : Agree Z A T o m n) (here : ∀ t, T t → (m.strand? t).isSome = true) (new : List (Strand P)) :
    Agree Z A T o { m with strands := m.strands ++ new } { n with strands := n.strands ++ new } := by
  refine ⟨h.recordL, h.recordR, h.ended, h.counts, fun t ht => ?_, h.places, fun act ha =>
    ⟨(h.acts act ha).live, (h.acts act ha).roots, (h.acts act ha).ended⟩⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (here t ht)
  have hy : n.strand? t = some x := (h.strands t ht).symm.trans hx
  exact (find?_append_some hx).trans (find?_append_some hy).symm

namespace Pair

variable {Z : Place → Prop} {A : ActId → Prop} {T : StrandId → Prop} {o : StrandId} {ks : List EvKind}

/-- What a step reads of two machines that agree on it (`ReadsAgree`). -/
theorem start {env : Env} (im : Inv m) (inn : Inv n) (bm : m.unrecorded = m) (bn : n.unrecorded = n)
    (ag : ReadsAgree env m n m' s) :
    Pair (Named m m') (· ∈ m.stepActs m' s) (· = s) (m.originOf s) m n [] m n := by
  refine ⟨⟨im.record, inn.record, ag.ended.symm, ag.counts.symm, fun t ht => ?_, ?_, ?_⟩, List.prefix_refl _,
    List.prefix_refl _, ?_, ?_⟩
  · have ht : t = s := ht
    rw [ht]
    exact (ag.same bm bn).symm
  · rintro q ⟨e, he, x, k, rfl⟩
    obtain ⟨ex, entry, get⟩ := ag.places e he x k
    exact reads_of_agree ex.symm (fun l hl => (get l hl).symm) entry.symm
  · intro act h
    obtain ⟨live, each⟩ := ag.activations act h
    exact ⟨live.symm, fun name => (each name).1.symm, fun name => (each name).2.symm⟩
  · rw [stepEvents_self, stepEvents_self]
    exact .refl _
  · rw [stepEvents_self]
    rfl

/-- A machine beside itself. -/
theorem self (hr : m.record = true) (T : StrandId → Prop) (o : StrandId) :
    Pair (fun _ => True) (fun _ => True) T o m m [] m m :=
  ⟨⟨hr, hr, rfl, rfl, fun _ _ => rfl, fun _ _ => ⟨⟨rfl, Iff.rfl⟩, rfl⟩,
    fun _ _ => ⟨Iff.rfl, fun _ => rfl, fun _ => Iff.rfl⟩⟩, List.prefix_refl _, List.prefix_refl _, .refl _, by
    rw [stepEvents_self]
    rfl⟩

/-- An operation that makes no event. -/
theorem silent {m₁ n₁ : Machine P} (h : Pair Z A T o a b ks m n) (agree : Agree Z A T o m₁ n₁)
    (tl : m₁.trace = m.trace) (tr : n₁.trace = n.trace) : Pair Z A T o a b ks m₁ n₁ := by
  have el : stepEvents a m₁ = stepEvents a m := by unfold stepEvents; rw [tl]
  have er : stepEvents b n₁ = stepEvents b n := by unfold stepEvents; rw [tr]
  exact ⟨agree, by rw [tl]; exact h.preL, by rw [tr]; exact h.preR, by rw [el, er]; exact h.events,
    by rw [el]; exact h.kinds⟩

/-- Events that are alike, such as the ends of scope of one activation in the
order of each machine's store. -/
theorem emitAlike (h : Pair Z A T o a b ks m n) (hy : T y) {new new' : List EvKind} (same : KindsAlike new new') :
    Pair Z A T o a b (ks ++ new) (m.emit y new) (n.emit y new') :=
  ⟨h.agree.emit y same, h.preL.trans (emit_grows h.agree.recordL y new),
    h.preR.trans (emit_grows h.agree.recordR y new'),
    stepEvents_alike h.preL h.preR h.agree.recordL h.agree.recordR h.events same (h.agree.origin hy), by
    rw [stepEvents_emit h.preL h.agree.recordL, List.map_append, h.kinds, emitted_kinds]⟩

theorem emit (h : Pair Z A T o a b ks m n) (hy : T y) (new : List EvKind) :
    Pair Z A T o a b (ks ++ new) (m.emit y new) (n.emit y new) :=
  h.emitAlike hy (.refl _)

theorem setStrand (h : Pair Z A T o a b ks m n) (x : Strand P) (hx : T x.id)
    (here : (m.strand? x.id).isSome = true) : Pair Z A T o a b ks (m.setStrand x) (n.setStrand x) :=
  h.silent (h.agree.setStrand x here (by rw [← h.agree.strands _ hx]; exact here)) rfl rfl

theorem noteLaunch (h : Pair Z A T o a b ks m n) (x : StrandId) (site : Nat) (pt : P) :
    Pair Z A T o a b ks (m.noteLaunch x site pt) (n.noteLaunch x site pt) :=
  h.silent ⟨h.agree.recordL, h.agree.recordR, h.agree.ended, h.agree.counts, h.agree.strands,
    h.agree.places, fun act ha => ⟨(h.agree.acts act ha).live, (h.agree.acts act ha).roots,
      (h.agree.acts act ha).ended⟩⟩ rfl rfl

theorem write (h : Pair Z A T o a b ks m n) (hy : T y) {hs : List ObjId} {p : Place} {v : Held} (hp : Z p)
    (ok : lifecycleWrite m y hs p v = .ok m') :
    ∃ n', lifecycleWrite n y hs p v = .ok n' ∧ Pair Z A T o a b (ks ++ written p v) m' n' ∧
      m'.strands = m.strands ∧ m'.members = m.members ∧ n'.members = n.members := by
  obtain ⟨t, u, rfl, right, ta, ua, keep⟩ := writeAlike (h.agree.places p hp) ok
  exact ⟨_, right, (h.silent (h.agree.stores ta ua keep) rfl rfl).emit hy _, Machine.emit_strands _ _ _,
    emit_members _ _ _, emit_members _ _ _⟩

/-- The accesses of a row. -/
theorem row (h : Pair Z A T o m n [] m n) (hy : T y) {r : StrandReach} {code : Row P} {t : Store}
    {evs : List RowEvent} {ctl : Control P} (run : execRow r code m.store [] = .ok t evs ctl)
    (named : ∀ x ∈ RowEvent.accesses evs, Z x.place) :
    ∃ u, execRow r code n.store [] = .ok u evs ctl ∧
      Pair Z A T o m n (evs.map RowEvent.toEvKind) (afterRow m y t evs) (afterRow n y u evs) := by
  obtain ⟨u, run', ta, ua, keep⟩ := rowAlike code run fun z hz => h.agree.places _ (named z hz)
  have p := (h.silent (h.agree.stores ta ua keep) rfl rfl).emit hy (evs.map RowEvent.toEvKind)
  exact ⟨u, run', p.silent (p.agree.noteClaims (RowEvent.accesses evs)) (claims_trace _ _)
    (claims_trace _ _)⟩

/-- The whole conclusion of the frame of reads, from two steps built side by
side: they add the same members, and each object they create has one record and
one walk at both. -/
theorem repeatsMade [Code C P] {c : C} {env : Env} {src : StepSource} {m₁ n₁ : Machine P}
    {e : List Effect} {added : List (StrandId × MemberKey)}
    (h : Pair (Named m (commit m₁ e)) (· ∈ m.stepActs (commit m₁ e) s) T o m n ks m₁ n₁) (hs : T s)
    (ho : m.originOf s = o) (step : stepAt c env.unordered n src = some (commit n₁ e))
    (ml : m₁.members = m.members ++ added) (mr : n₁.members = n.members ++ added)
    (made : ∀ x, EvKind.create x ∈ ks → n₁.obj? x = m₁.obj? x ∧ n₁.walk? x = m₁.walk? x)
    (begun : ∀ t, EvKind.start t ∈ ks → n₁.strand? t = m₁.strand? t)
    (source : src.concerns = s := by rfl) : Repeats c env m (commit m₁ e) n src := by
  subst source
  have kind : ∀ ev ∈ stepEvents m (commit m₁ e), ev.kind ∈ ks := fun ev hv => by
    rw [← h.kinds]
    exact List.mem_map.mpr ⟨ev, hv, rfl⟩
  refine ⟨commit n₁ e, step, h.events.symm, (h.agree.strands _ hs).symm, ?_, h.agree.ended.symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show m.originOf src.concerns = o from ho]
    exact h.agree.counts.symm
  · rintro q ⟨ev, hv, x, k, _, cov⟩
    obtain ⟨root, d, path⟩ := ov_covers_iff.mp cov
    have g := below_of (h.agree.places x.place ⟨ev, hv, x, k, rfl⟩).get.symm d
    have e : q = ⟨x.place.root, x.place.path ++ d⟩ := by
      obtain ⟨r, l⟩ := q
      dsimp only at root path
      rw [root, ← path]
    rw [e]
    exact g
  · intro act ha
    have g := h.agree.acts act ha
    exact ⟨g.live.symm, fun name => ⟨(g.roots name).symm, (g.ended name).symm⟩⟩
  · intro ev hv x k
    exact made x (by rw [← k]; exact kind ev hv)
  · intro z
    constructor
    · intro hz
      have hz : z ∈ m₁.members := hz
      rw [ml] at hz
      exact (List.mem_append.mp hz).imp id fun hz => by
        show z ∈ n₁.members
        rw [mr]
        exact List.mem_append_right _ hz
    · intro hz
      have hz : z ∈ n₁.members := hz
      rw [mr] at hz
      exact (List.mem_append.mp hz).imp id fun hz => by
        show z ∈ m₁.members
        rw [ml]
        exact List.mem_append_right _ hz
  · intro ev hv t k
    exact begun t (by rw [← k]; exact kind ev hv)

/-- The whole conclusion of the frame of reads, from two steps built side by
side that create no object and add the same members. -/
theorem repeats [Code C P] {c : C} {env : Env} {src : StepSource} {m₁ n₁ : Machine P}
    {e : List Effect} {added : List (StrandId × MemberKey)}
    (h : Pair (Named m (commit m₁ e)) (· ∈ m.stepActs (commit m₁ e) s) T o m n ks m₁ n₁) (hs : T s)
    (ho : m.originOf s = o) (step : stepAt c env.unordered n src = some (commit n₁ e))
    (ml : m₁.members = m.members ++ added) (mr : n₁.members = n.members ++ added)
    (made : ∀ x, EvKind.create x ∉ ks) (begun : ∀ t, EvKind.start t ∈ ks → n₁.strand? t = m₁.strand? t)
    (source : src.concerns = s := by rfl) : Repeats c env m (commit m₁ e) n src :=
  h.repeatsMade hs ho step ml mr (fun x hx => absurd hx (made x)) begun source

end Pair

/-! ## The values an activation holds -/

/-- Two machines that agree on an activation find the same of the values its
bindings hold. -/
theorem heldAlike {act : ActId} (h : SameAct m n act) (um : (m.store.roots.map (·.1)).Nodup)
    (un : (n.store.roots.map (·.1)).Nodup) (copies : List Place) (q : Held → Bool) :
    (m.store.held act copies).any q = (n.store.held act copies).any q := by
  have one : ∀ {m n : Machine P}, SameAct m n act → (m.store.roots.map (·.1)).Nodup →
      (m.store.held act copies).any q = true → (n.store.held act copies).any q = true := by
    intro m n h um some
    obtain ⟨v, hv, qv⟩ := List.any_eq_true.mp some
    refine List.any_eq_true.mpr ⟨v, ?_, qv⟩
    unfold Store.held at hv ⊢
    obtain ⟨⟨r, x⟩, mem, eq⟩ := List.mem_filterMap.mp hv
    refine List.mem_filterMap.mpr ⟨(r, x), ?_, eq⟩
    cases r with
    | binding z name =>
      have hz : z = act := by
        dsimp only at eq
        split at eq
        · rename_i c
          exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp c).1
        · cases eq
      subst hz
      exact StrandLocal.mem_of_root? ((h.roots name).symm.trans (Store.root?_of_mem um mem))
    | _ => simp at eq
  exact Bool.eq_iff_iff.mpr ⟨one h um,
    one ⟨h.live.symm, fun x => (h.roots x).symm, fun x => (h.ended x).symm⟩ un⟩

/-! ## The kinds of a step's events -/

/-- An event that creates no object and starts no strand. -/
def Plain (k : EvKind) : Prop := (∀ o, k ≠ .create o) ∧ ∀ t, k ≠ .start t

theorem plain_nil : ∀ k ∈ ([] : List EvKind), Plain k := fun _ h => absurd h List.not_mem_nil

theorem plain_append {ks ks' : List EvKind} (h : ∀ k ∈ ks, Plain k) (h' : ∀ k ∈ ks', Plain k) :
    ∀ k ∈ ks ++ ks', Plain k := fun k hk => (List.mem_append.mp hk).elim (h k) (h' k)

theorem row_plain {evs : List RowEvent} {k : EvKind} (h : k ∈ evs.map RowEvent.toEvKind) : Plain k := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
  cases r <;> exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩

theorem bind_plain {act : ActId} {args : List (String × Held)} {k : EvKind} (h : k ∈ bindEvents act args) :
    Plain k := by
  unfold bindEvents at h
  obtain ⟨⟨_, v⟩, _, h⟩ := List.mem_filterMap.mp h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩

theorem access_kind {evs : List RowEvent} {x : Access} (h : x ∈ RowEvent.accesses evs) :
    EvKind.access x ∈ evs.map RowEvent.toEvKind := by
  unfold RowEvent.accesses at h
  obtain ⟨r, hr, h⟩ := List.mem_filterMap.mp h
  refine List.mem_map.mpr ⟨r, hr, ?_⟩
  cases r with
  | access y v =>
    cases h
    rfl
  | refBind => cases h

/-- An activation the step begins is one it compares. -/
theorem born {act : ActId} (no : act ∉ m.store.acts) (yes : act ∈ m'.store.acts) : act ∈ m.stepActs m' s := by
  unfold Machine.stepActs
  exact List.mem_append_left _ (List.mem_filter.mpr
    ⟨List.mem_append_right _ yes, contains_bne_iff.mpr fun h => no (h.mpr yes)⟩)

theorem originOf_top {st : Strand P} {f : Frame P} {callers : List (Frame P)} (hs : m.strand? s = some st)
    (top : st.frames = f :: callers) : m.originOf s = f.origin := by
  simp only [Machine.originOf, hs, Strand.origin, top]

/-! ## A call -/

/-- The machine after a call, from the one after its row, whose counts of the
frame's origin are `k`. -/
def called (m : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (k : Counts) (entry : P)
    (args : List (String × Held)) (dests : List Place) (resume : P) : Machine P :=
  ((({ m with store := bindArgs m.store (f.origin, k.acts) args } : Machine P).emit st.id
    (bindEvents (f.origin, k.acts) args)).setCounts f.origin { k with acts := k.acts + 1 }).setStrand
    { st with frames := { point := entry, act := (f.origin, k.acts), dests, origin := f.origin } ::
        { f with point := resume } :: callers }

section Call

variable {st : Strand P} {f : Frame P} {callers : List (Frame P)} {k : Counts} {entry resume : P}
  {args : List (String × Held)} {dests : List Place}

theorem called_acts : (called m st f callers k entry args dests resume).store.acts =
    (f.origin, k.acts) :: m.store.acts := by
  show ((({ m with store := bindArgs m.store (f.origin, k.acts) args } : Machine P).emit st.id
    (bindEvents (f.origin, k.acts) args)).store).acts = _
  rw [emit_store]
  exact (bindArgs_roots _ _ _).1

theorem called_mem :
    (f.origin, k.acts) ∈ (called m st f callers k entry args dests resume).store.acts := by
  rw [called_acts]
  exact List.mem_cons_self

theorem Pair.called {Z : Place → Prop} {A : ActId → Prop} {ks : List EvKind}
    (h : Pair Z A (· = st.id) f.origin a b ks m n) (here : (m.strand? st.id).isSome = true)
    (ha : A (f.origin, k.acts)) :
    Pair Z A (· = st.id) f.origin a b (ks ++ bindEvents (f.origin, k.acts) args)
      (called m st f callers k entry args dests resume) (called n st f callers k entry args dests resume) := by
  have p := (h.silent (bind_agree h.agree ha args) rfl rfl).emit (y := st.id) rfl
    (bindEvents (f.origin, k.acts) args)
  have q := p.silent (p.agree.setCounts { k with acts := k.acts + 1 }) rfl rfl
  refine q.setStrand _ rfl ?_
  show ((({ m with store := bindArgs m.store (f.origin, k.acts) args } : Machine P).emit st.id
    (bindEvents (f.origin, k.acts) args)).strands.find? (·.id == st.id)).isSome = true
  rw [Machine.emit_strands]
  exact here

end Call

/-! ## A share -/

/-- What a share's control makes of its operation's result. -/
def sharedStep (st : Strand P) (f : Frame P) (callers : List (Frame P)) (next : P) (eff : List Effect) :
    Except String (Machine P) → StrandStep P
  | .ok m => .next (m.setStrand { st with frames := { f with point := next } :: callers }) eff
  | .error e => .stop (.stuck e)

theorem share_shape {hs : List ObjId} {o : ObjId} {p : Place} (ok : share m y hs o p = .ok m') :
    ∃ ob, m.obj? o = some ob ∧ (ob.handles != 0) = true ∧
      lifecycleWrite ((m.setObj o { ob with handles := ob.handles + 1 }).emit y [.share o]) y hs p
        (.owned (.handle o)) = .ok m' := by
  unfold share at ok
  split at ok
  · rename_i ob ho
    split at ok
    · rename_i live
      exact ⟨ob, ho, live, ok⟩
    · cases ok
  · cases ok

/-- A share of an object that has a handle left at both machines, or at
neither. -/
theorem Pair.shared {Z : Place → Prop} {A : ActId → Prop} {T : StrandId → Prop} {o : StrandId}
    {ks : List EvKind} (h : Pair Z A T o a b ks m n) (hy : T y) {hs : List ObjId} {x : ObjId} {p : Place}
    (hp : Z p) (ok : share m y hs x p = .ok m')
    (same : (n.obj? x).map (·.handles == 0) = (m.obj? x).map (·.handles == 0)) :
    ∃ n', share n y hs x p = .ok n' ∧ Pair Z A T o a b (ks ++ [.share x] ++ written p (.owned (.handle x))) m' n' ∧
      m'.strands = m.strands ∧ m'.members = m.members ∧ n'.members = n.members := by
  obtain ⟨ob, ho, live, left⟩ := share_shape ok
  rw [ho] at same
  cases hn : n.obj? x with
  | none =>
    rw [hn] at same
    cases same
  | some ob' =>
    rw [hn] at same
    have zero : (ob'.handles == 0) = (ob.handles == 0) := Option.some.inj same
    have live' : (ob'.handles != 0) = true := by
      show (!(ob'.handles == 0)) = true
      rw [zero]
      exact live
    have q := (h.silent (h.agree.setObj x { ob with handles := ob.handles + 1 }
      { ob' with handles := ob'.handles + 1 }) rfl rfl).emit hy [.share x]
    obtain ⟨n', right, r, str, ml, mr⟩ := q.write hy hp left
    refine ⟨n', ?_, r, str.trans (Machine.emit_strands _ _ _), ml.trans (emit_members _ _ _),
      mr.trans (emit_members _ _ _)⟩
    simp only [share, hn, live', ↓reduceIte]
    exact right

/-- A share is taken alike, with the whole conclusion of the frame of reads. -/
theorem repeats_share [Code C P] [RecordFree C P] {c : C} {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {t : Store} {evs : List RowEvent} {x : ObjId} {dest : Place} {next : P}
    (rm : Framed m) (rn : Framed n)
    (hs : m.strand? s = some st) (owes : st.pending = []) (mode : st.mode = .run)
    (top : st.frames = f :: callers)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs (.share x dest next))
    (step : stepAt c env.unordered m (.strand s) = some m') (ag : ReadsAgree env.unordered m n m' s) :
    Repeats c env m m' n (.strand s) := by
  have im := rm.inv
  have inn := rn.inv
  obtain ⟨m₁, e, hn, turn, rfl⟩ := stepAt_next step
  obtain ⟨going, ⟨st', hs', active⟩, _⟩ := stepStrand_next_shape hn
  obtain rfl : st = st' := Option.some.inj (hs.symm.trans hs')
  obtain rfl : st.id = s := StepWalk.found_id hs
  have ho := originOf_top hs top
  rw [stepRow rm.bare going hs active owes mode top row] at hn
  have hn : sharedStep { st with steps := st.steps + 1 } f callers next
      (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared)
      (share (afterRow m st.id t evs) st.id st.writes x (st.reached dest)) = .next m₁ e := hn
  cases ok : share (afterRow m st.id t evs) st.id st.writes x (st.reached dest) with
  | error w =>
    rw [ok] at hn
    cases hn
  | ok m₂ =>
    rw [ok] at hn
    obtain ⟨rfl, rfl⟩ := StrandStep.next.inj hn
    obtain ⟨t', run, left⟩ := (Pair.self im.record (· = st.id) f.origin).row (y := st.id) rfl row
      fun _ _ => trivial
    obtain rfl : t = t' := (RowResult.ok.inj (row.symm.trans run)).1
    obtain ⟨_, _, left, strands, ml, _⟩ := left.shared (y := st.id) rfl trivial ok rfl
    have kinds := left.kinds
    have p := Pair.start im inn rm.bare rn.bare ag
    rw [ho] at p
    obtain ⟨u, run', p⟩ := p.row (y := st.id) rfl row fun z hz =>
      named_of kinds (List.mem_append_left _ (List.mem_append_left _ (access_kind hz)))
    have shares : EvKind.share x ∈ (stepEvents m m₂).map (·.kind) := by
      rw [kinds]
      exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨ev, hv, k⟩ := List.mem_map.mp shares
    have handles : (n.obj? x).map (·.handles == 0) = (m.obj? x).map (·.handles == 0) :=
      ag.added ev hv x (by rw [k]; rfl)
    obtain ⟨n₂, okn, p, _, _, mr⟩ := p.shared (y := st.id) rfl
      (named_of kinds (List.mem_append_right _ (access_mem_ofWrite { kind := .write, place := st.reached dest } _ _)))
      ok (by rw [afterRow_handles, afterRow_handles]; exact handles)
    have q := p.setStrand { st with steps := st.steps + 1, frames := { f with point := next } :: callers } rfl (by
      show (m₂.strands.find? (·.id == st.id)).isSome = true
      rw [strands, afterRow_strands]
      show (m.strand? st.id).isSome = true
      rw [hs]
      rfl)
    have plain : ∀ k ∈ evs.map RowEvent.toEvKind ++ [.share x] ++ written (st.reached dest) (.owned (.handle x)),
        Plain k := by
      intro k hk
      rcases List.mem_append.mp hk with h | h
      · rcases List.mem_append.mp h with h | h
        · exact row_plain h
        · rw [List.mem_singleton.mp h]
          exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
      · exact row_plain h
    refine q.repeats (added := []) rfl ho (stepAt_of ?_ (turnAlike (fun i hi => ?_) turn)) ?_ ?_ ?_ ?_
    · refine (stepRow rn.bare (ag.ended.trans going) ((ag.same rm.bare rn.bare).trans hs) active owes mode top run').trans ?_
      show sharedStep { st with steps := st.steps + 1 } f callers next _
        (share (afterRow n st.id u evs) st.id st.writes x (st.reached dest)) = _
      rw [okn]
      rfl
    · rw [noHost] at hi
      exact absurd hi (Nat.not_lt_zero _)
    · exact (ml.trans (afterRow_members _ _ _ _)).trans (List.append_nil _).symm
    · exact (mr.trans (afterRow_members _ _ _ _)).trans (List.append_nil _).symm
    · exact fun o ho => (plain _ ho).1 o rfl
    · exact fun o ho => absurd rfl ((plain _ ho).2 o)

/-! ## A start -/

/-- The strand a start begins as `child`. -/
def begunStrand (child : StrandId) (entry : P) (dest : Option Place) (walk : Option (Owned → List ObjId)) :
    Strand P :=
  { id := child, frames := [{ point := entry, act := (child, 0), origin := child }], resultTo := dest,
    resultRelease := walk }

/-- The machine that holds the strand `child` a start begins and its
activation, `k` the counts of the frame's origin before. -/
def begunBase (m : Machine P) (f : Frame P) (k : Counts) (child : StrandId) (entry : P)
    (args : List (String × Held)) (dest : Option Place) (walk : Option (Owned → List ObjId)) : Machine P :=
  ({ m with store := bindArgs m.store (child, 0) args,
            strands := m.strands ++ [begunStrand child entry dest walk] } : Machine P).setCounts f.origin
    { k with started := k.started + 1 }

/-- The machine after a start of the strand `child`, from the one after its
row, whose counts of the frame's origin are `k`. -/
def launched (m : Machine P) (st : Strand P) (f : Frame P) (callers : List (Frame P)) (k : Counts)
    (child : StrandId) (entry : P) (args : List (String × Held)) (dest : Option Place) (next : P)
    (walk : Option (Owned → List ObjId)) : Machine P :=
  ((begunBase m f k child entry args dest walk).emit st.id (.start child :: bindEvents (child, 0) args)).setStrand
    { st with frames := { f with point := next, children := f.children ++ [child] } :: callers }

section Start

variable {st : Strand P} {f : Frame P} {callers : List (Frame P)} {k : Counts} {child : StrandId}
  {entry next : P} {args : List (String × Held)} {dest : Option Place} {walk : Option (Owned → List ObjId)}

theorem launched_acts : (launched m st f callers k child entry args dest next walk).store.acts =
    (child, 0) :: m.store.acts := by
  show (((begunBase m f k child entry args dest walk).emit st.id
    (.start child :: bindEvents (child, 0) args)).store).acts = _
  rw [emit_store]
  exact (bindArgs_roots _ _ _).1

theorem launched_mem :
    (child, 0) ∈ (launched m st f callers k child entry args dest next walk).store.acts := by
  rw [launched_acts]
  exact List.mem_cons_self

theorem launched_child (no : m.strand? child = none) (ne : child ≠ st.id) :
    (launched m st f callers k child entry args dest next walk).strand? child =
      some (begunStrand child entry dest walk) := by
  refine (strand?_setStrand_other (st := { st with frames :=
    { f with point := next, children := f.children ++ [child] } :: callers }) _ ne).trans ?_
  show ((begunBase m f k child entry args dest walk).emit st.id
        (.start child :: bindEvents (child, 0) args)).strands.find? (·.id == child) = _
  rw [Machine.emit_strands]
  show (m.strands ++ [begunStrand child entry dest walk]).find? (·.id == child) = _
  rw [find?_append_none no]
  simp [begunStrand]

theorem Pair.launched {Z : Place → Prop} {A : ActId → Prop} {ks : List EvKind}
    (h : Pair Z A (· = st.id) f.origin a b ks m n) (here : (m.strand? st.id).isSome = true)
    (ha : A (child, 0)) :
    Pair Z A (· = st.id) f.origin a b (ks ++ .start child :: bindEvents (child, 0) args)
      (launched m st f callers k child entry args dest next walk)
      (launched n st f callers k child entry args dest next walk) := by
  have p := h.silent (append_agree (bind_agree h.agree ha args) (fun t ht => by
    have ht : t = st.id := ht
    rw [ht]
    exact here) [begunStrand child entry dest walk]) rfl rfl
  have q := (p.silent (p.agree.setCounts { k with started := k.started + 1 }) rfl rfl).emit (y := st.id) rfl
    (.start child :: bindEvents (child, 0) args)
  refine q.setStrand _ rfl ?_
  show (((begunBase m f k child entry args dest walk).emit st.id
        (.start child :: bindEvents (child, 0) args)).strands.find? (·.id == st.id)).isSome = true
  rw [Machine.emit_strands]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp here
  show ((m.strands ++ [begunStrand child entry dest walk]).find? (·.id == st.id)).isSome = true
  rw [find?_append_some hx]
  rfl

/-- No strand has an identity an origin has not given to a start yet. -/
theorem freshStrand (h : Inv m) (o : StrandId) {j : Nat} (hj : (m.counts o).started ≤ j) :
    m.strand? (o ++ [j]) = none := by
  cases hy : m.strand? (o ++ [j]) with
  | none => rfl
  | some z =>
    have r := h.ids z (List.mem_of_find?_eq_some hy)
    rw [StepWalk.found_id hy] at r
    exact absurd (r o _ (List.prefix_refl _)) (Nat.not_lt.mpr hj)

/-- A start is taken alike, with the whole conclusion of the frame of reads. -/
theorem repeats_start [Code C P] [RecordFree C P] {c : C} {env : Env} {t : Store} {evs : List RowEvent}
    (rm : Framed m) (rn : Framed n)
    (hs : m.strand? s = some st) (owes : st.pending = []) (mode : st.mode = .run)
    (top : st.frames = f :: callers)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok t evs (.start entry args dest next walk))
    (step : stepAt c env.unordered m (.strand s) = some m') (ag : ReadsAgree env.unordered m n m' s) :
    Repeats c env m m' n (.strand s) := by
  have im := rm.inv
  have inn := rn.inv
  obtain ⟨m₁, e, hn, turn, rfl⟩ := stepAt_next step
  obtain ⟨going, ⟨st', hs', active⟩, _⟩ := stepStrand_next_shape hn
  obtain rfl : st = st' := Option.some.inj (hs.symm.trans hs')
  obtain rfl : st.id = s := StepWalk.found_id hs
  have ho := originOf_top hs top
  rw [stepRow rm.bare going hs active owes mode top row] at hn
  have hn : StrandStep.next (FrameSample.launched (afterRow m st.id t evs) { st with steps := st.steps + 1 } f
      callers ((afterRow m st.id t evs).counts f.origin)
      (f.origin ++ [((afterRow m st.id t evs).counts f.origin).started]) entry args dest next walk)
      (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) = .next m₁ e := hn
  obtain ⟨rfl, rfl⟩ := StrandStep.next.inj hn
  have here : ((afterRow m st.id t evs).strand? st.id).isSome = true := by
    rw [afterRow_strand, hs]
    rfl
  obtain ⟨t', run, left⟩ := (Pair.self im.record (· = st.id) f.origin).row (y := st.id) rfl row
    fun _ _ => trivial
  obtain rfl : t = t' := (RowResult.ok.inj (row.symm.trans run)).1
  have kinds := (left.launched (st := { st with steps := st.steps + 1 }) (callers := callers)
    (k := (afterRow m st.id t evs).counts f.origin)
    (child := f.origin ++ [((afterRow m st.id t evs).counts f.origin).started]) (entry := entry) (args := args)
    (dest := dest) (next := next) (walk := walk) here trivial).kinds
  have p := Pair.start im inn rm.bare rn.bare ag
  rw [ho] at p
  obtain ⟨u, run', p⟩ := p.row (y := st.id) rfl row fun x hx =>
    named_of kinds (List.mem_append_left _ (access_kind hx))
  have same := p.agree.counts
  have q := p.launched (st := { st with steps := st.steps + 1 }) (callers := callers)
    (k := (afterRow m st.id t evs).counts f.origin)
    (child := f.origin ++ [((afterRow m st.id t evs).counts f.origin).started]) (entry := entry) (args := args)
    (dest := dest) (next := next) (walk := walk) here (born
      (by rw [afterRow_counts]; exact (FrameStep.Rel.refl (s := st.id) im).freshChild f.origin)
      (launched_mem (m := afterRow m st.id t evs) (st := { st with steps := st.steps + 1 }) (f := f)
        (callers := callers) (k := (afterRow m st.id t evs).counts f.origin) (entry := entry) (args := args)
        (dest := dest) (next := next) (walk := walk)))
  have counts : m.counts f.origin = n.counts f.origin := by
    rw [afterRow_counts, afterRow_counts] at same
    exact same
  have noL : (afterRow m st.id t evs).strand?
      (f.origin ++ [((afterRow m st.id t evs).counts f.origin).started]) = none := by
    rw [afterRow_strand, afterRow_counts]
    exact freshStrand im _ (Nat.le_refl _)
  have noR : (afterRow n st.id u evs).strand?
      (f.origin ++ [((afterRow m st.id t evs).counts f.origin).started]) = none := by
    rw [afterRow_strand, afterRow_counts, counts]
    exact freshStrand inn _ (Nat.le_refl _)
  have ne : f.origin ++ [((afterRow m st.id t evs).counts f.origin).started] ≠ st.id := by
    intro eq
    rw [eq] at noL
    rw [noL] at here
    cases here
  refine q.repeats (added := []) rfl ho (stepAt_of ?_ (turnAlike (fun i hi => ?_) turn)) ?_ ?_ ?_ ?_
  · refine (stepRow rn.bare (ag.ended.trans going) ((ag.same rm.bare rn.bare).trans hs) active owes mode top run').trans ?_
    show StrandStep.next (FrameSample.launched (afterRow n st.id u evs) { st with steps := st.steps + 1 } f
      callers ((afterRow n st.id u evs).counts f.origin)
      (f.origin ++ [((afterRow n st.id u evs).counts f.origin).started]) entry args dest next walk) _ = _
    rw [← same]
  · rw [noHost] at hi
    exact absurd hi (Nat.not_lt_zero _)
  · rw [List.append_nil]
    exact (emit_members _ _ _).trans (afterRow_members _ _ _ _)
  · rw [List.append_nil]
    exact (emit_members _ _ _).trans (afterRow_members _ _ _ _)
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact (row_plain h).1 x rfl
    · rcases List.mem_cons.mp h with h | h
      · cases h
      · exact (bind_plain h).1 x rfl
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact absurd rfl ((row_plain h).2 x)
    · rcases List.mem_cons.mp h with h | h
      · cases h
        exact (launched_child (st := { st with steps := st.steps + 1 }) noR ne).trans
          (launched_child (st := { st with steps := st.steps + 1 }) noL ne).symm
      · exact absurd rfl ((bind_plain h).2 x)

end Start

end FrameSample
end Kernel
