import Whitefoot.OwnProofs.StateOrigins
import Whitefoot.OwnProofs.ExitLanding
import Whitefoot.OwnProofs.HoldingChanges
import Whitefoot.OwnProofs.RowLastBinding
import Whitefoot.OwnProofs.RowBinding
import Whitefoot.OwnProofs.StackOrder

/-!
# Part L4, block E: one row keeps where a frame's state selections come from

`StateOriginsLanding` (`OwnProofs/StateOrigins.lean`) is proved here: a
successful row of the running frame, entered with what `ExitFacts.trackedAt`
keeps, leaves it at the next point of its control, with the holding the
control leaves, and leaves `ExitFacts.originsAt` at its own point where the
strand waits there.

The proof reads the run's own selections, never the analysis's possible
targets. A reference variable a node binds selects what the run-time
resolution of its place gives (`captureSelection`), and that selection's
states are those of the selection its start holds (`RowTail.resolved_states`):
an earlier binding of the node, a reference variable's binding in the store
the row started with, or an entry target's. The invariant over a node's
captures (`CapturesKept`) carries, for each valid holder, that the states its
newest capture selects, and those its key sets lie in, have an origin with a
target or a key set of the holder rooted at the open statement's binding
(`Src`). A capture's key sets are those its place inherits from where it
starts, and for an entries formation also those of its selecting set and the
set itself, which the reference's key sets record for each of its targets.
A holder the node does not bind keeps its binding from the row's start
(`ExitHistory.inherited`), and the entry targets keep their last record across
a row that does not transfer. The statement open at a node is read from the
forward pass's label: an edge carries it when the node neither begins nor ends
a statement, and a begin and an end stand alone in their nodes.
-/

namespace Kernel
namespace StateLanding

open ExitFacts

/-! ## The labels of a body -/

section Labels

variable {Ty : Type}

private theorem snoc_fold {α : Type} (g : List α → Nat → α) : ∀ n,
    ((List.range n).foldl (fun acc j => acc ++ [g acc j]) []).length = n ∧
    ∀ k < n, ((List.range n).foldl (fun acc j => acc ++ [g acc j]) [])[k]? =
      some (g (((List.range n).foldl (fun acc j => acc ++ [g acc j]) []).take k) k)
  | 0 => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨len, get⟩ := snoc_fold g n
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl (fun acc j => acc ++ [g acc j]) [] = L at len get ⊢
    refine ⟨by simp [len], ?_⟩
    intro k hk
    rcases Nat.lt_or_ge k n with lt | ge
    · rw [List.getElem?_append_left (by omega), get k lt, List.take_append_of_le_length (by omega)]
    · have e : k = n := by omega
      subst e
      have h1 : (L ++ [g L k])[k]? = some (g L k) := by
        rw [List.getElem?_append_right (by omega), len, Nat.sub_self]
        simp
      have h2 : (L ++ [g L k]).take k = L := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      rw [h1, h2]

/-- The label of node `k` that the forward pass computes from the labels
`acc` of the nodes before it (`Body.opensOnEntry`). -/
def into (b : Body Ty) (acc : List (Option (Option String))) (k : Nat) : Option (Option String) :=
  if k == 0 then some none
  else ((preds b k).filterMap fun i =>
    ((acc[i]?).bind id).bind fun o => (b.nodes[i]?).bind (·.openAfter o)).head?

theorem opens_fold (b : Body Ty) :
    b.opensOnEntry = (List.range b.nodes.length).foldl (fun acc j => acc ++ [into b acc j]) [] := rfl

theorem opens_length (b : Body Ty) : b.opensOnEntry.length = b.nodes.length := by
  rw [opens_fold]
  exact (snoc_fold (into b) b.nodes.length).1

theorem preds_lt {b : Body Ty} {k i : Nat} (h : i ∈ preds b k) : i < k :=
  List.mem_range.mp (List.mem_filter.mp h).1

private theorem filterMap_eq {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons, h x List.mem_cons_self,
      filterMap_eq xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- The label of a node is what the pass computes from the labels of the
nodes before it. -/
theorem opens_get (b : Body Ty) {k : Nat} (hk : k < b.nodes.length) :
    b.opensOnEntry[k]? = some (into b b.opensOnEntry k) := by
  have h := (snoc_fold (into b) b.nodes.length).2 k hk
  rw [← opens_fold] at h
  rw [h]
  congr 1
  unfold into
  by_cases h0 : k = 0
  · simp [h0]
  · rw [ite_eq_right (by simpa using h0), ite_eq_right (by simpa using h0)]
    congr 1
    apply filterMap_eq
    intro i hi
    simp [preds_lt hi]

theorem label_get {b : Body Ty} {k : Nat} (hk : k < b.nodes.length) :
    labelAt b k = into b b.opensOnEntry k := by
  simp [labelAt, opens_get b hk]

private theorem mem_of_head {α : Type} {xs : List α} {y : α} (h : xs.head? = some y) : y ∈ xs := by
  cases xs with
  | nil => cases h
  | cons z zs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    exact List.mem_cons_self

private theorem head_some {α : Type} {xs : List α} {y : α} (h : y ∈ xs) : ∃ z, xs.head? = some z := by
  cases xs with
  | nil => cases h
  | cons z zs => exact ⟨z, rfl⟩

/-- The statement a sequence of events leaves open is the one open before
them or one they begin. -/
theorem openAfter_from : ∀ (evs : List (Ev Ty)) (o : Option String) {x : String},
    evs.foldlM (fun o e => Ev.openAfter o e) o = some (some x) →
      o = some x ∨ ∃ p g, Ev.atomicBegin x p g ∈ evs
  | [], o, x, h => by
    rw [List.foldlM_nil] at h
    simp only [Option.pure_def, Option.some.injEq] at h
    exact .inl h
  | e :: es, o, x, h => by
    rw [List.foldlM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o', h1, h2⟩ := h
    rcases openAfter_from es o' h2 with same | ⟨p, g, mem⟩
    · subst same
      cases e
      case atomicBegin y p g =>
        simp only [Ev.openAfter] at h1
        split at h1
        · simp only [Option.some.injEq] at h1
          subst h1
          exact .inr ⟨p, g, List.mem_cons_self⟩
        · cases h1
      case atomicEnd y =>
        simp only [Ev.openAfter] at h1
        split at h1 <;> simp at h1
      case ret s r =>
        simp only [Ev.openAfter] at h1
        split at h1 <;> simp at h1
      case transfer f k =>
        simp only [Ev.openAfter] at h1
        split at h1 <;> simp at h1
      all_goals
        simp only [Ev.openAfter, Option.some.injEq] at h1
        exact .inl h1
    · exact .inr ⟨p, g, List.mem_cons_of_mem _ mem⟩

/-- Events that neither begin nor end a statement keep an open statement
open, and a return or a transfer cannot stand where one is open. -/
theorem openAfter_stays : ∀ (evs : List (Ev Ty)) {x : String} {out : Option String},
    (∀ e ∈ evs, (∀ y p g, e ≠ .atomicBegin y p g) ∧ (∀ y, e ≠ .atomicEnd y)) →
    evs.foldlM (fun o e => Ev.openAfter o e) (some x) = some out → out = some x
  | [], x, out, _, h => by
    rw [List.foldlM_nil] at h
    simp only [Option.pure_def, Option.some.injEq] at h
    exact h.symm
  | e :: es, x, out, ok, h => by
    rw [List.foldlM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o', h1, h2⟩ := h
    have keep : o' = some x := by
      obtain ⟨nb, ne⟩ := ok e List.mem_cons_self
      cases e
      case atomicBegin y p g => exact absurd rfl (nb y p g)
      case atomicEnd y => exact absurd rfl (ne y)
      case ret s r => simp [Ev.openAfter] at h1
      case transfer f k => simp [Ev.openAfter] at h1
      all_goals
        simp only [Ev.openAfter, Option.some.injEq] at h1
        exact h1.symm
    subst keep
    exact openAfter_stays es (fun y hy => ok y (List.mem_cons_of_mem _ hy)) h2

theorem begin_open {o out : Option String} {x : String} {p : RPlace Ty} {g : AtomicHead Ty}
    (h : [Ev.atomicBegin x p g].foldlM (fun o e => Ev.openAfter o e) o = some out) :
    o = none ∧ out = some x := by
  cases o with
  | none =>
    simp [List.foldlM_cons, Ev.openAfter] at h
    subst h
    exact ⟨rfl, rfl⟩
  | some y => simp [List.foldlM_cons, Ev.openAfter] at h

theorem end_open {o out : Option String} {x : String}
    (h : [(Ev.atomicEnd x : Ev Ty)].foldlM (fun o e => Ev.openAfter o e) o = some out) :
    o = some x ∧ out = none := by
  by_cases hx : o = some x
  · subst hx
    simp [List.foldlM_cons, Ev.openAfter] at h
    subst h
    exact ⟨rfl, rfl⟩
  · simp [List.foldlM_cons, Ev.openAfter, hx] at h

/-- Each statement a label names is one an event of the body begins. -/
theorem label_binder (b : Body Ty) : ∀ n k, k < n → ∀ {x : String},
    labelAt b k = some (some x) → x ∈ b.atomicBinders
  | 0, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hkn, x, h => by
    rcases Nat.lt_or_ge k b.nodes.length with hk | hk
    · rw [label_get hk] at h
      unfold into at h
      by_cases h0 : k = 0
      · rw [ite_eq_left (by simp [h0])] at h
        simp at h
      · rw [ite_eq_right (by simpa using h0)] at h
        obtain ⟨i, hi, hv⟩ := List.mem_filterMap.mp (mem_of_head h)
        cases hli : (b.opensOnEntry[i]?).bind id with
        | none => simp [hli] at hv
        | some oi =>
          cases hni : b.nodes[i]? with
          | none => simp [hli, hni] at hv
          | some ni =>
            simp only [hli, hni, Option.bind_some] at hv
            rcases openAfter_from ni.evs oi hv with same | ⟨p, g, mem⟩
            · subst same
              exact label_binder b n i (by have := preds_lt hi; omega) hli
            · exact Body.mem_atomicBinders.mpr
                ⟨ni, List.mem_of_getElem? hni, _, mem, Ev.target_begun x p g⟩
    · have none : b.opensOnEntry[k]? = none :=
        List.getElem?_eq_none_iff.mpr (by rw [opens_length]; exact hk)
      simp [labelAt, none] at h

theorem atomic_of_binder {b : Body Ty} {x : String} (h : x ∈ b.atomicBinders) : b.hasAtomic = true := by
  obtain ⟨node, hn, e, he, hx⟩ := Body.mem_atomicBinders.mp h
  obtain ⟨_, _, _, _, rfl, _⟩ := Ev.begin_of_begun hx
  unfold Body.hasAtomic
  rw [List.any_eq_true]
  refine ⟨node, hn, ?_⟩
  rw [List.any_eq_true]
  exact ⟨_, he, rfl⟩

/-- A labelled node's events leave a statement open or closed. -/
theorem closed_out {b : Body Ty} (closed : b.atomicsClosed = true) {j : Nat} {node : Node Ty}
    (hn : b.nodes[j]? = some node) {o : Option String} (hl : labelAt b j = some o) :
    ∃ out, node.openAfter o = some out := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hn
  have check := List.all_eq_true.mp closed j (List.mem_range.mpr lt)
  simp only [labelAt] at hl
  simp only [hl, hn, Option.bind_some] at check
  cases ho : node.openAfter o with
  | none => simp [ho] at check
  | some out => exact ⟨out, rfl⟩

/-- A forward edge carries the label its node leaves. -/
theorem label_forward {b : Body Ty} (closed : b.atomicsClosed = true)
    (edges : b.edgesFormed = true) {j k : Nat} {node : Node Ty} (hn : b.nodes[j]? = some node)
    (succ : k ∈ node.succ) {o out : Option String} (hl : labelAt b j = some o)
    (ho : node.openAfter o = some out) : labelAt b k = some out := by
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hn
  have hs := List.all_eq_true.mp edges j (List.mem_range.mpr hj)
  simp only [hn, Bool.and_eq_true] at hs
  have hl2 := List.all_eq_true.mp hs.1 k succ
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl2
  obtain ⟨jk, hk⟩ := hl2
  have pj : j ∈ preds b k := by simp [preds, jk, hn, succ]
  obtain ⟨ok, hok⟩ : ∃ ok, labelAt b k = some ok := by
    rw [label_get hk]
    unfold into
    rw [ite_eq_right (by simp; omega)]
    refine head_some (y := out) (List.mem_filterMap.mpr ⟨j, pj, ?_⟩)
    simp only [labelAt] at hl
    simp [hl, hn, ho]
  have check := List.all_eq_true.mp closed k (List.mem_range.mpr hk)
  simp only [labelAt] at hok hl
  simp only [hok] at check
  split at check
  · simp at check
  · have all := (Bool.and_eq_true_iff.mp check).1
    have pj' := List.all_eq_true.mp all j pj
    simp [hl, hn, ho] at pj'
    simp only [labelAt]
    rw [hok, pj']

/-- An edge carries the label its node leaves, a backedge in a body with
atomic events. -/
theorem label_next {b : Body Ty} (closed : b.atomicsClosed = true) (edges : b.edgesFormed = true)
    (atomic : b.hasAtomic = true) {j k : Nat} {node : Node Ty} (hn : b.nodes[j]? = some node)
    (edge : k ∈ node.succ ∨ node.back = some k) {o out : Option String} (hl : labelAt b j = some o)
    (ho : node.openAfter o = some out) : labelAt b k = some out := by
  rcases edge with succ | back
  · exact label_forward closed edges hn succ hl ho
  · obtain ⟨out', ho', hk⟩ := Body.openAfter_backedge closed atomic hn hl back
    rw [ho] at ho'
    cases ho'
    exact hk

variable [DecidableEq Ty]

theorem closed_of_formed {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {fn : Nat} {b : Body Ty} (hf : programFormed tc pr prog = true) (hb : prog[fn]? = some b) :
    b.atomicsClosed = true := by
  simp only [programFormed, Bool.and_eq_true] at hf
  have shape := List.all_eq_true.mp hf.2.2.1 b (List.mem_of_getElem? hb)
  simp only [Body.atomicsFormed, Bool.and_eq_true] at shape
  exact shape.1.2

theorem edges_of_formed {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {fn : Nat} {b : Body Ty} (hf : programFormed tc pr prog = true) (hb : prog[fn]? = some b) :
    b.edgesFormed = true := by
  simp only [programFormed, Bool.and_eq_true] at hf
  exact List.all_eq_true.mp hf.1.1.1.2 b (List.mem_of_getElem? hb)

/-- A statement's binding is no parameter. -/
theorem binder_not_param {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
    {fn : Nat} {b : Body Ty} (hf : programFormed tc pr prog = true) (hb : prog[fn]? = some b)
    {x : String} (hx : x ∈ b.atomicBinders) {t : Ty} {m : BindMode} (hp : (x, t, m) ∈ b.params) : False := by
  simp only [programFormed, Bool.and_eq_true] at hf
  have shape := List.all_eq_true.mp hf.2.2.1 b (List.mem_of_getElem? hb)
  simp only [Body.atomicsFormed, Bool.and_eq_true] at shape
  have one := List.all_eq_true.mp shape.1.1.1.2 x hx
  have param : b.params.any (·.1 == x) = true := List.any_eq_true.mpr ⟨_, hp, by simp⟩
  simp [param] at one

end Labels

/-! ## One row -/

section Row

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- What the input of the row keeps. -/
abbrev TrackedIn (d : RowRun C P Ty) : Prop :=
  trackedAt d.m.store d.m.trace d.st.holding d.f.act d.b d.j d.input

/-- The trace after the row's events. -/
abbrev after (d : RowWhole C P Ty) : History :=
  (d.m.afterRow d.strand d.store d.events).trace

/-- Where a state a valid holder uses comes from, read at the row's start: an
entry target's last record, or the open statement's object, held by the
strand and reached through a target of the holder, or a key set it depends
on, rooted at the statement's binding. -/
abbrev Src (d : RowRun C P Ty) (ts : List (Loc Ty)) (ds : List (SelectionDep Ty)) (o : ObjId) : Prop :=
  entryRecords d.m.trace d.f.act d.b o ∨
    ∃ x, isOpen d.b d.j x ∧ bindsHeld d.m.trace d.st.holding d.f.act x o ∧
      (Joins.Has (fun l => l.root = .state x) ts ∨ Joins.HasSet (fun l => l.root = .state x) ds)

theorem src_mono (d : RowRun C P Ty) {ts ts' : List (Loc Ty)} {ds ds' : List (SelectionDep Ty)}
    {o : ObjId} (ht : ∀ P, Joins.Has P ts → Joins.Has P ts')
    (hd : ∀ P, Joins.HasSet P ds → Joins.HasSet P ds') (h : Src d ts ds o) : Src d ts' ds' o := by
  rcases h with en | ⟨x, hl, ho, has | has⟩
  · exact Or.inl en
  · exact Or.inr ⟨x, hl, ho, .inl (ht _ has)⟩
  · exact Or.inr ⟨x, hl, ho, .inr (hd _ has)⟩

/-- An origin through targets alone. -/
theorem src_wide (d : RowRun C P Ty) {ts : List (Loc Ty)} {ds : List (SelectionDep Ty)} {o : ObjId}
    (h : Src d ts [] o) : Src d ts ds o :=
  src_mono d (fun _ has => has) (fun _ has => by obtain ⟨_, hd, _⟩ := has; cases hd) h

/-- What a holder's binding holds as the row starts, read with the record the
trace keeps of it. -/
theorem held_start (d : RowRun C P Ty) {name : String} {o : ObjId}
    (h : holdsState d.m.store d.f.act name o) : selectsTarget d.m.store d.m.trace d.f.act name o := by
  obtain ⟨held, ts, get, ht, sl⟩ := h
  obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt d.reached _ held ts get ht
  exact ⟨⟨held, ts, get, ht, .inl sl⟩, i, ts, held.support, last, sl⟩

/-- What the trace records of a binding after the row, read from the store
the row leaves. -/
theorem held_after (d : RowWhole C P Ty) {name : String} {o : ObjId}
    (h : selectsTarget d.store (after d) d.f.act name o) : holdsState d.store d.f.act name o := by
  obtain ⟨⟨held, ts, get, ht, _⟩, k, ts', base, last, sl⟩ := h
  obtain ⟨i, _, logged, _⟩ := ExitHistory.recordedAfter d.reached d.running d.ran _ held ts get ht
  have same := last.symm.trans logged
  simp only [Option.some.injEq, Prod.mk.injEq] at same
  obtain ⟨_, rfl, rfl⟩ := same
  exact ⟨held, ts', get, ht, sl⟩

theorem alone (d : RowWhole C P Ty) {e : Ev Ty} (he : e ∈ d.node.evs) (hs : e.standsAlone = true) :
    d.node.evs = [e] := by
  have any : d.node.evs.any Ev.standsAlone = true := List.any_eq_true.mpr ⟨e, he, hs⟩
  have hf := d.binding_formed
  simp only [nodeFormed, Bool.and_eq_true, any, Bool.not_true, Bool.false_or, beq_iff_eq] at hf
  obtain ⟨ev, hev⟩ := List.length_eq_one_iff.mp hf.1.1.2
  have eq : e = ev := by simpa [hev] using he
  rw [hev, eq]

theorem tail_ends (d : RowWhole C P Ty) : tailCallEnds d.node.evs = true := by
  have hf := d.binding_formed
  simp only [nodeFormed, Bool.and_eq_true] at hf
  exact hf.1.1.1.1.1.1.1.1.2

theorem running_label (d : RowWhole C P Ty) (hasl : AtomicStackHolds) {callers : List (Frame P)}
    (frames : d.st.frames = d.f :: callers) (atomic : d.b.hasAtomic = true) :
    ∃ o, labelAt d.b d.j = some o := by
  have A := hasl C P Ty d.R d.m d.strand d.st d.reached d.running.2.1 d.running.2.2.1
  have stack := A.1
  rw [frames] at stack
  obtain ⟨fn', j', b', hn, hb, c⟩ := HoldingChanges.stackHolding_cons stack
  rw [d.point] at hn
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hn)
  rw [d.body] at hb
  cases hb
  rcases c with ⟨hA, _⟩ | ⟨_, hl, _⟩ | ⟨x, _, hl, _⟩
  · rw [atomic] at hA
    cases hA
  · exact ⟨none, hl⟩
  · exact ⟨some x, hl⟩

theorem begun_binder (d : RowWhole C P Ty) {e : Ev Ty} (he : e ∈ d.node.evs) {x : String} (hx : x ∈ e.begun) :
    x ∈ d.b.atomicBinders :=
  Body.mem_atomicBinders.mpr ⟨d.node, List.mem_of_getElem? d.atNode, e, he, hx⟩

theorem begin_binder (d : RowWhole C P Ty) {x : String} {p : RPlace Ty} {g : AtomicHead Ty}
    (he : Ev.atomicBegin x p g ∈ d.node.evs) : x ∈ d.b.atomicBinders :=
  begun_binder d he (Ev.target_begun x p g)

/-- A statement's binding is bound by no source of the body. -/
theorem binder_unbound (d : RowWhole C P Ty) {e : Ev Ty} (he : e ∈ d.node.evs) {x : String}
    (hx : x ∈ d.b.atomicBinders) (hb : x ∈ e.boundRefs) : False := by
  have form := d.reached.1.2.1
  simp only [programFormed, Bool.and_eq_true] at form
  have shape := List.all_eq_true.mp form.2.2.1 d.b (List.mem_of_getElem? d.body)
  simp only [Body.atomicsFormed, Bool.and_eq_true] at shape
  have node := List.all_eq_true.mp shape.1.1.2 d.node (List.mem_of_getElem? d.atNode)
  have check := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp node e he)).2
  have one := List.all_eq_true.mp check x hb
  simp [hx] at one

/-- The label the node leaves is the one it entered with, when the node
neither begins nor ends a statement. -/
theorem label_step (d : RowWhole C P Ty) {k : Nat} (edge : k ∈ d.node.succ ∨ d.node.back = some k)
    {x : String} (hl : labelAt d.b d.j = some (some x))
    (nb : ∀ y p gs, Ev.atomicBegin y p gs ∉ d.node.evs) (ne : ∀ y, Ev.atomicEnd y ∉ d.node.evs) :
    labelAt d.b k = some (some x) := by
  have closed := closed_of_formed d.reached.1.2.1 d.body
  have edges := edges_of_formed d.reached.1.2.1 d.body
  have atomic := atomic_of_binder (label_binder d.b (d.j + 1) d.j (Nat.lt_succ_self _) hl)
  obtain ⟨out, ho⟩ := closed_out closed d.atNode hl
  have stays := openAfter_stays d.node.evs
    (fun e he => ⟨fun y p gs eq => nb y p gs (eq ▸ he), fun y eq => ne y (eq ▸ he)⟩) ho
  subst stays
  exact label_next closed edges atomic d.atNode edge hl ho

/-- The same of each binding of the open statement. -/
theorem open_step (d : RowWhole C P Ty) {k : Nat} (edge : k ∈ d.node.succ ∨ d.node.back = some k)
    {x : String} (hx : isOpen d.b d.j x)
    (nb : ∀ y p gs, Ev.atomicBegin y p gs ∉ d.node.evs) (ne : ∀ y, Ev.atomicEnd y ∉ d.node.evs) :
    isOpen d.b k x :=
  have ⟨t, hl, mem⟩ := hx
  ⟨t, label_step d edge hl nb ne, mem⟩

omit [DecidableEq Ty] in
/-- A binding of an open statement is one of the body's. -/
theorem open_binder {b : Body Ty} {j : Nat} {x : String} (h : isOpen b j x) : x ∈ b.atomicBinders :=
  have ⟨_, hl, mem⟩ := h
  Body.statementBinders_atomic (label_binder b (j + 1) j (Nat.lt_succ_self _) hl) mem

omit [DecidableEq Ty] in
/-- A node with no begin begins no statement with any binding. -/
theorem none_begun {evs : List (Ev Ty)} (nb : ∀ y p gs, Ev.atomicBegin y p gs ∉ evs) (x : String) :
    ∀ e ∈ evs, x ∉ e.begun :=
  fun _ he => Ev.not_begun (fun y p gs eq => nb y p gs (eq ▸ he)) x

end Row

/-! ## The entry targets' records across a row that does not transfer -/

section Trace

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

theorem last_append (r : Root) (s a : StrandId) :
    ∀ (ks : List EvKind) (t : History), (∀ ts b, EvKind.refBind r ts b ∉ ks) →
      lastBind (Creation.appendEvents t s a ks) r = lastBind t r
  | [], t, _ => by simp
  | k :: ks, t, free => by
    rw [Creation.append_cons, last_append r s a ks _ (fun ts b m => free ts b (List.mem_cons_of_mem _ m)),
      Creation.last_push]
    cases k
    case refBind q ts b =>
      have ne : (q == r) = false := by
        cases h : q == r
        · rfl
        · exact absurd (show EvKind.refBind r ts b ∈ EvKind.refBind q ts b :: ks by
            rw [beq_iff_eq.mp h]; exact List.mem_cons_self) (free ts b)
      simp [ne]
    all_goals rfl

/-- A statement's binding is no machine name. -/
theorem binder_user (d : RowWhole C P Ty) {y : String} {e : Ev Ty} (he : e ∈ d.node.evs) (hy : y ∈ e.begun) :
    machineName y = false := by
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  have body := List.all_eq_true.mp names d.b (List.mem_of_getElem? d.body)
  have named := (Bool.and_eq_true_iff.mp body).2
  have src : y ∈ d.b.nodes.flatMap (·.evs.flatMap Ev.names) :=
    List.mem_flatMap.mpr ⟨d.node, List.mem_of_getElem? d.atNode,
      List.mem_flatMap.mpr ⟨_, he, Ev.begun_names hy⟩⟩
  simpa using List.all_eq_true.mp named y (List.mem_append.mpr (.inr src))

/-- A holder of the state on entry to the node is a declared reference
variable, so its name is no machine name. -/
theorem input_user (d : RowWhole C P Ty) {g : Holder Ty} (mem : g ∈ d.input.holders) :
    machineName g.name = false := by
  obtain ⟨_, _, _, typed, _, _, _, _, names, _⟩ := d.reached.1
  have hj := (List.getElem?_eq_some_iff.mp d.atNode).1
  have declared := FirstEvent.declared_at names typed d.body hj (Realized.ins_of_stateAt d.body d.state)
  obtain ⟨_, hd⟩ := RowTail.isRef_decl (declared g mem)
  exact RowTail.decl_not_machine d.toRowRun hd

/-- An ordinary row records no binding of an entry target. -/
theorem no_entry_bind (d : RowWhole C P Ty) (x : String) (ts : List Place) (base : RefSupport) :
    RowEvent.refBind (.binding d.f.act (entryName x)) ts base ∉ d.events := by
  intro mem
  have h := (stepLeaves_parts d.stepChecks.2).refBindsMatch
  simp only [refBindsMatch, Bool.and_eq_true] at h
  rcases matchRefRecords_origin h.2 mem with ⟨b, hb, eq, _⟩ | other
  · have nameEq := (Root.binding.inj eq).2
    have written := d.source_binding_written hb
    rw [← nameEq, Creation.entry_machine] at written
    contradiction
  · rcases Bool.or_eq_true_iff.mp other with tr | atomic
    · rw [d.nonargument_not_transfer (entry_ne_argument x)] at tr
      contradiction
    · obtain ⟨y, e, last, begun, eq⟩ := atomicBindMatches_root atomic
      have nameEq := (Root.binding.inj eq).2
      have user := binder_user d (Ev.mem_of_getLast? last) begun
      rw [← nameEq, Creation.entry_machine] at user
      contradiction

/-- An ordinary row records no binding of a statement's binding that its node
does not begin. -/
theorem no_binder_bind (d : RowWhole C P Ty) {x : String} (hx : x ∈ d.b.atomicBinders)
    (nb : ∀ e ∈ d.node.evs, x ∉ e.begun) (ts : List Place) (base : RefSupport) :
    RowEvent.refBind (.binding d.f.act x) ts base ∉ d.events := by
  intro mem
  have user : machineName x = false := by
    obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
    have body := List.all_eq_true.mp names d.b (List.mem_of_getElem? d.body)
    have named := (Bool.and_eq_true_iff.mp body).2
    obtain ⟨node, hn, e, he, begun⟩ := Body.mem_atomicBinders.mp hx
    have src : x ∈ d.b.nodes.flatMap (·.evs.flatMap Ev.names) :=
      List.mem_flatMap.mpr ⟨node, hn, List.mem_flatMap.mpr ⟨e, he, Ev.begun_names begun⟩⟩
    simpa using List.all_eq_true.mp named x (List.mem_append.mpr (.inr src))
  have h := (stepLeaves_parts d.stepChecks.2).refBindsMatch
  simp only [refBindsMatch, Bool.and_eq_true] at h
  rcases matchRefRecords_origin h.2 mem with ⟨b, hb, eq, _⟩ | other
  · have nameEq := (Root.binding.inj eq).2
    have written : b.name ∈ d.node.evs.flatMap Ev.boundRefs := by
      rw [← nodeCaptures_names d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input]
      exact List.mem_map_of_mem (f := RefCapture.name) hb
    rw [← nameEq] at written
    obtain ⟨e, he, bound⟩ := List.mem_flatMap.mp written
    exact binder_unbound d he hx bound
  · rcases Bool.or_eq_true_iff.mp other with tr | atomic
    · rw [d.nonargument_not_transfer (fun i eq => by
        rw [eq, Creation.argument_machine] at user
        cases user)] at tr
      contradiction
    · obtain ⟨y, e, last, begun, eq⟩ := atomicBindMatches_root atomic
      obtain rfl := (Root.binding.inj eq).2
      exact nb e (Ev.mem_of_getLast? last) begun

/-- A binding of the open statement names the same held object after a row
that does not begin it. -/
theorem binds_kept (d : RowWhole C P Ty) {x : String} (hx : x ∈ d.b.atomicBinders)
    (nb : ∀ e ∈ d.node.evs, x ∉ e.begun) {held : List ObjId} {o : ObjId}
    (h : bindsHeld d.m.trace held d.f.act x o) : bindsHeld (after d) held d.f.act x o := by
  obtain ⟨mem, k, support, last⟩ := h
  refine ⟨mem, k, support, ?_⟩
  show lastBind (d.m.afterRow d.strand d.store d.events).trace _ = _
  rw [RowKept.trace_after _ (ExitHistory.recording d.reached), last_append]
  · exact last
  · intro ts' b' mem
    obtain ⟨ev, hev, he⟩ := List.mem_map.mp mem
    cases ev with
    | access a v => cases he
    | refBind r ts'' b'' =>
      simp only [RowEvent.toEvKind, EvKind.refBind.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact no_binder_bind d hx nb _ _ hev

/-- An entry target's last record is the same after an ordinary row. -/
theorem entry_kept (d : RowWhole C P Ty) {o : ObjId} (h : entryRecords d.m.trace d.f.act d.b o) :
    entryRecords (after d) d.f.act d.b o := by
  obtain ⟨x, k, ts, base, last, sel⟩ := h
  refine ⟨x, k, ts, base, ?_, sel⟩
  show lastBind (d.m.afterRow d.strand d.store d.events).trace _ = _
  rw [RowKept.trace_after _ (ExitHistory.recording d.reached), last_append]
  · exact last
  · intro ts' b' mem
    obtain ⟨ev, hev, he⟩ := List.mem_map.mp mem
    cases ev with
    | access a v => cases he
    | refBind r ts'' b'' =>
      simp only [RowEvent.toEvKind, EvKind.refBind.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact no_entry_bind d x _ _ hev

/-- An entry target's binding in the store after any row is the last one
the trace records. -/
theorem entry_logged (d : RowWhole C P Ty) {x : String} {o : ObjId}
    (h : selectsState d.store d.f.act (entryName x) o) : entryRecords (after d) d.f.act d.b o := by
  obtain ⟨held, ts, get, ht, sl⟩ := h
  obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAfter d.reached d.running d.ran _ held ts get ht
  exact ⟨x, i, ts, held.support, last, sl⟩

/-- The same, in the store the row starts with. -/
theorem entry_logged_start (d : RowRun C P Ty) {x : String} {o : ObjId}
    (h : selectsState d.m.store d.f.act (entryName x) o) : entryRecords d.m.trace d.f.act d.b o := by
  obtain ⟨held, ts, get, ht, sl⟩ := h
  obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt d.reached _ held ts get ht
  exact ⟨x, i, ts, held.support, last, sl⟩

/-- With no prepared reference, an argument temporary selects nothing. -/
theorem temp_empty {s : Store} {act : ActId} (empty : noPreparedRefs s act = true) (i : Nat) (o : ObjId) :
    ¬ selectsState s act (tempName "arg" i) o := by
  rintro ⟨held, ts, get, ht, _⟩
  have ok := List.all_eq_true.mp empty _ (ov_root?_mem get)
  cases held with
  | owned v => simp [Held.targets] at ht
  | ref q _ => simp [Held.targets, Creation.argument_name] at ok
  | range b es _ => simp [Held.targets, Creation.argument_name] at ok

theorem no_prepared (d : RowWhole C P Ty) (h : d.node.evs.any Ev.isTailCall = false) :
    noPreparedRefs d.store d.f.act = true := by
  have np := (stepLeaves_parts d.stepChecks.2).noPreparedRefs
  rw [h, Bool.false_or] at np
  exact np

end Trace

/-! ## A node's captures -/

section Captures

variable {Ty : Type} [DecidableEq Ty]

private theorem distinct_binders {bs : List (String × Nat)} (hf : fieldBindersFormed bs = true) :
    (bs.map Prod.fst).Nodup :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp hf).1

omit [DecidableEq Ty] in
private theorem bind_holder {a : AState Ty} {name : String} {ls : List (Loc Ty)}
    {subjects : RefSubjects Ty} {capturedRange : Bool} {deps : List (SelectionDep Ty)}
    {h : Holder Ty} (hm : h ∈ (a.bindRef name ls subjects capturedRange deps).holders) (hn : h.name = name) :
    h.targets = ls ∧ h.dependencies = deps := by
  simp only [AState.bindRef, List.mem_append, List.mem_filter, List.mem_singleton] at hm
  rcases hm with ⟨_, other⟩ | rfl
  · simp [hn] at other
  · exact ⟨rfl, rfl⟩

omit [DecidableEq Ty] in
private theorem extend_append (l : Loc Ty) (xs ys : List (StepR Ty)) :
    (l.extend xs).extend ys = l.extend (xs ++ ys) := by
  cases l <;> simp [Loc.extend, RPlace.extend, List.append_assoc]

omit [DecidableEq Ty] in
/-- Extending a place by one step extends each location it resolves to. -/
theorem resolve_extend_step (a : AState Ty) (q : RPlace Ty) {step : StepR Ty} (hd : step ≠ .deref) :
    (resolve a q).map (·.extend [step]) = resolve a (q.extend [step]) := by
  rcases q with ⟨root, steps⟩
  cases root with
  | binding x =>
    cases steps with
    | nil => cases step <;> first | exact absurd rfl hd | rfl
    | cons first rest =>
      cases first <;> try rfl
      simp only [RPlace.extend, List.cons_append, resolve]
      cases a.holders.find? (·.name == x) with
      | none => rfl
      | some source =>
        rw [List.map_map]
        apply List.map_congr_left
        intro l _
        exact extend_append l rest [step]
  | _ => rfl

/-- The static output names exactly the locations of the written source in
the incoming state, with at least the key sets the source depends on. -/
theorem formed_source {c : Ctx Ty} {a : AState Ty} {e : Ev Ty}
    {h : Holder Ty} {p : RPlace Ty} {prog : OwnProgram Ty} {fn : Nat}
    (typed : evTyped c.tc prog fn c.body e = true) (formed : e.referentFormed c = true)
    (clean : (evStep c a e).2 = []) (hm : h ∈ (evStep c a e).1.holders)
    (hn : h.name ∈ e.boundRefs) (hp : e.formedPlace c h.name = some p) :
    h.targets = resolve a p ∧
      (∀ P, Joins.HasSet P (dependenciesOf a p) → Joins.HasSet P h.dependencies) ∧
      .deref ∉ (writtenSteps c p).2 := by
  have extended {q : RPlace Ty} {step : StepR Ty} (nd : step ≠ .deref)
      (hform : !(writtenSteps c q).2.contains .deref = true) :
      .deref ∉ (writtenSteps c (q.extend [step])).2 := by
    have base : .deref ∉ (writtenSteps c q).2 := by simpa using hform
    have hd : .deref ∉ ([step] : List (StepR Ty)) := by simpa using Ne.symm nd
    rw [writtenSteps, FirstEvent.holder_extend c q [step] hd]
    rcases q with ⟨root, steps⟩
    cases steps with
    | nil =>
      cases root <;> simpa [holderOf, RPlace.extend] using hd
    | cons first rest =>
      cases he : holderOf c ⟨root, first :: rest⟩ <;>
        simp only [writtenSteps, he] at base <;>
        simpa [RPlace.extend, List.cons_append, Ne.symm nd] using base
  cases e with
  | formRef name q =>
    have eq : h.name = name := by simpa [Ev.boundRefs] using hn
    have ep : q = p := by simpa [Ev.formedPlace, eq] using hp
    subst p
    simp only [evStep, formRef] at clean hm
    cases check : formationRejection c a q with
    | some _ => simp [check] at clean
    | none =>
      rw [check] at hm
      obtain ⟨ht, hd⟩ := bind_holder hm eq
      exact ⟨ht, fun P has => by rw [hd]; exact has, by simpa [Ev.referentFormed] using formed⟩
  | formRange name base lo hi =>
    have eq : h.name = name := by simpa [Ev.boundRefs] using hn
    cases ht : c.body.placeTy c.tc base with
    | none => simp [Ev.formedPlace, eq, ht] at hp
    | some t =>
      have ep : base.extend [.range t lo hi] = p := by simpa [Ev.formedPlace, eq, ht] using hp
      subst p
      simp only [evStep, formRange, ht, formRef] at clean hm
      cases check : formationRejection c a (base.extend [.range t lo hi]) with
      | some _ => simp [check] at clean
      | none =>
        rw [check] at hm
        obtain ⟨htg, hd⟩ := bind_holder hm eq
        exact ⟨htg, fun P has => by rw [hd]; exact has,
          extended (by simp) (by simpa [Ev.referentFormed] using formed)⟩
  | formEntries name m keys i =>
    have eq : h.name = name := by simpa [Ev.boundRefs] using hn
    have ep : m.extend [.keys i] = p := by simpa [Ev.formedPlace, eq] using hp
    subst p
    have fm := formed
    simp only [Ev.referentFormed, Bool.and_eq_true] at fm
    simp only [evStep] at clean hm
    cases cm : formationRejection c a m with
    | some _ => simp [cm] at clean
    | none =>
      cases ck : formationRejection c a keys with
      | some _ => simp [cm, ck] at clean
      | none =>
        rw [cm, ck] at hm
        have hm' : h ∈ (a.bindEntries c name m keys i).holders := hm
        unfold AState.bindEntries at hm'
        obtain ⟨htg, hd⟩ := bind_holder hm' eq
        refine ⟨by rw [htg]; exact resolve_extend_step a m (by simp), fun P has => ?_,
          extended (by simp) fm.1⟩
        rw [hd]
        obtain ⟨dd, hdd, pd⟩ := has
        exact ⟨dd, List.mem_eraseDups.mpr (List.mem_append_left _ hdd), pd⟩
  | selectRef q tag bs =>
    have unique : (bs.map Prod.fst).Nodup :=
      distinct_binders (Bool.and_eq_true_iff.mp typed).1
    simp only [evStep] at clean hm
    cases check : accessRejection c a q with
    | some _ => simp [check] at clean
    | none =>
      rw [check] at hm
      obtain ⟨i, pick, targets, deps⟩ := RowEdit.select_source a q tag bs unique h hm hn
      have ep : q.extend [.payload tag i] = p := by simpa [Ev.formedPlace, pick] using hp
      subst p
      refine ⟨by rw [targets]; exact resolve_extend_step a q (by simp),
        fun P has => by rw [deps]; exact has, extended (by simp) (by simpa [Ev.referentFormed] using formed)⟩
  | _ => simp [Ev.boundRefs] at hn

omit [DecidableEq Ty] in
theorem refWrites_mem {e : Ev Ty} {x : String} (h : x ∈ refWrites e) :
    x ∈ e.boundRefs ∨ x ∈ e.begun :=
  List.mem_append.mp h

omit [DecidableEq Ty] in
theorem found_valid {hs : List (Holder Ty)} {r : String}
    (h : (hs.find? (·.name == r)).any (·.invalid.isNone) = true) :
    ∃ g, hs.find? (·.name == r) = some g ∧ g.invalid = none := by
  cases hf : hs.find? (·.name == r) with
  | none => rw [hf] at h; simp at h
  | some g => rw [hf] at h; exact ⟨g, rfl, by simpa using h⟩

theorem access_valid {c : Ctx Ty} {st : AState Ty} {p : RPlace Ty} {r : String}
    (h : accessRejection c st p = none) (hh : holderOf c p = some r) :
    ∃ g, st.holders.find? (·.name == r) = some g ∧ g.invalid = none := by
  replace h := access_placed h
  unfold placeRejection at h
  split at h
  · cases h
  · rw [hh] at h
    cases hf : st.holders.find? (·.name == r) with
    | none => simp [hf] at h
    | some g =>
      cases hi : g.invalid with
      | some why => simp [hf, hi] at h
      | none => exact ⟨g, rfl, hi⟩

/-- The holder a formation reads through is valid in the state it is checked
in. -/
theorem formation_valid {c : Ctx Ty} {a : AState Ty} {e : Ev Ty} {x : String} {p : RPlace Ty} {r : String}
    (clean : (evStep c a e).2 = []) (hp : e.formedPlace c x = some p) (hh : holderOf c p = some r) :
    ∃ g, a.holders.find? (·.name == r) = some g ∧ g.invalid = none := by
  cases e with
  | formRef y q =>
    simp only [Ev.formedPlace] at hp
    split at hp
    · cases hp
      simp only [evStep, formRef] at clean
      cases check : formationRejection c a p with
      | some _ => simp [check] at clean
      | none =>
        have v := RowTail.formation_holder check
        rw [hh] at v
        exact found_valid v
    · cases hp
  | formRange y q lo hi =>
    simp only [Ev.formedPlace] at hp
    split at hp
    · obtain ⟨t, ht, eq⟩ := Option.map_eq_some_iff.mp hp
      have eq' : q.extend [.range t lo hi] = p := eq
      subst eq'
      simp only [evStep, formRange, ht, formRef] at clean
      cases check : formationRejection c a (q.extend [.range t lo hi]) with
      | some _ => simp [check] at clean
      | none =>
        have v := RowTail.formation_holder check
        rw [hh] at v
        exact found_valid v
    · cases hp
  | selectRef q v bs =>
    simp only [Ev.formedPlace] at hp
    obtain ⟨⟨y, i⟩, _, eq⟩ := Option.map_eq_some_iff.mp hp
    have eq' : q.extend [.payload v i] = p := eq
    subst eq'
    simp only [evStep] at clean
    cases check : accessRejection c a q with
    | some _ => simp [check] at clean
    | none =>
      rw [FirstEvent.holder_extend c q [.payload v i] (by simp)] at hh
      exact access_valid check hh
  | formEntries y m ks i =>
    simp only [Ev.formedPlace] at hp
    split at hp
    · cases hp
      simp only [evStep] at clean
      cases cm : formationRejection c a m with
      | some _ => simp [cm] at clean
      | none =>
        have v := RowTail.formation_holder cm
        rw [FirstEvent.holder_extend c m [.keys i] (by simp)] at hh
        rw [hh] at v
        exact found_valid v
    · cases hp
  | _ => cases hp

/-- The holder an entries formation's selecting set reads through is valid in
the state it is checked in. -/
theorem entries_valid {c : Ctx Ty} {a : AState Ty} {y : String} {m ks : RPlace Ty} {i : Sym} {r : String}
    (clean : (evStep c a (.formEntries y m ks i)).2 = []) (hh : holderOf c ks = some r) :
    ∃ g, a.holders.find? (·.name == r) = some g ∧ g.invalid = none := by
  simp only [evStep] at clean
  cases cm : formationRejection c a m with
  | some _ => simp [cm] at clean
  | none =>
    cases ck : formationRejection c a ks with
    | some _ => simp [cm, ck] at clean
    | none =>
      have v := RowTail.formation_holder ck
      rw [hh] at v
      exact found_valid v

omit [DecidableEq Ty] in
/-- A formed place has the root of a place its event names. -/
theorem formed_root {c : Ctx Ty} {e : Ev Ty} {x : String} {p : RPlace Ty} (hp : e.formedPlace c x = some p) :
    ∃ q ∈ e.places, q.root = p.root := by
  cases e with
  | formRef r q =>
    simp only [Ev.formedPlace] at hp
    split at hp
    · cases hp
      exact ⟨p, by simp [Ev.places], rfl⟩
    · cases hp
  | formRange r q lo hi =>
    simp only [Ev.formedPlace] at hp
    split at hp
    · obtain ⟨t, _, eq⟩ := Option.map_eq_some_iff.mp hp
      have eq' : q.extend [.range t lo hi] = p := eq
      subst eq'
      exact ⟨q, by simp [Ev.places], rfl⟩
    · cases hp
  | selectRef q v bs =>
    simp only [Ev.formedPlace] at hp
    obtain ⟨⟨y, i⟩, _, eq⟩ := Option.map_eq_some_iff.mp hp
    have eq' : q.extend [.payload v i] = p := eq
    subst eq'
    exact ⟨q, by simp [Ev.places], rfl⟩
  | formEntries r m ks i =>
    simp only [Ev.formedPlace] at hp
    split at hp
    · cases hp
      exact ⟨m, by simp [Ev.places], rfl⟩
    · cases hp
  | _ => cases hp

omit [DecidableEq Ty] in
/-- A place through a holder resolves to the holder's targets extended, with
their roots. -/
theorem has_resolve {a : AState Ty} {c : Ctx Ty} {p : RPlace Ty} {r : String} {g : Holder Ty}
    (hh : holderOf c p = some r) (hf : a.holders.find? (·.name == r) = some g) (x : String)
    (has : Joins.Has (fun l => l.root = .state x) g.targets) :
    Joins.Has (fun l => l.root = .state x) (resolve a p) := by
  obtain ⟨rest, rfl, _⟩ := RowBinding.holder_shape hh
  obtain ⟨l, hl, pl⟩ := has
  refine ⟨l.extend rest, ?_, ?_⟩
  · simp only [resolve, hf]
    exact List.mem_map_of_mem hl
  · show (l.extend rest).root = .state x
    rw [LiveTargets.root_extend]
    exact pl

omit [DecidableEq Ty] in
/-- A place through a holder depends on the holder's key sets. -/
theorem hasSet_deps {a : AState Ty} {c : Ctx Ty} {p : RPlace Ty} {r : String} {g : Holder Ty}
    (hh : holderOf c p = some r) (hf : a.holders.find? (·.name == r) = some g) {P : Loc Ty → Prop}
    (has : Joins.HasSet P g.dependencies) : Joins.HasSet P (dependenciesOf a p) := by
  obtain ⟨rest, rfl, _⟩ := RowBinding.holder_shape hh
  obtain ⟨dd, hd, pd⟩ := has
  refine ⟨{ dd with target := dd.target.extend rest }, ?_, pd⟩
  simp only [dependenciesOf, hf]
  exact List.mem_map_of_mem hd

theorem targets_of_selector {held : Held} {q : Place} (h : q ∈ held.selectors) :
    ∃ ts, held.targets = some ts := by
  cases held with
  | owned v => simp [Held.selectors] at h
  | ref p _ => exact ⟨_, rfl⟩
  | range b es _ => exact ⟨_, rfl⟩

omit [DecidableEq Ty] in
/-- A key set a capture inherits comes from a capture of the node, the
store's binding of the reference variable the place starts at, or an entry
target's binding. -/
theorem pathSel_cases {c : Ctx Ty} {st : Store} {act : ActId} {prior : String → Option (List Place)}
    {p : RPlace Ty} {q : Place} (nd : .deref ∉ (writtenSteps c p).2)
    (hq : q ∈ pathSelectors st act prior p) :
    (∃ r, holderOf c p = some r ∧ ((∃ keys, prior r = some keys ∧ q ∈ keys) ∨
      (prior r = none ∧ ∃ held, st.root? (.binding act r) = some held ∧ q ∈ held.selectors))) ∨
    (∃ z, p.root = .refParam z ∧ ∃ held, st.root? (.binding act (entryName z)) = some held ∧
      q ∈ held.selectors) := by
  rcases p with ⟨root, steps⟩
  cases root with
  | binding r =>
    cases steps with
    | nil => simp [pathSelectors] at hq
    | cons s rest =>
      cases s
      case deref =>
        have hh : holderOf c ⟨.binding r, .deref :: rest⟩ = some r := by
          cases hr : c.body.isRef r
          · exact (nd (by simp [writtenSteps, holderOf, hr])).elim
          · simp [holderOf, hr]
        refine .inl ⟨r, hh, ?_⟩
        simp only [pathSelectors] at hq
        cases hp : prior r with
        | some keys =>
          rw [hp] at hq
          exact .inl ⟨keys, rfl, hq⟩
        | none =>
          rw [hp] at hq
          cases hs : st.root? (.binding act r) with
          | none => simp [hs] at hq
          | some held =>
            rw [hs] at hq
            exact .inr ⟨rfl, held, rfl, hq⟩
      all_goals simp [pathSelectors] at hq
  | refParam z =>
    refine .inr ⟨z, rfl, ?_⟩
    simp only [pathSelectors] at hq
    cases hs : st.root? (.binding act (entryName z)) with
    | none => simp [hs] at hq
    | some held =>
      rw [hs] at hq
      exact ⟨held, rfl, hq⟩
  | _ => simp [pathSelectors] at hq

omit [DecidableEq Ty] in
/-- The key sets a capture records: those its place inherits, and for an
entries formation those its selecting set inherits and the set itself. -/
theorem captureSelectors_cases {c : Ctx Ty} {val : Valuation} {act : ActId} {s : CaptureState Ty}
    {now : Store} {e : Ev Ty} {x : String} {p : RPlace Ty} {q : Place}
    (hp : e.formedPlace c x = some p) (hq : q ∈ captureSelectors c val act s (some now) e x) :
    q ∈ pathSelectors now act (fun r => (s.rev.find? (·.name == r)).map (·.selectors)) p ∨
      ∃ y m keys i, e = .formEntries y m keys i ∧
        (q ∈ pathSelectors now act (fun r => (s.rev.find? (·.name == r)).map (·.selectors)) keys ∨
          resolveFormation c val now act s.refs keys = some (.one q)) := by
  unfold captureSelectors at hq
  rw [hp] at hq
  cases e
  case formEntries y m keys i =>
    cases hr : resolveFormation c val now act s.refs keys with
    | none => simp [hr] at hq
    | some z =>
      cases z with
      | one q' =>
        simp only [hr, List.mem_append, List.mem_singleton] at hq
        rcases hq with (h1 | h2) | h3
        · exact .inl h1
        · exact .inr ⟨y, m, keys, i, rfl, .inl h2⟩
        · subst h3
          exact .inr ⟨y, m, keys, i, rfl, .inr hr⟩
      | elems b es => simp [hr] at hq
  all_goals exact .inl hq

omit [DecidableEq Ty] in
theorem lookup_none_of_find {f : RefCapture Ty → Option Sel} :
    ∀ (l : List (RefCapture Ty)) (r : String), l.find? (·.name == r) = none →
      (l.map fun b => (b.name, f b)).lookup r = none
  | [], _, _ => rfl
  | c :: cs, r, h => by
    have ne : (c.name == r) = false := by
      cases h' : (c.name == r)
      · rfl
      · simp [h'] at h
    have ne' : (r == c.name) = false := by
      cases h' : (r == c.name)
      · rfl
      · exact absurd (beq_iff_eq.mp h').symm (by simpa using ne)
    have rest : cs.find? (·.name == r) = none := by simpa [List.find?_cons, ne] using h
    simp only [List.map_cons, List.lookup, ne']
    exact lookup_none_of_find cs r rest

omit [DecidableEq Ty] in
/-- Each capture a successful match consumes is formed and has a static
target. -/
theorem matchRefRecords_each {tc : TypeCells Ty} {val : Valuation} {st : Store} {act : ActId}
    {transfer : Root → List Place → RefSupport → Bool} :
    ∀ (rows : List RowEvent) (bs : List (RefCapture Ty)),
      matchRefRecords tc val st act transfer bs rows = true →
      ∀ b ∈ bs, ∃ ts sup, b.matchesRecord tc val st act ts sup = true := by
  intro rows
  induction rows with
  | nil =>
    intro bs h b hb
    simp only [matchRefRecords] at h
    cases bs with
    | nil => cases hb
    | cons _ _ => simp at h
  | cons row rows ih =>
    intro bs h b hb
    cases row with
    | access a v =>
      simp only [matchRefRecords] at h
      exact ih bs h b hb
    | refBind r ts sup =>
      cases bs with
      | nil => cases hb
      | cons c cs =>
        rw [matchRefRecords] at h
        split at h
        · obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp h
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact ⟨ts, sup, here⟩
          · exact ih cs rest b hb'
        · obtain ⟨_, rest⟩ := Bool.and_eq_true_iff.mp h
          exact ih (c :: cs) rest b hb

omit [DecidableEq Ty] in
theorem targets_of_match {b : RefCapture Ty} {tc : TypeCells Ty} {val : Valuation} {st : Store}
    {act : ActId} {ts : List Place} {sup : RefSupport} (h : b.matchesRecord tc val st act ts sup = true) :
    (∃ t, t ∈ b.targets) ∧ ∃ data, b.formed = some data := by
  unfold RefCapture.matchesRecord at h
  cases hf : b.formed with
  | none => simp [hf] at h
  | some data =>
    obtain ⟨now, sel, reads⟩ := data
    simp only [hf, Bool.and_eq_true] at h
    obtain ⟨l, hl, _⟩ := List.any_eq_true.mp h.1.1
    exact ⟨⟨l, hl⟩, _, rfl⟩

/-- After an invalidation, a valid holder has no key set the event reaches. -/
theorem invalidate_deps {a : AState Ty} {c : Ctx Ty} {e : InvEv (Loc Ty) String} {why : String}
    {h : Holder Ty} (hm : h ∈ (a.invalidate c e why).holders) (hv : h.invalid = none) :
    ∀ dd ∈ h.dependencies,
      invalidates { staticRel c with properPrefix := (staticRel c).prefixOrSelf } e dd.selector = false := by
  simp only [AState.invalidate, List.mem_map] at hm
  obtain ⟨g, hg, he⟩ := hm
  split at he
  · subst he
    simp at hv
  · rename_i hc
    subst he
    intro dd hd
    have hn : g.invalid.isNone = true := by simp [hv]
    rw [hn, Bool.true_and] at hc
    cases hb : invalidates { staticRel c with properPrefix := (staticRel c).prefixOrSelf } e dd.selector
    · rfl
    · have hit : g.endedBy c e = true := by
        simp only [Holder.endedBy, Bool.or_eq_true]
        exact .inr (List.any_eq_true.mpr ⟨dd, hd, hb⟩)
      exact absurd hit hc

/-- The key sets of an entries formation's selecting set, and those it
depends on, are key sets of the reference it binds, when that reference has
a target. -/
theorem keys_deps {c : Ctx Ty} {a : AState Ty} {y : String} {m keys : RPlace Ty} {i : Sym}
    {g : Holder Ty} (clean : (evStep c a (.formEntries y m keys i)).2 = [])
    (hg : g ∈ (evStep c a (.formEntries y m keys i)).1.holders) (hy : g.name = y)
    {t : Loc Ty} (ht : t ∈ g.targets) {P : Loc Ty → Prop}
    (has : Joins.Has P (resolve a keys) ∨ Joins.HasSet P (dependenciesOf a keys)) :
    Joins.HasSet P g.dependencies := by
  simp only [evStep] at clean hg
  cases cm : formationRejection c a m with
  | some _ => simp [cm] at clean
  | none =>
    cases ck : formationRejection c a keys with
    | some _ => simp [cm, ck] at clean
    | none =>
      rw [cm, ck] at hg
      have hg' : g ∈ (a.bindEntries c y m keys i).holders := hg
      unfold AState.bindEntries at hg'
      obtain ⟨htg, hd⟩ := bind_holder hg' hy
      obtain ⟨k, hk, pk⟩ : ∃ k ∈ resolve a keys ++ (dependenciesOf a keys).map (·.selector), P k := by
        rcases has with ⟨k, hk, pk⟩ | ⟨dd, hdd, pd⟩
        · exact ⟨k, List.mem_append_left _ hk, pk⟩
        · exact ⟨dd.selector, List.mem_append_right _ (List.mem_map_of_mem hdd), pd⟩
      rw [htg] at ht
      rw [hd]
      exact ⟨⟨t, k⟩, List.mem_eraseDups.mpr (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem hk⟩)), pk⟩

/-- The selection a held reference holds uses the states its targets and
base are in. -/
theorem selects_uses {held : Held} {sel : Sel} {ts : List Place} {o : ObjId}
    (hs : held.selects sel = true) (ht : held.targets = some ts)
    (sl : ExitHistory.Selects ts held.base (.state o)) : SelUses sel o := by
  cases held with
  | owned v => simp [Held.targets] at ht
  | ref q _ =>
    cases sel with
    | one p =>
      have e : q = p := by simpa [Held.selects] using hs
      subst e
      simp only [Held.targets, Option.some.injEq] at ht
      subst ht
      rcases sl with ⟨q', hq', hr⟩ | ⟨q', hb, _⟩
      · rw [List.mem_singleton.mp hq'] at hr
        exact hr
      · simp [Held.base] at hb
    | elems b es => simp [Held.selects] at hs
  | range b es _ =>
    cases sel with
    | one p => simp [Held.selects] at hs
    | elems b' es' =>
      have e : b = b' ∧ es = es' := by simpa [Held.selects] using hs
      obtain ⟨rfl, rfl⟩ := e
      simp only [Held.targets, Option.some.injEq] at ht
      subst ht
      rcases sl with ⟨q', hq', hr⟩ | ⟨q', hb, hr⟩
      · exact Or.inr ⟨q', hq', hr⟩
      · simp only [Held.base, Option.some.injEq] at hb
        subst hb
        exact Or.inl hr

omit [DecidableEq Ty] in
theorem find_of_lookup {f : RefCapture Ty → Option Sel} :
    ∀ (l : List (RefCapture Ty)) (r : String) (v : Option Sel),
      (l.map fun b => (b.name, f b)).lookup r = some v → ∃ b, l.find? (·.name == r) = some b ∧ f b = v
  | [], _, _, h => by simp at h
  | b :: bs, r, v, h => by
    by_cases hb : r = b.name
    · subst hb
      simp only [List.map_cons, List.lookup, beq_self_eq_true, Option.some.injEq] at h
      exact ⟨b, by simp, h⟩
    · have ne : (r == b.name) = false := by
        cases h' : (r == b.name)
        · rfl
        · exact absurd (beq_iff_eq.mp h') hb
      have ne' : (b.name == r) = false := by
        cases h' : (b.name == r)
        · rfl
        · exact absurd (beq_iff_eq.mp h').symm hb
      have rest : (bs.map fun b => (b.name, f b)).lookup r = some v := by
        simpa [List.lookup, ne] using h
      obtain ⟨c, hc, hv⟩ := find_of_lookup bs r v rest
      exact ⟨c, by simp [ne', hc], hv⟩

omit [DecidableEq Ty] in
theorem lookup_of_find {f : RefCapture Ty → Option Sel} :
    ∀ (l : List (RefCapture Ty)) (r : String) (b : RefCapture Ty),
      l.find? (·.name == r) = some b → (l.map fun c => (c.name, f c)).lookup r = some (f b)
  | [], _, _, h => by simp at h
  | c :: cs, r, b, h => by
    by_cases hc : c.name = r
    · have same : c = b := by simpa [List.find?_cons, hc] using h
      subst same
      simp [hc]
    · have ne : (c.name == r) = false := by
        cases h' : (c.name == r)
        · rfl
        · exact absurd (beq_iff_eq.mp h') hc
      have ne' : (r == c.name) = false := by
        cases h' : (r == c.name)
        · rfl
        · exact absurd (beq_iff_eq.mp h').symm hc
      have rest : cs.find? (·.name == r) = some b := by simpa [List.find?_cons, ne] using h
      simp only [List.map_cons, List.lookup, ne']
      exact lookup_of_find cs r b rest

private theorem captureEvent_names (c : Ctx Ty) (val : Valuation) (act : ActId)
    (before : Nat → Option Store) (s : CaptureState Ty) (e : Ev Ty) :
    (captureEvent c val act before s e).rev.map RefCapture.name =
      e.boundRefs.reverse ++ s.rev.map RefCapture.name := by
  simp [captureEvent, List.map_reverse, List.map_map, Function.comp_def]

private theorem fold_names (c : Ctx Ty) (val : Valuation) (act : ActId)
    (before : Nat → Option Store) : ∀ (evs : List (Ev Ty)) (s : CaptureState Ty),
    ((evs.foldl (captureEvent c val act before) s).rev.map RefCapture.name).reverse =
      (s.rev.map RefCapture.name).reverse ++ evs.flatMap Ev.boundRefs
  | [], s => by simp
  | e :: evs, s => by
    rw [List.foldl_cons, fold_names c val act before evs, captureEvent_names]
    simp [List.reverse_append, List.append_assoc]

theorem fold_quiet (c : Ctx Ty) (val : Valuation) (act : ActId) (before : Nat → Option Store) :
    ∀ (es : List (Ev Ty)) (s : CaptureState Ty), (∀ e ∈ es, e.boundRefs = []) →
      (es.foldl (captureEvent c val act before) s).rev = s.rev
  | [], _, _ => rfl
  | e :: es, s, h => by
    rw [List.foldl_cons, fold_quiet c val act before es _ (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp [captureEvent, h e List.mem_cons_self]

omit [DecidableEq Ty] in
theorem captureSelection_parts {c : Ctx Ty} {val : Valuation} {act : ActId} {s : CaptureState Ty}
    {snap : Option Store} {e : Ev Ty} {x : String} {now : Store} {sel : Sel} {reads : List (Nat × Place)}
    (h : captureSelection c val act s snap e x = some (now, sel, reads)) :
    snap = some now ∧ ∃ p, e.formedPlace c x = some p ∧ resolveFormation c val now act s.refs p = some sel := by
  unfold captureSelection at h
  cases hs : snap with
  | none => simp [hs] at h
  | some w =>
    cases hp : e.formedPlace c x with
    | none => simp [hs, hp] at h
    | some p =>
      cases hr : resolveFormation c val w act s.refs p with
      | none => simp [hs, hp, hr] at h
      | some z =>
        cases hq : formationReads c val act s w e p with
        | none => simp [hs, hp, hr, hq] at h
        | some rd =>
          simp [hs, hp, hr, hq] at h
          obtain ⟨h1, h2, -⟩ := h
          subst h1
          subst h2
          exact ⟨rfl, p, rfl, hr⟩

end Captures

/-! ## Where the selections of the node's reference variables come from -/

section Kept

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- For each valid holder of the state before an event of the node, every
state its newest capture selects has an origin (`Src`) through the holder's
own targets, and every state a key set of that capture lies in has one through
its targets and key sets. -/
def CapturesKept (d : RowRun C P Ty) (s : CaptureState Ty) : Prop :=
  Joins.Good (fun _ => True) s.input ∧
    ∀ g ∈ s.input.holders, g.invalid = none → ∀ b, s.rev.find? (·.name == g.name) = some b →
      (∀ now sel reads, b.formed = some (now, sel, reads) → ∀ o, SelUses sel o →
        Src d g.targets [] o) ∧
      ∀ q ∈ b.selectors, ∀ o, q.root = .state o → Src d g.targets g.dependencies o

/-- An origin through a holder is one through a place read through it. -/
theorem src_resolve (d : RowRun C P Ty) {a : AState Ty} {p : RPlace Ty} {r : String} {g : Holder Ty}
    (hh : holderOf d.context p = some r) (hf : a.holders.find? (·.name == r) = some g) {o : ObjId}
    (h : Src d g.targets g.dependencies o) : Src d (resolve a p) (dependenciesOf a p) o := by
  rcases h with en | ⟨y, hl, ho, has | has⟩
  · exact Or.inl en
  · exact Or.inr ⟨y, hl, ho, .inl (has_resolve hh hf y has)⟩
  · exact Or.inr ⟨y, hl, ho, .inr (hasSet_deps hh hf has)⟩

/-- The same of an origin through targets alone. -/
theorem src_through (d : RowRun C P Ty) {a : AState Ty} {p : RPlace Ty} {r : String} {g : Holder Ty}
    (hh : holderOf d.context p = some r) (hf : a.holders.find? (·.name == r) = some g) {o : ObjId}
    (h : Src d g.targets [] o) : Src d (resolve a p) [] o := by
  rcases h with en | ⟨y, hl, ho, has | ⟨_, hd, _⟩⟩
  · exact Or.inl en
  · exact Or.inr ⟨y, hl, ho, .inl (has_resolve hh hf y has)⟩
  · cases hd

theorem fold_rev_mem (c : Ctx Ty) (val : Valuation) (act : ActId) (before : Nat → Option Store) :
    ∀ (evs : List (Ev Ty)) (s : CaptureState Ty) (b : RefCapture Ty), b ∈ s.rev →
      b ∈ (evs.foldl (captureEvent c val act before) s).rev
  | [], _, _, hb => hb
  | e :: es, s, b, hb => by
    rw [List.foldl_cons]
    exact fold_rev_mem c val act before es _ b (by simp [captureEvent, hb])

/-- Every capture of the node is matched with a record, so it is formed and
has a static target. -/
theorem capture_matched (d : RowRun C P Ty) {pre : List (Ev Ty)} (hp : pre <+: d.node.evs)
    {b : RefCapture Ty} (hb : b ∈ (d.captures pre).rev) :
    (∃ t, t ∈ b.targets) ∧ ∃ data, b.formed = some data := by
  obtain ⟨rest, eq⟩ := hp
  have mem : b ∈ nodeCaptures d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input d.node.evs := by
    have more := fold_rev_mem d.context (d.R.val d.m d.f) d.f.act d.snapshot rest (d.captures pre) b hb
    simp only [nodeCaptures, List.mem_reverse]
    rw [← eq]
    simpa [RowRun.captures, capturesThrough, List.foldl_append] using more
  obtain ⟨ts, sup, m⟩ := matchRefRecords_each _ _ d.records.2 b mem
  exact targets_of_match m

theorem captures_snoc (d : RowRun C P Ty) (pre : List (Ev Ty)) (e : Ev Ty) :
    d.captures (pre ++ [e]) =
      captureEvent d.context (d.R.val d.m d.f) d.f.act d.snapshot (d.captures pre) e := by
  simp only [RowRun.captures, capturesThrough, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem event_formed (d : RowRun C P Ty) {e : Ev Ty} (he : e ∈ d.node.evs) :
    e.referentFormed d.context = true ∧ Joins.FormationRoot (fun _ => True) e := by
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have lt := (List.getElem?_eq_some_iff.mp d.atWhole).1
  have formed := pass.formed.2 d.j lt
  rw [d.atWhole, Option.getD_some] at formed
  exact formed e (d.mem_whole he)

theorem kept_nil (d : RowRun C P Ty) : CapturesKept d (d.captures []) := by
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have lt := (List.getElem?_eq_some_iff.mp d.atWhole).1
  have start := (pass.goodAt lt).1
  have eqi := Option.some.inj (Option.some.inj
    ((pass.atNode lt).before.symm.trans (Realized.ins_of_stateAt d.body d.state)))
  rw [eqi] at start
  refine ⟨start, ?_⟩
  intro g _ _ b found
  simp [RowRun.captures, capturesThrough] at found

theorem bound_found (d : RowRun C P Ty) {pre : List (Ev Ty)} {name : String}
    (h : name ∈ pre.flatMap Ev.boundRefs) :
    ∃ b, (d.captures pre).rev.find? (·.name == name) = some b := by
  have names := fold_names d.context (d.R.val d.m d.f) d.f.act d.snapshot pre ⟨d.input, 0, 0, []⟩
  have mem : name ∈ (d.captures pre).rev.map RefCapture.name := by
    have rev : name ∈ ((d.captures pre).rev.map RefCapture.name).reverse := by
      simp only [RowRun.captures, capturesThrough]
      rw [names]
      simpa using h
    simpa using rev
  obtain ⟨b, hb, eq⟩ := List.mem_map.mp mem
  cases hf : (d.captures pre).rev.find? (·.name == name) with
  | some b' => exact ⟨b', rfl⟩
  | none =>
    have absent := List.find?_eq_none.mp hf b hb
    simp [eq] at absent

/-- A name the node's events before `pre`'s end bound has a capture there. -/
theorem lookup_bound (d : RowRun C P Ty) {pre : List (Ev Ty)} {name : String}
    (h : name ∈ pre.flatMap Ev.boundRefs) (miss : (d.captures pre).refs.lookup name = none) : False := by
  obtain ⟨b, found⟩ := bound_found d h
  unfold CaptureState.refs at miss
  rw [lookup_of_find _ name b found] at miss
  cases miss

omit [Code C P] [DecidableEq Ty] in
theorem lookup_ne_none {V : Type} (r : String) (v : V) :
    ∀ (l1 l2 : List (String × V)), (l1 ++ (r, v) :: l2).lookup r ≠ none
  | [], l2 => by simp
  | (k, w) :: l1, l2 => by
    by_cases hk : r = k
    · subst hk
      simp
    · have ne : (r == k) = false := by
        cases h' : (r == k)
        · rfl
        · exact absurd (beq_iff_eq.mp h') hk
      simp only [List.cons_append, List.lookup, ne]
      exact lookup_ne_none r v l1 l2

/-- A reference variable the node has not bound yet holds, at an event
boundary, the binding it held when the row started. -/
theorem snapshot_binding (d : RowRun C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) {source : String} (hs : source ∈ e.boundRefs)
    {r : String} (user : machineName r = false) (miss : (d.captures pre).refs.lookup r = none)
    {now : Store} (snap : d.snapshot (d.captures pre).accesses = some now)
    {held : Held} {ts : List Place} (get : now.root? (.binding d.f.act r) = some held)
    (ht : held.targets = some ts) : d.m.store.root? (.binding d.f.act r) = some held := by
  have hp : pre <+: d.node.evs := ⟨e :: post, he.symm⟩
  obtain ⟨w, prior, bd⟩ := d.boundary_exists pre hp
  have pos := d.position_of_boundary pre w prior bd
  have same : now = w := Option.some.inj (snap.symm.trans pos.2.2.2.1)
  subst same
  have src : source ∈ d.node.evs.flatMap Ev.boundRefs := by
    rw [he]
    exact List.mem_flatMap.mpr ⟨e, by simp, hs⟩
  have written := d.written_lookup bd src user
  rw [miss] at written
  have claims := d.cut_claims bd
  obtain ⟨_, _, row, path, _⟩ := bd
  rcases path.reference_origin claims get ht with start | bind
  · exact start
  · exfalso
    have bound : (boundSoFar d.f.act prior).lookup r ≠ none := by
      obtain ⟨xs, ys, split⟩ := List.append_of_mem bind
      have one : boundSoFar d.f.act [RowEvent.refBind (.binding d.f.act r) ts held.support] =
          [(r, recordSel ts held.support.base)] := by
        simp [boundSoFar]
      rw [split, show xs ++ RowEvent.refBind (.binding d.f.act r) ts held.support :: ys =
          xs ++ ([RowEvent.refBind (.binding d.f.act r) ts held.support] ++ ys) from rfl,
        boundSoFar_append, boundSoFar_append, one]
      simpa using lookup_ne_none r (recordSel ts held.support.base) (boundSoFar d.f.act ys)
        (boundSoFar d.f.act xs)
    exact bound written

/-- A capture the event makes is of a name it binds, with the event's
selection; any other capture found is an earlier one. -/
theorem event_found (c : Ctx Ty) (val : Valuation) (act : ActId) (before : Nat → Option Store)
    (s : CaptureState Ty) (e : Ev Ty) {name : String} {b : RefCapture Ty}
    (found : (captureEvent c val act before s e).rev.find? (·.name == name) = some b) :
    (name ∈ e.boundRefs ∧ b.formed = captureSelection c val act s (before s.accesses) e name ∧
        b.selectors = captureSelectors c val act s (before s.accesses) e name ∧
        b.targets = (((evStep c s.input e).1.holders.find? (·.name == name)).map (·.targets)).getD []) ∨
      (name ∉ e.boundRefs ∧ s.rev.find? (·.name == name) = some b) := by
  generalize hF : (fun x => (⟨x, (((evStep c s.input e).1.holders.find? (·.name == x)).map
      (·.targets)).getD [], captureSelection c val act s
      (if e.boundRefs.isEmpty then none else before s.accesses) e x,
      captureSelectors c val act s (if e.boundRefs.isEmpty then none else before s.accesses) e x⟩ :
        RefCapture Ty)) = F
  have rev : (captureEvent c val act before s e).rev = (e.boundRefs.map F).reverse ++ s.rev := by
    subst hF
    rfl
  have nameF : ∀ x, (F x).name = x := by
    intro x
    subst hF
    rfl
  rw [rev] at found
  cases hit : (e.boundRefs.map F).reverse.find? (·.name == name) with
  | some y =>
    have yb : y = b := by simpa [List.find?_append, hit] using found
    subst yb
    left
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hit))
    have nm := List.find?_some hit
    simp only [nameF, beq_iff_eq] at nm
    subst nm
    have nonempty : e.boundRefs.isEmpty = false := by
      cases hb : e.boundRefs with
      | nil => rw [hb] at hx; cases hx
      | cons _ _ => rfl
    subst hF
    refine ⟨hx, ?_, ?_, rfl⟩
    · show captureSelection c val act s (if e.boundRefs.isEmpty then none else before s.accesses) e x = _
      simp only [nonempty, Bool.false_eq_true, ↓reduceIte]
    · show captureSelectors c val act s (if e.boundRefs.isEmpty then none else before s.accesses) e x = _
      simp only [nonempty, Bool.false_eq_true, ↓reduceIte]
  | none =>
    right
    refine ⟨fun mem => ?_, by simpa [List.find?_append, hit] using found⟩
    have absent := List.find?_eq_none.mp hit (F name)
      (List.mem_reverse.mpr (List.mem_map.mpr ⟨name, mem, rfl⟩))
    simp [nameF] at absent

theorem clean_at (d : RowRun C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) : (evStep d.context (d.captures pre).input e).2 = [] := by
  rw [(d.capturePositions pre).2.2.1]
  exact event_not_rejected d.reached.1.1 d.nodeAtRow pre e _ (d.whole_split he)

/-- A capture's start is an earlier capture of the node. -/
theorem earlier_src (d : RowRun C P Ty) {pre : List (Ev Ty)} (h : CapturesKept d (d.captures pre))
    {r : String} {g : Holder Ty} (hf : (d.captures pre).input.holders.find? (·.name == r) = some g)
    (valid : g.invalid = none) {b : RefCapture Ty}
    (fb : (d.captures pre).rev.find? (·.name == r) = some b) :
    (∀ now sel reads, b.formed = some (now, sel, reads) → ∀ o, SelUses sel o →
      Src d g.targets [] o) ∧
      ∀ q ∈ b.selectors, ∀ o, q.root = .state o → Src d g.targets g.dependencies o := by
  have gname : g.name = r := by simpa using List.find?_some hf
  exact h.2 g (List.mem_of_find?_eq_some hf) valid b (by rw [gname]; exact fb)

/-- A reference variable the node has not bound yet has the holder it had on
entry to the node, and holds what it held as the row started. -/
theorem unbound_input (d : RowRun C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) {x : String} (hx : x ∈ e.boundRefs) {p : RPlace Ty}
    {r : String} (hh : holderOf d.context p = some r) {g' : Holder Ty}
    (hf : (d.captures pre).input.holders.find? (·.name == r) = some g') (valid' : g'.invalid = none)
    (look : (d.captures pre).refs.lookup r = none) {now : Store}
    (snap : d.snapshot (d.captures pre).accesses = some now) :
    g' ∈ d.input.holders ∧ ∀ held ts, now.root? (.binding d.f.act r) = some held →
      held.targets = some ts → d.m.store.root? (.binding d.f.act g'.name) = some held := by
  have emem : e ∈ d.node.evs := by rw [he]; exact List.mem_append_right _ List.mem_cons_self
  have gname : g'.name = r := by simpa using List.find?_some hf
  obtain ⟨_, _, isRef⟩ := RowBinding.holder_shape hh
  obtain ⟨_, decl⟩ := RowTail.isRef_decl isRef
  have user : machineName r = false := RowTail.decl_not_machine d decl
  have free : g'.name ∉ pre.flatMap refWrites := by
    intro mem
    obtain ⟨e0, he0, hw⟩ := List.mem_flatMap.mp mem
    rcases refWrites_mem hw with bound | begun
    · exact lookup_bound d (List.mem_flatMap.mpr ⟨e0, he0, bound⟩) (by rw [gname]; exact look)
    · obtain ⟨x0, p0, gs0, _, rfl, _⟩ := Ev.begin_of_begun begun
      have only := d.atomic_only (show Ev.atomicBegin x0 p0 gs0 ∈ d.node.evs by
        rw [he]; exact List.mem_append_left _ he0)
      rw [only] at emem
      rw [List.mem_singleton.mp emem] at hx
      simp [Ev.boundRefs] at hx
  have prev : g' ∈ d.input.holders := EntryHolder.earlier_of_unbound d.context pre free valid'
    (by rw [← (d.capturePositions pre).2.2.1]; exact List.mem_of_find?_eq_some hf)
  exact ⟨prev, fun held ts get ht => by rw [gname]; exact snapshot_binding d he hx user look snap get ht⟩

/-- A capture's start is a reference variable the node has not bound yet. -/
theorem unbound_src (d : RowRun C P Ty) (tin : TrackedIn d) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) {x : String} (hx : x ∈ e.boundRefs) {p : RPlace Ty}
    {r : String} (hh : holderOf d.context p = some r) {g' : Holder Ty}
    (hf : (d.captures pre).input.holders.find? (·.name == r) = some g') (valid' : g'.invalid = none)
    (look : (d.captures pre).refs.lookup r = none) {now : Store}
    (snap : d.snapshot (d.captures pre).accesses = some now) {o : ObjId}
    (sst : selectsState now d.f.act r o) : Src d g'.targets g'.dependencies o := by
  obtain ⟨prev, same⟩ := unbound_input d he hx hh hf valid' look snap
  obtain ⟨held, ts, get, ht, sl⟩ := sst
  exact tin.1 g' prev valid' o ⟨held, ts, same held ts get ht, ht, sl⟩

/-- The same of a state the variable's targets lie in. -/
theorem unbound_target (d : RowRun C P Ty) (tin : TrackedIn d) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) {x : String} (hx : x ∈ e.boundRefs) {p : RPlace Ty}
    {r : String} (hh : holderOf d.context p = some r) {g' : Holder Ty}
    (hf : (d.captures pre).input.holders.find? (·.name == r) = some g') (valid' : g'.invalid = none)
    (look : (d.captures pre).refs.lookup r = none) {now : Store}
    (snap : d.snapshot (d.captures pre).accesses = some now) {o : ObjId}
    (sst : holdsState now d.f.act r o) : Src d g'.targets [] o := by
  obtain ⟨prev, same⟩ := unbound_input d he hx hh hf valid' look snap
  obtain ⟨held, ts, get, ht, sl⟩ := sst
  rcases tin.2.2.2 g' prev valid' o (held_start d ⟨held, ts, same held ts get ht, ht, sl⟩) with
    en | ⟨y, hl, ho, has⟩
  · exact Or.inl en
  · exact Or.inr ⟨y, hl, ho, .inl has⟩

/-- A capture's start is an entry target, whose binding the row started
with. -/
theorem entry_start (d : RowRun C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) {x : String} (hx : x ∈ e.boundRefs) {now : Store}
    (snap : d.snapshot (d.captures pre).accesses = some now) {z : String} {o : ObjId}
    (sst : selectsState now d.f.act (entryName z) o) : entryRecords d.m.trace d.f.act d.b o := by
  obtain ⟨held, ts, get, ht, sl⟩ := sst
  have hp' : pre <+: d.node.evs := ⟨e :: post, he.symm⟩
  obtain ⟨w, prior, bd⟩ := d.boundary_exists pre hp'
  have pos := d.position_of_boundary pre w prior bd
  have same : now = w := Option.some.inj (snap.symm.trans pos.2.2.2.1)
  subst same
  have src : x ∈ d.node.evs.flatMap Ev.boundRefs := by
    rw [he]
    exact List.mem_flatMap.mpr ⟨e, by simp, hx⟩
  have start := d.cut_entry_reference bd src get ht
  exact entry_logged_start d ⟨held, ts, start, ht, sl⟩

/-- A selection a node's formation resolves uses only states with an origin
through the place's locations. -/
theorem start_src (d : RowRun C P Ty) (tin : TrackedIn d) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) (h : CapturesKept d (d.captures pre)) {x : String}
    (hx : x ∈ e.boundRefs) {now : Store} (snap : d.snapshot (d.captures pre).accesses = some now)
    {p : RPlace Ty} (nd : .deref ∉ (writtenSteps d.context p).2)
    (valid : ∀ r, holderOf d.context p = some r →
      ∃ g, (d.captures pre).input.holders.find? (·.name == r) = some g ∧ g.invalid = none)
    (named : ∃ q ∈ e.places, q.root = p.root) {sel : Sel}
    (res : resolveFormation d.context (d.R.val d.m d.f) now d.f.act (d.captures pre).refs p = some sel)
    {o : ObjId} (u : SelUses sel o) :
    Src d (resolve (d.captures pre).input p) [] o := by
  have emem : e ∈ d.node.evs := by rw [he]; exact List.mem_append_right _ List.mem_cons_self
  rcases RowTail.resolved_states nd res u with ⟨r, s', hh, look, u'⟩ | ⟨r, hh, look, sst⟩ |
      ⟨z, _, _, sst⟩ | ⟨z, _, root, _⟩
  · obtain ⟨g', hf, valid'⟩ := valid r hh
    unfold CaptureState.refs at look
    obtain ⟨b', fb, hb'⟩ := find_of_lookup _ r _ look
    obtain ⟨⟨now', s'', rd'⟩, fo, eqs⟩ := Option.map_eq_some_iff.mp hb'
    have es : s'' = s' := eqs
    subst es
    exact src_through d hh hf ((earlier_src d h hf valid' fb).1 now' s'' rd' fo o u')
  · obtain ⟨g', hf, valid'⟩ := valid r hh
    exact src_through d hh hf (unbound_target d tin he hx hh hf valid' look snap sst)
  · exact Or.inl (entry_start d he hx snap sst.uses)
  · obtain ⟨q, hq, qr⟩ := named
    exact absurd (qr.trans root) (RowTail.place_not_state d emem hq z)

/-- A key set a capture inherits through its place's start has an origin
through the place's locations and key sets. -/
theorem inherited_src (d : RowRun C P Ty) (tin : TrackedIn d) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) (h : CapturesKept d (d.captures pre)) {x : String}
    (hx : x ∈ e.boundRefs) {now : Store} (snap : d.snapshot (d.captures pre).accesses = some now)
    {p : RPlace Ty} (nd : .deref ∉ (writtenSteps d.context p).2)
    (valid : ∀ r, holderOf d.context p = some r →
      ∃ g, (d.captures pre).input.holders.find? (·.name == r) = some g ∧ g.invalid = none)
    {q : Place} (hq : q ∈ pathSelectors now d.f.act
      (fun r => ((d.captures pre).rev.find? (·.name == r)).map (·.selectors)) p)
    {o : ObjId} (root : q.root = .state o) :
    Src d (resolve (d.captures pre).input p) (dependenciesOf (d.captures pre).input p) o := by
  rcases pathSel_cases nd hq with ⟨r, hh, ⟨keys, look, hk⟩ | ⟨look, held, get, hk⟩⟩ |
      ⟨z, _, held, get, hk⟩
  · obtain ⟨g, hf, gv⟩ := valid r hh
    have look' : ((d.captures pre).rev.find? (·.name == r)).map (·.selectors) = some keys := look
    cases fb : (d.captures pre).rev.find? (·.name == r) with
    | none => rw [fb] at look'; simp at look'
    | some b =>
      rw [fb] at look'
      have eq : b.selectors = keys := by simpa using look'
      subst eq
      exact src_resolve d hh hf ((earlier_src d h hf gv fb).2 q hk o root)
  · obtain ⟨g, hf, gv⟩ := valid r hh
    have look' : ((d.captures pre).rev.find? (·.name == r)).map (·.selectors) = none := look
    have fnone : (d.captures pre).rev.find? (·.name == r) = none := by
      cases fb : (d.captures pre).rev.find? (·.name == r) with
      | none => rfl
      | some b => rw [fb] at look'; simp at look'
    have miss : (d.captures pre).refs.lookup r = none := by
      unfold CaptureState.refs
      exact lookup_none_of_find _ r fnone
    obtain ⟨ts, ht⟩ := targets_of_selector hk
    exact src_resolve d hh hf
      (unbound_src d tin he hx hh hf gv miss snap ⟨held, ts, get, ht, .inr ⟨q, hk, root⟩⟩)
  · obtain ⟨ts, ht⟩ := targets_of_selector hk
    exact Or.inl (entry_start d he hx snap ⟨held, ts, get, ht, .inr ⟨q, hk, root⟩⟩)

/-- What an entries formation's selecting set uses is reached through a key
set of the reference it binds. -/
theorem keys_src (d : RowRun C P Ty) {a : AState Ty} {y : String} {m keys : RPlace Ty} {i : Sym}
    {g : Holder Ty} (clean : (evStep d.context a (.formEntries y m keys i)).2 = [])
    (hg : g ∈ (evStep d.context a (.formEntries y m keys i)).1.holders) (hy : g.name = y)
    (nonempty : ∃ t, t ∈ g.targets) {o : ObjId}
    (h : Src d (resolve a keys) (dependenciesOf a keys) o) : Src d g.targets g.dependencies o := by
  obtain ⟨t, ht⟩ := nonempty
  rcases h with en | ⟨x, hl, ho, has | has⟩
  · exact Or.inl en
  · exact Or.inr ⟨x, hl, ho, .inr (keys_deps clean hg hy ht (.inl has))⟩
  · exact Or.inr ⟨x, hl, ho, .inr (keys_deps clean hg hy ht (.inr has))⟩

/-- The capture an event makes keeps its origin. -/
theorem fresh_src (d : RowRun C P Ty) (tin : TrackedIn d) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) (h : CapturesKept d (d.captures pre)) {g : Holder Ty}
    (hg : g ∈ (evStep d.context (d.captures pre).input e).1.holders) (hx : g.name ∈ e.boundRefs)
    (nonempty : ∃ t, t ∈ g.targets) {now : Store} {sel : Sel} {reads : List (Nat × Place)}
    (form : captureSelection d.context (d.R.val d.m d.f) d.f.act (d.captures pre)
      (d.snapshot (d.captures pre).accesses) e g.name = some (now, sel, reads)) :
    (∀ o, SelUses sel o → Src d g.targets [] o) ∧
      ∀ q ∈ captureSelectors d.context (d.R.val d.m d.f) d.f.act (d.captures pre)
          (d.snapshot (d.captures pre).accesses) e g.name, ∀ o, q.root = .state o →
        Src d g.targets g.dependencies o := by
  have emem : e ∈ d.node.evs := by rw [he]; exact List.mem_append_right _ List.mem_cons_self
  have formed := event_formed d emem
  have clean := clean_at d he
  have typed := (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atWhole) (d.mem_whole emem)).1
  obtain ⟨snap, p, hp, res⟩ := captureSelection_parts form
  obtain ⟨targets, deps, nd⟩ := formed_source (c := d.context) (a := (d.captures pre).input)
    typed formed.1 clean hg hx hp
  have mono : ∀ {o}, Src d (resolve (d.captures pre).input p) (dependenciesOf (d.captures pre).input p) o →
      Src d g.targets g.dependencies o :=
    fun s => src_mono d (fun _ has => by rw [targets]; exact has) deps s
  have valid : ∀ r, holderOf d.context p = some r →
      ∃ g', (d.captures pre).input.holders.find? (·.name == r) = some g' ∧ g'.invalid = none :=
    fun r hh => formation_valid clean hp hh
  refine ⟨fun o u => by rw [targets]; exact start_src d tin he h hx snap nd valid (formed_root hp) res u, ?_⟩
  intro q hq o root
  rw [snap] at hq
  rcases captureSelectors_cases hp hq with hin | ⟨y, m, keys, i, rfl, hk | hk⟩
  · exact mono (inherited_src d tin he h hx snap nd valid hin root)
  · have fm := formed.1
    simp only [Ev.referentFormed, Bool.and_eq_true] at fm
    have ndk : .deref ∉ (writtenSteps d.context keys).2 := by simpa using fm.2
    have hy : g.name = y := by simpa [Ev.boundRefs] using hx
    exact keys_src d clean hg hy nonempty
      (inherited_src d tin he h hx snap ndk (fun r hh => entries_valid clean hh) hk root)
  · have fm := formed.1
    simp only [Ev.referentFormed, Bool.and_eq_true] at fm
    have ndk : .deref ∉ (writtenSteps d.context keys).2 := by simpa using fm.2
    have hy : g.name = y := by simpa [Ev.boundRefs] using hx
    exact keys_src d clean hg hy nonempty
      (src_wide d (start_src d tin he h hx snap ndk (fun r hh => entries_valid clean hh)
        ⟨keys, by simp [Ev.places], rfl⟩ hk root))

/-- One event keeps the captures' origins. -/
theorem kept_step (d : RowRun C P Ty) (tin : TrackedIn d) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) (h : CapturesKept d (d.captures pre)) :
    CapturesKept d (d.captures (pre ++ [e])) := by
  have matched : ∀ b ∈ (d.captures (pre ++ [e])).rev,
      (∃ t, t ∈ b.targets) ∧ ∃ data, b.formed = some data :=
    fun b hb => capture_matched d ⟨post, by rw [he]; simp⟩ hb
  rw [captures_snoc] at matched ⊢
  have emem : e ∈ d.node.evs := by rw [he]; exact List.mem_append_right _ List.mem_cons_self
  have good := h.1.event _ e (event_formed d emem)
  refine ⟨good, ?_⟩
  intro g hg valid b found
  have hg' : g ∈ (evStep d.context (d.captures pre).input e).1.holders := hg
  rcases event_found _ _ _ _ _ e found with ⟨hx, fb, fs, ft⟩ | ⟨free, older⟩
  · have lk : (evStep d.context (d.captures pre).input e).1.holders.find? (·.name == g.name) = some g :=
      good.holders.lookup hg
    rw [lk] at ft
    obtain ⟨⟨t, ht⟩, ⟨⟨now, sel, reads⟩, hfo⟩⟩ := matched b (List.mem_of_find?_eq_some found)
    have nonempty : ∃ t, t ∈ g.targets := ⟨t, by simpa [ft] using ht⟩
    have form : captureSelection d.context (d.R.val d.m d.f) d.f.act (d.captures pre)
        (d.snapshot (d.captures pre).accesses) e g.name = some (now, sel, reads) := by
      rw [← fb]; exact hfo
    have fresh := fresh_src d tin he h hg' hx nonempty form
    refine ⟨fun now' sel' reads' form' o u => ?_, fun q hq o root => fresh.2 q (by rw [← fs]; exact hq) o root⟩
    rw [hfo] at form'
    simp only [Option.some.injEq, Prod.mk.injEq] at form'
    obtain ⟨rfl, rfl, rfl⟩ := form'
    exact fresh.1 o u
  · have freeW : g.name ∉ [e].flatMap refWrites := by
      intro mem
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at mem
      rcases refWrites_mem mem with bound | begun
      · exact free bound
      · obtain ⟨x0, p0, gs0, _, rfl, _⟩ := Ev.begin_of_begun begun
        have only := d.atomic_only emem
        have empty : pre = [] := by
          cases pre with
          | nil => rfl
          | cons x xs =>
            rw [he] at only
            simp at only
        subst empty
        simp [RowRun.captures, capturesThrough] at older
    have prev : g ∈ (d.captures pre).input.holders :=
      EntryHolder.earlier_of_unbound d.context [e] freeW valid hg'
    exact h.2 g prev valid b older

theorem kept_aux (d : RowRun C P Ty) (tin : TrackedIn d) :
    ∀ (xs acc post : List (Ev Ty)), d.node.evs = acc ++ xs ++ post → CapturesKept d (d.captures acc) →
      CapturesKept d (d.captures (acc ++ xs))
  | [], acc, _, _, h => by simpa using h
  | e :: xs, acc, post, he, h => by
    have split : d.node.evs = acc ++ e :: (xs ++ post) := by rw [he]; simp
    have next := kept_step d tin split h
    have more := kept_aux d tin xs (acc ++ [e]) post (by rw [he]; simp) next
    simpa using more

theorem kept_at (d : RowRun C P Ty) (tin : TrackedIn d) {pre post : List (Ev Ty)}
    (he : d.node.evs = pre ++ post) : CapturesKept d (d.captures pre) := by
  have := kept_aux d tin pre [] post (by simpa using he) (kept_nil d)
  simpa using this

/-- A valid holder of the state after the events made has, for each state its
targets lie in at the cut, an origin through its own targets. The node may go
on after the cut. -/
theorem boundary_src (d : RowRun C P Ty) (tin : TrackedIn d) {g : Holder Ty}
    (hg : g ∈ (d.captures d.node.evs).input.holders) (valid : g.invalid = none) (user : machineName g.name = false)
    (notBinder : ∀ e ∈ d.node.evs, g.name ∉ e.begun) {o : ObjId}
    (here : holdsState d.store d.f.act g.name o) : Src d g.targets [] o := by
  obtain ⟨held, ts, get, ht, sl⟩ := here
  by_cases bound : g.name ∈ d.node.evs.flatMap Ev.boundRefs
  · have kept := kept_at d tin (List.append_nil d.node.evs).symm
    obtain ⟨b, found⟩ := bound_found d bound
    obtain ⟨_, ⟨now, sel, reads⟩, form⟩ :=
      capture_matched d (List.prefix_refl _) (List.mem_of_find?_eq_some found)
    have look := d.written_lookup d.finalBoundary bound user
    unfold CaptureState.refs at look
    rw [lookup_of_find _ g.name b found, form] at look
    have look : (boundSoFar d.f.act d.events).lookup g.name = some (some sel) := look
    have claims := d.cut_claims d.finalBoundary
    obtain ⟨_, _, row, path, _⟩ := d.finalBoundary
    refine (kept.2 g hg valid b found).1 now sel reads form o (selects_uses (held := held) ?_ ht sl)
    cases held with
    | owned v => cases ht
    | ref q ks =>
      rcases RowBinding.prefix_newest path claims d.f.act g.name (sel := .one q) (ks := ks) get with none_ | some_
      · rw [look] at none_
        cases none_
      · obtain rfl : sel = .one q := by simpa [look] using some_
        simp [Held.selects]
    | range q es ks =>
      rcases RowBinding.prefix_newest path claims d.f.act g.name (sel := .elems q es) (ks := ks) get with none_ | some_
      · rw [look] at none_
        cases none_
      · obtain rfl : sel = .elems q es := by simpa [look] using some_
        simp [Held.selects]
  · have free : g.name ∉ d.node.evs.flatMap refWrites := by
      intro mem
      obtain ⟨e0, he0, hw⟩ := List.mem_flatMap.mp mem
      rcases refWrites_mem hw with b0 | begun
      · exact bound (List.mem_flatMap.mpr ⟨e0, he0, b0⟩)
      · exact notBinder e0 he0 begun
    have prev : g ∈ d.input.holders := EntryHolder.earlier_of_unbound d.context d.node.evs free valid
      (by rw [← (d.capturePositions d.node.evs).2.2.1]; exact hg)
    have before := ExitHistory.inherited_held d (a := d.f.act) (name := g.name) (fun _ => ⟨free, user⟩)
    rcases tin.2.2.2 g prev valid o (held_start d ⟨held, ts, before held ts get ht, ht, sl⟩) with
      en | ⟨y, hl, ho, has⟩
    · exact Or.inl en
    · exact Or.inr ⟨y, hl, ho, .inl has⟩

omit [DecidableEq Ty] in
theorem last_selects {tc : TypeCells Ty} {val : Valuation} {u v : Store} {act : ActId} {name : String}
    {bs : List (RefCapture Ty)} {b : RefCapture Ty} {held : Held}
    (all : boundRefsHeld tc val u act v bs = true)
    (last : bs.reverse.find? (·.name == name) = some b)
    (get : v.root? (.binding act name) = some held) :
    ∃ now sel reads, b.formed = some (now, sel, reads) ∧ held.selects sel = true ∧
      held.selectors = b.selectors := by
  induction bs with
  | nil => cases last
  | cons y ys ih =>
    simp only [boundRefsHeld, Bool.and_eq_true] at all
    cases hit : ys.reverse.find? (·.name == name) with
    | some z =>
      have same : z = b := by simpa [List.reverse_cons, List.find?_append, hit] using last
      exact ih all.2 (same ▸ hit)
    | none =>
      have eq : b.name = name := by simpa using List.find?_some last
      have only : y = b := by
        by_cases he : y.name = name
        · simpa [List.reverse_cons, List.find?_append, hit, he] using last
        · simp [List.reverse_cons, List.find?_append, hit, he] at last
      subst y
      have miss : ys.any (·.name == name) = false := by
        apply List.any_eq_false.mpr
        intro z hz
        simpa using List.find?_eq_none.mp hit z (List.mem_reverse.mpr hz)
      have checked := all.1
      cases form : b.formed with
      | none => simp [form] at checked
      | some data =>
        obtain ⟨now, sel, reads⟩ := data
        simp only [form, eq, miss, Bool.false_or, get, Bool.and_eq_true] at checked
        exact ⟨now, sel, reads, rfl, checked.1, beq_iff_eq.mp checked.2.1⟩

/-- A valid holder of the state after `pre`, which the rest of the node does
not bind, uses in the store the row leaves only states with an origin through
its own targets and key sets, and what its targets select has one through its
targets. -/
theorem store_src (d : RowWhole C P Ty) (tin : TrackedIn d.toRowRun) {pre post : List (Ev Ty)}
    (he : d.node.evs = pre ++ post) (quiet : ∀ y ∈ post, refWrites y = [])
    {g : Holder Ty} (hg : g ∈ (d.captures pre).input.holders) (valid : g.invalid = none)
    (user : machineName g.name = false) (notBinder : ∀ e ∈ d.node.evs, g.name ∉ e.begun)
    {o : ObjId} :
    (selectsState d.store d.f.act g.name o → Src d.toRowRun g.targets g.dependencies o) ∧
      (holdsState d.store d.f.act g.name o → Src d.toRowRun g.targets [] o) := by
  by_cases bound : g.name ∈ pre.flatMap Ev.boundRefs
  · have kept := kept_at d.toRowRun tin he
    obtain ⟨b, found⟩ := bound_found d.toRowRun bound
    have same : (d.captures d.node.evs).rev = (d.captures pre).rev := by
      simp only [RowRun.captures, capturesThrough, he, List.foldl_append]
      apply fold_quiet
      intro y hy
      have := quiet y hy
      unfold refWrites at this
      exact (List.append_eq_nil_iff.mp this).1
    have bs : (nodeCaptures d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input d.node.evs).reverse =
        (d.captures d.node.evs).rev := by
      simp [nodeCaptures, RowRun.captures]
    have kb := kept.2 g hg valid b found
    have targeted : holdsState d.store d.f.act g.name o → Src d.toRowRun g.targets [] o := by
      rintro ⟨held, ts, get, ht, sl⟩
      obtain ⟨now, s', reads, form, selects, _⟩ := last_selects
        (stepLeaves_parts d.stepChecks.2).boundRefsHeld (by rw [bs, same]; exact found) get
      exact kb.1 now s' reads form o (selects_uses selects ht sl)
    refine ⟨?_, targeted⟩
    rintro ⟨held, ts, get, ht, sl | ⟨q, hq, root⟩⟩
    · exact src_wide d.toRowRun (targeted ⟨held, ts, get, ht, sl⟩)
    · obtain ⟨_, _, _, _, _, sels⟩ := last_selects
        (stepLeaves_parts d.stepChecks.2).boundRefsHeld (by rw [bs, same]; exact found) get
      exact kb.2 q (by rw [← sels]; exact hq) o root
  · have free : g.name ∉ d.node.evs.flatMap refWrites := by
      intro mem
      obtain ⟨e0, he0, hw⟩ := List.mem_flatMap.mp mem
      rcases refWrites_mem hw with b0 | begun
      · rw [he] at he0
        rcases List.mem_append.mp he0 with inPre | inPost
        · exact bound (List.mem_flatMap.mpr ⟨e0, inPre, b0⟩)
        · have q := quiet e0 inPost
          unfold refWrites at q
          rw [(List.append_eq_nil_iff.mp q).1] at b0
          cases b0
      · exact notBinder e0 he0 begun
    have freePre : g.name ∉ pre.flatMap refWrites := by
      intro mem
      apply free
      rw [he, List.flatMap_append]
      exact List.mem_append_left _ mem
    have prev : g ∈ d.input.holders := EntryHolder.earlier_of_unbound d.context pre freePre valid
      (by rw [← (d.capturePositions pre).2.2.1]; exact hg)
    have before := ExitHistory.inherited_held d.toRowRun (a := d.f.act) (name := g.name) (fun _ => ⟨free, user⟩)
    refine ⟨?_, ?_⟩
    · rintro ⟨held, ts, get, ht, sl⟩
      exact tin.1 g prev valid o ⟨held, ts, before held ts get ht, ht, sl⟩
    · rintro ⟨held, ts, get, ht, sl⟩
      rcases tin.2.2.2 g prev valid o (held_start d.toRowRun ⟨held, ts, before held ts get ht, ht, sl⟩) with
        en | ⟨y, hl, ho, has⟩
      · exact Or.inl en
      · exact Or.inr ⟨y, hl, ho, .inl has⟩

end Kept


/-! ## The edges out of the node -/

section Edges

variable {Ty : Type} [DecidableEq Ty]

/-- A valid holder at the end of an edge has a valid holder of the same name
at the edge's start, and the edge keeps each of its targets rooted at a
statement's binding. -/
theorem transfer_has {k : Nat} {rb : List String} {o a : AState Ty}
    (tr : Joins.Transfer k (o.atHeader k rb) a) {g : Holder Ty} (hg : g ∈ a.holders)
    (valid : g.invalid = none) :
    ∃ z ∈ o.holders, z.name = g.name ∧ z.invalid = none ∧
      (∀ x, Joins.Has (fun l => l.root = .state x) z.targets →
        Joins.Has (fun l => l.root = .state x) g.targets) ∧
      ∀ x, Joins.HasSet (fun l => l.root = .state x) z.dependencies →
        Joins.HasSet (fun l => l.root = .state x) g.dependencies := by
  obtain ⟨y, hy, eq, good, keeps⟩ := tr.refs g hg valid
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  rw [Holder.atHeader_name] at eq
  rw [Holder.atHeader_invalid] at good
  have stable : ∀ (t : Nat × String) (x : String),
      Joins.StableAt t (fun l : Loc Ty => l.root = .state x) := by
    intro t x loc path _ ok prefixRoot _ _
    show path.root = .state x
    rw [prefixRoot, Joins.known_root]
    exact ok
  refine ⟨z, hz, eq, good, fun x has => ?_, fun x has => ?_⟩
  · obtain ⟨l, hl, root⟩ := has
    apply keeps.1 (stable _ x)
    unfold Holder.atHeader
    split
    · exact ⟨_, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩),
        by simpa only [Joins.root_atHeader] using root⟩
    · exact ⟨l, hl, root⟩
  · obtain ⟨dd, hd, root⟩ := has
    apply keeps.2 (stable _ x)
    unfold Holder.atHeader
    split
    · exact ⟨_, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨dd, hd, rfl⟩),
        by simpa only [Joins.root_atHeader] using root⟩
    · exact ⟨dd, hd, root⟩

theorem zip_partner {α β : Type} : ∀ (xs : List α) (ys : List β), xs.length = ys.length →
    ∀ {x : α}, x ∈ xs → ∃ y ∈ ys, (x, y) ∈ xs.zip ys
  | [], _, _, _, h => by cases h
  | _ :: _, [], len, _, _ => by simp at len
  | a :: as, b :: bs, len, x, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨b, List.mem_cons_self, by simp⟩
    · obtain ⟨y, hy, hz⟩ := zip_partner as bs (by simpa using len) h'
      exact ⟨y, List.mem_cons_of_mem _ hy, by simp [hz]⟩

omit [DecidableEq Ty] in
/-- A value a call binds past its callee's parameters is the same reference
as one it binds to a parameter. -/
theorem entry_copies {cb : Body Ty} {args : List (String × Held)} (h : entryArgsMatch cb args = true)
    {v : Held} (hv : v ∈ (args.drop cb.params.length).map (·.2)) :
    ∃ w ∈ (args.take cb.params.length).map (·.2), w.targets = v.targets ∧ w.support = v.support := by
  simp only [entryArgsMatch, entriesPaired, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨_, len, all⟩ := h
  obtain ⟨w, hw, pair⟩ := zip_partner _ _ len hv
  have same := List.all_eq_true.mp all _ pair
  simp only [Held.sameRef, Bool.and_eq_true, beq_iff_eq] at same
  obtain ⟨⟨⟨se, _⟩, te⟩, be⟩ := same
  have sup : w.support = v.support := by
    show RefSupport.mk w.base w.selectors = RefSupport.mk v.base v.selectors
    rw [se, be]
  refine ⟨w, ?_, te.symm, sup⟩
  obtain ⟨⟨par, y, w'⟩, hm, hf⟩ := List.mem_filterMap.mp hw
  have eq : w' = w := by
    try simp only at hf
    split at hf
    · exact Option.some.inj hf
    · cases hf
  subst eq
  exact List.mem_map.mpr ⟨(y, w'), (List.of_mem_zip hm).2, rfl⟩

/-- A held value a call's arguments match is owned or selects what a
reference argument's place resolves to in the store the row leaves. -/
theorem argsMatch_refs {c : Ctx Ty} {val : Valuation} {store : Store} {act : ActId} {sa : AState Ty} :
    ∀ (tys : List Ty) (eargs : List (Arg Ty)) (hs : List Held),
      argsMatch c val store act sa tys eargs hs = true → ∀ v ∈ hs, ∀ ts, v.targets = some ts →
        ∃ p, Arg.ref p ∈ eargs ∧
          (∃ sel, resolveFormation c val store act [] p = some sel ∧ v.selects sel = true) ∧
          v.selectors = pathSelectors store act (fun _ => none) p
  | [], eargs, hs, ok, v, hv, _, _ => by
    cases eargs with
    | nil =>
      cases hs with
      | nil => cases hv
      | cons _ _ => simp [argsMatch] at ok
    | cons a as => cases a <;> cases hs <;> simp [argsMatch] at ok
  | _ :: _, [], hs, ok, _, _, _, _ => by cases hs <;> simp [argsMatch] at ok
  | _ :: _, a :: _, [], ok, _, _, _, _ => by cases a <;> simp [argsMatch] at ok
  | _ :: tys, .own _ :: as, h :: hs, ok, v, hv, ts, ht => by
    simp only [argsMatch, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp hv with rfl | hv'
    · cases v with
      | owned w => simp [Held.targets] at ht
      | ref q => simp at ok
      | range b es => simp at ok
    · obtain ⟨p, hp, rest⟩ := argsMatch_refs tys as hs ok.2 v hv' ts ht
      exact ⟨p, List.mem_cons_of_mem _ hp, rest⟩
  | _ :: tys, .ref p :: as, h :: hs, ok, v, hv, ts, ht => by
    simp only [argsMatch, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp hv with rfl | hv'
    · obtain ⟨sel, hsel, sl⟩ := any_witness ok.1.2.1
      exact ⟨p, List.mem_cons_self, ⟨sel, hsel, sl⟩, beq_iff_eq.mp ok.1.2.2.1⟩
    · obtain ⟨q, hq, rest⟩ := argsMatch_refs tys as hs ok.2 v hv' ts ht
      exact ⟨q, List.mem_cons_of_mem _ hq, rest⟩

omit [DecidableEq Ty] in
/-- An argument temporary keeps the key sets its place inherits. -/
theorem prepared_selectors {c : Ctx Ty} {val : Valuation} {act : ActId} {args : List (Arg Ty)}
    {source prepared : Store} (h : preparedRefsMatch c val act args source prepared = true) {i : Nat}
    {p : RPlace Ty} (hi : args[i]? = some (.ref p)) {v : Held}
    (get : prepared.root? (.binding act (tempName "arg" i)) = some v) :
    v.selectors = pathSelectors source act (fun _ => none) p := by
  have lt : i < args.length := (List.getElem?_eq_some_iff.mp hi).1
  have one := List.all_eq_true.mp h i (List.mem_range.mpr lt)
  rw [hi] at one
  rw [get] at one
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp one).2

theorem tail_some (c : Ctx Ty) : ∀ (evs : List (Ev Ty)) (s : AState Ty), evs.any Ev.isTailCall = true →
    ∃ r, tailCallArgs c s evs = some r
  | [], _, h => by simp at h
  | e :: es, s, h => by
    cases e
    case call f as ws dd tl =>
      cases tl
      · have h' : es.any Ev.isTailCall = true := by simpa [Ev.isTailCall] using h
        obtain ⟨r, hr⟩ := tail_some c es _ h'
        exact ⟨r, by simpa [tailCallArgs] using hr⟩
      · exact ⟨_, rfl⟩
    all_goals
      have h' : es.any Ev.isTailCall = true := by simpa [Ev.isTailCall] using h
      obtain ⟨r, hr⟩ := tail_some c es _ h'
      exact ⟨r, by simpa [tailCallArgs] using hr⟩

theorem tail_at (c : Ctx Ty) : ∀ (evs : List (Ev Ty)) (s : AState Ty) {st : AState Ty} {args : List (Arg Ty)},
    tailCallArgs c s evs = some (st, args) →
      ∃ pre f ws dst post, evs = pre ++ Ev.call f args ws dst true :: post ∧
        st = pre.foldl (fun s e => (evStep c s e).1) s
  | [], _, _, _, h => by simp [tailCallArgs] at h
  | e :: es, s, st, args, h => by
    have step : tailCallArgs c (evStep c s e).1 es = some (st, args) →
        ∃ pre f ws dst post, e :: es = pre ++ Ev.call f args ws dst true :: post ∧
          st = pre.foldl (fun s e => (evStep c s e).1) s := by
      intro h'
      obtain ⟨pre, f, ws, dst, post, eq, rfl⟩ := tail_at c es _ h'
      exact ⟨e :: pre, f, ws, dst, post, by rw [eq]; rfl, rfl⟩
    cases e
    case call f as ws dd tl =>
      cases tl
      · exact step (by simpa [tailCallArgs] using h)
      · simp only [tailCallArgs, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], f, ws, dd, es, rfl, rfl⟩
    all_goals exact step (by simpa [tailCallArgs] using h)

theorem last_split {α : Type} : ∀ {l : List α} {a : α}, l.getLast? = some a → ∃ pre, l = pre ++ [a]
  | [], _, h => by cases h
  | [x], a, h => by
    have e : x = a := by simpa using h
    subst e
    exact ⟨[], rfl⟩
  | x :: y :: ys, a, h => by
    obtain ⟨pre, eq⟩ := last_split (l := y :: ys) h
    exact ⟨x :: pre, by rw [eq]; rfl⟩

end Edges

/-! ## What the row leaves at the node's successors -/

section Out

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- What the row leaves in the analysis state after its node, with the
store and trace after it, the holding of the next point and the statements
`lab` the next point has open. -/
structure OutKept (d : RowWhole C P Ty) (trace : History) (held : List ObjId) (lab : String → Prop) :
    Prop where
  holders : ∀ h ∈ d.output.holders, h.invalid = none → ∀ o, selectsState d.store d.f.act h.name o →
    entryRecords trace d.f.act d.b o ∨
      ∃ x, lab x ∧ bindsHeld trace held d.f.act x o ∧ (Joins.Has (fun l => l.root = .state x) h.targets ∨
        Joins.HasSet (fun l => l.root = .state x) h.dependencies)
  temps : ∀ (i : Nat) x t, d.b.params[i]? = some (x, t, .ref) → ∀ o,
    selectsState d.store d.f.act (tempName "arg" i) o →
      (∃ x, lab x ∧ o ∈ held) ∨ entryRecords trace d.f.act d.b o
  binders : ∀ x ∈ d.b.atomicBinders, ∀ h ∈ d.output.holders, h.name = x → h.invalid = none →
    lab x ∧ Joins.Has (fun l => l.root = .state x) h.targets
  targets : ∀ h ∈ d.output.holders, h.invalid = none → ∀ o, selectsTarget d.store trace d.f.act h.name o →
    entryRecords trace d.f.act d.b o ∨
      ∃ x, lab x ∧ bindsHeld trace held d.f.act x o ∧ Joins.Has (fun l => l.root = .state x) h.targets

theorem OutKept.land (d : RowWhole C P Ty) {trace : History} {held : List ObjId} {lab : String → Prop}
    (h : OutKept d trace held lab) {k : Nat} (edge : k ∈ d.node.succ ∨ d.node.back = some k)
    (lk : ∀ x, lab x → isOpen d.b k x) {a : AState Ty}
    (ha : d.R.stateAt d.fn k = some a) : trackedAt d.store trace held d.f.act d.b k a := by
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have out := d.out
  simp only [Realized.outAt, Realized.analysis, d.body, Option.map_some, Option.bind_some] at out
  have tr := Joins.edge_transfer pass d.reached.1.2.1 d.body d.atNode edge out
    (Realized.ins_of_stateAt d.body ha)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg valid o sel
    obtain ⟨z, hz, name, zvalid, keep, keepSet⟩ := transfer_has tr hg valid
    rcases h.holders z hz zvalid o (by rw [name]; exact sel) with en | ⟨x, lx, ho, has | has⟩
    · exact Or.inl en
    · exact Or.inr ⟨x, lk x lx, ho, .inl (keep x has)⟩
    · exact Or.inr ⟨x, lk x lx, ho, .inr (keepSet x has)⟩
  · intro i x t hp o sel
    rcases h.temps i x t hp o sel with ⟨y, ly, ho⟩ | en
    · obtain ⟨t', lt, _⟩ := lk y ly
      exact Or.inl ⟨t', lt, ho⟩
    · exact Or.inr en
  · intro x hx g hg name valid
    obtain ⟨z, hz, zname, zvalid, keep, _⟩ := transfer_has tr hg valid
    obtain ⟨lx, has⟩ := h.binders x hx z hz (zname.trans name) zvalid
    exact ⟨lk x lx, keep x has⟩
  · intro g hg valid o sel
    obtain ⟨z, hz, name, zvalid, keep, _⟩ := transfer_has tr hg valid
    rcases h.targets z hz zvalid o (by rw [name]; exact sel) with en | ⟨x, lx, ho, has⟩
    · exact Or.inl en
    · exact Or.inr ⟨x, lk x lx, ho, keep x has⟩

theorem OutKept.frame (d : RowWhole C P Ty) {trace : History} {held : List ObjId} {lab : String → Prop}
    (h : OutKept d trace held lab)
    (lk : ∀ k, (k ∈ d.node.succ ∨ d.node.back = some k) → ∀ x, lab x → isOpen d.b k x)
    (n : P) (next : (match d.R.nodeOf n with
      | some (g, k) => g == d.fn && (d.node.succ.contains k || d.node.back == some k)
      | none => false) = true) :
    trackedFrame d.R d.store trace held {d.f with point := n} := by
  intro g k b a pt hb ha
  change d.R.nodeOf n = some (g, k) at pt
  simp only [pt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at next
  obtain ⟨rfl, follows⟩ := next
  rw [d.body] at hb
  cases hb
  exact OutKept.land d h follows (lk k follows) ha

/-! ### A node's argument references -/

theorem call_typed (d : RowWhole C P Ty) {fn : Nat} {args : List (Arg Ty)} {writes : List (RPlace Ty)}
    {dest : Option String} (he : Ev.call fn args writes dest true ∈ d.node.evs) :
    fn = d.fn ∧ argsTyped d.R.tc d.b d.b args 0 = true := by
  have typed := (callsTyped_at d.reached.1.2.2.2.1 d.body (List.mem_of_getElem? d.atNode) he).1
  simp only [evTyped] at typed
  cases hf : d.R.prog[fn]? with
  | none => simp [hf] at typed
  | some cb =>
    simp only [hf, Bool.and_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at typed
    obtain ⟨⟨hargs, hfn⟩, _⟩ := typed
    subst hfn
    rw [d.body] at hf
    cases hf
    exact ⟨rfl, hargs⟩

theorem tail_held (d : RowWhole C P Ty) :
    tailArgsHeld d.context (d.R.val d.m d.f) d.store d.f.act d.input d.node.evs = true :=
  (stepLeaves_parts d.stepChecks.2).tailArgsHeld

theorem call_clean (d : RowWhole C P Ty) {pre post : List (Ev Ty)} {fn : Nat} {args : List (Arg Ty)}
    {ws : List (RPlace Ty)} {dest : Option String} {tl : Bool}
    (he : d.node.evs = pre ++ .call fn args ws dest tl :: post) :
    (RowEditEvents.argsFrom d.context args (d.captures pre).input []).2 = [] := by
  rw [(d.capturePositions pre).2.2.1]
  let st := pre.foldl (fun s e => (evStep d.context s e).1) d.input
  have clean : (callStep d.context st args ws dest).2 = [] :=
    event_not_rejected d.reached.1.1 d.nodeAtRow pre _ _ (d.whole_split he)
  have rs : (callStep d.context st args ws dest).2 =
      (RowEditEvents.argsFrom d.context args st []).2 ++
        (countedRejection d.context d.context.counted
          ((ws.flatMap (resolve (RowEditEvents.argsFrom d.context args st []).1)).map Loc.root)).toList := by
    cases dest <;> rfl
  rw [rs] at clean
  exact (List.append_eq_nil_iff.mp clean).1

theorem update_clean (d : RowWhole C P Ty) {pre post : List (Ev Ty)} {q : RPlace Ty} {fn : Nat}
    {args : List (Arg Ty)} {ws : List (RPlace Ty)}
    (he : d.node.evs = pre ++ .update q fn args ws :: post) :
    (RowEditEvents.argsFrom d.context args (d.captures pre).input []).2 = [] := by
  rw [(d.capturePositions pre).2.2.1]
  let st := pre.foldl (fun s e => (evStep d.context s e).1) d.input
  have clean : (evStep d.context st (.update q fn args ws)).2 = [] :=
    event_not_rejected d.reached.1.1 d.nodeAtRow pre _ _ (d.whole_split he)
  have call : (callStep d.context st args ws none).2 = [] := by
    simp only [evStep] at clean
    cases ha : accessRejection d.context st q with
    | some r => rw [ha] at clean; simp at clean
    | none =>
      rw [ha] at clean
      revert clean
      cases callStep d.context st args ws none with
      | mk s2 rs =>
        intro clean
        show rs = []
        cases hb : accessRejection d.context s2 q with
        | some r => simp [hb] at clean
        | none => simpa [hb] using clean
  have rs : (callStep d.context st args ws none).2 =
      (RowEditEvents.argsFrom d.context args st []).2 ++
        (countedRejection d.context d.context.counted
          ((ws.flatMap (resolve (RowEditEvents.argsFrom d.context args st []).1)).map Loc.root)).toList :=
    rfl
  rw [rs] at call
  exact (List.append_eq_nil_iff.mp call).1

/-- The holder a reference argument reads through is valid where its event
is judged. -/
theorem arg_valid (d : RowWhole C P Ty) {pre : List (Ev Ty)} {args : List (Arg Ty)}
    (clean : (RowEditEvents.argsFrom d.context args (d.captures pre).input []).2 = [])
    {p : RPlace Ty} (mem : Arg.ref p ∈ args) :
    (holderOf d.context p).all (fun r =>
      ((d.captures pre).input.holders.find? (·.name == r)).any (·.invalid.isNone)) = true := by
  obtain ⟨xs, ys, hxs⟩ := List.append_of_mem mem
  rw [hxs] at clean
  obtain ⟨_, _, steps, last⟩ := RowTail.argsFrom_split d.context xs (.ref p) ys _ [] clean
  have valid := RowTail.formation_holder last
  cases hh : holderOf d.context p with
  | none => rfl
  | some r =>
    rw [hh] at valid
    exact RowTail.steps_valid steps r valid

/-- A valid holder of the state before `e`, which neither `e` nor a later
event binds, uses in the store the row leaves only states with an origin
through its own targets and key sets (`store_src`). -/
theorem named_src (d : RowWhole C P Ty) (tin : TrackedIn d.toRowRun) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) (quiet : ∀ y ∈ e :: post, refWrites y = [])
    {p : RPlace Ty} {r : String} (hh : holderOf d.context p = some r)
    (valid : (holderOf d.context p).all (fun r =>
      ((d.captures pre).input.holders.find? (·.name == r)).any (·.invalid.isNone)) = true) (o : ObjId) :
    ∃ g, (d.captures pre).input.holders.find? (·.name == r) = some g ∧
      (selectsState d.store d.f.act r o → Src d.toRowRun g.targets g.dependencies o) ∧
      (holdsState d.store d.f.act r o → Src d.toRowRun g.targets [] o) := by
  have emem : e ∈ d.node.evs := by rw [he]; exact List.mem_append_right _ List.mem_cons_self
  rw [hh] at valid
  obtain ⟨g, hf, gvalid⟩ := found_valid valid
  have gname : g.name = r := by simpa using List.find?_some hf
  obtain ⟨_, _, isRef⟩ := RowBinding.holder_shape hh
  obtain ⟨_, decl⟩ := RowTail.isRef_decl isRef
  have user : machineName g.name = false := by
    rw [gname]
    exact RowTail.decl_not_machine d.toRowRun decl
  have notBinder : ∀ e0 ∈ d.node.evs, g.name ∉ e0.begun := by
    intro e0 mem begun
    obtain ⟨x0, q, gs, _, rfl, _⟩ := Ev.begin_of_begun begun
    have only := alone d mem rfl
    rw [only] at emem
    have none := quiet e List.mem_cons_self
    rw [List.mem_singleton.mp emem] at none
    have bad : g.name ∈ refWrites (Ev.atomicBegin x0 q gs) := List.mem_append_right _ begun
    rw [none] at bad
    cases bad
  have src := store_src d tin he quiet (List.mem_of_find?_eq_some hf) gvalid user notBinder (o := o)
  rw [gname] at src
  exact ⟨g, hf, src⟩

/-- The same, as an origin at the node. -/
theorem named_origin (d : RowWhole C P Ty) (tin : TrackedIn d.toRowRun) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) (quiet : ∀ y ∈ e :: post, refWrites y = [])
    {p : RPlace Ty} {r : String} (hh : holderOf d.context p = some r)
    (valid : (holderOf d.context p).all (fun r =>
      ((d.captures pre).input.holders.find? (·.name == r)).any (·.invalid.isNone)) = true)
    {o : ObjId} (sst : selectsState d.store d.f.act r o) :
    stateOrigin d.st.holding (after d) d.f.act d.b d.j o := by
  obtain ⟨_, _, src, _⟩ := named_src d tin he quiet hh valid o
  rcases src sst with en | ⟨_, ⟨t, hl, _⟩, ⟨ho, _⟩, _⟩
  · exact Or.inr (entry_kept d en)
  · exact Or.inl ⟨t, hl, ho⟩

/-- A place an event names, resolved in the store the row leaves by steps
that select what `selStep` does, selects only states with an origin, when no
later event of the node binds a reference. -/
theorem place_origin (d : RowWhole C P Ty) (tin : TrackedIn d.toRowRun) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) (quiet : ∀ y ∈ e :: post, refWrites y = [])
    {step : Sel → StepR Ty → Option Sel}
    (as : ∀ z a y, step z a = some y → selStep d.R.tc (d.R.val d.m d.f) d.store z a = some y)
    {p : RPlace Ty} (nd : .deref ∉ (writtenSteps d.context p).2) (hp : p ∈ e.places)
    (valid : (holderOf d.context p).all (fun r =>
      ((d.captures pre).input.holders.find? (·.name == r)).any (·.invalid.isNone)) = true)
    {sel : Sel} (res : resolvePlaceWith step d.b d.store d.f.act [] p = some sel)
    {o : ObjId} (u : SelUses sel o) : stateOrigin d.st.holding (after d) d.f.act d.b d.j o := by
  have emem : e ∈ d.node.evs := by rw [he]; exact List.mem_append_right _ List.mem_cons_self
  rcases RowTail.resolved_with (c := d.context) as nd res u with ⟨r, s', hh, look, _⟩ | ⟨r, hh, _, sst⟩ |
      ⟨z, _, _, sst⟩ | ⟨z, _, root, _⟩
  · simp [List.lookup] at look
  · exact named_origin d tin he quiet hh valid sst.uses
  · exact Or.inr (entry_logged d sst.uses)
  · exact absurd root (RowTail.place_not_state d.toRowRun emem hp z)

/-- A state such a place selects is an entry target's, or one of the place's
locations is rooted at the binding of the statement open at the node. -/
theorem place_targets (d : RowWhole C P Ty) (tin : TrackedIn d.toRowRun) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) (quiet : ∀ y ∈ e :: post, refWrites y = [])
    {step : Sel → StepR Ty → Option Sel}
    (as : ∀ z a y, step z a = some y → selStep d.R.tc (d.R.val d.m d.f) d.store z a = some y)
    {p : RPlace Ty} (nd : .deref ∉ (writtenSteps d.context p).2) (hp : p ∈ e.places)
    (valid : (holderOf d.context p).all (fun r =>
      ((d.captures pre).input.holders.find? (·.name == r)).any (·.invalid.isNone)) = true)
    {sel : Sel} (res : resolvePlaceWith step d.b d.store d.f.act [] p = some sel)
    {o : ObjId} (u : SelUses sel o) :
    entryRecords (after d) d.f.act d.b o ∨ ∃ x, isOpen d.b d.j x ∧ bindsHeld d.m.trace d.st.holding d.f.act x o ∧
      Joins.Has (fun l => l.root = .state x) (resolve (d.captures pre).input p) := by
  have emem : e ∈ d.node.evs := by rw [he]; exact List.mem_append_right _ List.mem_cons_self
  rcases RowTail.resolved_with (c := d.context) as nd res u with ⟨r, s', hh, look, _⟩ | ⟨r, hh, _, sst⟩ |
      ⟨z, _, _, sst⟩ | ⟨z, _, root, _⟩
  · simp [List.lookup] at look
  · obtain ⟨g, hf, _, src⟩ := named_src d tin he quiet hh valid o
    rcases src_through d.toRowRun hh hf (src sst) with en | ⟨x, hl, ho, has | ⟨_, hd, _⟩⟩
    · exact Or.inl (entry_kept d en)
    · exact Or.inr ⟨x, hl, ho, has⟩
    · cases hd
  · exact Or.inl (entry_logged d sst.uses)
  · exact absurd root (RowTail.place_not_state d.toRowRun emem hp z)

/-- A key set a reference argument's place inherits in the store the row
leaves lies only in states with an origin. -/
theorem selector_origin (d : RowWhole C P Ty) (tin : TrackedIn d.toRowRun) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) (quiet : ∀ y ∈ e :: post, refWrites y = [])
    {p : RPlace Ty} (nd : .deref ∉ (writtenSteps d.context p).2)
    (valid : (holderOf d.context p).all (fun r =>
      ((d.captures pre).input.holders.find? (·.name == r)).any (·.invalid.isNone)) = true)
    {q : Place} (hq : q ∈ pathSelectors d.store d.f.act (fun _ => none) p) {o : ObjId}
    (root : q.root = .state o) : stateOrigin d.st.holding (after d) d.f.act d.b d.j o := by
  rcases pathSel_cases nd hq with ⟨r, hh, ⟨keys, look, _⟩ | ⟨_, held, get, hk⟩⟩ |
      ⟨z, _, held, get, hk⟩
  · simp at look
  · obtain ⟨ts, ht⟩ := targets_of_selector hk
    exact named_origin d tin he quiet hh valid ⟨held, ts, get, ht, .inr ⟨q, hk, root⟩⟩
  · obtain ⟨ts, ht⟩ := targets_of_selector hk
    exact Or.inr (entry_logged d ⟨held, ts, get, ht, .inr ⟨q, hk, root⟩⟩)

/-- A reference argument's place, resolved in the store the row leaves,
selects only states with an origin. -/
theorem ref_origin (d : RowWhole C P Ty) (tin : TrackedIn d.toRowRun) {pre post : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ e :: post) (quiet : ∀ y ∈ e :: post, refWrites y = [])
    {p : RPlace Ty} (nd : .deref ∉ (writtenSteps d.context p).2) (hp : p ∈ e.places)
    (valid : (holderOf d.context p).all (fun r =>
      ((d.captures pre).input.holders.find? (·.name == r)).any (·.invalid.isNone)) = true)
    {sel : Sel} (res : resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p = some sel)
    {o : ObjId} (u : SelUses sel o) : stateOrigin d.st.holding (after d) d.f.act d.b d.j o :=
  place_origin d tin he quiet (step := formationStep d.R.tc (d.R.val d.m d.f) d.store)
    (fun _ _ _ h => RowTail.formation_sel h) nd hp valid res u

/-- The values a call or an update passes, read through what its arguments
match, select only states with an origin. -/
theorem taken_origin (d : RowWhole C P Ty) {sa : AState Ty} {tys : List Ty} {eargs : List (Arg Ty)}
    {hs : List Held}
    (refs : ∀ p, Arg.ref p ∈ eargs → ∀ sel,
      resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p = some sel →
        ∀ o, SelUses sel o → stateOrigin d.st.holding (after d) d.f.act d.b d.j o)
    (sels : ∀ p, Arg.ref p ∈ eargs → ∀ q ∈ pathSelectors d.store d.f.act (fun _ => none) p,
      ∀ o, q.root = .state o → stateOrigin d.st.holding (after d) d.f.act d.b d.j o)
    (am : argsMatch d.context (d.R.val d.m d.f) d.store d.f.act sa tys eargs hs = true) :
    ∀ w ∈ hs, ∀ ts o, w.targets = some ts → UsesState ts w.support o →
      stateOrigin d.st.holding (after d) d.f.act d.b d.j o := by
  intro w hw ts o ht sl
  obtain ⟨p, hp, ⟨sel, res, selects⟩, wsel⟩ := argsMatch_refs tys eargs hs am w hw ts ht
  rcases sl with sl | ⟨q, hq, root⟩
  · exact refs p hp sel res o (selects_uses selects ht sl)
  · exact sels p hp q (by rw [← wsel]; exact hq) o root

/-- The reference arguments of a node's last event, a call or an update. -/
theorem last_refs (d : RowWhole C P Ty) (tin : TrackedIn d.toRowRun) {pre : List (Ev Ty)} {e : Ev Ty}
    (he : d.node.evs = pre ++ [e]) (quiet : refWrites e = []) {eargs : List (Arg Ty)}
    (clean : (RowEditEvents.argsFrom d.context eargs (d.captures pre).input []).2 = [])
    (nd : ∀ p, Arg.ref p ∈ eargs → .deref ∉ (writtenSteps d.context p).2)
    (places : ∀ p, Arg.ref p ∈ eargs → p ∈ e.places) :
    (∀ p, Arg.ref p ∈ eargs → ∀ sel,
      resolveFormation d.context (d.R.val d.m d.f) d.store d.f.act [] p = some sel →
        ∀ o, SelUses sel o → stateOrigin d.st.holding (after d) d.f.act d.b d.j o) ∧
    (∀ p, Arg.ref p ∈ eargs → ∀ q ∈ pathSelectors d.store d.f.act (fun _ => none) p,
      ∀ o, q.root = .state o → stateOrigin d.st.holding (after d) d.f.act d.b d.j o) := by
  have quiet' : ∀ y ∈ [e], refWrites y = [] := by
    intro y hy
    rw [List.mem_singleton.mp hy]
    exact quiet
  exact ⟨fun p mem sel res o u =>
      ref_origin d tin he quiet' (nd p mem) (places p mem) (arg_valid d clean mem) res u,
    fun p mem q hq o root =>
      selector_origin d tin he quiet' (nd p mem) (arg_valid d clean mem) hq root⟩

/-- The values a call passes have origins. -/
theorem call_args_origin (d : RowWhole C P Ty) (tin : TrackedIn d.toRowRun) {entry : P}
    {args : List (String × Held)} {dests : List Place} {n : P}
    (ctl : d.ctl = .call entry args dests n) :
    ∀ y v, (y, v) ∈ args → ∀ ts o, v.targets = some ts → UsesState ts v.support o →
      stateOrigin d.st.holding (after d) d.f.act d.b d.j o := by
  have cm := (stepLeaves_parts d.stepChecks.2).callArgsMatch
  rw [ctl] at cm
  have finish : ∀ (f : Nat) (cb : Body Ty), d.R.prog[f]? = some cb → entryArgsMatch cb args = true →
      (∀ w ∈ (args.take (paramTys d.R.prog f).length).map (·.2), ∀ ts o, w.targets = some ts →
        UsesState ts w.support o → stateOrigin d.st.holding (after d) d.f.act d.b d.j o) →
      ∀ y v, (y, v) ∈ args → ∀ ts o, v.targets = some ts → UsesState ts v.support o →
        stateOrigin d.st.holding (after d) d.f.act d.b d.j o := by
    intro f cb hcb ent taken y v mem ts o ht sl
    have len : (paramTys d.R.prog f).length = cb.params.length := by simp [paramTys, hcb]
    rw [← List.take_append_drop cb.params.length args] at mem
    rcases List.mem_append.mp mem with early | late
    · exact taken v (by rw [len]; exact List.mem_map.mpr ⟨(y, v), early, rfl⟩) ts o ht sl
    · obtain ⟨w, hw, te, se⟩ := entry_copies ent (List.mem_map.mpr ⟨(y, v), late, rfl⟩)
      exact taken w (by rw [len]; exact hw) ts o (te.trans ht) (by rw [se]; exact sl)
  have callee : ∀ f : Nat, (match d.R.prog[f]? with
        | some (cb : Body Ty) => entryArgsMatch cb args
        | none => false) = true → ∃ cb, d.R.prog[f]? = some cb ∧ entryArgsMatch cb args = true := by
    intro f ent
    cases hcb : d.R.prog[f]? with
    | none => simp [hcb] at ent
    | some cb =>
      simp only [hcb] at ent
      exact ⟨cb, rfl, ent⟩
  cases hl : d.node.evs.getLast? with
  | none => simp [callArgsMatch, hl] at cm
  | some e =>
    obtain ⟨pre, split⟩ := last_split hl
    have split' : d.node.evs = pre ++ e :: [] := split
    cases e
    case call f eargs ws dd tl =>
      cases tl
      · simp only [callArgsMatch, hl, Bool.and_eq_true] at cm
        obtain ⟨am, ent⟩ := cm
        obtain ⟨cb, hcb, ent'⟩ := callee f ent
        have lr := last_refs d tin split rfl (call_clean d split')
          (fun p mem => d.refArg_noDeref split' (.inl ⟨f, eargs, ws, dd, false, rfl, mem⟩))
          (fun p mem => RowTail.ref_place mem)
        exact finish f cb hcb ent' (taken_origin d lr.1 lr.2 am)
      · simp [callArgsMatch, hl] at cm
    case update q f eargs ws =>
      simp only [callArgsMatch, hl, Bool.and_eq_true] at cm
      obtain ⟨⟨cmu, _⟩, ent⟩ := cm
      have refs := last_refs d tin split rfl (update_clean d split')
        (fun p mem => d.refArg_noDeref split' (.inr ⟨q, f, eargs, ws, rfl, mem⟩))
        (fun p mem => List.mem_cons_of_mem _ (List.mem_append_right ws (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)))
      obtain ⟨cb, hcb, ent'⟩ := callee f ent
      refine finish f cb hcb ent' ?_
      generalize paramTys d.R.prog f = T at cmu ⊢
      generalize args.take T.length = A at cmu ⊢
      cases T with
      | nil => simp at cmu
      | cons t ts =>
        cases A with
        | nil => simp at cmu
        | cons first rest =>
          obtain ⟨y0, h0⟩ := first
          cases h0 with
          | owned v0 =>
            simp only [Bool.and_eq_true] at cmu
            intro w hw tss o ht sl
            rcases List.mem_cons.mp hw with rfl | hw'
            · simp [Held.targets] at ht
            · exact taken_origin d refs.1 refs.2 cmu.2 w hw' tss o ht sl
          | ref _ => simp at cmu
          | range _ _ => simp at cmu
    all_goals simp [callArgsMatch, hl] at cm

/-- The places a call to the host lets the host write are in states with
origins: each is one a reference the call passes selects. -/
theorem host_writes_origin (d : RowWhole C P Ty) (tin : TrackedIn d.toRowRun) {name : String} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {n : P} (ctl : d.ctl = .host name args waits dest writes n) :
    ∀ q ∈ writes, ∀ o, q.root = .state o → stateOrigin d.st.holding (after d) d.f.act d.b d.j o := by
  intro q hq o root
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have control := acts.2
  have cm := (stepLeaves_parts d.stepChecks.2).callArgsMatch
  rw [ctl] at control cm
  obtain ⟨e, _, cb, hs, hl, _, _, _, _, places, _, passed⟩ := HostCalls.host_event control cm
  rw [places] at hq
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
  obtain ⟨v, hv, _, _, sel⟩ := StackOrder.host_write_target hy
  obtain ⟨x, hx, eq⟩ := heldRowPlaces_target sel
  have here : x.root = .state o := by
    rw [eq] at root
    exact root
  rcases passed v hv with ⟨w, rfl⟩ | ⟨tys, eargs, vs, mem, am, last⟩
  · simp [Held.targets] at hx
  · cases ht : v.targets with
    | none => simp [ht] at hx
    | some ts =>
      rw [ht] at hx
      have uses : UsesState ts v.support o := .inl (.inl ⟨x, hx, here⟩)
      obtain ⟨pre, split⟩ := last_split hl
      have split' : d.node.evs = pre ++ e :: [] := split
      rcases last with ⟨f, ws, dd, rfl⟩ | ⟨p, f, ws, rfl⟩
      · have refs := last_refs d tin split rfl (call_clean d split')
          (fun p mem => d.refArg_noDeref split' (.inl ⟨f, eargs, ws, dd, false, rfl, mem⟩))
          (fun p mem => RowTail.ref_place mem)
        exact taken_origin d refs.1 refs.2 am v mem ts o ht uses
      · have refs := last_refs d tin split rfl (update_clean d split')
          (fun p mem => d.refArg_noDeref split' (.inr ⟨_, f, eargs, ws, rfl, mem⟩))
          (fun p mem => List.mem_cons_of_mem _ (List.mem_append_right ws (List.mem_filterMap.mpr ⟨_, mem, rfl⟩)))
        exact taken_origin d refs.1 refs.2 am v mem ts o ht uses

/-- A start passes only owned values. -/
theorem start_args_origin (d : RowWhole C P Ty) {entry : P} {args : List (String × Held)}
    {dest walk} {n : P} (ctl : d.ctl = .start entry args dest n walk) {f : Nat} {eargs : List (Leaf Ty)}
    {dd : Option String} (hl : d.node.evs.getLast? = some (Ev.start f eargs dd)) :
    ∀ y v, (y, v) ∈ args → ∀ ts o, v.targets = some ts → UsesState ts v.support o →
      stateOrigin d.st.holding (after d) d.f.act d.b d.j o := by
  have cm := (stepLeaves_parts d.stepChecks.2).callArgsMatch
  rw [ctl] at cm
  simp only [callArgsMatch, hl] at cm
  intro y v mem ts o ht _
  obtain ⟨p, hp, _⟩ := argsMatch_refs _ _ _ cm v (List.mem_map.mpr ⟨(y, v), mem, rfl⟩) ts ht
  obtain ⟨l, _, eq⟩ := List.mem_map.mp hp
  cases eq

/-! ### What the node leaves -/

/-- A frame waiting at its own node after a row whose events write no
reference of a valid holder keeps its origins there. -/
theorem origins_here (d : RowWhole C P Ty) (tin : TrackedIn d.toRowRun) (held : List ObjId)
    (keep : ∀ x o, labelAt d.b d.j = some (some x) → o ∈ d.st.holding → o ∈ held)
    (free : ∀ g ∈ d.input.holders, g.invalid = none → g.name ∉ d.node.evs.flatMap refWrites)
    (np : d.node.evs.any Ev.isTailCall = false) :
    originsAt d.store (after d) held d.f.act d.b d.j d.input := by
  intro o sel
  rcases sel with ⟨g, hg, valid, s⟩ | ⟨i, x, t, hp, s⟩
  · have points := ExitHistory.inherited d (a := d.f.act) (name := g.name)
      (fun _ => ⟨free g hg valid, input_user d hg⟩) (.state o) s
    rcases tin.1 g hg valid o points with en | ⟨_, ⟨t, hl, _⟩, ⟨ho, _⟩, _⟩
    · exact Or.inr (entry_kept d en)
    · exact Or.inl ⟨t, hl, keep t o hl ho⟩
  · exact absurd s (temp_empty (no_prepared d np) i o)

/-- An argument temporary selects only states with an origin. -/
theorem temps_kept (d : RowWhole C P Ty) (tin : TrackedIn d.toRowRun) {i : Nat} {x : String} {t : Ty}
    (hp : d.b.params[i]? = some (x, t, .ref)) {o : ObjId}
    (sel : selectsState d.store d.f.act (tempName "arg" i) o) :
    stateOrigin d.st.holding (after d) d.f.act d.b d.j o := by
  cases tc : d.node.evs.any Ev.isTailCall with
  | false => exact absurd sel (temp_empty (no_prepared d tc) i o)
  | true =>
    obtain ⟨⟨st0, args⟩, ta⟩ := tail_some d.context d.node.evs d.input tc
    have held := tail_held d
    simp only [tailArgsHeld, ta] at held
    obtain ⟨pre, f, ws, dst, post, he, _⟩ := tail_at d.context d.node.evs d.input ta
    have emem : Ev.call f args ws dst true ∈ d.node.evs := by
      rw [he]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨_, typed⟩ := call_typed d emem
    obtain ⟨p, hi⟩ := RowTail.ref_arg typed hp
    obtain ⟨v, s, get, res, selects⟩ := RowTail.prepared_at held hi
    obtain ⟨heldv, ts, get', ht, sl⟩ := sel
    have same : heldv = v := Option.some.inj (get'.symm.trans get)
    subst same
    have mem : Arg.ref p ∈ args := List.mem_of_getElem? hi
    have exits := (RowTail.tail_split (post := post) (rfl : (Ev.call f args ws dst true).isTailCall = true) pre
      (by rw [← he]; exact tail_ends d)).2
    have quiet : ∀ y ∈ Ev.call f args ws dst true :: post, refWrites y = [] := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · have ex := exits y hy
        cases y <;> simp [Ev.isScopeExit] at ex
        rfl
    have nd := d.refArg_noDeref he (.inl ⟨f, args, ws, dst, true, rfl, mem⟩)
    rcases sl with sl | ⟨q, hq, root⟩
    · exact ref_origin d tin he quiet nd (RowTail.ref_place mem) (arg_valid d (call_clean d he) mem) res
        (selects_uses selects ht sl)
    · have sels := prepared_selectors held hi get
      exact selector_origin d tin he quiet nd (arg_valid d (call_clean d he) mem)
        (by rw [← sels]; exact hq) root

/-- What a node that neither begins nor ends a statement leaves. -/
theorem plain_kept (d : RowWhole C P Ty) (tin : TrackedIn d.toRowRun)
    (nb : ∀ y p gs, Ev.atomicBegin y p gs ∉ d.node.evs) (_ne : ∀ y, Ev.atomicEnd y ∉ d.node.evs) :
    OutKept d (after d) d.st.holding (fun x => isOpen d.b d.j x) := by
  have outEq : d.output = (d.captures d.node.evs).input := by
    rw [(d.capturePositions d.node.evs).2.2.1, d.output_after]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h hm valid o sel
    have hg : h ∈ (d.captures d.node.evs).input.holders := by rw [← outEq]; exact hm
    rcases (store_src d tin (List.append_nil _).symm (fun _ hy => by cases hy) hg valid
        (d.output_user hm) (none_begun nb h.name)).1 sel with en | ⟨x, hl, ho, has⟩
    · exact Or.inl (entry_kept d en)
    · exact Or.inr ⟨x, hl, binds_kept d (open_binder hl) (none_begun nb x) ho, has⟩
  · intro i x t hp o sel
    rcases temps_kept d tin hp sel with ⟨y, hl, ho⟩ | en
    · exact Or.inl ⟨y, ⟨y, hl, List.mem_cons_self⟩, ho⟩
    · exact Or.inr en
  · intro x hx h hm name valid
    have free : h.name ∉ d.node.evs.flatMap refWrites := by
      intro mem
      obtain ⟨e, he, hw⟩ := List.mem_flatMap.mp mem
      rcases refWrites_mem hw with bound | begun
      · exact binder_unbound d he hx (name ▸ bound)
      · exact none_begun nb h.name e he begun
    have hin : h ∈ d.input.holders :=
      EntryHolder.earlier_of_unbound d.context d.node.evs free valid (by rw [← d.output_after]; exact hm)
    exact tin.2.2.1 x hx h hin name valid
  · intro h hm valid o sel
    have hg : h ∈ (d.captures d.node.evs).input.holders := by rw [← outEq]; exact hm
    rcases (store_src d tin (List.append_nil _).symm (fun _ hy => by cases hy) hg valid
        (d.output_user hm) (none_begun nb h.name)).2 (held_after d sel) with en | ⟨x, hl, ho, has | ⟨_, hd, _⟩⟩
    · exact Or.inl (entry_kept d en)
    · exact Or.inr ⟨x, hl, binds_kept d (open_binder hl) (none_begun nb x) ho, has⟩
    · cases hd

/-- A node that neither begins nor ends a statement keeps the origins at
each next point of its control. -/
theorem plain_landing (d : RowWhole C P Ty) (tin : TrackedIn d.toRowRun)
    (nb : ∀ y p gs, Ev.atomicBegin y p gs ∉ d.node.evs) (ne : ∀ y, Ev.atomicEnd y ∉ d.node.evs) :
    originLanding d.R d.store (after d) d.st.holding d.f d.b d.j d.input d.ctl := by
  have follow := OutKept.frame d (plain_kept d tin nb ne) (fun k edge x hl => open_step d edge hl nb ne)
  have waits : ∀ {e : Ev Ty}, d.node.evs.getLast? = some e → refWrites e = [] →
      e.isTailCall = false → e.standsAlone = true →
      originsAt d.store (after d) d.st.holding d.f.act d.b d.j d.input := by
    intro e hl quiet np sa
    have only := alone d (Ev.mem_of_getLast? hl) sa
    apply origins_here d tin d.st.holding (fun _ _ _ h => h)
    · intro g _ _ mem
      rw [only] at mem
      simp [quiet] at mem
    · rw [only]
      simp [np]
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have control := acts.2
  have hnd : d.context.body.nodes[d.context.node]? = some d.node := d.atNode
  unfold controlMatches at control
  generalize nodeReleases d.context d.input d.node.evs = pair at control
  obtain ⟨_, _⟩ := pair
  simp only [hnd, Option.map_some, Option.getD_some] at control
  cases ctl : d.ctl <;> rw [ctl] at control
  case goto n =>
    have matchGoto := acts.2
    rw [ctl] at matchGoto
    obtain ⟨k, target, kind⟩ := SelfTransfer.target d.atNode matchGoto
      (fun tr => by rw [d.ordinary] at tr; contradiction)
    rcases kind with ⟨_, step⟩ | ⟨tr, _⟩
    · apply follow n
      simp [target, step]
    · rw [d.ordinary] at tr
      contradiction
  case scopeExit =>
    exact follow _ (Bool.and_eq_true_iff.mp control).2
  case ret => trivial
  case call entry args dest n =>
    refine ⟨?_, call_args_origin d tin ctl⟩
    have last := (Bool.and_eq_true_iff.mp control).2
    split at last
    · simp only [Bool.and_eq_true, beq_iff_eq] at last
      exact follow n last.2
    · simp only [Bool.and_eq_true, beq_iff_eq] at last
      exact follow n last.1.2
    · contradiction
  case start entry args dest n walk =>
    have last := (Bool.and_eq_true_iff.mp control).2
    split at last
    · rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq] at last
      exact ⟨follow n last.2, start_args_origin d ctl heq⟩
    · contradiction
  case create kind walk value dest n =>
    cases kind <;> try contradiction
    have last := (Bool.and_eq_true_iff.mp control).2
    split at last
    · exact follow _ (Bool.and_eq_true_iff.mp last).2
    · contradiction
  case join n =>
    have last := (Bool.and_eq_true_iff.mp control).2
    split at last
    · rename_i heq
      exact ⟨follow n last, waits heq rfl rfl rfl⟩
    · contradiction
  case joinOne dest n =>
    have last := (Bool.and_eq_true_iff.mp control).2
    split at last
    · rename_i heq
      exact ⟨follow n (Bool.and_eq_true_iff.mp last).2, waits heq rfl rfl rfl⟩
    · contradiction
  case atomicBegin o h n =>
    have last := (Bool.and_eq_true_iff.mp control).2
    split at last
    · rename_i heq
      exact absurd (Ev.mem_of_getLast? heq) (nb _ _ _)
    · contradiction
  case atomicEnd n =>
    have last := (Bool.and_eq_true_iff.mp control).2
    split at last
    · rename_i heq
      exact absurd (Ev.mem_of_getLast? heq) (ne _)
    · contradiction
  case endExecution => trivial
  case host name args waits dest writes n =>
    have last := (Bool.and_eq_true_iff.mp control).2
    split at last
    · exact follow n (Bool.and_eq_true_iff.mp last).2
    · simp only [Bool.and_eq_true] at last
      exact follow n last.1.2
    · contradiction
  all_goals
    first
    | contradiction
    | have last := (Bool.and_eq_true_iff.mp control).2
      split at last
      · first | exact follow _ last | exact follow _ (Bool.and_eq_true_iff.mp last).2
      · contradiction

/-- The label at the node and at each edge out of a node that is one event
alone, from the statement stack the strand keeps. -/
theorem alone_labels (d : RowWhole C P Ty) (hasl : AtomicStackHolds) {callers : List (Frame P)}
    (frames : d.st.frames = d.f :: callers) {e : Ev Ty} (only : d.node.evs = [e])
    (atomic : d.b.hasAtomic = true) :
    ∃ o out, labelAt d.b d.j = some o ∧ [e].foldlM (fun o e => Ev.openAfter o e) o = some out ∧
      ∀ k, (k ∈ d.node.succ ∨ d.node.back = some k) → labelAt d.b k = some out := by
  have closed := closed_of_formed d.reached.1.2.1 d.body
  have edges := edges_of_formed d.reached.1.2.1 d.body
  obtain ⟨o, hl⟩ := running_label d hasl frames atomic
  obtain ⟨out, ho⟩ := closed_out closed d.atNode hl
  refine ⟨o, out, hl, ?_, fun k edge => label_next closed edges atomic d.atNode edge hl ho⟩
  have h : d.node.openAfter o = some out := ho
  unfold Node.openAfter at h
  rw [only] at h
  exact h

/-- The bindings a begin names hold the states of the objects its control
holds, in the store its row leaves. -/
theorem begun_names (d : RowWhole C P Ty) {x : String} {q : RPlace Ty} {gs : AtomicHead Ty}
    (last : d.node.evs.getLast? = some (Ev.atomicBegin x q gs)) {o : ObjId} {h : Atomic} {n : P}
    (ctl : d.ctl = .atomicBegin o h n) :
    NamesAll d.store d.f.act x (Ev.atomicBegin x q gs).begun (h.held o) := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have control := acts.2
  rw [ctl] at control
  obtain ⟨x', q', gs', last', named⟩ := begin_ctl control
  rw [last] at last'
  cases last'
  exact named

/-- A statement's begin: the holder of each binding it names selects the state
of the object the binding names, which the strand holds at the next point. -/
theorem begin_landing (d : RowWhole C P Ty) (hasl : AtomicStackHolds) {callers : List (Frame P)}
    (frames : d.st.frames = d.f :: callers) (tin : TrackedIn d.toRowRun) {x : String} {q : RPlace Ty}
    {gs : AtomicHead Ty} (mem : Ev.atomicBegin x q gs ∈ d.node.evs) :
    originLanding d.R d.store (after d) d.st.holding d.f d.b d.j d.input d.ctl := by
  have only := alone d mem rfl
  have hx := begin_binder d mem
  obtain ⟨lj, out, hl, ho, next⟩ := alone_labels d hasl frames only (atomic_of_binder hx)
  obtain ⟨rfl, rfl⟩ := begin_open ho
  have notOpen : ∀ y, labelAt d.b d.j ≠ some (some y) := by
    intro y h
    rw [hl] at h
    simp at h
  have hlast : d.node.evs.getLast? = some (Ev.atomicBegin x q gs) := by rw [only]; rfl
  have np : d.node.evs.any Ev.isTailCall = false := by rw [only]; rfl
  have writes : d.node.evs.flatMap refWrites = (Ev.atomicBegin x q gs).begun := by
    rw [only]
    simp [refWrites, Ev.boundRefs, Ev.begun]
  have nd := Body.binders_nodup (by
    have form := d.reached.1.2.1
    simp only [programFormed, Bool.and_eq_true] at form
    exact List.all_eq_true.mp form.2.2.1 d.b (List.mem_of_getElem? d.body))
  have opens : ∀ y ∈ (Ev.atomicBegin x q gs).begun, y ∈ d.b.statementBinders x :=
    fun y hy => (Body.statementBinders_begun nd (List.mem_of_getElem? d.atNode) mem).mpr hy
  have shut : ∀ y, ¬ isOpen d.b d.j y := fun y ⟨t, h, _⟩ => notOpen t h
  have outEq : d.output = d.input.bindStates (gs.named x q) := by
    rw [d.output_after, only]
    rfl
  have inputName : ∀ g ∈ d.input.holders, g.invalid = none →
      g.name ∉ (Ev.atomicBegin x q gs).begun := by
    intro g hg valid begun
    exact shut _ (tin.2.2.1 _ (begun_binder d mem begun) g hg rfl valid).1
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have control := acts.2
  have hnd : d.context.body.nodes[d.context.node]? = some d.node := d.atNode
  unfold controlMatches at control
  generalize nodeReleases d.context d.input d.node.evs = pair at control
  obtain ⟨_, _⟩ := pair
  simp only [hnd, Option.map_some, Option.getD_some] at control
  cases ctl : d.ctl <;> rw [ctl] at control
  case atomicBegin o h n =>
    have named := begun_names d hlast ctl
    simp only [hlast, Bool.and_eq_true, beq_iff_eq] at control
    obtain ⟨_, _, follows⟩ := control
    have kept : OutKept d (after d) (h.held o) (fun y => y ∈ (Ev.atomicBegin x q gs).begun) := by
      have origin : ∀ g ∈ d.output.holders, g.invalid = none → ∀ o', selectsState d.store d.f.act g.name o' →
          entryRecords (after d) d.f.act d.b o' ∨
            ∃ y, y ∈ (Ev.atomicBegin x q gs).begun ∧ bindsHeld (after d) (h.held o) d.f.act y o' ∧ Joins.Has (fun l => l.root = .state y) g.targets := by
        intro g hm valid o' sel
        rw [outEq] at hm
        rcases AState.mem_bindStates.mp hm with ⟨hin, _⟩ | ⟨⟨y, q'⟩, hy, rfl⟩
        · have free : g.name ∉ d.node.evs.flatMap refWrites := by
            rw [writes]
            exact inputName g hin valid
          have points := ExitHistory.inherited d (a := d.f.act) (name := g.name)
            (fun _ => ⟨free, input_user d hin⟩) (.state o') sel
          rcases tin.1 g hin valid o' points with en | ⟨y, hy, _, _⟩
          · exact Or.inl (entry_kept d en)
          · exact absurd hy (shut y)
        · have begun : y ∈ (Ev.atomicBegin x q gs).begun := List.mem_map.mpr ⟨_, hy, rfl⟩
          obtain ⟨i, hi, bound⟩ := named.each y begun
          obtain ⟨held, ts, get, ht, sl⟩ := sel
          have get' : d.store.root? (.binding d.f.act y) = some held := get
          rw [bound] at get'
          cases get'
          simp only [Held.targets, Option.some.injEq] at ht
          subst ht
          rcases sl with (⟨p, hp, root⟩ | ⟨p, hb, _⟩) | ⟨p, hp, _⟩
          · rw [List.mem_singleton.mp hp] at root
            have e : i = o' := by simpa using root
            subst e
            obtain ⟨k, _, last, _⟩ := ExitHistory.recordedAfter d.reached d.running d.ran _ _ _ bound rfl
            exact Or.inr ⟨y, begun, ⟨hi, k, _, last⟩, _, List.mem_singleton_self _, rfl⟩
          · simp [Held.support, Held.base] at hb
          · simp [Held.support, Held.selectors] at hp
      refine ⟨?_, ?_, ?_, fun g hm valid o' sel => origin g hm valid o' sel.1⟩
      · intro g hm valid o' sel
        rcases origin g hm valid o' sel with en | ⟨y, hy, ho', has⟩
        · exact Or.inl en
        · exact Or.inr ⟨y, hy, ho', .inl has⟩
      · intro i _ _ _ o' sel
        exact absurd sel (temp_empty (no_prepared d np) i o')
      · intro y hy g hm name valid
        rw [outEq] at hm
        rcases AState.mem_bindStates.mp hm with ⟨hin, _⟩ | ⟨⟨z, q'⟩, hz, rfl⟩
        · exact absurd (tin.2.2.1 y hy g hin name valid).1 (shut y)
        · obtain rfl : z = y := name
          exact ⟨List.mem_map.mpr ⟨_, hz, rfl⟩, _, List.mem_singleton_self _, rfl⟩
    refine ⟨OutKept.frame d kept (fun k edge y hy => ⟨x, next k edge, opens y hy⟩) n follows, ?_⟩
    apply origins_here d tin [] (fun y _ h _ => absurd h (notOpen y))
    · intro g hg valid
      rw [writes]
      exact inputName g hg valid
    · exact np
  case create kind _ _ _ _ => cases kind <;> simp [hlast] at control
  all_goals simp [hlast, Ev.goesOn, Ev.endsStep] at control

/-- What a statement's end leaves: every holder reached through its binding
becomes invalid, so what stays valid has an entry target's origin. -/
theorem end_kept (d : RowWhole C P Ty) (hasl : AtomicStackHolds) {callers : List (Frame P)}
    (frames : d.st.frames = d.f :: callers) (tin : TrackedIn d.toRowRun) {x : String}
    (mem : Ev.atomicEnd x ∈ d.node.evs) : OutKept d (after d) [] (fun _ => False) := by
  have only := alone d mem rfl
  have atomic : d.b.hasAtomic = true := by
    unfold Body.hasAtomic
    rw [List.any_eq_true]
    refine ⟨d.node, List.mem_of_getElem? d.atNode, ?_⟩
    rw [List.any_eq_true]
    exact ⟨_, mem, rfl⟩
  obtain ⟨lj, out, hl, ho, _⟩ := alone_labels d hasl frames only atomic
  obtain ⟨rfl, rfl⟩ := end_open ho
  have np : d.node.evs.any Ev.isTailCall = false := by rw [only]; rfl
  have writes : d.node.evs.flatMap refWrites = [] := by rw [only]; rfl
  have outEq : d.output = (evStep d.context d.input (.atomicEnd x)).1 := by
    rw [d.output_after, only]
    rfl
  have missed : ∀ g ∈ d.output.holders, g.invalid = none →
      g ∈ d.input.holders ∧ ∀ y ∈ d.b.statementBinders x, ¬ Joins.Has (fun l => l.root = .state y) g.targets ∧
        ¬ Joins.HasSet (fun l => l.root = .state y) g.dependencies := by
    intro g hm valid
    rw [outEq] at hm
    obtain ⟨hin, no⟩ := LiveTargets.mem_invalidate hm valid
    have nod := invalidate_deps hm valid
    refine ⟨hin, fun y hy => ⟨?_, ?_⟩⟩
    · rintro ⟨l, hl', root⟩
      have hit := no l hl'
      simp only [invalidates, List.any_eq_false] at hit
      exact hit y hy (by simp [root])
    · rintro ⟨dd, hd, root⟩
      have hit := nod dd hd
      simp only [invalidates, List.any_eq_false] at hit
      exact hit y hy (by simp [root])
  have origin : ∀ g ∈ d.output.holders, g.invalid = none → ∀ o, selectsState d.store d.f.act g.name o →
      entryRecords (after d) d.f.act d.b o := by
    intro g hm valid o sel
    obtain ⟨hin, miss⟩ := missed g hm valid
    have free : g.name ∉ d.node.evs.flatMap refWrites := by rw [writes]; simp
    have points := ExitHistory.inherited d (a := d.f.act) (name := g.name)
      (fun _ => ⟨free, input_user d hin⟩) (.state o) sel
    rcases tin.1 g hin valid o points with en | ⟨y, ⟨t, lab, hy⟩, _, has⟩
    · exact entry_kept d en
    · rw [hl] at lab
      cases lab
      rcases has with has | has
      · exact absurd has (miss y hy).1
      · exact absurd has (miss y hy).2
  refine ⟨fun g hm valid o sel => Or.inl (origin g hm valid o sel), ?_, ?_,
    fun g hm valid o sel => Or.inl (origin g hm valid o sel.1)⟩
  · intro i _ _ _ o sel
    exact absurd sel (temp_empty (no_prepared d np) i o)
  · intro y hy g hm name valid
    obtain ⟨hin, miss⟩ := missed g hm valid
    obtain ⟨⟨t, lab, hy'⟩, has⟩ := tin.2.2.1 y hy g hin name valid
    rw [hl] at lab
    cases lab
    exact absurd has (miss y hy').1

/-- A statement's end keeps the origins at the next point of its control. -/
theorem end_landing (d : RowWhole C P Ty) (hasl : AtomicStackHolds) {callers : List (Frame P)}
    (frames : d.st.frames = d.f :: callers) (tin : TrackedIn d.toRowRun) {x : String}
    (mem : Ev.atomicEnd x ∈ d.node.evs) :
    originLanding d.R d.store (after d) d.st.holding d.f d.b d.j d.input d.ctl := by
  have only := alone d mem rfl
  have hlast : d.node.evs.getLast? = some (Ev.atomicEnd x) := by rw [only]; rfl
  have kept := end_kept d hasl frames tin mem
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have control := acts.2
  have hnd : d.context.body.nodes[d.context.node]? = some d.node := d.atNode
  unfold controlMatches at control
  generalize nodeReleases d.context d.input d.node.evs = pair at control
  obtain ⟨_, _⟩ := pair
  simp only [hnd, Option.map_some, Option.getD_some] at control
  cases ctl : d.ctl <;> rw [ctl] at control
  case atomicEnd n =>
    simp only [hlast, Bool.and_eq_true] at control
    exact OutKept.frame d kept (fun _ _ _ h => h.elim) n control.2
  case create kind _ _ _ _ => cases kind <;> simp [hlast] at control
  all_goals simp [hlast, Ev.goesOn, Ev.endsStep] at control

/-- A row of a node with no self transfer. -/
theorem ordinary_landing (d : RowWhole C P Ty) (hasl : AtomicStackHolds) {callers : List (Frame P)}
    (frames : d.st.frames = d.f :: callers) (tin : TrackedIn d.toRowRun) :
    originLanding d.R d.store (after d) d.st.holding d.f d.b d.j d.input d.ctl := by
  by_cases hb : ∃ x q gs, Ev.atomicBegin x q gs ∈ d.node.evs
  · obtain ⟨x, q, gs, mem⟩ := hb
    exact begin_landing d hasl frames tin mem
  by_cases he : ∃ x, Ev.atomicEnd x ∈ d.node.evs
  · obtain ⟨x, mem⟩ := he
    exact end_landing d hasl frames tin mem
  simp only [not_exists] at hb he
  exact plain_landing d tin hb he

end Out

/-! ## A self transfer -/

section Transfer

variable {Ty : Type} [DecidableEq Ty]

omit [DecidableEq Ty] in
/-- After a self transfer each reference parameter holds the reference its
entry target holds. -/
theorem entry_same {c : Ctx Ty} {store : Store} {act : ActId} {evs : List (Ev Ty)} {f k : Nat}
    (single : evs = [.transfer f k]) (eh : entryHeld c store act evs = true) {x : String} {t : Ty}
    (hp : (x, t, BindMode.ref) ∈ c.body.params) {o : ObjId} (sel : selectsState store act x o) :
    selectsState store act (entryName x) o := by
  rw [single] at eh
  simp only [entryHeld, List.getLast?_singleton] at eh
  have one := List.all_eq_true.mp eh _ hp
  obtain ⟨held, ts, get, ht, sl⟩ := sel
  cases h2 : store.root? (.binding act (entryName x)) with
  | none => simp [get, h2] at one
  | some held2 =>
    have same : held.sameRef held2 = true := by simpa [get, h2] using one
    simp only [Held.sameRef, Bool.and_eq_true, beq_iff_eq] at same
    obtain ⟨⟨⟨se, _⟩, te⟩, be⟩ := same
    have sup : held2.support = held.support := by
      show RefSupport.mk held2.base held2.selectors = RefSupport.mk held.base held.selectors
      rw [se, be]
    exact ⟨held2, ts, h2, te ▸ ht, by rw [sup]; exact sl⟩

end Transfer

end StateLanding

open StateLanding ExitFacts in
/-- `StateOriginsLanding` holds. -/
theorem stateOriginsLanding : StateOriginsLanding := by
  intro hasl C P Ty _ _ R _ m s st f callers fn j b a store evs ctl reach run frames point body state tin res
  obtain ⟨fn', j', point', hz⟩ := realizes_at reach.1 run
  rw [point] at point'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
  have exec := res
  unfold Realized.result at exec
  rw [exec] at hz
  obtain ⟨c, a', node, hat, acts, leaves⟩ := stepRealizes_ok hz
  have formed := nodeFormed_of_programFormed reach.1.2.1 hat
  obtain ⟨b', body', hi, hn, rfl⟩ := nodeAt?_some hat
  rw [body] at body'
  cases body'
  have same : a' = a := Option.some.inj ((Realized.stateAt_of body hi).symm.trans state)
  subst same
  cases tr : node.transfers with
  | false =>
    obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
    have lt := (List.getElem?_eq_some_iff.mp hn).1
    let d : RowWhole C P Ty := StepRow.whole
      { R, m, strand := s, st, f, fn, j, b, node, input := a', output := _
        store, events := evs, ctl, runs := reach.bare, running := run, point, body
        atNode := hn, ordinary := tr, state := Realized.stateAt_of body hi
        out := Realized.outAt_of (R := R) body (pass.atNode lt).after, result := res }
    exact ordinary_landing d hasl frames tin
  | true =>
    have single := SelfTransfer.singleton reach.1.2.2.2.1 body hn formed tr
    have checked := acts
    simp only [stepActs, Bool.and_eq_true] at checked
    have control := checked.2
    unfold controlMatches at control
    generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a' node.evs = pair at control
    obtain ⟨_, _⟩ := pair
    cases ctl <;> try simp [single] at control
    case create kind walk value dest n => cases kind <;> simp at control
    case scopeExit => simp [Ev.goesOn, Ev.endsStep] at control
    case goto n =>
      obtain ⟨k, target, kind⟩ := SelfTransfer.target hn checked.2 (fun _ => single)
      have zero : k = 0 := kind.elim (fun h => by simp [tr] at h) And.right
      subst k
      have facts := stepLeaves_parts leaves
      have logged := ExitHistory.recordedAfter reach run res
      have np : noPreparedRefs store f.act = true := by
        have h := facts.noPreparedRefs
        rw [single] at h
        simpa [Ev.isTailCall] using h
      show trackedFrame R store (m.afterRow s store evs).trace st.holding {f with point := n}
      intro g k b' a'' pt hb ha
      change R.nodeOf n = some (g, k) at pt
      rw [target] at pt
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj pt)
      rw [body] at hb
      cases hb
      have ne : 0 < b.nodes.length := by
        have := (List.getElem?_eq_some_iff.mp hn).1
        omega
      have tr0 := Joins.entry_transfer ne (Realized.ins_of_stateAt body ha)
      have origin : ∀ h ∈ a''.holders, h.invalid = none → ∀ o, selectsState store f.act h.name o →
          entryRecords (m.afterRow s store evs).trace f.act b o := by
        intro h hh valid o sel
        obtain ⟨z, hz, name, _, _⟩ := transfer_has tr0 hh valid
        obtain ⟨t, ref, _⟩ := SelfTransfer.entry_holder b z hz
        rw [name] at ref
        obtain ⟨held, ts, get, ht, sl⟩ := entry_same single facts.entryHeld ref sel
        obtain ⟨i, _, last, _⟩ := logged _ held ts get ht
        exact ⟨h.name, i, ts, held.support, last, sl⟩
      refine ⟨fun h hh valid o sel => Or.inl (origin h hh valid o sel), ?_, ?_,
        fun h hh valid o sel => Or.inl (origin h hh valid o sel.1)⟩
      · intro i _ _ _ o sel
        exact absurd sel (temp_empty np i o)
      · intro x hx h hh name valid
        obtain ⟨z, hz, zname, _, _⟩ := transfer_has tr0 hh valid
        obtain ⟨t, ref, _⟩ := SelfTransfer.entry_holder b z hz
        rw [zname, name] at ref
        exact (binder_not_param reach.1.2.1 body hx ref).elim

end Kernel
