import Whitefoot.OwnProofs.RowKept
import Whitefoot.OwnProofs.StackOrder

/-!
# The last binding of a stored reference

The trace records the actual selection, including the base of an empty
range. This fact holds even for invalidated references. Prove it for the
whole store so that a step of any strand can use it without a premise about
the frames that step leaves waiting.
-/

namespace Kernel
namespace ExitHistory

open Creation ExitFacts

variable {C P Ty : Type} {u v : Store} {t : History} {s a : StrandId}

def Logged (u : Store) (t : History) : Prop :=
  ∀ r x ts, u.root? r = some x → x.targets = some ts → recorded t 0 r ts x.support

private theorem keep_record {r : Root} {ts : List Place} {base : RefSupport}
    (h : recorded t 0 r ts base) (e : Event) (same : lastBind (t.push e) r = lastBind t r) :
    recorded (t.push e) 0 r ts base := by
  obtain ⟨i, lo, last, b, at_i, kind⟩ := h
  exact ⟨i, lo, same.trans last, b,
    (get_old t e (Array.getElem?_eq_some_iff.mp at_i).1).trans at_i, kind⟩

private theorem Logged.push (h : Logged u t) (e : Event)
    (quiet : ∀ r ts b, e.kind ≠ .refBind r ts b) : Logged u (t.push e) := by
  intro r x ts hr ht
  apply keep_record (h _ _ _ hr ht)
  rw [last_push]
  cases hk : e.kind <;> first | rfl | exact (quiet _ _ _ hk).elim

private theorem Logged.quiet (h : Logged u t) (ks : List EvKind)
    (hq : ∀ k ∈ ks, ∀ r ts b, k ≠ .refBind r ts b) :
    Logged u (appendEvents t s a ks) := by
  induction ks generalizing t with
  | nil => simpa using h
  | cons k ks ih =>
    rw [append_cons]
    exact ih (h.push _ (hq k (by simp))) (fun x hx => hq x (List.mem_cons_of_mem _ hx))

private theorem Logged.plain (h : Logged u t) {p : Place} {w : Option Held}
    (hp : u.put p w = some v) (hw : ∀ x, w = some x → x.targets = none) : Logged v t := by
  intro r x ts hr ht
  rcases reference_after_put hp hr ht with old | ⟨_, eq⟩
  · exact h _ _ _ old ht
  · rw [hw _ eq] at ht
    cases ht

private theorem Logged.set (h : Logged u t) (r : Root) (w : Option Held)
    (hw : ∀ x, w = some x → x.targets = none) : Logged (u.setRoot r w) t :=
  h.plain (Store.put_root u r w) hw

private theorem Logged.bind (h : Logged u t) {r : Root} {x : Held} {ts : List Place}
    (hx : x.targets = some ts) :
    Logged (u.setRoot r (some x)) (t.push ⟨s, .refBind r ts x.support, a, false⟩) := by
  intro q y ys hq hy
  by_cases e : q = r
  · subst q
    rw [Store.root?_setRoot_self] at hq
    cases hq
    rw [hx] at hy
    cases hy
    exact ⟨t.size, Nat.zero_le _, by simp [last_push],
      ⟨s, .refBind r ts x.support, a, false⟩, by simp, rfl⟩
  rw [Store.root?_setRoot_other u _ e] at hq
  exact keep_record (h _ _ _ hq hy) _ (by simp [last_push, Ne.symm e])

private theorem Logged.args (h : Logged u t) (act : ActId) (args : List (String × Held)) :
    Logged (bindArgs u act args) (appendEvents t s a (bindEvents act args)) := by
  suffices aux : ∀ (xs : List (String × Held)) (v : Store) (tr : History), Logged v tr →
      Logged (xs.foldl (fun z p => z.setRoot (.binding act p.1) (some p.2)) v)
        (appendEvents tr s a (bindEvents act xs)) from aux args (u.beginActivation act) t h
  intro xs
  induction xs with
  | nil => intro v tr hv; simpa [bindEvents] using hv
  | cons x xs ih =>
    intro v tr hv
    obtain ⟨n, w⟩ := x
    rw [List.foldl_cons]
    cases hw : w.targets with
    | none =>
      simp only [bindEvents, List.filterMap_cons, hw, Option.map_none]
      exact ih _ _ (hv.set _ (some w) (by rintro _ ⟨⟩; exact hw))
    | some ts =>
      simp only [bindEvents, List.filterMap_cons, hw, Option.map_some, append_cons]
      exact ih _ _ (hv.bind hw)

private theorem Logged.write (h : Logged u t) {p : Place} {x : Held} {acc : Access}
    (hp : u.put p (some x) = some v) :
    Logged v (appendEvents t s a (EvKind.ofWrite acc p x)) := by
  have ha := h.push (⟨s, .access acc, a, false⟩ : Event) (by simp)
  cases hx : x.targets with
  | none =>
    have hv := ha.plain hp (by rintro _ ⟨⟩; exact hx)
    cases he : p.path <;>
      simpa [EvKind.ofWrite, RowEvent.ofWrite, he, hx, RowEvent.toEvKind, append_cons] using hv
  | some ts =>
    rcases p with ⟨r, _ | ⟨j, js⟩⟩
    · rw [Store.put_root] at hp
      cases hp
      simp only [EvKind.ofWrite, RowEvent.ofWrite, hx, List.map_cons, List.map_nil,
        RowEvent.toEvKind, append_cons, append_nil]
      exact ha.bind hx
    · cases x <;> simp [Held.targets] at hx
      all_goals
        cases hu : u.root? r with
        | none => simp [Store.put, hu] at hp
        | some y => cases y <;> simp [Store.put, hu] at hp

/-- One access of a row. A claim records the access alone. Realization rules
out a reference as its result, including when the row is inside an atomic
statement. -/
private theorem Logged.advance {reach : StrandReach} {row next : Row P} {acc : Access} {added : List RowEvent}
    (h : Logged u t) (step : RowAdvance reach row u acc added next v)
    (claims : ∀ b w, RowEvent.access b (some w) ∈ added → b.claim = true → w.targets = none) :
    Logged v (appendEvents t s a (added.map RowEvent.toEvKind)) := by
  cases step with
  | read => exact h.quiet _ (by simp [RowEvent.toEvKind])
  | consume _ _ _ hp =>
    exact (h.plain hp (by intros; contradiction)).quiet _ (by simp [RowEvent.toEvKind])
  | write _ _ hp => exact h.write (acc := acc) hp
  | @claim p update k _ _ old value _ ha _ _ _ hp =>
    refine Logged.quiet ?_ _ (by simp [RowEvent.toEvKind])
    cases value with
    | none => cases hp; exact h
    | some x =>
      have hx := claims acc x (by simp) (by rw [ha])
      exact h.plain hp (by rintro _ ⟨⟩; exact hx)

private theorem Logged.row {reach : StrandReach} {row : Row P} {es : List RowEvent} {ctl : Control P}
    (h : Logged u t) (run : execRow reach row u [] = .ok v es ctl)
    (claims : ∀ acc w, RowEvent.access acc (some w) ∈ es → acc.claim = true → w.targets = none) :
    Logged v (appendEvents t s a (es.map RowEvent.toEvKind)) := by
  refine execRow_induction reach row u v es ctl run
    (fun w xs => Logged w (appendEvents t s a (xs.map RowEvent.toEvKind))) (by simpa using h) ?_
  intro r w prior acc added next z _ step rest ih
  rw [List.map_append, append_more]
  obtain ⟨more, he⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
  exact ih.advance step fun b x hb => claims b x (by rw [he]; simp [hb])

private theorem Logged.upto {reach : StrandReach} {start row : Row P} {es : List RowEvent}
    (h : Logged u t) (path : RowPrefix reach start u row v es)
    (claims : ∀ acc w, RowEvent.access acc (some w) ∈ es → acc.claim = true → w.targets = none) :
    Logged v (appendEvents t s a (es.map RowEvent.toEvKind)) := by
  induction path with
  | entry => simpa using h
  | step _ step ih =>
    rw [List.map_append, append_more]
    exact (ih fun b x hb => claims b x (List.mem_append_left _ hb)).advance step
      fun b x hb => claims b x (List.mem_append_right _ hb)

private theorem Logged.drop (h : Logged u t) (act : ActId) : Logged (u.dropActivation act) t :=
  fun _ _ _ hr ht => h _ _ _ (Store.root?_of_dropActivation hr) ht

private theorem Logged.drops (h : Logged u t) (acts : List ActId) :
    Logged (acts.foldl Store.dropActivation u) t := by
  induction acts generalizing u with
  | nil => exact h
  | cons act acts ih => exact ih (h.drop act)

/-! ## Steps outside a row -/

private def Kept (m : Machine P) : Prop := m.record = true ∧ Logged m.store m.trace

variable {m n : Machine P} {ps : List Pending}

private theorem Kept.emit (h : Kept m) (sid : StrandId) (ks : List EvKind)
    (hq : ∀ k ∈ ks, ∀ r ts b, k ≠ .refBind r ts b) : Kept (m.emit sid ks) := by
  simp only [Machine.emit, h.1, ↓reduceIte]
  exact ⟨rfl, h.2.quiet _ hq⟩

private theorem Kept.replace (h : Kept m) (o : ObjId) (ob : Obj) : Kept (m.setObj o ob) := h

private theorem Kept.lifecycle (h : Kept m) {holding : List ObjId} {dest : Place} {x : Held}
    (he : lifecycleWrite m s holding dest x = .ok n) : Kept n := by
  simp only [lifecycleWrite] at he
  split at he
  · rename_i store _ hp
    cases he
    simp only [Machine.emit, h.1, ↓reduceIte]
    exact ⟨rfl, h.2.write hp⟩
  · cases he

private theorem Kept.pairs (h : Kept m) {holding : List ObjId} {xs : List (Place × Held)}
    (he : writePairs m s holding xs = .ok n) : Kept n := by
  induction xs generalizing m with
  | nil => simp only [writePairs] at he; cases he; exact h
  | cons x xs ih =>
    obtain ⟨p, v⟩ := x
    simp only [writePairs] at he
    split at he
    · rename_i hw
      exact ih (h.lifecycle hw) he
    · cases he

private theorem Kept.joined (h : Kept m) {reach : StrandReach} {ids : List StrandId}
    (he : joinResults m s reach ids = .ok n) : Kept n := by
  induction ids generalizing m with
  | nil => simp only [joinResults] at he; cases he; exact h
  | cons i ids ih =>
    simp only [joinResults] at he
    repeat' split at he
    all_goals first
      | (cases he; done)
      | exact ih h he
      | exact ih (h.lifecycle ‹lifecycleWrite _ _ _ _ _ = .ok _›) he

private theorem Kept.created (h : Kept m) {holding : List ObjId} {o : ObjId} {k : ObjKind}
    {walk : Owned → List ObjId} {v : Owned} {d : Place}
    (he : create m s holding o k walk v d = .ok n) : Kept n := by
  unfold create at he
  refine Kept.lifecycle ?_ he
  refine Kept.emit ?_ _ _ (by simp)
  exact ⟨h.1, h.2.set _ (some (.owned v)) (by rintro _ ⟨⟩; rfl)⟩

private theorem Kept.shared (h : Kept m) {holding : List ObjId} {o : ObjId} {d : Place}
    (he : share m s holding o d = .ok n) : Kept n := by
  simp only [share] at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | exact ((h.replace _ _).emit _ _ (by simp)).lifecycle he

private theorem Kept.endOne (h : Kept m) {o : ObjId} {recv : Option Place}
    (he : endHandle m s o recv = .ok (n, ps)) : Kept n := by
  simp only [endHandle] at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (cases he; exact (h.replace _ _).emit _ _ (by simp))

private theorem Kept.endMany (h : Kept m) {os : List ObjId}
    (he : endHandles m s os = .ok (n, ps)) : Kept n := by
  induction os generalizing m ps with
  | nil => simp only [endHandles] at he; cases he; exact h
  | cons o os ih =>
    simp only [endHandles] at he
    split at he
    · cases he
    · rename_i y ys hy
      split at he
      · cases he
      · rename_i z zs hz
        cases he
        exact ih (h.endOne hy) hz

private theorem Kept.complete (h : Kept m) {os : List ObjId}
    (he : completeStatement m s os = .ok (n, ps)) : Kept n := by
  induction os generalizing m ps with
  | nil => simp only [completeStatement] at he; cases he; exact h
  | cons o os ih =>
    simp only [completeStatement] at he
    split at he
    · cases he
    · rename_i y ys hy
      split at he
      · cases he
      · rename_i z zs hz
        cases he
        exact ih ((h.emit _ [.atomicEnd o] (by simp)).endOne hy) hz

private theorem Kept.close (h : Kept m) {holding : List ObjId} {p d : Place}
    (he : Kernel.close m s holding p d = .ok (n, ps)) : Kept n := by
  simp only [Kernel.close] at he
  split at he
  · rename_i o store _ _ _ hp
    have hu : Kept { m with store } :=
      ⟨h.1, h.2.plain hp (by intros; contradiction)⟩
    exact (hu.emit s _ (by simp)).endOne he
  · cases he
  · cases he

private theorem Kept.release (h : Kept m) {p : Place} {walk : Owned → List ObjId}
    (he : Kernel.release walk m s p = .ok (n, ps)) : Kept n := by
  simp only [Kernel.release] at he
  split at he
  · rename_i x store _ hp
    have hu : Kept { m with store } :=
      ⟨h.1, h.2.plain hp (by intros; contradiction)⟩
    have ha := hu.emit s [.access {kind := .consume, place := p}] (by simp)
    repeat' split at he
    all_goals first
      | (cases he; exact ha)
      | exact (ha.emit _ [.free _] (by simp)).endMany he
      | exact ha.endMany he
  · cases he

private theorem Kept.life {now : Prop} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
    (h : Kept m) {K : Machine P → Prop} (reach : R.ReachedOver now K m) {o : ObjId} {recv : Option Place}
    (he : endOfLife m s o recv = .ok (n, ps)) : Kept n := by
  simp only [endOfLife] at he
  split at he
  · cases he
  · rename_i ob _
    split at he
    · cases he
    · have ha := (h.replace o { ob with live := false }).emit s
        [.endOfLife o recv.isSome] (by simp)
      split at he
      · split at he
        · cases he; exact ha
        · cases he
      · split at he
        · cases he
        · split at he
          · cases he
          · rename_i v hv
            split at he
            · cases he
            · rename_i hp
              cases he
              have plain : v.targets = none := StackOrder.object_owned reach
                (k := ob.kind) (o := o) (by simpa only [Machine.emit_store, Machine.setObj] using hv)
              refine Kept.emit ?_ _ _ (by simp)
              exact ⟨ha.1, (ha.2.set _ none (by intros; contradiction)).plain hp
                (by rintro _ ⟨⟩; exact (Held.received_targets _).trans plain)⟩

private theorem Kept.drop (h : Kept m) (sid : StrandId) (act : ActId) :
    Kept ((m.emit sid (activationEnd m act)).dropActivation act) := by
  have hs := h.emit sid (activationEnd m act) (by
    intro k hk
    obtain ⟨_, rfl⟩ := activationEnd_scope hk
    simp)
  exact ⟨hs.1, hs.2.drop act⟩

private theorem Kept.lastReturn (h : Kept m) (sid : StrandId) (act : ActId) :
    Kept (m.lastReturn sid act) := by
  rcases Machine.lastReturn_cases m sid act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
  · exact h
  · exact h.drop sid act

private theorem Kept.ret (h : Kept m) {env : Env} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {r : List Owned} {accs : List Access} {eff e : List Effect}
    (hc : applyControl env m st f callers (.ret r) accs eff = .next n e) : Kept n := by
  cases callers <;> simp only [applyControl] at hc
  all_goals
    repeat' split at hc
    all_goals first
      | (cases hc; done)
      | (cases hc; exact h)
      | (cases hc; exact h.lastReturn st.id f.act)
      | (rename_i he; cases hc; have kept := h.lifecycle he; exact kept)
      | (rename_i he; cases hc; have kept := (h.drop st.id f.act).pairs he; exact kept)
      | (cases hc; refine Kept.emit ?_ _ _ (by simp); exact h)

private theorem Kept.beginAtomic (h : Kept m) {os : List ObjId}
    (he : beginStatements m s os = .ok n) : Kept n := by
  refine beginStatements_keeps (R := Kept) (fun _ h he => ?_) h he
  simp only [beginStatement] at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (cases he; exact (h.replace _ _).emit _ _ (by simp))

private theorem Logged.startArgs (h : Logged u t) (child : StrandId) (args : List (String × Held)) :
    Logged (bindArgs u (child, 0) args)
      (appendEvents t s a (.start child :: bindEvents (child, 0) args)) := by
  rw [append_cons]
  exact (h.push _ (by simp)).args _ args

private theorem Kept.install (h : Kept m) (x : Strand P) : Kept (m.setStrand x) := h

private theorem Kept.counted (h : Kept m) (o : StrandId) (k : Counts) : Kept (m.setCounts o k) := h

/-- What the host does is recorded with the host as its source, which changes
no selection the trace records. -/
private theorem Kept.mark (h : Kept m) (n : Nat) : Kept (m.markHost n) := by
  refine ⟨h.1, fun r x ts hr ht => ?_⟩
  obtain ⟨i, low, last, e, at', kind⟩ := h.2 r x ts hr ht
  have kinds := HostCalls.mark_kinds m n
  refine ⟨i, low, (HostCalls.lastBind_kinds kinds r).trans last, ?_⟩
  have same := congrArg (fun l : List EvKind => l[i]?) kinds
  simp only [List.getElem?_map, Array.getElem?_toList, at', Option.map_some] at same
  obtain ⟨e', found, eq⟩ := Option.map_eq_some_iff.mp same
  exact ⟨e', found, eq.trans kind⟩

private theorem Kept.control (h : Kept m) {env : Env} {st : Strand P} {f : Frame P}
    {callers : List (Frame P)} {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (ok : (ctl.realizable || ctl.concurrent) = true)
    (hc : applyControl env m st f callers ctl accs eff = .next n e) : Kept n := by
  cases ctl
  case goto =>
    simp only [applyControl] at hc
    cases hc
    exact h
  case scopeExit ends rel next =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
      apply Kept.install
      split
      · exact h
      · exact h.emit _ _ (by simp)
    · cases hc
  case call entry args dests resume =>
    simp only [applyControl] at hc
    cases hc
    simp only [Machine.emit, h.1, ↓reduceIte]
    exact ⟨rfl, h.2.args _ args⟩
  case tail entry args rel =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
    split at hc
    · cases hc
    cases hc
    simp only [Machine.emit, h.1, ↓reduceIte]
    exact ⟨rfl, h.2.args _ args⟩
  case ret => exact h.ret hc
  case create =>
    simp only [applyControl] at hc
    split at hc
    · rename_i he
      cases hc
      have kept := h.created he
      exact kept
    · cases hc
  case start entry args dest next walk =>
    simp only [applyControl] at hc
    cases hc
    apply Kept.install
    simp only [Machine.emit, Machine.setCounts, h.1, ↓reduceIte]
    exact ⟨rfl, h.2.startArgs _ args⟩
  case join =>
    simp only [applyControl] at hc
    cases hc
    exact h
  case joinOne =>
    simp only [applyControl] at hc
    split at hc
    · cases hc; exact h
    · cases hc
  case share =>
    simp only [applyControl] at hc
    split at hc
    · rename_i he
      cases hc
      apply Kept.install
      exact h.shared he
    · cases hc
  case atomicBegin =>
    simp only [applyControl] at hc
    repeat' split at hc
    all_goals first
      | (cases hc; done)
      | (rename_i he; cases hc; apply Kept.install; exact h.beginAtomic he)
  case atomicEnd =>
    simp only [applyControl] at hc
    split at hc
    · rename_i he
      cases hc
      apply Kept.install
      exact h.complete he
    · cases hc
  case close =>
    simp only [applyControl] at hc
    split at hc
    · rename_i he
      cases hc
      apply Kept.install
      exact h.close he
    · cases hc
  case input =>
    simp only [applyControl] at hc
    split at hc
    · rename_i he
      cases hc
      exact ((h.lifecycle he).counted _ _).install _
    · cases hc
  case host name args waits dest writes n =>
    simp only [applyControl] at hc
    cases waits with
    | true =>
      simp only [↓reduceIte] at hc
      split at hc
      · cases hc
      · cases hc
        exact ((h.counted _ _).emit _ _ (by simp)).install _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      split at hc
      · cases hc
      · rename_i he
        split at hc
        · rename_i he'
          cases hc
          exact ((((h.counted _ _).emit _ _ (by simp)).pairs he).lifecycle he').install _
        · cases hc
  case endExecution name args status dest =>
    simp only [applyControl] at hc
    split at hc
    · cases hc
    · cases hc
      have ended : Kept ({ m with ended := some [status] } : Machine P) := h
      exact (ended.emit _ _ (by simp)).counted _ _
  all_goals simp [Control.realizable, Control.concurrent] at ok

private theorem Kept.join (h : Kept m) (sid : StrandId) (ids : List StrandId) (reach : StrandReach)
    (he : joinResults (m.emit sid (ids.map EvKind.join)) sid reach ids = .ok n) :
    let acts := ids.map fun i => (i, 0)
    Kept ((n.emit sid (acts.flatMap (activationEnd n))).dropActivations acts) := by
  have hj := (h.emit sid (ids.map EvKind.join) (by simp)).joined he
  let acts : List ActId := ids.map fun i => (i, 0)
  have hend := hj.emit sid (acts.flatMap (activationEnd n)) (by
    intro k hk
    obtain ⟨_, _, mem⟩ := List.mem_flatMap.mp hk
    obtain ⟨_, rfl⟩ := activationEnd_scope mem
    simp)
  exact ⟨hend.1, hend.2.drops acts⟩

/-! ## Execution from the entry point -/

variable [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}

private theorem Kept.after (h : Kept m) {K : Machine P → Prop} (reach : R.ReachedWith K m) {st : Strand P} {f : Frame P}
    {es : List RowEvent} {ctl : Control P} (run : R.Running m s st f)
    (res : R.result m st f = .ok u es ctl) (id : StrandId) :
    Kept (m.afterRow id u es) ∧ (ctl.realizable || ctl.concurrent) = true := by
  obtain ⟨fn, j, _, hrz⟩ := realizes_at reach.1 run
  unfold Realized.result at res
  rw [res] at hrz
  obtain ⟨_, _, _, _, acts, _⟩ := stepRealizes_ok hrz
  have claims := StackOrder.claims_plain acts
  simp only [stepActs, Bool.and_eq_true] at acts
  refine ⟨⟨(Machine.afterRow_record ..).trans h.1, ?_⟩, controlMatches_realizable acts.2⟩
  rw [Machine.afterRow_store, RowKept.trace_after _ h.1]
  exact h.2.row res claims

private theorem Kept.strand (h : Kept m) {K : Machine P → Prop} (reach : R.ReachedWith K m) {e : List Effect}
    (step : stepStrand R.code R.env m s = .next n e) : Kept n := by
  have shape := reached_strands reach.1 reach.2.2.1
  obtain ⟨hend, ⟨st, hs, hc⟩, hex⟩ := stepStrand_next_shape step
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  cases hp : st.pending with
  | cons p ps =>
    rw [stepStrand_pending hend hs hc hex hp] at step
    cases p with
    | release q walk =>
      cases he : Kernel.release walk m st.id q with
      | error err => simp [pendingStep, he] at step
      | ok pair =>
        obtain ⟨y, ys⟩ := pair
        simp only [pendingStep, he] at step
        cases step
        apply Kept.install
        exact h.release he
    | endOfLife o recv =>
      cases he : endOfLife m st.id o recv with
      | error err => simp [pendingStep, he] at step
      | ok pair =>
        obtain ⟨y, ys⟩ := pair
        simp only [pendingStep, he] at step
        cases step
        apply Kept.install
        exact h.life reach he
    | drop act =>
      simp only [pendingStep] at step
      split at step
      · cases step
      · cases step
        exact h.drop st.id act
  | nil =>
    rcases (shape.2.2 st hmem).mode with mode | ⟨g, rest, ids, next, hfr, mode, _⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, mode, _, _⟩ |
        ⟨g, rest, k, dest, writes, produced, hfr, mode⟩
    · rw [stepStrand_row hend hs hc hex hp mode] at step
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at step
      rw [hreach] at step
      cases hfr : st.frames with
      | nil => simp [hfr] at step
      | cons f callers =>
        cases res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, res] at step
        | ok store es ctl =>
          have run : R.Running m s st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row res, reach.2.2.1.calm hex⟩, hend, hs, hp, mode, callers, hfr⟩
          obtain ⟨post, ok⟩ := h.after reach run res st.id
          simp only [hfr, res] at step
          exact post.control ok step
    · simp only [stepStrand, hend, hs, hc, hex, hp, mode, Bool.false_eq_true, ↓reduceIte] at step
      split at step
      · cases step
      split at step
      · rename_i m₃ h₃
        split at step
        · rename_i m₄ h₄
          cases step
          simp only [reduceCells_nil] at h₃
          cases h₃
          exact h.join s ids st.reach h₄
        · cases step
      · cases step
    · simp only [stepStrand, hend, hs, hc, hex, hp, mode, Bool.false_eq_true, ↓reduceIte,
        atomicStep] at step
      repeat' split at step
      all_goals first
        | (cases step; done)
        | (cases step; exact h)
        | (cases step; apply Kept.install; refine h.emit _ _ ?_; simp; done)
        | (cases step
           apply Kept.install
           refine h.emit _ _ fun k hk => ?_
           rcases List.mem_append.mp hk with effect | read
           · obtain ⟨_, _, _, rfl⟩ := Atomic.effects_of effect
             simp
           · obtain ⟨_, _, rfl⟩ := List.mem_map.mp read
             simp)
    · obtain ⟨_, _, _, written, rfl⟩ := HostCalls.resume_step hend hs hc hex hp mode step
      exact ((h.emit _ _ (by simp)).lifecycle written).install _

private theorem kept {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) : Kept m := by
  refine reach.invariant Kept ?_ ?_
  · refine ⟨rfl, ?_⟩
    have plain : Logged (StartState.before (P := P) R.code) (StartState.prepared (P := P) R.code).trace := by
      intro r x ts hx ht
      rw [StartState.before_plain (EntryStart.mem_of_lookup hx)] at ht
      cases ht
    have bound := plain.args (s := []) (a := (StartState.prepared (P := P) R.code).originOf [])
      (Code.entryStart (P := P) R.code).act (Code.entryStart (P := P) R.code).args
    rw [StartState.store_eq, StartState.trace_eq]
    simp only [Machine.emit, show (StartState.prepared (P := P) R.code).record = true from rfl, ↓reduceIte]
    exact bound
  intro x y src hr _ h step
  have path := hr.2.2.1
  cases path.steps step with
  | @shift s _ sh =>
    refine ⟨sh.same.2.2.1.trans h.1, ?_⟩
    rcases sh.begun with ⟨store, trace⟩ | ⟨args, _, _, _, _, _, store, trace⟩ | ⟨_, _, _, store, trace⟩
    · rw [store, trace]
      exact h.2
    · rw [store, trace]
      simp only [Machine.emit, h.1, ↓reduceIte]
      exact h.2.args _ args
    · rw [store, trace]
      have ended := (Kept.drop h s sh.last).2
      rwa [Machine.dropActivation_store, Machine.emit_store] at ended
  | honest step => ?_
  cases src with
  | host =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, given, rfl⟩ := Strands.stepAt_host step
    obtain ⟨_, written, rfl⟩ := HostCalls.produce_step given
    have kept := ((h.emit _ _ (by simp)).pairs written).mark x.trace.size
    exact kept
  | terminate =>
    simp only [stepAt] at step
    split at step
    · cases ht : R.env.inputs.termination with
      | none => simp [terminateStep, ht] at step
      | some ks =>
        obtain ⟨k, status⟩ := ks
        simp only [terminateStep, ht, h.1, ↓reduceIte] at step
        split at step
        · obtain rfl := Option.some.inj step
          exact ⟨rfl, h.2.push ⟨[], .hostTermination status, [], true⟩ (by simp)⟩
        · cases step
    · cases step
  | strand sid =>
    change stepBy R.code R.env x sid = some y at step
    obtain ⟨z, eff, hs⟩ := stepBy_next step
    have eq : y = commit z eff := by
      unfold stepBy at step
      simp only [hs] at step
      split at step
      · exact (Option.some.inj step).symm
      · cases step
    subst eq
    exact h.strand (n := z) hr hs

theorem recording {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) : m.record = true := (kept reach).1

theorem recordedAt {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) : Logged m.store m.trace := (kept reach).2

theorem recordedAfter {K : Machine P → Prop} (reach : R.ReachedWith K m) {st : Strand P} {f : Frame P}
    {es : List RowEvent} {ctl : Control P} (run : R.Running m s st f)
    (res : R.result m st f = .ok u es ctl) :
    Logged u (m.afterRow s u es).trace := by
  have logged := ((kept reach).after reach run res s).1.2
  rwa [Machine.afterRow_store] at logged

/-- Before each access of a row, the trace so far records what each binding
that holds a reference selects. -/
theorem recordedBefore {d : RowRun C P Ty} (x : RowAccess d) :
    Logged x.before (d.m.afterRow d.strand x.before x.prior).trace := by
  rw [RowKept.trace_after _ (recording d.reached)]
  obtain ⟨_, whole⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
  exact (recordedAt d.reached).upto x.path fun b y hb claim =>
    Option.isNone_iff_eq_none.mp (d.claims b (some y) (by rw [whole]; simp [hb]) claim)

/-- The same after the records of a row that is still to run on and has made no
claim that writes a reference. -/
theorem recordedCut {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) (s : StrandId) {r : StrandReach}
    {start row : Row P} {u : Store} {es : List RowEvent} (path : RowPrefix r start m.store row u es)
    (claims : ∀ acc w, RowEvent.access acc (some w) ∈ es → acc.claim = true → w.targets = none) :
    Logged u (m.afterRow s u es).trace := by
  rw [RowKept.trace_after _ (recording reach)]
  exact (recordedAt reach).upto path claims

theorem recordsAt (reach : R.Reached m) (act : ActId) (state : AState Ty) :
    records m.store m.trace act state (accessible R.order act) := by
  intro holder _ _
  exact ⟨accessible.self, fun _ _ hr ht =>
    ⟨recordedAt reach _ _ _ hr ht, StackOrder.targetsAt reach hr ht⟩⟩

end ExitHistory
end Kernel
