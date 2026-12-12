import Whitefoot.OwnProofs.RowNext
import Whitefoot.OwnProofs.RowSteps
import Whitefoot.OwnProofs.Joins

/-!
# A shared creation keeps the frame invariant

EXEC-2 writes the state root and then the handle binding. REF-2 judges
these writes against the last recorded binding, including the base of a
range with no elements. We relate that record to the reference in the store
and keep both away from an object that has not yet been created.
-/

namespace Kernel
namespace Creation

/-! ## Extending the history -/

private theorem fold_eq {α β : Type} {f g : α → β → α} (xs : List β)
    (h : ∀ x ∈ xs, ∀ a, f a x = g a x) (a : α) :
    xs.foldl f a = xs.foldl g a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, h x (by simp)]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

private theorem get_old (t : History) (e : Event) {i : Nat} (hi : i < t.size) :
    (t.push e)[i]? = t[i]? := by
  simp [Array.getElem?_eq_getElem, hi, Nat.lt_succ_of_lt hi]

private theorem get_new (t : History) (e : Event) : (t.push e)[t.size]? = some e := by
  simp

theorem last_push (t : History) (e : Event) (r : Root) :
    lastBind (t.push e) r =
      match e.kind with
      | .refBind q ts b => if q == r then some (t.size, ts, b) else lastBind t r
      | _ => lastBind t r := by
  let read := fun (u : History) (acc : Option (Nat × List Place × Option Place)) (i : Nat) =>
    match u[i]? with
    | some x =>
      match x.kind with
      | .refBind q ts b => if q == r then some (i, ts, b) else acc
      | _ => acc
    | _ => acc
  have he : (List.range t.size).foldl (read (t.push e)) none =
      (List.range t.size).foldl (read t) none := by
    apply fold_eq
    intro i hi acc
    simp only [read, get_old t e (List.mem_range.mp hi)]
  change (List.range (t.push e).size).foldl (read (t.push e)) none = _
  rw [Array.size_push, List.range_succ, List.foldl_append, he, List.foldl_cons, List.foldl_nil]
  simp only [read, get_new, lastBind]

/-- A new event that neither binds nor invalidates the reference keeps
validity. The index recorded for the binding is unchanged. -/
theorem valid_push {t : History} {r : Root} {i : Nat} {ts : List Place} {base : Option Place}
    (hb : lastBind t r = some (i, ts, base)) (hv : refValid t r = true) (e : Event)
    (same : lastBind (t.push e) r = lastBind t r)
    (ok : ∀ ev, invEvOf (fun _ => none) e = some ev →
      ts.any (invalidates machineRel ev) = false ∧ base.any (rangePathEnds ev) = false ∧
        (match ev with | .scopeEnd rs => rs.contains r | _ => false) = false) :
    refValid (t.push e) r = true := by
  simp only [refValid, refValidWith, same, hb, List.all_eq_true, List.mem_filter,
    List.mem_range, Array.size_push] at hv ⊢
  intro k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk.1) with lt | eq
  · rw [get_old t e lt]
    exact hv k ⟨lt, hk.2⟩
  · subst k
    rw [get_new]
    cases h : invEvOf (fun _ => none) e with
    | none => rfl
    | some ev =>
      obtain ⟨h₁, h₂, h₃⟩ := ok ev h
      simp [h, h₁, h₂, h₃]

/-- The same strand and origin label all events of one emission. -/
def appendEvents (t : History) (s a : StrandId) (ks : List EvKind) : History :=
  t ++ (ks.map fun k => (⟨s, k, a⟩ : Event)).toArray

@[simp] theorem append_nil (t : History) (s a : StrandId) : appendEvents t s a [] = t := by
  simp [appendEvents]

theorem append_cons (t : History) (s a : StrandId) (k : EvKind) (ks : List EvKind) :
    appendEvents t s a (k :: ks) = appendEvents (t.push ⟨s, k, a⟩) s a ks := by
  apply Array.ext'
  simp [appendEvents]

theorem append_more (t : History) (s a : StrandId) (xs ys : List EvKind) :
    appendEvents t s a (xs ++ ys) = appendEvents (appendEvents t s a xs) s a ys := by
  induction xs generalizing t with
  | nil => simp
  | cons k ks ih => rw [List.cons_append, append_cons, append_cons t s a k ks, ih]

/-! ## The store and the last bindings for one as yet uncreated object -/

variable {o : ObjId} {u v : Store} {t : History} {s a : StrandId}

def Away (o : ObjId) (ts : List Place) (b : Option Place) : Prop :=
  (∀ q ∈ ts, q.root ≠ .state o) ∧ ∀ q, b = some q → q.root ≠ .state o

def Avoids (o : ObjId) (x : Held) : Prop :=
  ∀ ts, x.targets = some ts → Away o ts x.base

structure Tracked (o : ObjId) (u : Store) (t : History) : Prop where
  empty : u.root? (.state o) = none
  refs : ∀ r x ts, u.root? r = some x → x.targets = some ts →
    Away o ts x.base ∧ ∃ i, lastBind t r = some (i, ts, x.base)

theorem Tracked.at_place (h : Tracked o u t) {q : Place} {x : Held}
    (hx : u.get? q = some x) : Avoids o x := by
  intro ts ht
  rcases q with ⟨r, _ | ⟨j, js⟩⟩
  · exact (h.refs r x ts hx ht).1
  · simp only [Store.get?] at hx
    split at hx
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hx
      cases ht
    · cases hx

theorem Tracked.restrict (h : Tracked o u t)
    (sub : ∀ r x, v.root? r = some x → u.root? r = some x) : Tracked o v t := by
  refine ⟨?_, fun r x ts e => h.refs r x ts (sub _ _ e)⟩
  cases he : v.root? (.state o) with
  | none => rfl
  | some x => exact False.elim (by have := sub _ _ he; rw [h.empty] at this; cases this)

theorem Tracked.push (h : Tracked o u t) (e : Event)
    (quiet : ∀ r ts b, e.kind ≠ .refBind r ts b) : Tracked o u (t.push e) := by
  refine ⟨h.empty, ?_⟩
  intro r x ts hr ht
  obtain ⟨ha, i, hi⟩ := h.refs r x ts hr ht
  refine ⟨ha, i, ?_⟩
  rw [last_push]
  cases hk : e.kind <;> first | exact hi | exact (quiet _ _ _ hk).elim

theorem Tracked.quiet (h : Tracked o u t) (ks : List EvKind)
    (hq : ∀ k ∈ ks, ∀ r ts b, k ≠ .refBind r ts b) :
    Tracked o u (appendEvents t s a ks) := by
  induction ks generalizing t with
  | nil => simpa using h
  | cons k ks ih =>
    rw [append_cons]
    exact ih (h.push _ (hq k (by simp))) (fun x hx => hq x (List.mem_cons_of_mem _ hx))

/-- The only new trace obligation is for a reference actually installed.
A removed or overwritten reference can still have a binding in the trace. -/
theorem Tracked.set (h : Tracked o u t) {r : Root} {w : Option Held}
    (hne : r ≠ .state o) (hw : ∀ x, w = some x → x.targets = none) :
    Tracked o (u.setRoot r w) t := by
  refine ⟨(Store.root?_setRoot_other u w (Ne.symm hne)).trans h.empty, ?_⟩
  intro q x ts hq ht
  by_cases e : q = r
  · subst q
    rw [Store.root?_setRoot_self] at hq
    rw [hw _ hq] at ht
    cases ht
  rw [Store.root?_setRoot_other u w e] at hq
  exact h.refs _ _ _ hq ht

theorem Tracked.bind (h : Tracked o u t) {r : Root} {x : Held} {ts : List Place}
    (hne : r ≠ .state o) (hx : x.targets = some ts) (ha : Away o ts x.base) :
    Tracked o (u.setRoot r (some x)) (t.push ⟨s, .refBind r ts x.base, a⟩) := by
  refine ⟨(Store.root?_setRoot_other u _ (Ne.symm hne)).trans h.empty, ?_⟩
  intro q y ys hq hy
  by_cases e : q = r
  · subst q
    rw [Store.root?_setRoot_self] at hq
    cases hq
    rw [hx] at hy
    cases hy
    exact ⟨ha, t.size, by simp [last_push]⟩
  rw [Store.root?_setRoot_other u _ e] at hq
  obtain ⟨hy', i, hi⟩ := h.refs _ _ _ hq hy
  exact ⟨hy', i, by simp [last_push, Ne.symm e, hi]⟩

theorem Tracked.put (h : Tracked o u t) {p : Place} {w : Option Held}
    (hne : p.root ≠ .state o) (hw : ∀ x, w = some x → x.targets = none)
    (hp : u.put p w = some v) : Tracked o v t := by
  rcases p with ⟨r, _ | ⟨j, js⟩⟩
  · rw [Store.put_root] at hp
    cases hp
    exact h.set hne hw
  · simp only [Store.put] at hp
    split at hp
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp
      exact h.set hne (by rintro _ ⟨⟩; rfl)
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp
      exact h.set hne (by rintro _ ⟨⟩; rfl)
    · cases hp

theorem Tracked.remove (h : Tracked o u t) {p : Place} (hp : u.put p none = some v) :
    Tracked o v t := by
  by_cases he : p.root = .state o
  · rcases p with ⟨r, _ | ⟨j, js⟩⟩
    · rw [Store.put_root] at hp
      cases hp
      apply h.restrict
      intro q x hq
      by_cases e : q = r
      · subst q; rw [Store.root?_setRoot_self] at hq; cases hq
      rwa [Store.root?_setRoot_other u _ e] at hq
    · change r = .state o at he
      simp [Store.put, he, h.empty] at hp
  exact h.put he (by intros; contradiction) hp

theorem Tracked.bindArgs (h : Tracked o u t) (act : ActId) (args : List (String × Held))
    (ha : ∀ x ∈ args, Avoids o x.2) :
    Tracked o (Kernel.bindArgs u act args) (appendEvents t s a (bindEvents act args)) := by
  suffices aux : ∀ (xs : List (String × Held)) (v : Store) (tr : History),
      Tracked o v tr → (∀ x ∈ xs, Avoids o x.2) →
      Tracked o (xs.foldl (fun z p => z.setRoot (.binding act p.1) (some p.2)) v)
        (appendEvents tr s a (bindEvents act xs)) by
    exact aux args (u.beginActivation act) t ⟨h.empty, h.refs⟩ ha
  intro xs
  induction xs with
  | nil => intro v tr hv _; simpa [bindEvents] using hv
  | cons x xs ih =>
    intro v tr hv hs
    obtain ⟨n, w⟩ := x
    have ht := fun y hy => hs y (List.mem_cons_of_mem _ hy)
    rw [List.foldl_cons]
    cases hw : w.targets with
    | none =>
      simp only [bindEvents, List.filterMap_cons, hw, Option.map_none]
      exact ih _ _ (hv.set (by simp) (by rintro _ ⟨⟩; exact hw)) ht
    | some ts =>
      simp only [bindEvents, List.filterMap_cons, hw, Option.map_some, append_cons]
      exact ih _ _ (hv.bind (by simp) hw (hs (n, w) (by simp) ts hw)) ht

/-- What the row's realization must supply at a write. A claim emits no
binding record, so its successful result cannot be a reference. -/
def Records (o : ObjId) (es : List RowEvent) : Prop :=
  ∀ e ∈ es, match e with
    | .refBind _ ts b => Away o ts b
    | .access acc w => acc.claim = true → w.bind Held.targets = none

theorem admitted_ne {p : Access} (h : p.defined u [] = true) : p.place.root ≠ .state o := by
  intro e
  simp [Access.defined, Access.admitted, e] at h

theorem Tracked.write (h : Tracked o u t) {p : Place} {x : Held} {acc : Access}
    (hne : p.root ≠ .state o) (hp : u.put p (some x) = some v)
    (hr : Records o (RowEvent.ofWrite acc p x)) :
    Tracked o v (appendEvents t s a ((RowEvent.ofWrite acc p x).map RowEvent.toEvKind)) := by
  have ha := h.push (⟨s, .access acc, a⟩ : Event) (by intros; contradiction)
  cases hx : x.targets with
  | none =>
    have hv := ha.put hne (w := some x) (by rintro _ ⟨⟩; exact hx) hp
    cases he : p.path <;> simpa [RowEvent.ofWrite, he, hx, RowEvent.toEvKind, append_cons] using hv
  | some ts =>
    rcases p with ⟨r, _ | ⟨j, js⟩⟩
    · rw [Store.put_root] at hp
      cases hp
      have hb : Away o ts x.base := hr (.refBind r ts x.base) (by simp [RowEvent.ofWrite, hx])
      simp only [RowEvent.ofWrite, hx, List.map_cons, List.map_nil, RowEvent.toEvKind, append_cons,
        append_nil]
      exact ha.bind hne hx hb
    · cases x <;> simp [Held.targets] at hx
      all_goals simp only [Store.put] at hp; split at hp <;> contradiction

variable {P : Type}

theorem Tracked.advance {reach : StrandReach} {row next : Row P} {acc : Access}
    {added : List RowEvent} (h : Tracked o u t) (hw : reach.writeHolding = [])
    (had : RowAdvance reach row u acc added next v) (hr : Records o added) :
    Tracked o v (appendEvents t s a (added.map RowEvent.toEvKind)) := by
  cases had with
  | read => exact h.quiet _ (by simp [RowEvent.toEvKind])
  | consume _ _ _ hp => exact (h.remove hp).quiet _ (by simp [RowEvent.toEvKind])
  | write _ hd hp =>
    rw [hw] at hd
    exact h.write (admitted_ne hd) hp hr
  | @claim p update k _ acc old value _ ha hd _ _ hp =>
    rw [hw] at hd
    have hv : value.bind Held.targets = none := hr (.access acc value) (by simp) (by rw [ha])
    refine Tracked.quiet ?_ _ (by simp [RowEvent.toEvKind])
    cases value with
    | none => cases hp; exact h
    | some x => exact h.put (admitted_ne hd) (w := some x) (by rintro _ ⟨⟩; exact hv) hp

/-- Intermediate stores are paired with precisely the records produced
so far, including both records of a reference write. -/
theorem Tracked.row {reach : StrandReach} {row : Row P} {es : List RowEvent} {ctl : Control P}
    (h : Tracked o u t) (hw : reach.writeHolding = [])
    (run : execRow reach row u [] = .ok v es ctl) (hr : Records o es) :
    Tracked o v (appendEvents t s a (es.map RowEvent.toEvKind)) := by
  refine execRow_induction reach row u v es ctl run
    (fun w xs => Tracked o w (appendEvents t s a (xs.map RowEvent.toEvKind))) (by simpa using h) ?_
  intro r w prior acc added next z _ step rest ih
  rw [List.map_append, append_more]
  apply ih.advance hw step
  obtain ⟨more, he⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
  intro e hm
  exact hr e (by rw [he]; simp [hm])

theorem Tracked.drop (h : Tracked o u t) (act : ActId) : Tracked o (u.dropActivation act) t := by
  apply h.restrict
  intro r x hx
  let keep := fun (p : Root × Held) =>
    match p.1 with
    | .binding a _ => a != act
    | _ => true
  change ((u.roots.filter keep).find? (·.1 == r)).map Prod.snd = some x at hx
  by_cases hk : keep (r, x) = true
  · have keep_all : ∀ p : Root × Held, (p.1 == r) = true → keep p = true := by
      rintro ⟨q, w⟩ he
      have eq : q = r := beq_iff_eq.mp he
      subst q
      exact hk
    rw [own_find?_filter_of_keeps keep (fun p => p.1 == r) keep_all] at hx
    exact hx
  obtain ⟨⟨q, w⟩, he, rfl⟩ := Option.map_eq_some_iff.mp hx
  have eq : q = r := beq_iff_eq.mp (List.find?_some he)
  subst q
  exact (hk (List.mem_filter.mp (List.mem_of_find?_eq_some he)).2).elim

/-! ## From the row to the next node -/

variable {C Ty : Type} [Code C P] [DecidableEq Ty]

theorem next_of_create {c : Ctx Ty} {fn : Nat} {prog : Program Ty}
    {nodeOf : P → Option (Nat × Nat)} {val : Valuation} {st0 : AState Ty} {node : Node Ty}
    {act : ActId} {w : Owned → List ObjId} {x : Owned} {d : Place} {n : P}
    (hn : c.body.nodes[c.node]? = some node)
    (hc : controlMatches c fn prog nodeOf val st0 node.evs u act (.create .shared w x d n) = true) :
    (∃ name src ty, node.evs.getLast? = some (.share name src ty) ∧ d = Place.binding act name) ∧
      ∃ k, nodeOf n = some (fn, k) ∧ (k ∈ node.succ ∨ node.back = some k) := by
  unfold controlMatches at hc
  generalize nodeReleases c st0 node.evs = z at hc
  obtain ⟨rels, ends⟩ := z
  simp only [hn, Option.map_some, Option.getD_some, Bool.and_eq_true] at hc
  have h := hc.2
  cases he : node.evs.getLast? with
  | none => simp [he] at h
  | some e =>
    cases e <;> simp only [he, Bool.false_eq_true] at h
    rename_i name src ty
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨⟨name, src, ty, rfl, h.1.2⟩, ?_⟩
    have hx := h.2
    cases hp : nodeOf n with
    | none => simp [hp] at hx
    | some y =>
      obtain ⟨g, k⟩ := y
      simp [hp, hn] at hx
      exact ⟨k, by simp [hx.1], hx.2⟩

theorem formed_at {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : Program Ty}
    {fn j : Nat} {b : Body Ty} {input : AState Ty} {node : Node Ty}
    (hf : programFormed tc pr prog = true) (hb : prog[fn]? = some b)
    (hi : (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some input))
    (hn : b.nodes[j]? = some node) :
    nodeFormed (ctxAt tc (pr fn) b j) input node.evs = true := by
  simp only [programFormed, programNodesFormed, Bool.and_eq_true] at hf
  obtain ⟨lf, _⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨lj, _⟩ := List.getElem?_eq_some_iff.mp hn
  have h := List.all_eq_true.mp hf.1.1.1.1 fn (List.mem_range.mpr lf)
  simp only [hb, List.all_eq_true, List.mem_range] at h
  have he := h j lj
  simpa only [hi, hn, Option.bind_some, id, ctxAt] using he

theorem ordinary {c : Ctx Ty} {input : AState Ty} {node : Node Ty}
    {x : String} {src : Src Ty} {ty : Ty}
    (hf : nodeFormed c input node.evs = true)
    (hl : node.evs.getLast? = some (.share x src ty)) : node.transfers = false := by
  simp only [nodeFormed, Bool.and_eq_true] at hf
  unfold Node.transfers
  cases he : node.evs.any Ev.isTransfer with
  | false => rfl
  | true =>
    have h := hf.1.1.2
    simp [he] at h
    obtain ⟨e, eq⟩ := List.length_eq_one_iff.mp h
    simp [eq] at hl
    subst e
    simp [eq, Ev.isTransfer] at he

theorem stack_types {R : Realized C P Ty} {m : Machine P} {fs gs : List (Frame P)}
    (ht : R.rootTy gs = R.rootTy fs) (holes : List Place) (f : Frame P) (callers : List (Frame P))
    (h : R.SuspendedAgree m fs holes f callers) : R.SuspendedAgree m gs holes f callers := by
  induction callers generalizing f holes with
  | nil => trivial
  | cons g rest ih =>
    simp only [Realized.SuspendedAgree] at h ⊢
    refine ⟨?_, h.2.1, ih _ _ h.2.2⟩
    unfold Realized.FrameAgreesAt
    rw [ht]
    exact h.1

/-- Agreement just after the creation's writes still uses the point and
valuation before the step. Carry it along the edge and transport both parts
of the stack to the reached machine. -/
theorem finish {R : Realized C P Ty} {m m' : Machine P} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {store : Store} {es : List RowEvent}
    {w : Owned → List ObjId} {x : Owned} {d : Place} {n : P}
    {fn j k : Nat} {b : Body Ty} {node : Node Ty} {out : AState Ty}
    (fromStep : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (res : R.result m st f = .ok store es (.create .shared w x d n))
    (hj : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (hk : R.nodeOf n = some (fn, k))
    (he : k ∈ node.succ ∨ node.back = some k) (ho : R.outAt fn j = some out)
    (top : frameAgrees R.tc (R.val m f) m'.store m'.trace (R.rootTy st.frames) b f.act [] [] out = true)
    (rest : (R.valuedAt m).SuspendedAgree m' st.frames [] f callers) : R.AllAgree m' := by
  obtain ⟨_, record, here, only⟩ := create_after fromStep hp hm hfr res
  obtain ⟨reached, agree, hs, step⟩ := fromStep
  obtain ⟨real, _, reach, _⟩ := reached
  refine ⟨record.trans agree.1, ?_⟩
  intro ended t y hy
  have eq := only t y hy
  subst y
  let g := { f with point := n }
  let z := { st with steps := st.steps + 1, frames := g :: callers }
  have run : RunningFrame R.code R.env m' s z g :=
    ⟨reach.tail step, ended, here, hp, hm, callers, rfl⟩
  obtain ⟨fn', k', b', a', _, point, body, input, _⟩ := stateAt_running real run
  have eqp : (fn, k) = (fn', k') := Option.some.inj (hk.symm.trans point)
  obtain ⟨ef, ek⟩ := Prod.mk.inj eqp
  subst fn'
  subst k'
  have eqb := Option.some.inj (hb.symm.trans body)
  subst b'
  have next := edgeKeepsAgreement C P Ty R fn j k b node out a' _ _ _ _ _ [] []
    real.1 real.2.1 hb hn he ho input top
  have types : R.rootTy (g :: callers) = R.rootTy st.frames := by
    rw [hfr]
    exact stackRootTy_point hj hk
  change R.StackAgrees m' (pendingPlaces st.pending) (g :: callers)
  rw [hp]
  change R.FrameAgreesAt m' (g :: callers) g [] [] ∧ R.SuspendedAgree m' (g :: callers) [] g callers
  constructor
  · apply frameAgreesAt_of_valued (R := R) (f' := g) (rest := callers)
      real reach step hs hfr here rfl rfl hk hb input
    rw [types]
    exact next
  · apply (suspendedAgree_after (R := R) (f' := g) real reach step hs hfr here rfl
      (g :: callers) []).mp
    have above := (suspendedAgree_point (R := R.valuedAt m) (m := m') (frames := st.frames)
      hj hk [] callers).mpr rest
    exact stack_types (R := R.valuedAt m) (fs := st.frames) types [] g callers above

/-- Combine the two stack obligations. Only the active frame needs a
proof about how the last share event changed the analysis's output. -/
theorem assemble (row : RowEventsAgree) (suspended : SuspendedFramesAgree)
    (waiting : CreateKeepsSuspended)
    (running : ∀ (R : Realized C P Ty) (m m' : Machine P) (s : StrandId) (st : Strand P)
      (f : Frame P) (callers : List (Frame P)) (store : Store) (es : List RowEvent)
      (w : Owned → List ObjId) (x : Owned) (n : P) (fn j : Nat) (b : Body Ty) (node : Node Ty)
      (input out : AState Ty) (name : String) (src : Src Ty) (ty : Ty),
      R.StepFrom m s st m' → RunningFrame R.code R.env m s st f → st.frames = f :: callers →
      R.result m st f = .ok store es (.create .shared w x (Place.binding f.act name) n) →
      R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b → b.nodes[j]? = some node →
      nodeFormed (ctxAt R.tc (R.pr fn) b j) input node.evs = true →
      node.evs.getLast? = some (.share name src ty) →
      R.stateAt fn j = some input → R.outAt fn j = some out →
      frameAgrees R.tc (R.val m f) store (m.afterRow s store es).trace (R.rootTy st.frames) b f.act
        [Place.binding f.act name] [] out = true →
      frameAgrees R.tc (R.val m f) m'.store m'.trace (R.rootTy st.frames) b f.act [] [] out = true)
    (R : Realized C P Ty) (m m' : Machine P) (s : StrandId) (st : Strand P)
    (f : Frame P) (callers : List (Frame P)) (store : Store) (es : List RowEvent)
    (w : Owned → List ObjId) (x : Owned) (d : Place) (n : P)
    (hf : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (res : R.result m st f = .ok store es (.create .shared w x d n)) :
    R.AllAgree m' := by
  have real := hf.1.1
  obtain ⟨_, _, hss⟩ := stepBy_next hf.2.2.2
  have hend := (stepStrand_next_shape hss).1
  have run : RunningFrame R.code R.env m s st f :=
    ⟨hf.1.2.2.1, hend, hf.2.2.1, hp, hm, callers, hfr⟩
  have stack := hf.2.1.2 hend s st hf.2.2.1
  have before : R.FrameAgreesAt m st.frames f [] [] ∧ R.SuspendedAgree m st.frames [] f callers := by
    rw [hfr, hp] at stack
    rw [hfr]
    exact stack
  obtain ⟨fn, j, point, rz⟩ := realizes_at real run
  unfold Realized.result at res
  rw [res] at rz
  obtain ⟨c, input, node, hnode, acts, _⟩ := stepRealizes_ok rz
  obtain ⟨b, hb, hi, hn, rfl⟩ := nodeAt?_some hnode
  have form := formed_at real.2.1 hb hi hn
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨⟨name, src, ty, last, hd⟩, k, next, edge⟩ := next_of_create hn acts.2
  subst d
  have state := Realized.stateAt_of (R := R) hb hi
  obtain ⟨extra, pass⟩ := Joins.final_pass real.1 real.2.1 hb
  have hj := (List.getElem?_eq_some_iff.mp hn).1
  have out := Realized.outAt_of (R := R) hb (pass.atNode hj).after
  have rest := suspended C P Ty R m s st f callers store es _ hf.1 run hfr before.1 before.2 res
  have kept := waiting C P Ty R m m' s st f callers store es w x _ n hf hp hm hfr res rest
  obtain ⟨fn', j', b', a', p', bdy, inp, hag⟩ := before.1
  obtain ⟨ef, ej⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans p'))
  subst fn'
  subst j'
  have eb := Option.some.inj (hb.symm.trans bdy)
  have ei := Option.some.inj (state.symm.trans inp)
  subst b'
  subst a'
  have after := row C P Ty R m s st f fn j b node input _ store es _ hf.1 run point hb hn
    (ordinary form last) state out hag res
  exact finish hf hp hm hfr res point hb hn next edge out
    (running R m m' s st f callers store es w x n fn j b node input _ name src ty
      hf run hfr res point hb hn form last state out after) kept

end Creation
end Kernel
