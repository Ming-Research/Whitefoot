import Whitefoot.OwnProofs.ReleaseWork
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

theorem get_old (t : History) (e : Event) {i : Nat} (hi : i < t.size) :
    (t.push e)[i]? = t[i]? := by
  rw [← Array.getElem?_toList, Array.toList_push, List.getElem?_append_left (by simpa using hi),
    Array.getElem?_toList]

private theorem get_new (t : History) (e : Event) : (t.push e)[t.size]? = some e := by
  simp

theorem last_push (t : History) (e : Event) (r : Root) :
    lastBind (t.push e) r =
      match e.kind with
      | .refBind q ts b => if q == r then some (t.size, ts, b) else lastBind t r
      | _ => lastBind t r := by
  let read := fun (u : History) (acc : Option (Nat × List Place × RefSupport)) (i : Nat) =>
    match (u[i]? : Option Event) with
    | some x =>
      match x.kind with
      | .refBind q ts b => if q == r then some (i, ts, b) else acc
      | _ => acc
    | none => acc
  have he : (List.range t.size).foldl (read (t.push e)) none =
      (List.range t.size).foldl (read t) none := by
    apply fold_eq
    intro i hi acc
    simp only [read, get_old t e (List.mem_range.mp hi)]
  unfold lastBind
  change (List.range (t.push e).size).foldl (read (t.push e)) none = _
  rw [Array.size_push, List.range_succ, List.foldl_append, he, List.foldl_cons, List.foldl_nil]
  simp only [read, get_new]
  cases e with
  | mk s k a _ => cases k <;> rfl

/-- A new event that neither binds nor invalidates the reference keeps
validity. The index recorded for the binding is unchanged. -/
theorem valid_push {t : History} {r : Root} {i : Nat} {ts : List Place} {base : RefSupport}
    (hb : lastBind t r = some (i, ts, base)) (hv : refValid t r = true) (e : Event)
    (same : lastBind (t.push e) r = lastBind t r)
    (ok : ∀ ev, invEvOf (fun _ => none) e = some ev →
      ts.any (invalidates machineRel ev) = false ∧ base.endedBy ev = false ∧
        (match ev with | .scopeEnd rs => rs.contains r | _ => false) = false) :
    refValid (t.push e) r = true := by
  simp only [refValid, refValidWith, same, hb, List.all_eq_true, List.mem_filter,
    List.mem_range, Array.size_push] at hv ⊢
  intro k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk.1) with lt | eq
  · rw [get_old t e lt]
    exact hv k ⟨lt, hk.2⟩
  · subst k
    simp only [get_new]
    cases h : invEvOf (fun _ => none) e with
    | none => rfl
    | some ev =>
      obtain ⟨h₁, h₂, h₃⟩ := ok ev h
      cases ev <;> simp_all only [Bool.not_false, Bool.and_true]

/-- The same strand and origin label all events of one emission. -/
def appendEvents (t : History) (s a : StrandId) (ks : List EvKind) : History :=
  t ++ (ks.map fun k => (⟨s, k, a, false⟩ : Event)).toArray

@[simp] theorem append_nil (t : History) (s a : StrandId) : appendEvents t s a [] = t := by
  simp [appendEvents]

theorem append_cons (t : History) (s a : StrandId) (k : EvKind) (ks : List EvKind) :
    appendEvents t s a (k :: ks) = appendEvents (t.push ⟨s, k, a, false⟩) s a ks := by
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
    Away o ts x.base ∧ ∃ i, lastBind t r = some (i, ts, x.support)

theorem Tracked.at_place (h : Tracked o u t) {q : Place} {x : Held}
    (hx : u.get? q = some x) : Avoids o x := by
  intro ts ht
  rcases q with ⟨r, _ | ⟨j, js⟩⟩
  · exact (h.refs r x ts hx ht).1
  · cases e : u.root? r with
    | none => simp [Store.get?, e] at hx
    | some w =>
      cases w <;> simp [Store.get?, e] at hx
      obtain ⟨_, _, rfl⟩ := hx
      cases ht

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
    Tracked o (u.setRoot r (some x)) (t.push ⟨s, .refBind r ts x.support, a, false⟩) := by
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
    | .refBind _ ts b => Away o ts b.base
    | .access acc w => acc.claim = true → w.bind Held.targets = none

theorem admitted_ne {p : Access} (h : p.defined u [] = true) : p.place.root ≠ .state o := by
  intro e
  simp [Access.defined, Access.admitted, e] at h

theorem Tracked.write (h : Tracked o u t) {p : Place} {x : Held} {acc : Access}
    (hne : p.root ≠ .state o) (hp : u.put p (some x) = some v)
    (hr : Records o (RowEvent.ofWrite acc p x)) :
    Tracked o v (appendEvents t s a ((RowEvent.ofWrite acc p x).map RowEvent.toEvKind)) := by
  have ha := h.push (⟨s, .access acc, a, false⟩ : Event) (by simp)
  cases hx : x.targets with
  | none =>
    have hv := ha.put hne (w := some x) (by rintro _ ⟨⟩; exact hx) hp
    cases he : p.path <;> simpa [RowEvent.ofWrite, he, hx, RowEvent.toEvKind, append_cons] using hv
  | some ts =>
    rcases p with ⟨r, _ | ⟨j, js⟩⟩
    · rw [Store.put_root] at hp
      cases hp
      have hb : Away o ts x.base := hr (.refBind r ts x.support) (by simp [RowEvent.ofWrite, hx])
      simp only [RowEvent.ofWrite, hx, List.map_cons, List.map_nil, RowEvent.toEvKind, append_cons,
        append_nil]
      exact ha.bind hne hx hb
    · cases x <;> simp [Held.targets] at hx
      all_goals
        cases hu : u.root? r with
        | none => simp [Store.put, hu] at hp
        | some y => cases y <;> simp [Store.put, hu] at hp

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
  exact h.restrict (fun _ _ hx => Store.root?_of_dropActivation hx)

/-! ## From the row to the next node -/

variable {C Ty : Type} [Code C P] [DecidableEq Ty]

theorem next_of_create {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty}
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
      simp [hp] at hx
      exact ⟨k, by simp [hx.1], hx.2⟩

theorem formed_at {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool} {prog : OwnProgram Ty}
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
    have alone : node.evs.any Ev.standsAlone = true := by
      obtain ⟨e, hm, hi⟩ := List.any_eq_true.mp he
      exact List.any_eq_true.mpr ⟨e, hm, by cases e <;> first | rfl | cases hi⟩
    have h := hf.1.1.2
    simp [alone] at h
    obtain ⟨e, eq⟩ := List.length_eq_one_iff.mp h
    simp [eq] at hl
    subst e
    simp [eq, Ev.isTransfer] at he

omit [Code C P] in
theorem stack_types {R : Realized C P Ty} {m : Machine P} {fs gs : List (Frame P)}
    (ht : R.rootTy gs = R.rootTy fs) (holes : List Place) (f : Frame P) (callers : List (Frame P))
    (h : R.SuspendedAgree m fs holes f callers) : R.SuspendedAgree m gs holes f callers := by
  induction callers generalizing f holes with
  | nil => trivial
  | cons g rest ih =>
    simp only [Realized.SuspendedAgree] at h ⊢
    refine ⟨?_, h.2.1, h.2.2.1, ih _ _ h.2.2.2⟩
    unfold Realized.FrameAgreesAt
    rw [ht]
    exact h.1

/-- Agreement just after the creation's writes still uses the point and
valuation before the step. Carry it along the edge and transport both parts
of the stack to the reached machine. -/
theorem finish {R : Realized C P Ty} {m m' : Machine P} {st : Strand P} (hseq : R.prog.sequential = true)
    {f : Frame P} {callers : List (Frame P)} {store : Store} {es : List RowEvent}
    {w : Owned → List ObjId} {x : Owned} {d : Place} {n : P}
    {fn j k : Nat} {b : Body Ty} {node : Node Ty} {out : AState Ty}
    (fromStep : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (res : R.result m st f = .ok store es (.create .shared w x d n))
    (hj : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (hk : R.nodeOf n = some (fn, k))
    (he : k ∈ node.succ ∨ node.back = some k) (ho : R.outAt fn j = some out)
    (top : frameAgrees R.tc (R.val m f) m'.store m'.trace (R.rootTy st.frames m'.store) b f.act [] [] out = true)
    (rest : (R.valuedAt m).SuspendedAgree m' st.frames [] f callers) : R.AllAgree m' := by
  obtain ⟨_, record, here, only⟩ := create_after hseq fromStep hp hm hfr res
  obtain ⟨reached, agree, hs, step, _⟩ := fromStep
  obtain ⟨real, _, reach, _⟩ := reached
  refine ⟨record.trans agree.1, ?_⟩
  intro ended t y hy
  have eq := only t y hy
  subst y
  let g := { f with point := n }
  let z := { st with steps := st.steps + 1, frames := g :: callers }
  have run : RunningFrame R.code R.env m' s z g :=
    ⟨reach.tail (s := .strand s) step, ended, here, hp, hm, callers, rfl⟩
  obtain ⟨fn', k', b', a', _, point, body, input, _⟩ := stateAt_running real run
  have eqp : (fn, k) = (fn', k') := Option.some.inj (hk.symm.trans point)
  obtain ⟨ef, ek⟩ := Prod.mk.inj eqp
  subst fn'
  subst k'
  have eqb := Option.some.inj (hb.symm.trans body)
  subst b'
  have carried : CapturesCarried R.tc (reboundAt b k) a' (R.val m f) (R.val m' g) m'.store f.act :=
    ((capturesKept_of_realizes real m m' s s s st z f g reach step hs (by rw [hfr]; exact List.mem_cons_self)
      here rfl).1 callers rfl fn k b a' hk hb (Realized.ins_of_stateAt hb input)).1
  have next := edgeKeepsAgreement C P Ty R fn j k b node out a' _ _ _ _ _ _ [] []
    real.1 real.2.1 hb hn he ho input carried top
  have types : R.rootTy (g :: callers) = R.rootTy st.frames := by
    rw [hfr]
    exact stackRootTy_point hj hk
  change R.StackAgrees m' (pendingPlaces st.pending) (g :: callers)
  rw [hp]
  change R.FrameAgreesAt m' (g :: callers) g [] [] ∧ R.SuspendedAgree m' (g :: callers) [] g callers
  constructor
  · refine ⟨fn, k, b, a', hk, hb, input, ?_⟩
    rw [types]
    exact next
  · apply (suspendedAgree_after (R := R) (f' := g) real reach step hs hfr here rfl
      (g :: callers) []).mp
    have above := (suspendedAgree_point (R := R.valuedAt m) (m := m') (frames := st.frames)
      hj hk [] callers).mpr rest
    exact stack_types (R := R.valuedAt m) (fs := st.frames) types [] g callers above

/-! ## Reachability

A realized strand never enters an atomic statement and never executes a
close. Consequently its rows cannot write an object state and a pending
end of life has no destination to which to move that state.
-/

def NoReceiver : Pending → Prop
  | .release .. | .drop .. => True
  | .endOfLife _ r => r = none

def Jobs (ps : List Pending) : Prop := ∀ p ∈ ps, NoReceiver p

theorem Jobs.append {ps qs : List Pending} (h : Jobs ps) (g : Jobs qs) : Jobs (ps ++ qs) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (h p) (g p)

def Absent (o : ObjId) (m : Machine P) : Prop := ∀ ob, (o, ob) ∉ m.objects

structure Safe (m : Machine P) : Prop where
  record : m.record = true
  strands : ∀ st ∈ m.strands, st.writes = [] ∧ Jobs st.pending
  tracked : ∀ o, Absent o m → Tracked o m.store m.trace

variable {m m' : Machine P} {ps : List Pending}

theorem Safe.install (h : Safe m) {st : Strand P} (hw : st.writes = []) (hp : Jobs st.pending) :
    Safe (m.setStrand st) := by
  refine ⟨h.record, ?_, h.tracked⟩
  intro y hy
  obtain ⟨x, hx, eq⟩ := List.mem_map.mp hy
  change (if x.id == st.id then st else x) = y at eq
  split at eq <;> subst y
  · exact ⟨hw, hp⟩
  · exact h.strands x hx

theorem Safe.counts (h : Safe m) (origin : StrandId) (c : Counts) : Safe (m.setCounts origin c) :=
  ⟨h.record, h.strands, h.tracked⟩

theorem Safe.emit (h : Safe m) (s : StrandId) (ks : List EvKind)
    (hq : ∀ k ∈ ks, ∀ r ts b, k ≠ .refBind r ts b) : Safe (m.emit s ks) := by
  simp only [Machine.emit, h.record, ↓reduceIte]
  exact ⟨rfl, h.strands, fun o ho => (h.tracked o ho).quiet _ hq⟩

theorem absent_set {q : ObjId} {v : Obj} (ho : Absent o (m.setObj q v)) : Absent o m := by
  intro ob hx
  by_cases e : o = q
  · apply ho v
    exact List.mem_map.mpr ⟨(o, ob), hx, by simp [e]⟩
  · apply ho ob
    exact List.mem_map.mpr ⟨(o, ob), hx, by simp [e]⟩

theorem Safe.replace (h : Safe m) (q : ObjId) (v : Obj) : Safe (m.setObj q v) :=
  ⟨h.record, h.strands, fun o ho => h.tracked o (absent_set ho)⟩

theorem Safe.claims (h : Safe m) (as : List Access) : Safe (m.noteClaims as) ∧
    ∀ o, Absent o (m.noteClaims as) → Absent o m := by
  induction as generalizing m with
  | nil => exact ⟨h, fun _ x => x⟩
  | cons a as ih =>
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons]
    split <;> (try split) <;> try exact ih h
    suffices aux : ∀ q v, Safe ((m.setObj q v).noteClaims as) ∧
        ∀ o, Absent o ((m.setObj q v).noteClaims as) → Absent o m from aux _ _
    intro q v
    obtain ⟨h₁, h₂⟩ := ih (h.replace q v)
    exact ⟨h₁, fun o ho => absent_set (h₂ o ho)⟩

theorem Safe.write (h : Safe m) {d : Place} {x : Owned}
    (he : lifecycleWrite m s [] d (.owned x) = .ok m') : Safe m' := by
  simp only [lifecycleWrite] at he
  split at he
  · rename_i u hd hp
    cases he
    have hs : Safe { m with store := u } :=
      ⟨h.record, h.strands, fun o ho =>
        (h.tracked o ho).put (admitted_ne hd) (w := some (.owned x)) (by rintro _ ⟨⟩; rfl) hp⟩
    apply hs.emit
    cases d with
    | mk r path => cases path <;> simp [EvKind.ofWrite, RowEvent.ofWrite, Held.targets, RowEvent.toEvKind]
  · cases he

/-- A return writes owned values in order. Each write preserves the
tracking of references to objects that have yet to be created. -/
theorem Safe.writeResults (h : Safe m) (ds : List Place) (vs : List Owned)
    (he : writePairs m s [] (ds.zip (vs.map Held.owned)) = .ok m') : Safe m' := by
  induction vs generalizing m ds with
  | nil => cases ds <;> cases he <;> exact h
  | cons v vs ih =>
    cases ds with
    | nil => cases he; exact h
    | cons d ds =>
      change writePairs m s [] ((d, .owned v) :: ds.zip (vs.map Held.owned)) = .ok m' at he
      cases hw : lifecycleWrite m s [] d (.owned v) with
      | error _ => simp [writePairs, hw] at he
      | ok z =>
        simp only [writePairs, hw] at he
        exact ih (m := z) (ds := ds) (h.write hw) he

theorem Safe.create (h : Safe m) {q : ObjId} {walk : Owned → List ObjId} {x : Owned} {d : Place}
    (he : Kernel.create m s [] q .shared walk x d = .ok m') : Safe m' := by
  unfold Kernel.create at he
  refine Safe.write ?_ he
  refine Safe.emit ?_ _ _ (by simp)
  refine ⟨h.record, h.strands, ?_⟩
  intro o ho
  have old : Absent o m := fun ob hm => ho ob (List.mem_append_left _ hm)
  have ne : Root.state q ≠ .state o := by
    intro eq
    cases eq
    exact ho _ (List.mem_append_right _ List.mem_cons_self)
  exact (h.tracked o old).set (w := some (.owned x)) ne (by rintro _ ⟨⟩; rfl)

theorem Safe.end_one (h : Safe m) {q : ObjId}
    (he : endHandle m s q none = .ok (m', ps)) : Safe m' ∧ Jobs ps := by
  simp only [endHandle, ite_self] at he
  split at he
  · cases he
  · split at he
    · cases he
    · split at he <;> cases he
      all_goals
        refine ⟨(h.replace _ _).emit _ _ (by simp), ?_⟩
        simp [Jobs, NoReceiver]

theorem Safe.end_many (h : Safe m) {os : List ObjId}
    (he : endHandles m s os = .ok (m', ps)) : Safe m' ∧ Jobs ps := by
  induction os generalizing m ps with
  | nil =>
    simp only [endHandles] at he
    cases he
    exact ⟨h, by simp [Jobs]⟩
  | cons q qs ih =>
    simp only [endHandles] at he
    split at he
    · cases he
    · rename_i y ys hy
      obtain ⟨hs, hp⟩ := h.end_one hy
      split at he
      · cases he
      · rename_i z zs hz
        cases he
        obtain ⟨hs', hp'⟩ := ih hs hz
        exact ⟨hs', hp.append hp'⟩

theorem Safe.release (h : Safe m) {q : Place} {w : Owned → List ObjId}
    (he : Kernel.release w m s q = .ok (m', ps)) : Safe m' ∧ Jobs ps := by
  simp only [Kernel.release] at he
  split at he
  · rename_i x u _ hp
    have hu : Safe { m with store := u } :=
      ⟨h.record, h.strands, fun o ho => (h.tracked o ho).remove hp⟩
    have ha := hu.emit s [.access {kind := .consume, place := q}] (by simp)
    repeat' split at he
    all_goals first
      | (cases he; exact ⟨ha, by simp [Jobs]⟩)
      | exact (ha.emit _ _ (by simp)).end_many he
      | exact ha.end_many he
  · cases he

theorem Safe.life (h : Safe m) {q : ObjId}
    (he : endOfLife m s q none = .ok (m', ps)) : Safe m' ∧ Jobs ps := by
  simp only [endOfLife] at he
  repeat' split at he
  all_goals first
    | (cases he; done)
    | (cases he; exact ⟨(h.replace _ _).emit _ _ (by simp), by simp [Jobs, NoReceiver]⟩)

theorem Safe.drop (h : Safe m) (s : StrandId) (act : ActId) :
    Safe ((m.emit s (activationEnd m act)).dropActivation act) := by
  have hs := h.emit s (activationEnd m act) (by
    intro k hk
    obtain ⟨_, rfl⟩ := activationEnd_scope hk
    simp)
  exact ⟨hs.record, hs.strands, fun o ho => (hs.tracked o ho).drop act⟩

theorem Safe.pending (h : Safe m) {st : Strand P} {p : Pending} {eff : List Effect}
    (hw : st.writes = []) (hj : Jobs (p :: st.pending))
    (he : pendingStep m st p = .next m' eff) : Safe m' := by
  have tail : Jobs st.pending := fun x hx => hj x (List.mem_cons_of_mem _ hx)
  cases p with
  | drop act =>
    simp only [pendingStep] at he
    split at he
    · cases he
    · cases he
      exact (h.drop st.id act).install hw tail
  | release q w =>
    cases er : Kernel.release w m st.id q with
    | error err => simp [pendingStep, er] at he
    | ok res =>
      obtain ⟨z, pend⟩ := res
      simp only [pendingStep, er] at he
      cases he
      obtain ⟨hz, hp⟩ := h.release er
      exact hz.install (st := {st with pending := pend ++ st.pending}) hw (hp.append tail)
  | endOfLife q r =>
    have ex : r = none := hj _ List.mem_cons_self
    subst r
    cases er : endOfLife m st.id q none with
    | error err => simp [pendingStep, er] at he
    | ok res =>
      obtain ⟨z, pend⟩ := res
      simp only [pendingStep, er] at he
      cases he
      obtain ⟨hz, hp⟩ := h.life er
      exact hz.install (st := {st with pending := pend ++ st.pending}) hw (hp.append tail)

def Passes (o : ObjId) : Control P → Prop
  | .call _ args .. => ∀ x ∈ args, Avoids o x.2
  | _ => True

/-- Track the row's records from its input and its call arguments from
the store after those records have been made. -/
def OriginsAt (R : Realized C P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P) (store : Store)
    (es : List RowEvent) (ctl : Control P),
    RunningFrame R.code R.env m s st f → R.result m st f = .ok store es ctl →
    ∀ o, Tracked o m.store m.trace → Records o es ∧ Passes o ctl

def Origins (R : Realized C P Ty) : Prop := ∀ m, OriginsAt R m

theorem Safe.call (h : Safe m) (s : StrandId) (act : ActId) (args : List (String × Held))
    (ha : ∀ o, Absent o m → ∀ x ∈ args, Avoids o x.2) :
    Safe (({m with store := bindArgs m.store act args} : Machine P).emit s (bindEvents act args)) := by
  simp only [Machine.emit, h.record, ↓reduceIte]
  exact ⟨rfl, h.strands, fun o ho => (h.tracked o ho).bindArgs act args (ha o ho)⟩

theorem Safe.control (h : Safe m) {st : Strand P} {env : Env} {f : Frame P} {fs : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (hw : st.writes = []) (hp : st.pending = []) (hr : ctl.realizable = true)
    (ha : ∀ o, Absent o m → Passes o ctl)
    (he : applyControl env m st f fs ctl accs eff = .next m' e) : Safe m' := by
  have hj : Jobs st.pending := by simp [hp, Jobs]
  cases ctl
  case goto n =>
    simp only [applyControl] at he
    cases he
    exact h.install hw hj
  case scopeExit ends rel n =>
    simp only [applyControl, hp, List.nil_append] at he
    split at he
    · cases he
      apply Safe.install
      · split
        · exact h
        · exact h.emit _ _ (by simp)
      · exact hw
      · intro p hp
        obtain ⟨⟨q, w⟩, _, rfl⟩ := List.mem_map.mp hp
        trivial
    · cases he
  case call entry args dest resume =>
    simp only [applyControl] at he
    cases he
    exact ((h.call _ _ args ha).counts _ _).install hw hj
  case create k walk x d n =>
    cases k <;> try cases hr
    simp only [applyControl, hw] at he
    split at he
    · rename_i z hz
      cases he
      exact ((h.create hz).counts _ _).install hw hj
    · cases he
  case ret result =>
    have hd := h.drop st.id f.act
    have ended : Safe (({m with ended := some (.owned (result.head?.getD .unit))} : Machine P).emit st.id
        [.ended]) := by
      refine Safe.emit ?_ _ _ (by simp)
      exact ⟨h.record, h.strands, h.tracked⟩
    cases fs with
    | nil =>
      simp only [applyControl, hw] at he
      repeat' split at he
      all_goals first
        | (cases he; done)
        | (cases he; exact ended)
        | (rename_i write; have saved := h.write write; cases he
           exact saved.install hw (by simp [Jobs, NoReceiver]))
        | (cases he; exact h.install hw hj)
        | (cases he
           rcases Machine.lastReturn_cases m st.id f.act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
           · exact h.install hw hj
           · exact hd.install hw hj)
    | cons g rest =>
      have pairs : (if !f.dests.isEmpty then (f.dests.map st.reached).zip (result.map Held.owned)
                    else []) = (f.dests.map st.reached).zip (result.map Held.owned) := by
        cases f.dests <;> rfl
      simp only [applyControl, hw, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, pairs] at he
      repeat' split at he
      all_goals first
        | (cases he; done)
        | (rename_i z hz
           cases he
           exact (hd.writeResults (f.dests.map st.reached) result hz).install hw hj)
  all_goals cases hr

omit [DecidableEq Ty] in
theorem Safe.row (h : Safe m) {R : Realized C P Ty} {st : Strand P} {f : Frame P}
    {store : Store} {es : List RowEvent} {ctl : Control P} (origins : OriginsAt R m)
    (hr : RunningFrame R.code R.env m s st f) (hw : st.writes = [])
    (run : R.result m st f = .ok store es ctl) :
    Safe (m.afterRow st.id store es) ∧ ∀ o, Absent o (m.afterRow st.id store es) → Passes o ctl := by
  let m₁ := ({m with store} : Machine P).emit st.id (es.map RowEvent.toEvKind)
  have hs : Safe m₁ := by
    simp only [m₁, Machine.emit, h.record, ↓reduceIte]
    refine ⟨rfl, h.strands, ?_⟩
    intro o ho
    have ht := h.tracked o ho
    exact ht.row hw run (origins _ _ _ _ _ _ hr run o ht).1
  obtain ⟨hc, keep⟩ := hs.claims (RowEvent.accesses es)
  refine ⟨hc, ?_⟩
  intro o ho
  have h₁ := keep o ho
  have h₀ : Absent o m := by
    simpa only [m₁, Machine.emit, h.record, ↓reduceIte, Absent] using h₁
  exact (origins _ _ _ _ _ _ hr run o (h.tracked o h₀)).2

theorem safe_reached {R : Realized C P Ty} (hseq : R.prog.sequential = true)
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog
    R.nodeOf R.val) (origins : ∀ x, Safe x → OriginsAt R x)
    (reach : Reaches R.code R.env (Machine.start R.code) m) :
    Safe m := by
  refine reaches_invariant Safe ?_ ?_ reach
  · refine ⟨rfl, ?_, ?_⟩
    · simp [Machine.start, Strand.writes, Strand.reach, StrandReach.writeHolding, Jobs]
    · intro o _
      refine ⟨Machine.start_root?_state _ _ o, ?_⟩
      intro r x ts hx ht
      obtain ⟨_, w, _, _, rfl⟩ := Machine.start_root?_some hx
      simp [Held.targets] at ht
  intro x y src path h step
  cases src
  case host =>
    obtain ⟨_, one, mode, _⟩ := reached_shape hseq real path
    exact (RunShape.no_production one mode step).elim
  case terminate =>
    simp only [stepAt] at step
    split at step
    · cases ht : R.env.inputs.termination with
      | none => simp [terminateStep, ht] at step
      | some ks =>
        obtain ⟨k, status⟩ := ks
        simp only [terminateStep, ht, h.record, ↓reduceIte] at step
        split at step
        · obtain rfl := Option.some.inj step
          exact ⟨rfl, h.strands, fun o ho =>
            (h.tracked o ho).push ⟨[], .hostTermination status, [], true⟩ (by simp)⟩
        · cases step
    · cases step
  rename_i s
  change stepBy R.code R.env x s = some y at step
  obtain ⟨z, eff, hs⟩ := stepBy_next step
  have eq : y = commit z eff := by
    unfold stepBy at step
    simp only [hs] at step
    split at step
    · exact (Option.some.inj step).symm
    · cases step
  subst y
  suffices hz : Safe z from ⟨hz.record, hz.strands, hz.tracked⟩
  obtain ⟨hend, ⟨st, hst, comp⟩, exh⟩ := stepStrand_next_shape hs
  obtain ⟨hw, hj⟩ := h.strands st (List.mem_of_find?_eq_some hst)
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hst comp exh hp] at hs
    rw [hp] at hj
    exact h.pending (st := {st with steps := st.steps + 1, pending := rest}) hw hj hs
  | nil =>
    obtain ⟨st', one, mode, _⟩ := reached_shape hseq real path
    have eq := RunShape.strand_eq one hst
    subst st'
    rw [stepStrand_row hend hst comp exh hp mode] at hs
    have sr : ({st with steps := st.steps + 1} : Strand P).reach = st.reach := rfl
    unfold rowStep at hs
    rw [sr] at hs
    cases hf : st.frames with
    | nil => simp [hf] at hs
    | cons f fs =>
      have hr : RunningFrame R.code R.env x s st f := ⟨path, hend, hst, hp, mode, fs, hf⟩
      obtain ⟨fn, j, _, rz⟩ := realizes_at real hr
      cases run : execRow st.reach (Code.rowAt R.code f.point f.act) x.store [] with
      | stuck why => simp [hf, run] at hs
      | ok store es ctl =>
        rw [run] at rz
        simp only [hf, run] at hs
        obtain ⟨after, passed⟩ := h.row (R := R) (origins x h) hr hw run
        exact after.control (st := {st with steps := st.steps + 1, frames := f :: fs})
          hw hp (stepRealizes_realizable hseq rz) passed hs

/-- The table bound is needed only at the pre-step machine. The row
changes the store and appends its records before the object is installed. -/
theorem at_creation (wf : ReachableWellFormed) {R : Realized C P Ty} (hseq : R.prog.sequential = true)
    (origins : Origins R)
    {st : Strand P} {f : Frame P} {store : Store} {es : List RowEvent} {ctl : Control P}
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (run : RunningFrame R.code R.env m s st f) (res : R.result m st f = .ok store es ctl) :
    Tracked (f.origin, (m.counts f.origin).creations) store (m.afterRow s store es).trace := by
  have h := safe_reached (R := R) hseq real (fun x _ => origins x) run.1
  have hw := (h.strands st (List.mem_of_find?_eq_some run.2.2.1)).1
  let o : ObjId := (f.origin, (m.counts f.origin).creations)
  have absent : Absent o m := fun ob hmem =>
    (Nat.lt_irrefl _) ((wf C P R.code R.env m run.1).2.2.2.2.1 o ob hmem)
  have ht := h.tracked o absent
  have after := ht.row (s := s) (a := m.originOf s) hw res (origins _ _ _ _ _ _ _ run res o ht).1
  have claims : ∀ (xs : List Access) (p : Machine P), (p.noteClaims xs).trace = p.trace := by
    intro xs
    induction xs with
    | nil => intro p; rfl
    | cons x xs ih =>
      intro p
      unfold Machine.noteClaims at ih ⊢
      rw [List.foldl_cons, ih]
      split <;> (try split) <;> rfl
  simp only [Machine.afterRow, claims, Machine.emit, h.record, ↓reduceIte]
  exact after

/-! ## Roots of references formed or passed by a realized row -/

open Joins

variable {tc : TypeCells Ty} {val : Valuation} {act : ActId} {b : Body Ty} {prog : OwnProgram Ty}
  {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {node : Node Ty} {c : Ctx Ty}
  {input : AState Ty} {ts : List Place} {base : Option Place}

def OffState (r : SRoot) : Prop := ∀ x, r ≠ .state x

theorem typed_event (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b) :
    ∀ nd ∈ b.nodes, ∀ e ∈ nd.evs, evTyped tc prog fn b e = true :=
  fun _ hn _ he => (callsTyped_at ht hb hn he).1

omit [DecidableEq Ty] in
theorem typed_root {p : RPlace Ty} {ty : Ty} (ht : b.placeTy tc p = some ty) : OffState p.root := by
  intro name he
  simp [Body.placeTy, he] at ht

theorem formation_roots (hseq : prog.sequential = true) (ht : callsTyped tc prog = true)
    (hb : prog[fn]? = some b) :
    ∀ nd ∈ b.nodes, ∀ e ∈ nd.evs, FormationRoot OffState e := by
  intro nd hn e he
  have h := typed_event ht hb nd hn e he
  cases e <;> try exact True.intro
  case atomicBegin =>
    exact absurd (OwnProgram.sequential_mem hseq (List.mem_of_getElem? hb) hn he) (by simp [Ev.concurrent])
  case selectRef =>
    simp only [evTyped, Bool.and_eq_true] at h
    obtain ⟨_, h⟩ := h
    split at h <;> first | contradiction | exact typed_root (b := b) (tc := tc) (by assumption)
  all_goals
    simp only [evTyped] at h
    split at h <;> first | contradiction | exact typed_root (b := b) (tc := tc) (by assumption)

/-- No reference of a body is formed at the state of an atomic statement named
by an own-mode binding: a statement's binding is reference-mode [SHARE-2]. -/
theorem formation_roots_own (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b) {name : String} {ty : Ty}
    (own : b.decl? name = some (ty, .own)) :
    ∀ nd ∈ b.nodes, ∀ e ∈ nd.evs, FormationRoot (· ≠ .state name) e := by
  intro nd hn e he
  have h := typed_event ht hb nd hn e he
  cases e <;> try exact True.intro
  case atomicBegin x g gs =>
    intro same
    cases same
    simp [evTyped, own] at h
  case selectRef =>
    simp only [evTyped, Bool.and_eq_true] at h
    obtain ⟨_, h⟩ := h
    split at h <;> first | contradiction | exact typed_root (b := b) (tc := tc) (by assumption) name
  all_goals
    simp only [evTyped] at h
    split at h <;> first | contradiction | exact typed_root (b := b) (tc := tc) (by assumption) name

theorem typed_input (hseq : prog.sequential = true) (hc : accepted tc pr prog = true)
    (hf : programFormed tc pr prog = true) (ht : callsTyped tc prog = true) (hb : prog[fn]? = some b)
    (hi : (analyzeBody tc (pr fn) b).pass.ins[j]? = some (some input)) (hj : j < b.nodes.length) :
    Joins.Good OffState input := by
  obtain ⟨_, pass⟩ := final_pass_for hc hf hb (by simp [OffState]) (formation_roots hseq ht hb)
  rw [(pass.atNode hj).before] at hi
  exact Option.some.inj (Option.some.inj hi) ▸ (pass.goodAt hj).1

/-- Restrict the roots of selected places and also the root of a range's
base. A subrange of an empty range can still retain that base. -/
def RootsAt (pred : Root → Prop) (sel : Option Sel) : Prop :=
  ∀ q, UnderBase sel q → pred q.root

variable {pred : Root → Prop} {sel : Option Sel}

theorem RootsAt.none : RootsAt pred none := by
  rintro q (⟨p, hp, _⟩ | ⟨es, he⟩)
  · exact (ov_mem_none hp).elim
  · cases he

theorem RootsAt.one {p : Place} (h : pred p.root) : RootsAt pred (some (.one p)) := by
  rintro q (⟨x, hx, hc⟩ | ⟨es, he⟩)
  · rw [(ov_covers_iff.mp hc).1, ov_mem_one.mp hx]
    exact h
  · cases he

theorem RootsAt.elems {p : Place} (hb : pred p.root) (hs : ∀ x ∈ ts, pred x.root) :
    RootsAt pred (some (.elems p ts)) := by
  rintro q (⟨x, hx, hc⟩ | ⟨es, he⟩)
  · rw [(ov_covers_iff.mp hc).1]
    exact hs x hx
  · cases he
    exact hb

theorem RootsAt.step (h : RootsAt pred sel) {step : StepR Ty} (hd : step ≠ .deref) :
    RootsAt pred (ovStep tc val u sel step) :=
  fun q hq => h q (base_step hd hq)

theorem Tracked.root {r : SRoot} (h : Tracked o u t) (hr : OffState r) :
    RootsAt (· ≠ .state o) (rootSel u act r) := by
  cases r with
  | binding | constant => exact RootsAt.one (by simp [Place.binding])
  | state name => exact (hr name rfl).elim
  | refParam x =>
    simp only [rootSel]
    split
    · rename_i p ks hp
      have ha := (h.refs _ _ [p] hp rfl).1
      exact RootsAt.one (ha.1 _ List.mem_cons_self)
    · rename_i p ps ks hp
      have ha := (h.refs _ _ ps hp rfl).1
      exact RootsAt.elems (ha.2 p rfl) ha.1
    · exact RootsAt.none

theorem Tracked.steps (h : Tracked o u t) (hs : RootsAt (· ≠ .state o) sel)
    (steps : List (StepR Ty)) :
    RootsAt (· ≠ .state o) (steps.foldl (ovStep tc val u) sel) := by
  apply fold_inv (RootsAt (· ≠ .state o)) hs
  intro z hz step _
  by_cases hd : step = .deref
  · subst step
    cases z with
    | none => exact RootsAt.none
    | some z =>
      rw [ov_step_some]
      cases z with
      | elems => exact hz
      | one p =>
        simp only [selStep]
        split
        · rename_i q ks hq
          exact RootsAt.one ((h.at_place hq [q] rfl).1 _ List.mem_cons_self)
        · rename_i q qs ks hq
          have ha := h.at_place hq qs rfl
          exact RootsAt.elems (ha.2 q rfl) ha.1
        · exact hz
  · exact hz.step hd

theorem Tracked.location (h : Tracked o u t) {l : Loc Ty} (hr : OffState l.known.root)
    (hl : locHolds tc val u act l ts base = true) : Away o ts base := by
  have he := encloses_of_selects (Bool.and_eq_true_iff.mp hl).1
  have hs : RootsAt (· ≠ .state o) (concretize tc val u act l.known) :=
    h.steps (tc := tc) (val := val) (h.root (act := act) hr) l.known.steps
  exact ⟨fun q hq => hs q (.inl (he.1 q hq)), fun q hq => hs q (he.2 q hq)⟩

omit [DecidableEq Ty] in
theorem argument_root {p : RPlace Ty} (hp : OffState p.root)
    (hg : Joins.Good OffState input) {l : Loc Ty} (hl : l ∈ resolve input p) :
    OffState l.known.root := by
  unfold resolve at hl
  split at hl
  · split at hl
    · rename_i g he
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hl
      have hr := (hg.holders.paths g (List.mem_of_find?_eq_some he) w hw).2
      cases w <;> exact hr
    · rw [List.mem_singleton.mp hl]
      exact hp
  · rw [List.mem_singleton.mp hl]
    exact hp

theorem Tracked.argument (h : Tracked o u t) {p : RPlace Ty} (hp : OffState p.root)
    (hg : Joins.Good OffState input)
    (ha : (resolve input p).any (fun l => locHolds tc val u act l ts base) = true) :
    Away o ts base := by
  obtain ⟨l, hl, hs⟩ := List.any_eq_true.mp ha
  exact h.location (argument_root hp hg hl) hs

variable {evs : List (Ev Ty)} {args : List (Arg Ty)} {rows : List RowEvent}

def ArgRoots (args : List (Arg Ty)) : Prop := ∀ p, .ref p ∈ args → OffState p.root

def PassedRoots : Ev Ty → Prop
  | .call _ as .. | .update _ _ as _ => ArgRoots as
  | _ => True

theorem typed_args {cb : Body Ty} {off : Nat} (h : argsTyped tc b cb args off = true) :
    ArgRoots args := by
  intro p hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
  cases ht : b.placeTy tc p with
  | some ty => exact typed_root ht
  | none =>
    cases hc : cb.params[i + off]? with
    | none => simp [hi, hc] at hh
    | some x =>
      obtain ⟨name, ty, mode⟩ := x
      cases mode <;> simp [hi, hc, ht] at hh

theorem passed_roots {e : Ev Ty} (h : evTyped tc prog fn b e = true) : PassedRoots e := by
  cases e <;> try exact True.intro
  case call =>
    simp only [evTyped] at h
    split at h
    · exact typed_args (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    · contradiction
  case update =>
    simp only [evTyped] at h
    split at h
    · exact typed_args (Bool.and_eq_true_iff.mp h).2
    · contradiction

def Checked (c : Ctx Ty) (evs : List (Ev Ty)) : Prop :=
  ∀ e ∈ evs, (e.referentFormed c = true ∧ FormationRoot OffState e) ∧ PassedRoots e

theorem checked_at (hseq : prog.sequential = true) (hf : programFormed tc pr prog = true)
    (ht : callsTyped tc prog = true)
    (hb : prog[fn]? = some b) (hn : b.nodes[j]? = some node) :
    Checked (ctxAt tc (pr fn) b j) node.evs := by
  intro e he
  have forms := bindings_formed hf hb (by simp [OffState]) (formation_roots hseq ht hb)
  have form := forms.2 j (List.getElem?_eq_some_iff.mp hn).1
  rw [hn] at form
  exact ⟨form e he,
    passed_roots (typed_event ht hb node (List.mem_of_getElem? hn) e he)⟩

theorem Checked.step {e : Ev Ty} (h : Checked c evs) (he : e ∈ evs) (hg : Joins.Good OffState input) :
    Joins.Good OffState (evStep c input e).1 :=
  hg.event _ _ (h e he).1

theorem Checked.rest {e : Ev Ty} (h : Checked c (e :: evs)) : Checked c evs :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem Checked.captures (h : Checked c evs) {s : CaptureState Ty}
    (hg : Joins.Good OffState s.input)
    (prior : ∀ cap ∈ s.rev, Paths OffState cap.targets) {before : Nat → Option Store} :
    ∀ cap ∈ (evs.foldl (captureEvent c val act before) s).rev, Paths OffState cap.targets := by
  induction evs generalizing s with
  | nil => exact prior
  | cons e es ih =>
    have hg' := h.step List.mem_cons_self hg
    rw [List.foldl_cons]
    refine ih h.rest (s := captureEvent c val act before s e) hg' ?_
    intro cap hb
    simp only [captureEvent, List.mem_append, List.mem_reverse] at hb
    rcases hb with here | old
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp here
      cases he : (evStep c s.input e).1.holders.find? (·.name == x) with
      | none => simp [Paths]
      | some g =>
        simpa [he] using hg'.holders.paths g (List.mem_of_find?_eq_some he)
    · exact prior cap old

theorem Checked.bound (h : Checked c evs) (hg : Joins.Good OffState input)
    {before : Nat → Option Store} {cap : RefCapture Ty}
    (hb : cap ∈ nodeCaptures c val act before input evs) : Paths OffState cap.targets := by
  exact h.captures (s := ⟨input, 0, 0, []⟩) (val := val) (act := act) (before := before)
    hg (by simp) cap (List.mem_reverse.mp hb)

/-- A resolved path can select different slots after a descriptor write.
Its steps keep the root, and a parameter root keeps its entry target. -/
theorem Tracked.formation (h : Tracked o u t) {l : Loc Ty} (hd : Joins.Resolved l)
    (hr : OffState l.known.root)
    (hl : locHolds tc val (formationStore u v act l.known.root) act l ts base = true) :
    Away o ts base := by
  have he := encloses_of_selects (Bool.and_eq_true_iff.mp hl).1
  have hs := enclose_prefix (tc := tc) (v := val) (st := formationStore u v act l.known.root)
    l.known.steps (rootSel (formationStore u v act l.known.root) act l.known.root) hd he
  have same : rootSel (formationStore u v act l.known.root) act l.known.root =
      rootSel u act l.known.root := by
    cases eq : l.known.root with
    | state x => exact (hr x eq).elim
    | refParam x => simp [formationStore, rootSel, Store.root?_setRoot_self]
    | binding | constant => rfl
  rw [same] at hs
  have roots := h.root (act := act) hr
  exact ⟨fun q hq => roots q (.inl (hs.1 q hq)), fun q hq => roots q (hs.2 q hq)⟩

theorem Checked.tail (h : Checked c evs) (hg : Joins.Good OffState input) {sa : AState Ty}
    (ht : tailCallArgs c input evs = some (sa, args)) : Joins.Good OffState sa ∧ ArgRoots args := by
  induction evs generalizing input with
  | nil => cases ht
  | cons e es ih =>
    have here := (h e List.mem_cons_self).2
    have next := ih h.rest (h.step List.mem_cons_self hg)
    cases e <;> try exact next ht
    rename_i f as ws dest tail
    cases tail
    · exact next ht
    · simp only [tailCallArgs, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨hg, here⟩

omit [DecidableEq Ty] in
theorem last_event {e : Ev Ty} (he : evs.getLast? = some e) : evs = evs.dropLast ++ [e] := by
  induction evs with
  | nil => cases he
  | cons x xs ih =>
    cases xs with
    | nil => cases he; rfl
    | cons => exact congrArg (List.cons x) (ih he)

theorem Checked.last {e : Ev Ty} (h : Checked c evs) (hg : Joins.Good OffState input)
    (he : evs.getLast? = some e) : Joins.Good OffState (stateBeforeLast c input evs) ∧ PassedRoots e := by
  have eq := last_event he
  refine ⟨?_, (h e (by rw [eq]; simp)).2⟩
  apply fold_inv (fun a => Joins.Good OffState a) hg
  intro a ha x hx
  exact h.step (by rw [eq]; exact List.mem_append_left _ hx) ha

theorem Tracked.transferBind (h : Tracked o u t) (hc : Checked c evs) (hg : Joins.Good OffState input)
    {accs : List Access} {r : Root}
    {support : RefSupport}
    (hm : transferBindMatches c val u v act input evs accs r ts support = true) : Away o ts support.base := by
  cases r <;> simp only [transferBindMatches, Bool.false_eq_true] at hm
  have hs := (Bool.and_eq_true_iff.mp hm).2
  rcases Bool.or_eq_true_iff.mp hs with tail | copied
  · split at tail
    · rename_i sa as he
      obtain ⟨g, hr⟩ := hc.tail hg he
      obtain ⟨i, _, hit⟩ := List.any_eq_true.mp tail
      have hi := (Bool.and_eq_true_iff.mp hit).2
      split at hi
      · rename_i p hp
        obtain ⟨l, hl, ok⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hi).2
        unfold argLocHolds at ok
        obtain ⟨path, held⟩ := Bool.and_eq_true_iff.mp ok
        have hd := (Bool.and_eq_true_iff.mp path).1
        have resolved : Joins.Resolved l := by
          intro step hs eq
          subst step
          simp [RPlace.hasDeref] at hd
          exact hd hs
        exact h.formation resolved (argument_root (hr p (List.mem_of_getElem? hp)) g hl) held
      · contradiction
    · contradiction
  · obtain ⟨acc, _, hit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp copied).2
    have hi := (Bool.and_eq_true_iff.mp hit).2
    split at hi
    · rename_i x hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hi
      rw [← hi.2]
      exact h.at_place hx ts hi.1
    · contradiction

theorem Tracked.arguments (h : Tracked o u t) (hg : Joins.Good OffState input) (ha : ArgRoots args)
    {tys : List Ty} {xs : List Held} (hm : argsMatch c val u act input tys args xs = true) :
    ∀ x ∈ xs, Avoids o x := by
  induction args generalizing tys xs with
  | nil => cases tys <;> cases xs <;> simp [argsMatch] at hm ⊢
  | cons arg as ih =>
    have hr : ArgRoots as := fun p hp => ha p (List.mem_cons_of_mem _ hp)
    cases tys with
    | nil => cases arg <;> cases xs <;> simp [argsMatch] at hm
    | cons ty tys =>
      cases xs with
      | nil => cases arg <;> simp [argsMatch] at hm
      | cons x xs =>
        cases arg with
        | own =>
          have ⟨owned, rest⟩ := Bool.and_eq_true_iff.mp hm
          refine List.forall_mem_cons.mpr ⟨?_, ih hr rest⟩
          cases x <;> simp [Avoids, Held.targets] at owned ⊢
        | ref p =>
          have ⟨ref, rest⟩ := Bool.and_eq_true_iff.mp hm
          refine List.forall_mem_cons.mpr ⟨?_, ih hr rest⟩
          intro ts ht
          simp only [ht, Bool.and_eq_true] at ref
          apply h.argument (tc := c.tc) (val := val) (act := act) (ha p List.mem_cons_self) hg
          obtain ⟨l, hl, ok⟩ := List.any_eq_true.mp ref.1.1.1.2
          unfold argLocHolds at ok
          exact List.any_eq_true.mpr ⟨l, hl, (Bool.and_eq_true_iff.mp ok).2⟩

theorem entry_copies {xs ys : List Held}
    (len : xs.length = ys.length) (same : (xs.zip ys).all (fun (a, b) => a.sameRef b) = true)
    (hs : ∀ y ∈ ys, Avoids o y) : ∀ x ∈ xs, Avoids o x := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at same
      intro z hz
      rcases List.mem_cons.mp hz with rfl | tail
      · have eq := same.1
        simp only [Held.sameRef, Bool.and_eq_true, beq_iff_eq] at eq
        intro ts ht
        rw [eq.1.2] at ht
        rw [eq.2]
        exact hs y List.mem_cons_self ts ht
      · exact ih len same.2 (fun a ha => hs a (List.mem_cons_of_mem _ ha)) z tail

omit [DecidableEq Ty] in
theorem entries {xs : List (String × Held)} (he : entryArgsMatch b xs = true)
    (hs : ∀ x ∈ (xs.take b.params.length).map Prod.snd, Avoids o x) :
    ∀ x ∈ xs, Avoids o x.2 := by
  let n := b.params.length
  unfold entryArgsMatch at he
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  have tail : ∀ y ∈ (xs.drop n).map Prod.snd, Avoids o y := by
    apply entry_copies he.1 he.2
    intro y hy
    obtain ⟨⟨p, name, h⟩, hm, eh⟩ := List.mem_filterMap.mp hy
    split at eh
    · cases eh
      exact hs h (List.mem_map.mpr ⟨(name, h), (List.of_mem_zip hm).2, rfl⟩)
    · cases eh
  intro x hx
  rw [← List.take_append_drop n xs] at hx
  rcases List.mem_append.mp hx with hl | hr
  · exact hs _ (List.mem_map.mpr ⟨x, hl, rfl⟩)
  · exact tail _ (List.mem_map.mpr ⟨x, hr, rfl⟩)

theorem Tracked.passes (h : Tracked o v t) (check : Checked c evs) (hg : Joins.Good OffState input)
    {nodeOf : P → Option (Nat × Nat)} {ctl : Control P}
    (hc : controlMatches c fn prog nodeOf val input evs v act ctl = true)
    (hm : callArgsMatch c prog val v act input evs rows ctl = true) : Passes o ctl := by
  cases ctl <;> try exact True.intro
  rename_i entry xs dest resume
  unfold controlMatches at hc
  generalize nodeReleases c input evs = pair at hc
  obtain ⟨rels, ends⟩ := pair
  have hk := (Bool.and_eq_true_iff.mp hc).2
  split at hk
  · rename_i f as ws d he
    obtain ⟨hs, ha⟩ := check.last hg he
    cases hb : prog[f]? with
    | none => simp [callArgsMatch, he, hb] at hm
    | some cb =>
      simp only [callArgsMatch, he, hb, paramTys, Option.map_some, Option.getD_some,
        List.length_map, Bool.and_eq_true] at hm
      exact entries hm.2 (h.arguments hs ha hm.1)
  · rename_i p f as ws he
    obtain ⟨hs, ha⟩ := check.last hg he
    cases hb : prog[f]? with
    | none => simp [callArgsMatch, he, hb] at hm
    | some cb =>
      simp only [callArgsMatch, he, hb, paramTys, Option.map_some, Option.getD_some,
        List.length_map, Bool.and_eq_true] at hm
      apply entries hm.2
      have hd := hm.1.1
      split at hd
      · rename_i ty tys name x rest _ eq
        rw [eq, List.map_cons]
        intro z hz
        rcases List.mem_cons.mp hz with rfl | tail
        · simp [Avoids, Held.targets]
        · exact h.arguments hs ha (Bool.and_eq_true_iff.mp hd).2 z tail
      · contradiction
  · contradiction

/-- The induction hypothesis supplies the strand's empty write holding.
Once the records are accounted for, the call store is tracked too. -/
theorem origins_at {R : Realized C P Ty} (hseq : R.prog.sequential = true)
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (m : Machine P) (safe : Safe m) : OriginsAt R m := by
  intro s st f store es ctl run res o h
  obtain ⟨fn, j, _, rz⟩ := realizes_at real run
  unfold Realized.result at res
  rw [res] at rz
  obtain ⟨ctx, a, nd, here, acts, leaves⟩ := stepRealizes_ok rz
  obtain ⟨b, hb, hi, hn, rfl⟩ := nodeAt?_some here
  have ht := real.2.2.2.1
  have hg := typed_input hseq real.1 real.2.1 ht hb hi (List.getElem?_eq_some_iff.mp hn).1
  have check := checked_at hseq real.2.1 ht hb hn
  simp only [stepActs, Bool.and_eq_true] at acts
  have hl := stepLeaves_parts leaves
  suffices records : Records o es by
    have hw := (safe.strands st (List.mem_of_find?_eq_some run.2.2.1)).1
    have after := h.row (s := s) (a := m.originOf s) hw res records
    exact ⟨records, after.passes check hg acts.2 hl.callArgsMatch⟩
  intro e he
  cases e with
  | refBind r qs b =>
    have hr := hl.refBindsMatch
    unfold refBindsMatch at hr
    rcases matchRefRecords_origin (Bool.and_eq_true_iff.mp hr).2 he with ⟨cap, hb, _, hm⟩ | ht
    · unfold RefCapture.matchesRecord at hm
      split at hm
      · contradiction
      · obtain ⟨l, hl, hit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hm).1).1
        obtain ⟨hd, hr, _⟩ := check.bound hg hb l hl
        exact h.formation hd (by rw [known_root]; exact hr) hit
    · rcases Bool.or_eq_true_iff.mp ht with ht | ht
      · exact h.transferBind check hg ht
      · exfalso
        obtain ⟨x, q, g, hlast, _⟩ := atomicBindMatches_root ht
        have := OwnProgram.sequential_mem hseq (List.mem_of_getElem? hb) (List.mem_of_getElem? hn)
          (Ev.mem_of_getLast? hlast)
        simp [Ev.concurrent] at this
  | access acc x =>
    intro claim
    have hx := List.all_eq_true.mp acts.1.1.1 _ he
    simp [claim] at hx
    simpa using hx.1

/-- References in row events and in parameter bindings originate in a
typed formation, a call argument or a value already read from the store. -/
theorem origins {R : Realized C P Ty} (hseq : R.prog.sequential = true)
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val) : Origins R := by
  intro m s st f store es ctl run
  have safe := safe_reached (R := R) hseq real (origins_at (R := R) hseq real) run.1
  exact origins_at (R := R) hseq real m safe s st f store es ctl run

/-! ## Static effect of the handle write -/

variable {name : String} {ty : Ty} {out : AState Ty} {rootTy : Root → Option Ty}

theorem argument_name (i : Nat) : isArgName (tempName "arg" i) = true := by
  have eq : tempName "arg" i = "$arg" ++ toString i := by rfl
  rw [isArgName, eq, String.startsWith_string_iff, String.toList_append]
  exact ⟨_, rfl⟩

theorem entry_machine (x : String) : machineName (entryName x) = true := by
  have eq : entryName x = "$in" ++ x := by rfl
  apply Bool.or_eq_true_iff.mpr
  left
  rw [eq, String.startsWith_string_iff, String.toList_append]
  exact ⟨['i', 'n'] ++ x.toList, rfl⟩

theorem arg_reserved {n : String} (hn : isArgName n = true) : machineName n = true := by
  rw [isArgName, String.startsWith_string_iff] at hn
  obtain ⟨rest, eq⟩ := hn
  apply Bool.or_eq_true_iff.mpr
  left
  rw [String.startsWith_string_iff]
  exact ⟨['a', 'r', 'g'] ++ rest, eq⟩

theorem argument_machine (i : Nat) : machineName (tempName "arg" i) = true :=
  arg_reserved (argument_name i)

omit [DecidableEq Ty] in
theorem declared_name (hn : namesFormed prog = true) (hb : prog[fn]? = some b)
    (hd : b.decl? name = some (ty, .own)) : machineName name = false := by
  have hs := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hn b (List.mem_of_getElem? hb))).2
  obtain ⟨p, hp, _⟩ := Option.map_eq_some_iff.mp hd
  have hm : name ∈ (b.params ++ b.locals).map Prod.fst :=
    List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hp, by simpa using List.find?_some hp⟩
  have he := List.all_eq_true.mp hs name (List.mem_append_left _ (List.mem_append_left _ hm))
  simpa using he

/-- A cover of this binding could include proper descendants. Every
nonempty resolved path into it already has positive depth. -/
theorem survives {l : Loc Ty} (hr : Joins.Resolved l) (hn : l.known.root = .binding name)
    (hs : mayProperPrefix c.tc c.proves (.path (wholeOf name)) l = false) :
    l = .path (wholeOf name) := by
  cases l with
  | cover a token suffix =>
    change a.root = _ at hn
    simp [mayProperPrefix, judgeLoc, separatedBefore, wholeOf, RPlace.take, judge, hn,
      judgeSteps] at hs
  | path p =>
    obtain ⟨r, steps⟩ := p
    change r = _ at hn
    subst r
    cases steps with
    | nil => rfl
    | cons x xs =>
      have nd : x ≠ .deref := hr x List.mem_cons_self
      have pos : 0 < levelsOf (x :: xs) := by
        have hx : 0 < (levelStep (0, false) x).1 := by
          cases x <;> first | contradiction | simp [levelStep]
        exact Nat.lt_of_lt_of_le hx (foldl_levelStep_ge xs _)
      have hj (ss : List (StepR Ty)) :
          (judge c.tc c.proves (wholeOf name) ⟨.binding name, ss⟩ != .disjoint) = true := by
        cases ss <;> simp [judge, wholeOf, judgeSteps]
      have hz : levelsOf ([] : List (StepR Ty)) = 0 := rfl
      simp only [mayProperPrefix, wholeOf, depthsUnknown_self, Bool.false_eq_true, ↓reduceIte,
        hz, decide_eq_true pos, Bool.true_or, Bool.true_and] at hs
      exact Bool.noConfusion ((hj _).symm.trans hs)

theorem valid_after_write {st : AState Ty} {h : Holder Ty} {l : Loc Ty}
    (hd : c.body.decl? name = some (ty, .own)) (hn : c.tc.primitive ty = false)
    (hm : h ∈ (writeEffect c st (wholeOf name)).holders) (hv : h.invalid = none)
    (hl : l ∈ h.targets) : mayProperPrefix c.tc c.proves (.path (wholeOf name)) l = false := by
  simp only [writeEffect, Body.placeTy, wholeOf, hd, Option.map_some, Option.bind_some, stepsTy,
    List.foldl_nil, hn, Option.getD_some, Bool.false_eq_true, ↓reduceIte, resolve, List.foldl_cons,
    AState.invalidate] at hm
  obtain ⟨g, _, eq⟩ := List.mem_map.mp hm
  split at eq
  · subst h
    cases hv
  · rename_i no
    subst h
    have kept : g.endedBy c (.write (.path (wholeOf name))) = false := by
      simpa [hv, wholeOf] using no
    unfold Holder.endedBy at kept
    have hno := (Bool.or_eq_false_iff.mp kept).1
    simpa [invalidates, staticRel] using List.any_eq_false.mp hno l hl

/-- The whole binding that receives a control's owned result. -/
structure Receiver (rootTy : Root → Option Ty) (b : Body Ty)
    (out : AState Ty) (act : ActId) (name : String) (ty : Ty) : Prop where
  decl : b.decl? name = some (ty, .own)
  stack : rootTy (.binding act name) = some ty
  user : machineName name = false
  live : name ∈ out.live

structure Destination (tc : TypeCells Ty) (rootTy : Root → Option Ty) (b : Body Ty)
    (out : AState Ty) (act : ActId) (name : String) (ty : Ty) : Prop
    extends Receiver rootTy b out act name ty where
  handle : tc.handle ty = true
  paths : ∀ h ∈ out.holders, h.invalid = none → ∀ l ∈ h.targets,
    Joins.Resolved l ∧ OffState l.known.root ∧ (l.known.root = .binding name → l = .path (wholeOf name))

theorem share_output {src : Src Ty} {stateTy : Ty}
    (check : Checked c evs) (hg : Joins.Good OffState input)
    (he : evs.getLast? = some (.share name src stateTy))
    (ho : out = (passEvents c input evs).1) :
    Joins.Good OffState out ∧ ∃ st, out = (writeEffect c st (wholeOf name)).bind name := by
  subst out
  constructor
  · unfold passEvents
    apply fold_inv (fun z : AState Ty × List OwnRejection => Joins.Good OffState z.1) hg
    intro z hz e hm
    exact check.step hm hz
  · rw [last_event he]
    unfold passEvents
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨(useLeaves c (passEvents c input evs.dropLast).1 src.leaves).1, rfl⟩

theorem destination {R : Realized C P Ty} {f : Frame P} {callers : List (Frame P)} {store : Store}
    {src : Src Ty} {stateTy : Ty} (hseq : R.prog.sequential = true)
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (point : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (hf : nodeFormed (ctxAt R.tc (R.pr fn) b j) input node.evs = true)
    (he : node.evs.getLast? = some (.share name src stateTy))
    (hi : R.stateAt fn j = some input) (ho : R.outAt fn j = some out) :
    ∃ ty, Destination R.tc (R.rootTy (f :: callers) store) b out f.act name ty := by
  have ht := real.2.2.2.1
  have hm : Ev.share name src stateTy ∈ node.evs := by rw [last_event he]; simp
  have typed := typed_event ht hb node (List.mem_of_getElem? hn) _ hm
  simp only [nodeFormed, Bool.and_eq_true] at hf
  have own : b.isOwn name = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hf.1.1.1.2 _ hm) name List.mem_cons_self
  obtain ⟨ty, hd, handle⟩ : ∃ ty, b.decl? name = some (ty, .own) ∧ R.tc.handle ty = true := by
    cases eq : b.decl? name with
    | none => simp [Body.isOwn, eq] at own
    | some pair =>
      obtain ⟨ty, mode⟩ := pair
      simp [Body.isOwn, eq] at own
      subst mode
      exact ⟨ty, rfl, by simp only [evTyped, eq, Bool.and_eq_true] at typed; exact typed.1⟩
  have lawful : LawfulCells R.tc := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := real
    exact law
  have np : R.tc.primitive ty = false := by
    cases eq : R.tc.primitive ty with
    | false => rfl
    | true => exact Bool.noConfusion (handle.symm.trans (lawful.primitive_not_handle ty eq))
  have hj := (List.getElem?_eq_some_iff.mp hn).1
  have hinput := Realized.ins_of_stateAt hb hi
  obtain ⟨ex, pass⟩ := final_pass real.1 real.2.1 hb
  have hout := Realized.outAt_of (R := R) hb (pass.atNode hj).after
  have eq : out = (passEvents (ctxAt R.tc (R.pr fn) b j) input node.evs).1 := by
    have eqi := Option.some.inj (Option.some.inj ((pass.atNode hj).before.symm.trans hinput))
    have eqo := Option.some.inj (ho.symm.trans hout)
    simpa only [output, eqi, hn, Option.getD_some] using eqo
  obtain ⟨good, st, hw⟩ := share_output (checked_at hseq real.2.1 ht hb hn)
    (typed_input hseq real.1 real.2.1 ht hb hinput hj) he eq
  refine ⟨ty, ⟨hd, ?_, declared_name real.2.2.2.2.2.2.2.2.1 hb hd, ?_⟩, handle, ?_⟩
  · simp [Realized.rootTy, stackRootTy, point, hb, hd]
  · rw [hw]
    simp only [AState.bind]
    split
    · rename_i yes
      simpa using yes
    · simp
  · intro h hm hv l hl
    have path := good.holders.paths h hm l hl
    refine ⟨path.1, by rw [known_root]; exact path.2, fun hr => survives (c := ctxAt R.tc (R.pr fn) b j) path.1 hr ?_⟩
    rw [hw] at hm
    exact valid_after_write (c := ctxAt R.tc (R.pr fn) b j) (st := st) hd np hm hv hl

/-! ## The three events appended by creation -/

def written (d : Place) : EvKind := .access {kind := .write, place := d}

def createdTrace (t : History) (s a : StrandId) (o : ObjId) (d : Place) : History :=
  appendEvents (appendEvents t s a [.create o, written ⟨.state o, []⟩]) s a [written d]

theorem creation_trace {walk : Owned → List ObjId} {x : Owned} {holding : List ObjId} {d : Place}
    (recOn : m.record = true)
    (he : Kernel.create m s holding o .shared walk x d = .ok m') :
    m'.trace = createdTrace m.trace s (m.originOf s) o d := by
  simp only [Kernel.create, lifecycleWrite] at he
  split at he
  · cases he
    simp only [Machine.emit, recOn, ↓reduceIte]
    cases d with
    | mk r path => cases path <;> rfl
  · cases he

def Untouched (o : ObjId) (act : ActId) (name : String) (r : Root) : Prop :=
  r ≠ .state o ∧ r ≠ .binding act name

def Apart (o : ObjId) (act : ActId) (name : String) (ts : List Place) (base : Option Place) : Prop :=
  (∀ q ∈ ts, Untouched o act name q.root) ∧ ∀ q, base = some q → Untouched o act name q.root

def Protected (o : ObjId) (act : ActId) (name : String) (ts : List Place) (base : Option Place) : Prop :=
  Apart o act name ts base ∨ (ts = [Place.binding act name] ∧ base = none)

theorem write_valid {d : Place} {r : Root} {i : Nat} {ks : List Place}
    (hb : lastBind t r = some (i, ts, ⟨base, ks⟩))
    (hv : refValid t r = true) (ht : ∀ q ∈ ts, q.root ≠ d.root ∨ q = d)
    (hr : ∀ q, base = some q → q.root ≠ d.root) (hk : ∀ q ∈ ks, q.root ≠ d.root) (s a : StrandId) :
    refValid (t.push ⟨s, written d, a, false⟩) r = true := by
  apply valid_push hb hv _ (by simp [last_push, written])
  intro ev he
  change some (.write d : InvEv Place Root) = some ev at he
  cases he
  refine ⟨List.any_eq_false.mpr ?_, ?_, rfl⟩
  · intro q hq
    rcases ht q hq with ne | eq
    · simp [invalidates, machineRel, Ne.symm ne]
    · simp [invalidates, machineRel, eq]
  · change (base.toList ++ ks).any (rangePathEnds (.write d)) = false
    apply List.any_eq_false.mpr
    intro q hq
    have diff : q.root ≠ d.root := by
      rcases List.mem_append.mp hq with h | h
      · exact hr q (by simpa using h)
      · exact hk q h
    simp [rangePathEnds, invalidates, rangePathRel, Place.covers, diff]

theorem Protected.write {r : Root} {i : Nat} {ks : List Place} (p : Protected o act name ts base)
    (away : ∀ q ∈ ks, Untouched o act name q.root)
    (hb : lastBind t r = some (i, ts, ⟨base, ks⟩)) (hv : refValid t r = true) (s a : StrandId) :
    refValid (t.push ⟨s, written (Place.binding act name), a, false⟩) r = true := by
  apply write_valid hb hv
  · intro x hx
    rcases p with ha | ⟨rfl, _⟩
    · exact .inl (ha.1 x hx).2
    · exact .inr (List.mem_singleton.mp hx)
  · intro x hx
    rcases p with ha | ⟨_, rfl⟩
    · exact (ha.2 x hx).2
    · cases hx
  · exact fun x hx => (away x hx).2

theorem Protected.valid {r : Root} {i : Nat} {ks : List Place} (p : Protected o act name ts base)
    (away : ∀ q ∈ ks, Untouched o act name q.root)
    (hb : lastBind t r = some (i, ts, ⟨base, ks⟩)) (hv : refValid t r = true) (s a : StrandId) :
    refValid (createdTrace t s a o (Place.binding act name)) r = true := by
  let q : Place := ⟨.state o, []⟩
  let t₁ := t.push (⟨s, .create o, a, false⟩ : Event)
  have eq₁ : lastBind t₁ r = lastBind t r := by simp [t₁, last_push]
  have h₁ : refValid t₁ r = true := valid_push hb hv _ eq₁ (by simp [invEvOf])
  have eq₂ : lastBind (t₁.push ⟨s, written q, a, false⟩) r = lastBind t₁ r := by simp [last_push, written]
  have h₂ : refValid (t₁.push ⟨s, written q, a, false⟩) r = true := by
    apply write_valid (eq₁.trans hb) h₁
    · intro x hx
      rcases p with ha | ⟨rfl, _⟩
      · exact .inl (ha.1 x hx).1
      · rw [List.mem_singleton.mp hx]
        exact .inl (by simp [q, Place.binding])
    · intro x hx
      rcases p with ha | ⟨_, rfl⟩
      · exact (ha.2 x hx).1
      · cases hx
    · exact fun x hx => (away x hx).1
  simp only [createdTrace, append_cons, append_nil]
  exact p.write away (eq₂.trans (eq₁.trans hb)) h₂ s a

/-! ## Installing an owned result in a whole binding -/

/-- A return writes only the binding. A creation first installs the
state of a fresh object. In both cases the previous references avoid
the absent object and their last bindings agree with the trace. -/
structure Installed (o : ObjId) (act : ActId) (name : String) (u v : Store) (t : History)
    (value : Owned) : Prop where
  stores : v = u.setRoot (.binding act name) (some (.owned value)) ∨
    ∃ x, v = (u.setRoot (.state o) (some (.owned x))).setRoot (.binding act name) (some (.owned value))
  tracked : Tracked o u t
  outside : passedRefsOutside u act = true
  user : machineName name = false

variable {value : Owned}

namespace Installed

variable (h : Installed o act name u v t value)
include h

theorem root {r : Root} (hr : Untouched o act name r) : v.root? r = u.root? r := by
  rcases h.stores with rfl | ⟨_, rfl⟩
  · exact Store.root?_setRoot_other _ _ hr.2
  · rw [Store.root?_setRoot_other _ _ hr.2, Store.root?_setRoot_other _ _ hr.1]

theorem binding {x : String} (hx : x ≠ name) :
    v.root? (.binding act x) = u.root? (.binding act x) :=
  h.root ⟨by simp, by simp [hx]⟩

theorem machine {x : String} (hx : machineName x = true) :
    v.root? (.binding act x) = u.root? (.binding act x) :=
  h.binding (by intro e; rw [e, h.user] at hx; contradiction)

theorem result : v.root? (.binding act name) = some (.owned value) := by
  rcases h.stores with rfl | ⟨_, rfl⟩ <;> exact Store.root?_setRoot_self _ _ _

theorem get {p : Place} (hp : Untouched o act name p.root) : v.get? p = u.get? p := by
  simp only [Store.get?, h.root hp]

theorem existing {p : Place} (hp : Untouched o act name p.root ∨ p = Place.binding act name) :
    v.placeExists p = u.placeExists p := by
  have existsRoot : v.rootExists p.root = u.rootExists p.root := by
    rcases h.stores with rfl | ⟨_, rfl⟩ <;> cases p.root <;> rfl
  rcases hp with hp | rfl
  · simp only [Store.placeExists, existsRoot, Store.holds, Store.get?, h.root hp]
  · simpa [Store.placeExists, Place.binding] using existsRoot

/-- What an entry or argument temporary was passed cannot have either
written root. The test on the base does not require an element. -/
theorem passed {n : String} {x : Held} (hn : (isEntryName n || isArgName n) = true)
    (hx : u.root? (.binding act n) = some x) (ht : x.targets = some ts) :
    Apart o act name ts x.base := by
  have ha := (h.tracked.refs _ _ ts hx ht).1
  have hp : passedOutside act (.binding act n, x) = true :=
    List.all_eq_true.mp h.outside _ (ov_root?_mem hx)
  have self : (act != act) = false := by simp
  simp only [passedOutside, self, hn, Bool.not_true, Bool.false_or, ht,
    Option.getD_some, Bool.and_eq_true, List.all_eq_true] at hp
  refine ⟨fun q hq => ⟨ha.1 q hq, ?_⟩, fun q hq => ⟨ha.2 q hq, ?_⟩⟩
  · intro e
    have hh := hp.1 q hq
    simp [outsideAct, e] at hh
  · intro e
    have hh := hp.2 q (by simp [Held.support, RefSupport.places, hq])
    simp [outsideAct, e] at hh

/-- The root of an atomic statement's state is read from the statement's
binding, which is not the one written, and names an object some reference
selects. -/
theorem start {r : SRoot} (hs : r ≠ .state name) (hn : r ≠ .binding name) :
    rootSel v act r = rootSel u act r ∧ RootsAt (Untouched o act name) (rootSel u act r) := by
  cases r with
  | state x =>
    have hx : x ≠ name := by
      intro e
      exact hs (by rw [e])
    simp only [rootSel, h.binding hx, true_and]
    split
    · rename_i q ks hq
      have away := (h.tracked.refs _ _ [⟨.state q, []⟩] hq rfl).1.1 _ List.mem_cons_self
      exact RootsAt.one ⟨away, by intro e; cases e⟩
    · exact RootsAt.none
  | constant => exact ⟨rfl, RootsAt.one ⟨by simp, by simp⟩⟩
  | binding x =>
    have hx : x ≠ name := by simpa using hn
    exact ⟨rfl, RootsAt.one ⟨by simp [Place.binding], by simp [Place.binding, hx]⟩⟩
  | refParam x =>
    simp only [rootSel, h.machine (entry_machine x), true_and]
    have hn' : (isEntryName (entryName x) || isArgName (entryName x)) = true := by
      simp [ov_isEntryName]
    split
    · rename_i p ks hp
      exact RootsAt.one ((h.passed (ts := [p]) hn' hp rfl).1 p List.mem_cons_self)
    · rename_i p ps ks hp
      have ha := h.passed (ts := ps) hn' hp rfl
      exact RootsAt.elems (ha.2 p rfl) ha.1
    · exact RootsAt.none

theorem word {q : Place} (hq : Untouched o act name q.root) (i : Nat) :
    wordAt v q i = wordAt u q i := by
  unfold wordAt
  rw [h.get (p := q.below [i]) hq]

theorem select_step {step : StepR Ty} (hs : RootsAt (Untouched o act name) sel) :
    ovStep tc val v sel step = ovStep tc val u sel step := by
  cases sel with
  | none => rfl
  | some y =>
    rw [ov_step_some, ov_step_some]
    cases y with
    | elems => cases step <;> rfl
    | one q =>
      have hq := hs q (.inl ⟨q, ov_mem_one.mpr rfl, ov_covers_refl q⟩)
      have hd : descriptor v q = descriptor u q := by simp only [descriptor, h.word hq]
      cases step <;> simp only [selStep, h.get hq, hd]

theorem select_steps (steps : List (StepR Ty)) (hd : ∀ s ∈ steps, s ≠ .deref)
    (hs : RootsAt (Untouched o act name) sel) :
    steps.foldl (ovStep tc val v) sel = steps.foldl (ovStep tc val u) sel ∧
    RootsAt (Untouched o act name) (steps.foldl (ovStep tc val u) sel) := by
  induction steps generalizing sel with
  | nil => exact ⟨rfl, hs⟩
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, h.select_step hs]
    exact ih (fun y hy => hd y (List.mem_cons_of_mem _ hy)) (hs.step (hd x List.mem_cons_self))

theorem select {p : RPlace Ty} (hs : p.root ≠ .state name) (hn : p.root ≠ .binding name)
    (hd : ∀ s ∈ p.steps, s ≠ .deref) :
    concretize tc val v act p = concretize tc val u act p ∧
    RootsAt (Untouched o act name) (concretize tc val u act p) := by
  obtain ⟨eq, initial⟩ := h.start hs hn
  unfold concretize
  rw [eq]
  exact h.select_steps (tc := tc) (val := val) p.steps hd initial

theorem bounded {p : RPlace Ty} (hs : p.root ≠ .state name) (hn : p.root ≠ .binding name)
    (hd : ∀ s ∈ p.steps, s ≠ .deref) :
    boundedIn (fun q => q.holds tc val v act) p = boundedIn (fun q => q.holds tc val u act) p := by
  unfold boundedIn
  apply own_all_congr
  intro n _
  try dsimp only
  obtain ⟨eq, roots⟩ := h.select (tc := tc) (val := val) (p := p.take n) hs hn
    (fun x hx => hd x (List.mem_of_mem_take hx))
  have len : lenOf tc val v act (p.take n) = lenOf tc val u act (p.take n) := by
    unfold lenOf
    rw [eq]
    cases he : concretize tc val u act (p.take n) with
    | none => rfl
    | some z =>
      rw [he] at roots
      cases z with
      | elems => rfl
      | one q => exact h.word (roots q (.inl ⟨_, ov_mem_one.mpr rfl, ov_covers_refl _⟩)) _
  cases p.steps[n]? with
  | none => rfl
  | some step =>
    cases step <;> simp only [Query.holds, len]
    case page t i =>
      rw [eq]
      cases he : concretize tc val u act (p.take n) with
      | none => rfl
      | some z =>
        rw [he] at roots
        cases z with
        | elems => rfl
        | one q =>
          have hq := roots q (.inl ⟨_, ov_mem_one.mpr rfl, ov_covers_refl _⟩)
          simp only [Option.any_some, Sel.pageBound, h.word hq]

theorem shaped {p : RPlace Ty} (hs : p.root ≠ .state name) (hn : p.root ≠ .binding name)
    (hd : ∀ s ∈ p.steps, s ≠ .deref) :
    shapedAlong tc val v act p = shapedAlong tc val u act p := by
  unfold shapedAlong
  apply own_all_congr
  intro n _
  try dsimp only
  obtain ⟨eq, roots⟩ := h.select (tc := tc) (val := val) (p := p.take n) hs hn
    (fun x hx => hd x (List.mem_of_mem_take hx))
  cases p.steps[n]? with
  | none => rfl
  | some step =>
    simp only [eq]
    cases he : concretize tc val u act (p.take n) with
    | none => rfl
    | some sel =>
      rw [he] at roots
      change sel.stepShaped tc val v step = sel.stepShaped tc val u step
      cases sel with
      | elems => cases step <;> rfl
      | one q =>
        have hq := roots q (.inl ⟨_, ov_mem_one.mpr rfl, ov_covers_refl _⟩)
        have hd : descriptor v q = descriptor u q := by simp only [descriptor, h.word hq]
        cases step <;> simp only [Sel.stepShaped, Sel.lenShaped, hd, h.get hq]

theorem location {l : Loc Ty} (hr : Joins.Resolved l) (hs : l.known.root ≠ .state name)
    (he : l.known.root = .binding name → ts = [Place.binding act name] ∧ base = none)
    (hl : locHolds tc val u act l ts base = true) :
    locHolds tc val v act l ts base = true ∧ Protected o act name ts base := by
  by_cases hn : l.known.root = .binding name
  · -- A join can give a cover even when its actual target is the
    -- binding. A nonempty resolved anchor could not cover that root.
    obtain ⟨rfl, rfl⟩ := he hn
    have hg := (encloses_of_selects (Bool.and_eq_true_iff.mp hl).1).1 _ List.mem_cons_self
    have empty : l.known.steps = [] := by
      obtain ⟨q, hq, hc⟩ := hg
      have hp : q.path = [] := by simpa [Place.binding] using (ov_covers_iff.mp hc).2.length_le
      cases eq : l.known.steps with
      | nil => rfl
      | cons step steps =>
        have nd := hr step (by rw [eq]; exact List.mem_cons_self)
        have hd : DeepO (concretize tc val u act l.known) := by
          rw [concretize, eq, hn, List.foldl_cons]
          have deep := ov_deep_step (tc := tc) (val := val) (st := u)
            (o := some (.one (Place.binding act name))) trivial nd
          exact (ov_fold_deep (tc := tc) (val := val) (st := u) steps _ deep).1
        exact (hd q hq hp).elim
    refine ⟨?_, .inr ⟨rfl, rfl⟩⟩
    cases l <;> simp only [Loc.known] at hn empty <;>
      simp [locHolds, locSelects, Sel.matchesCapture, concretizesB, Loc.boundedAt, Loc.known,
        concretize, boundedIn, shapedAlong, empty, hn, rootSel, Sel.places, ov_covers_refl]
  obtain ⟨eq, roots⟩ := h.select (tc := tc) (val := val) (p := l.known) hs hn hr
  have encl := encloses_of_selects (Bool.and_eq_true_iff.mp hl).1
  refine ⟨?_, .inl ⟨fun q hq => roots q (.inl (encl.1 q hq)), fun q hq => roots q (encl.2 q hq)⟩⟩
  have boundedEq : l.boundedAt tc val v act = l.boundedAt tc val u act := by
    unfold Loc.boundedAt
    rw [h.bounded (p := l.known) hs hn hr, h.shaped (p := l.known) hs hn hr]
  unfold locHolds at hl ⊢
  rw [boundedEq]
  cases l with
  | path p =>
    change concretize tc val v act p = concretize tc val u act p at eq
    simpa only [locSelects, eq] using hl
  | cover p token suffix =>
    change concretize tc val v act p = concretize tc val u act p at eq
    have covers : concretizesB tc val v act (.cover p token suffix) =
        concretizesB tc val u act (.cover p token suffix) := by
      funext q
      simp only [concretizesB, eq]
    simpa only [locSelects, covers, eq] using hl

/-! ## Types and shapes after the binding write -/

omit [DecidableEq Ty] in
theorem fit {p : Place} (hp : Untouched o act name p.root) (tc : TypeCells Ty) (ty : Ty) :
    holdsFitExcept tc v ty p [] = holdsFitExcept tc u ty p [Place.binding act name] := by
  simp [holdsFitExcept, h.get hp, exemptUnder, Place.covers, Place.binding, hp.2, Ne.symm hp.2]

omit [DecidableEq Ty] in
theorem fit_result (ht : fitsTy tc ty value = true) :
    holdsFitExcept tc v ty (Place.binding act name) [] = true := by
  simpa [holdsFitExcept, exemptUnder, Store.get?, Place.binding, h.result, fitsTyExcept,
    fitsTy] using ht

theorem typed {p : Place} (hp : Untouched o act name p.root) (tc : TypeCells Ty)
    (rt : Root → Option Ty) (ty : Ty) : typedAt tc v rt ty p = typedAt tc u rt ty p := by
  have eq := h.get (p := ⟨p.root, []⟩) hp
  obtain ⟨r, path⟩ := p
  cases r <;> simp only [typedAt, typeUnder, eq]

omit [DecidableEq Ty] in
theorem selected {x : Held} (ha : ∀ q ∈ x.targets.getD [], Untouched o act name q.root)
    (tc : TypeCells Ty) (ty : Ty) :
    selFitsExcept tc v [] ty x.sel? =
      selFitsExcept tc u [Place.binding act name] ty x.sel? := by
  cases x with
  | owned => rfl
  | ref q => exact h.fit (p := q) (ha q List.mem_cons_self) _ _
  | range b es =>
    simp only [Held.sel?, selFitsExcept]
    cases tc.rangeElem? ty with
    | none => rfl
    | some e => exact own_all_congr (fun q hq => h.fit (p := q) (ha q hq) _ _)

theorem binding_type {n : String} {x : Held} (hn : n ≠ name) (hr : u.root? (.binding act n) = some x)
    (ha : ∀ q ∈ x.targets.getD [], Untouched o act name q.root)
    (tc : TypeCells Ty) (rt : Root → Option Ty) (ty : Ty) :
    bindingTyped tc v rt act ty n = bindingTyped tc u rt act ty n := by
  simp only [bindingTyped, h.binding hn, hr]
  cases x with
  | owned => rfl
  | ref q => exact h.typed (p := q) (ha q List.mem_cons_self) _ _ _
  | range b es =>
    cases tc.elem ty with
    | none => rfl
    | some e => exact own_all_congr (fun q hq => h.typed (p := q) (ha q hq) _ _ _)

theorem passed_targets {n : String} {x : Held} (hn : (isEntryName n || isArgName n) = true)
    (hx : u.root? (.binding act n) = some x) :
    ∀ q ∈ x.targets.getD [], Untouched o act name q.root := by
  cases ht : x.targets with
  | none => simp
  | some ts => exact (h.passed hn hx ht).1

theorem passed_type {n : String} (hn : (isEntryName n || isArgName n) = true)
    (hm : machineName n = true) (tc : TypeCells Ty) (rt : Root → Option Ty) (ty : Ty) :
    bindingTyped tc v rt act ty n = bindingTyped tc u rt act ty n := by
  cases hx : u.root? (.binding act n) with
  | none => simp only [bindingTyped, h.machine hm, hx]
  | some x =>
    apply h.binding_type _ hx (h.passed_targets hn hx)
    intro eq
    rw [eq, h.user] at hm
    cases hm

theorem entries_typed (tc : TypeCells Ty) (rt : Root → Option Ty) (b : Body Ty) :
    entriesTyped tc v rt b act = entriesTyped tc u rt b act := by
  unfold entriesTyped
  apply own_all_congr
  intro k _
  have he (x : String) := h.passed_type (by simp [ov_isEntryName]) (entry_machine x) tc rt
  have ha := h.passed_type (by simp [argument_name]) (argument_machine k) tc rt
  cases b.params[k]? with
  | none => rfl
  | some param =>
    obtain ⟨x, ty, mode⟩ := param
    cases mode <;> first | rfl | simp only [he, ha]

omit [DecidableEq Ty] in
theorem entry_fit (tc : TypeCells Ty) (b : Body Ty) :
    entryTargetsFit tc v b act [] = entryTargetsFit tc u b act [Place.binding act name] := by
  unfold entryTargetsFit
  apply own_all_congr
  rintro ⟨x, ty, mode⟩ _
  have eq : selFitsExcept tc v [] ty (rootSel v act (.refParam x)) =
      selFitsExcept tc u [Place.binding act name] ty (rootSel u act (.refParam x)) := by
    simp only [rootSel, h.machine (entry_machine x)]
    cases hx : u.root? (.binding act (entryName x)) with
    | none => rfl
    | some held =>
      have ht := h.selected (h.passed_targets (by simp [ov_isEntryName]) hx) tc ty
      cases held <;> exact ht
  simp only [eq]

omit [DecidableEq Ty] in
theorem live_fit (dest : Receiver rootTy b out act name ty) (hv : fitsTy tc ty value = true)
    (hold : liveFit tc u b act [Place.binding act name] out = true) :
    liveFit tc v b act [] out = true := by
  apply List.all_eq_true.mpr
  intro x hx
  by_cases he : x = name
  · subst x
    simp only [dest.decl, h.fit_result hv]
  have hp : Untouched o act name (Place.binding act x).root :=
    ⟨by simp [Place.binding], by simp [Place.binding, he]⟩
  have before := List.all_eq_true.mp hold x hx
  cases eq : b.decl? x with
  | none => rfl
  | some pair =>
    obtain ⟨valueTy, mode⟩ := pair
    cases mode with
    | ref => rfl
    | own =>
      simpa only [eq, h.fit (p := Place.binding act x) hp] using before

/-- A valid holder selects either unchanged roots or the destination
itself. In the latter case its referent type is the result type. -/
theorem reference {n : String} {x : Held} {want : Ty}
    (dest : Receiver rootTy b out act name ty) (hv : fitsTy tc ty value = true) (hn : n ≠ name)
    (hr : u.root? (.binding act n) = some x) (ht : x.targets = some ts)
    (hp : Protected o act name ts x.base) (typed : bindingTyped tc u rootTy act want n = true)
    (fit : selFitsExcept tc u [Place.binding act name] want x.sel? = true) :
    bindingTyped tc v rootTy act want n = true ∧ selFitsExcept tc v [] want x.sel? = true := by
  rcases hp with ha | ⟨he, hb⟩
  · have away : ∀ q ∈ x.targets.getD [], Untouched o act name q.root := by
      rw [ht]
      exact ha.1
    rw [h.binding_type hn hr away, h.selected away]
    exact ⟨typed, fit⟩
  cases x with
  | owned => cases ht
  | range => cases hb
  | ref p =>
    have hp : p = Place.binding act name := by simpa [Held.targets, he] using ht
    subst p
    have eq : ty = want := by
      simpa [bindingTyped, hr, typedAt, Place.binding, dest.stack, typeUnder, Place.covers] using typed
    subst want
    exact ⟨by simp [bindingTyped, h.binding hn, hr, typedAt, Place.binding, dest.stack,
      typeUnder, Place.covers], h.fit_result hv⟩

end Installed

/-! ## Bindings in the running activation -/

theorem held_set (r : Root) (x : Owned) (hf : heldWellFormed u act = true) :
    heldWellFormed (u.setRoot r (some (.owned x))) act = true := by
  obtain ⟨hp, hg⟩ := Bool.and_eq_true_iff.mp hf
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | old
    · cases r <;> simp [passedOutside, Held.targets, Held.support, Held.base, Held.selectors, RefSupport.places]
    exact List.all_eq_true.mp hp _ (List.mem_filter.mp old).1
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | old
    · rfl
    exact List.all_eq_true.mp hg _ (List.mem_filter.mp old).1

/-- For the actual selection of a valid holder, the only permitted
target in this binding is the binding itself. A range also has a base,
even if it selected no elements. -/
def WholeTargets (tc : TypeCells Ty) (val : Valuation) (u : Store) (act : ActId)
    (out : AState Ty) (name : String) : Prop :=
  ∀ z ∈ out.holders, z.invalid = none → ∀ l ∈ z.targets, Joins.Resolved l ∧ l.known.root ≠ .state name ∧
    (l.known.root = .binding name → ∀ x ts, u.root? (.binding act z.name) = some x →
      x.targets = some ts → locHolds tc val u act l ts x.base = true →
      ts = [Place.binding act name] ∧ x.base = none)

omit [DecidableEq Ty] in
theorem selected_whole (sel : locHolds tc val u act (.path (wholeOf name)) ts base = true) :
    ts = [Place.binding act name] ∧ base = none := by
  simpa [locHolds, locSelects, Sel.matchesCapture, wholeOf, concretize, rootSel, Loc.boundedAt,
    Loc.known, boundedIn, shapedAlong] using sel

omit [DecidableEq Ty] in
/-- Where the one location of a valid holder rooted at the binding is the
binding itself, a selection of it is the whole binding. -/
theorem whole_of_paths (paths : ∀ h ∈ out.holders, h.invalid = none → ∀ l ∈ h.targets,
    Joins.Resolved l ∧ l.known.root ≠ .state name ∧ (l.known.root = .binding name → l = .path (wholeOf name))) :
    WholeTargets tc val u act out name := by
  intro z hz hv l hl
  obtain ⟨hr, hs, he⟩ := paths z hz hv l hl
  refine ⟨hr, hs, ?_⟩
  intro hn x ts _ _ sel
  rw [he hn] at sel
  exact selected_whole sel

omit [DecidableEq Ty] in
theorem Destination.whole (dest : Destination tc rootTy b out act name ty) :
    WholeTargets tc val u act out name :=
  whole_of_paths fun h hm hv l hl =>
    have path := dest.paths h hm hv l hl
    ⟨path.1, path.2.1 name, path.2.2⟩

namespace Installed

variable (h : Installed o act name u v t value)
include h

theorem activation {r : Root} (hr : r ∈ v.activationRoots act) :
    ∃ n, r = .binding act n ∧ (n = name ∨ r ∈ u.activationRoots act) := by
  obtain ⟨⟨q, x⟩, hx, he⟩ := List.mem_filterMap.mp hr
  cases q with
  | binding a n =>
    by_cases ha : a = act
    · subst a
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at he
      subst r
      refine ⟨n, rfl, ?_⟩
      rcases h.stores with rfl | ⟨_, rfl⟩
      all_goals
        rcases List.mem_cons.mp hx with eq | tail
        · exact .inl (Root.binding.inj (Prod.mk.inj eq).1).2
      · exact .inr (List.mem_filterMap.mpr ⟨(_, _), (List.mem_filter.mp tail).1, by simp⟩)
      rcases List.mem_cons.mp (List.mem_filter.mp tail).1 with eq | old
      · cases eq
      exact .inr (List.mem_filterMap.mpr ⟨(_, _), (List.mem_filter.mp old).1, by simp⟩)
    · simp [ha] at he
  | _ => simp at he

omit [DecidableEq Ty] in
theorem owners (dest : Receiver rootTy b out act name ty)
    (hold : ownersLive u b act [Place.binding act name] [] out = true) :
    ownersLive v b act [] [] out = true := by
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, rfl⟩
  intro r hr
  obtain ⟨n, rfl, hx⟩ := h.activation hr
  by_cases e : n = name
  · subst n
    simp [h.result, dest.decl, dest.live]
  have old := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hold).1 _ (hx.resolve_left e)
  simpa only [h.binding e] using old

omit [DecidableEq Ty] in
/-- At a pending creation, the destination owns no allocation. The fresh
object has no state yet. Neither root can contain a live selecting set. -/
theorem selector_roots {x : Held}
    (own : ownersLive u b act [Place.binding act name] [] out = true)
    (live : selectorRootsLive u x = true) :
    (∀ q ∈ x.selectors, Untouched o act name q.root) ∧ selectorRootsLive v x = true := by
  have free := List.all_eq_true.mp (Bool.and_eq_true_iff.mp own).2 _ List.mem_cons_self
  have away : ∀ q ∈ x.selectors, Untouched o act name q.root := by
    intro q hq
    have work := RowOwners.selector_owner (s := u) (q := q) (List.all_eq_true.mp live q hq)
    constructor
    · intro eq
      rw [eq, h.tracked.empty] at work
      cases work
    · intro eq
      rw [eq] at work
      cases hr : u.root? (.binding act name) with
      | none => simp [hr] at work
      | some val =>
        simp [hr] at work
        simp [Store.get?, Place.binding, hr, work] at free
  refine ⟨away, List.all_eq_true.mpr ?_⟩
  intro q hq
  rw [h.get (away q hq)]
  exact List.all_eq_true.mp live q hq

omit [DecidableEq Ty] in
theorem temporaries (own : ownersLive u b act [Place.binding act name] [] out = true)
    (hold : temporariesFit tc u b act [Place.binding act name] = true) :
    temporariesFit tc v b act [] = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨n, rfl, hx⟩ := h.activation hr
  cases arg : isArgName n with
  | false => simp only [arg, Bool.not_false, Bool.true_or]
  | true =>
    have ne : n ≠ name := by
      intro e
      have hm := arg_reserved arg
      rw [e, h.user] at hm
      cases hm
    have old := List.all_eq_true.mp hold _ (hx.resolve_left ne)
    have hp : Untouched o act name (Place.binding act n).root :=
      ⟨by simp [Place.binding], by simp [Place.binding, ne]⟩
    simp only [arg, Bool.not_true, Bool.false_or] at old
    simp only [h.binding ne, arg, Bool.not_true, Bool.false_or]
    cases hx' : u.root? (.binding act n) with
    | none => cases (List.range b.params.length).find? (tempName "arg" · == n) <;> rfl
    | some held =>
      have eq := h.selected (h.passed_targets (by simp [arg]) hx') tc
      cases hi : (List.range b.params.length).find? (tempName "arg" · == n) with
      | none => simpa only [hx', hi] using old
      | some i =>
        have keep (live : selectorRootsLive u held = true) := (h.selector_roots own live).2
        cases he : b.params[i]? with
        | none => cases held <;> simpa only [hx', hi, he] using old
        | some param =>
          obtain ⟨x, ty, mode⟩ := param
          cases mode <;> cases held <;>
            simp only [hx', hi, he, h.fit (p := Place.binding act n) hp, eq, Bool.and_eq_true] at old ⊢
          all_goals first | exact old | exact ⟨old.1, keep old.2⟩

omit [DecidableEq Ty] in
theorem apart (b : Body Ty) : rowsApartHeld v b act = rowsApartHeld u b act := by
  have same (x n : String)
      (hn : n ∈ entryName x :: ((b.params.findIdx? (·.1 == x)).map (tempName "arg")).toList) :
      v.root? (.binding act n) = u.root? (.binding act n) := by
    rcases List.mem_cons.mp hn with rfl | hn
    · exact h.machine (entry_machine x)
    cases hi : b.params.findIdx? (·.1 == x) with
    | none => simp [hi] at hn
    | some i =>
      have he : n = tempName "arg" i := by simpa [hi] using hn
      subst n
      exact h.machine (argument_machine i)
  unfold rowsApartHeld
  apply own_all_congr
  intro e _
  apply congrArg (fun x => (e.cat != .writes) || x)
  apply own_all_congr
  intro e' _
  apply congrArg (fun x => (e'.path.param == e.path.param) || x)
  apply own_all_congr
  rintro ⟨n, m⟩ hm
  obtain ⟨ha, hb⟩ := List.of_mem_zip hm
  simp only [same e.path.param n ha, same e'.path.param m hb]

/-- Use the same selection for the holder's type, fit and trace validity.
The trace test also examines the base when the list of targets is empty. -/
theorem holder {after : History} (dest : Receiver rootTy b out act name ty)
    (resultFit : fitsTy tc ty value = true) (paths : WholeTargets tc val u act out name)
    (before : frameAgrees tc val u t rootTy b act [Place.binding act name] [] out = true)
    (s a : StrandId) (trace : after = createdTrace t s a o (Place.binding act name) ∨
      after = t.push ⟨s, written (Place.binding act name), a, false⟩)
    (z : Holder Ty) (hm : z ∈ out.holders) (hv : z.invalid = none) :
    holderTyped tc v rootTy b act z = true ∧
    ∃ x ts, v.root? (.binding act z.name) = some x ∧ x.targets = some ts ∧
      z.targets.any (fun l => locHolds tc val v act l ts x.base) = true ∧
      ts.all v.placeExists = true ∧
      refValid after (.binding act z.name) = true ∧
      heldFits tc v [] b z.name x = true := by
  obtain ⟨x, ts, hx, ht, locs, exist, valid, fit⟩ := holder_of_frameAgrees before hm hv
  obtain ⟨l, hl, sel⟩ := List.any_eq_true.mp locs
  obtain ⟨hr, hs, he⟩ := paths z hm hv l hl
  obtain ⟨kept, protectedPlaces⟩ := h.location hr hs (fun hn => he hn x ts hx ht sel) sel
  obtain ⟨i, last⟩ := (h.tracked.refs _ _ _ hx ht).2
  simp only [frameAgrees, refsTyped, Bool.and_eq_true, List.all_eq_true] at before
  have typed := before.1.2.1.2.2 z hm
  obtain ⟨want, decl, shape, live⟩ : ∃ want, b.decl? z.name = some (want, .ref) ∧
      selFitsExcept tc u [Place.binding act name] want x.sel? = true ∧ selectorRootsLive u x = true := by
    unfold heldFits at fit
    split at fit
    · exact ⟨_, by assumption, Bool.and_eq_true_iff.mp fit⟩
    · contradiction
  obtain ⟨away, live'⟩ := h.selector_roots before.1.1.2 live
  have valid' : refValid after (.binding act z.name) = true := by
    rcases trace with rfl | rfl
    · exact protectedPlaces.valid away last valid s a
    · exact protectedPlaces.write away last valid s a
  have ne : z.name ≠ name := by
    intro eq
    rw [eq, dest.decl] at decl
    cases decl
  simp only [hv, Option.isSome_none, Bool.false_or, holderTyped, decl] at typed
  obtain ⟨typed', fit'⟩ := h.reference dest resultFit ne hx ht protectedPlaces typed shape
  refine ⟨by simpa only [holderTyped, decl] using typed', x, ts, (h.binding ne).trans hx, ht,
    List.any_eq_true.mpr ⟨l, hl, kept⟩, List.all_eq_true.mpr ?_, valid',
    by simp only [heldFits, decl, fit', live', Bool.and_true]⟩
  intro q hq
  have ok : Untouched o act name q.root ∨ q = Place.binding act name := by
    rcases protectedPlaces with ha | ⟨rfl, _⟩
    · exact .inl (ha.1 q hq)
    · exact .inr (List.mem_singleton.mp hq)
  rw [h.existing ok]
  exact List.all_eq_true.mp exist q hq

/-- Discharge the one exemption left by the row. No release is pending. -/
theorem agrees {after : History} (dest : Receiver rootTy b out act name ty)
    (resultFit : fitsTy tc ty value = true) (paths : WholeTargets tc val u act out name)
    (before : frameAgrees tc val u t rootTy b act [Place.binding act name] [] out = true)
    (s a : StrandId) (trace : after = createdTrace t s a o (Place.binding act name) ∨
      after = t.push ⟨s, written (Place.binding act name), a, false⟩) :
    frameAgrees tc val v after rootTy b act [] [] out = true := by
  have kept := h.holder dest resultFit paths before s a trace
  simp only [frameAgrees, refsTyped, fitsIn, Bool.and_eq_true] at before ⊢
  obtain ⟨⟨⟨⟨⟨live, entry⟩, temps⟩, owners⟩, ⟨⟨apart, entries, _⟩, wf⟩⟩, _⟩ := before
  rw [h.entry_fit, h.apart, h.entries_typed]
  refine ⟨⟨⟨⟨⟨h.live_fit dest resultFit live, entry⟩, h.temporaries owners temps⟩, h.owners dest owners⟩,
    ⟨⟨apart, entries, List.all_eq_true.mpr ?_⟩, ?_⟩⟩, List.all_eq_true.mpr ?_⟩
  · intro z hz
    cases hv : z.invalid with
    | some => rfl
    | none => exact (kept z hz hv).1
  · rcases h.stores with rfl | ⟨_, rfl⟩
    · exact held_set _ _ wf
    · exact held_set _ _ (held_set _ _ wf)
  · intro z hz
    cases hv : z.invalid with
    | some => rfl
    | none =>
      obtain ⟨_, x, ts, hx, ht, sel, exist, valid, fit⟩ := kept z hz hv
      simp only [Option.isSome_none, Bool.false_or, hx, ht, Bool.and_eq_true]
      exact ⟨⟨⟨sel, exist⟩, valid⟩, fit⟩

end Installed

/-- Read the two writes and their records from the creation that committed.
The reachability argument applies to the pre-step machine. -/
theorem installed_at (wf : ReachableWellFormed) {R : Realized C P Ty} (hseq : R.prog.sequential = true)
    {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {store : Store} {es : List RowEvent}
    {w : Owned → List ObjId} {x : Owned} {n : P}
    (hf : R.StepFrom m s st m') (run : RunningFrame R.code R.env m s st f)
    (hfr : st.frames = f :: callers)
    (res : R.result m st f = .ok store es (.create .shared w x (Place.binding f.act name) n))
    (user : machineName name = false) (outside : passedRefsOutside store f.act = true) :
    let o := (f.origin, (m.counts f.origin).creations)
    let row := m.afterRow s store es
    Installed o f.act name store m'.store row.trace (.handle o) ∧
      m'.trace = createdTrace row.trace st.id (row.originOf st.id) o (Place.binding f.act name) := by
  have hp := run.2.2.2.1
  have hm := run.2.2.2.2.1
  have real := hf.1.1
  have tracked := at_creation wf hseq (origins (R := R) hseq real) real run res
  have put := (create_after hseq hf hp hm hfr res).1
  rw [Place.binding, Store.put_root] at put
  refine ⟨⟨.inr ⟨x, (Option.some.inj put).symm⟩, tracked, outside, user⟩, ?_⟩
  obtain ⟨mc, _, hmc, he⟩ := create_machine hf hp hm hfr res
  have noRedirect : st.redirect = [] :=
    (stepFrom_reaches hseq hf).2 st (by rw [(stepFrom_strands hseq hf).1]; simp)
  rw [Strand.reached_nil noRedirect, Machine.afterRow_counts] at hmc
  have recOn := (Machine.afterRow_record m s store es).trans hf.2.1.1
  have trace : m'.trace = mc.trace := by rw [he]; rfl
  exact trace.trans (creation_trace recOn hmc)

end Creation

open Creation in
/-- `CreateStepAgrees` for one sequential program: a
shared creation keeps the running frame after both writes. The row and the
waiting frames enter through their own obligations, and the bound on object
identities through the reachable machine's well-formedness. The run's one
strand (`reached_shape`) is what the proof reads, so of a program that is
not sequential the statement stays open. -/
theorem createStepAgrees_of_obligations
    (row : RowEventsAgreeShared) (suspended : SuspendedFramesAgree)
    (waiting : CreateKeepsSuspended) (wf : ReachableWellFormed)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (hseq : R.prog.sequential = true)
    (m m' : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (callers : List (Frame P))
    (store : Store) (es : List RowEvent) (w : Owned → List ObjId) (x : Owned) (d : Place) (n : P) :
    R.StepFrom m s st m' → st.pending = [] → st.mode = .run → st.frames = f :: callers →
    R.result m st f = .ok store es (.create .shared w x d n) → R.AllAgree m' := by
  intro hf hp hm hfr res
  have real := hf.1.1
  obtain ⟨_, _, hss⟩ := stepBy_next hf.2.2.2.1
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
  have rest := suspended C P Ty R m s st f callers store es _ hf.1 run hfr before.1 before.2 hf.2.2.2.2.2 res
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
    (ordinary form last) state out hag (Realized.shares_of_running hf.2.2.2.2.1 run point hb state)
    hf.2.2.2.2.2 res
  obtain ⟨ty', dest⟩ := destination (R := R) (callers := callers) (store := store) hseq real point hb hn form last state out
  rw [← hfr] at dest
  have outside : passedRefsOutside store f.act = true := by
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at after
    exact after.1.2.2.1
  obtain ⟨install, trace⟩ := installed_at wf hseq hf run hfr res dest.user outside
  refine finish hseq hf hp hm hfr res point hb hn next edge out ?_ kept
  rw [Realized.rootTy_store hseq st.frames m'.store store]
  exact install.agrees dest.toReceiver (by simp [fitsTy, fitsF, dest.handle]) dest.whole
    after st.id _ (.inl trace)

end Kernel
