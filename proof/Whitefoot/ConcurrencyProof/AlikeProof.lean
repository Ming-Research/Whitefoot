import Whitefoot.ConcurrencyLemmas
import Whitefoot.Reachability
import Whitefoot.StepCongr

/-!
# A step from two alike machines

Two alike machines an execution reaches (`Machine.Alike`) take the same step
of every source, to alike machines, with alike events. The walk over the
step function is `StepCongr.lean`'s; this file shows that the relation `Like`
gives every read a step makes and is kept by every operation a step is made
of (`likeCongr`).

`Like` holds more than `Machine.Alike`: the lists of roots and of strands are
permutations of each other, since a step scans both, and each trace is the
one the step started from followed by alike events, since the host's
production marks the events added since then. `Machine.Alike.like` gives both
from the distinct keys of a reached machine, and `Like.out` goes back.

`sameRespectsSteps` of part L1 and `alikeRespectsSteps` of part L12 follow.
-/

namespace Kernel
namespace AlikeProof

open StepCongr FrameStep

variable {C P : Type} {a b m n : Machine P} {ta tb : List Event} {s t : Store}

/-! ## Lists with the same members -/

theorem perm_of_mem {α : Type} : ∀ {l l' : List α}, l.Nodup → l'.Nodup → (∀ x, x ∈ l ↔ x ∈ l') → l.Perm l'
  | [], [], _, _, _ => .refl _
  | [], y :: _, _, _, e => by cases (e y).mpr List.mem_cons_self
  | x :: xs, l', h, h', e => by
    obtain ⟨u, v, rfl⟩ := List.append_of_mem ((e x).mp List.mem_cons_self)
    have p : (u ++ x :: v).Perm (x :: (u ++ v)) := List.perm_middle
    have h'' := p.nodup_iff.mp h'
    rw [List.nodup_cons] at h h''
    refine (List.Perm.cons x (perm_of_mem h.2 h''.2 fun y => ?_)).trans p.symm
    have ey := (e y).trans p.mem_iff
    constructor
    · intro hy
      rcases List.mem_cons.mp (ey.mp (List.mem_cons_of_mem _ hy)) with rfl | hm
      · exact absurd hy h.1
      · exact hm
    · intro hy
      rcases List.mem_cons.mp (ey.mpr (List.mem_cons_of_mem _ hy)) with rfl | hm
      · exact absurd hy h''.1
      · exact hm

theorem nodup_of_map {α β : Type} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 (List.mem_map_of_mem hx), nodup_of_map f h.2⟩

/-- A lookup by key past the same new entries. -/
theorem lookup_append {α β : Type} [BEq α] {l l' : List (α × β)} (e : List (α × β)) (i : α)
    (h : (l.find? (·.1 == i)).map (·.2) = (l'.find? (·.1 == i)).map (·.2)) :
    ((l ++ e).find? (·.1 == i)).map (·.2) = ((l' ++ e).find? (·.1 == i)).map (·.2) := by
  rw [List.find?_append, List.find?_append]
  cases hx : l.find? (·.1 == i) with
  | none =>
    cases hy : l'.find? (·.1 == i) with
    | none => rfl
    | some y => rw [hx, hy] at h; cases h
  | some x =>
    cases hy : l'.find? (·.1 == i) with
    | none => rw [hx, hy] at h; cases h
    | some y => rw [hx, hy] at h; exact h

/-! ## Stores -/

theorem mem_roots (nd : (s.roots.map (·.1)).Nodup) (x : Root × Held) :
    x ∈ s.roots ↔ s.root? x.1 = some x.2 := by
  constructor
  · exact Store.root?_of_mem nd
  · intro h
    unfold Store.root? at h
    cases hf : s.roots.find? (·.1 == x.1) with
    | none => rw [hf] at h; cases h
    | some y =>
      rw [hf] at h
      have e : y.1 = x.1 := by simpa using List.find?_some hf
      have e' : y.2 = x.2 := Option.some.inj h
      rw [show x = y from Prod.ext e.symm e'.symm]
      exact List.mem_of_find?_eq_some hf

theorem storeLike_set (h : StoreLike s t) (r : Root) (v : Option Held) :
    StoreLike (s.setRoot r v) (t.setRoot r v) where
  roots := by
    cases v with
    | none => exact h.roots.filter _
    | some v => exact (h.roots.filter _).cons _
  root? := by
    intro r'
    by_cases e : r' = r
    · rw [e, Store.root?_setRoot_self, Store.root?_setRoot_self]
    · rw [Store.root?_setRoot_other _ _ e, Store.root?_setRoot_other _ _ e, h.root?]
  acts := by
    intro x
    rw [setRoot_acts, setRoot_acts]
    exact h.acts x

theorem storeLike_drop (h : StoreLike s t) (act : ActId) :
    StoreLike (s.dropActivation act) (t.dropActivation act) where
  roots := h.roots.filter _
  root? := by
    intro r
    by_cases hr : ∃ n, r = .binding act n
    · obtain ⟨n, rfl⟩ := hr
      rw [root?_drop_self, root?_drop_self]
    · rw [root?_drop_other _ _ (fun n e => hr ⟨n, e⟩), root?_drop_other _ _ (fun n e => hr ⟨n, e⟩), h.root?]
  acts := by
    intro x
    rw [mem_drop, mem_drop, h.acts]

theorem likeStores : StoreCongr StoreLike where
  like h := h
  setRoot := storeLike_set
  begins h act := by
    refine ⟨h.roots, h.root?, fun x => ?_⟩
    show x ∈ act :: _ ↔ x ∈ act :: _
    rw [List.mem_cons, List.mem_cons, h.acts]

/-! ## Events that end scopes with their roots in another order -/

/-- The same kinds of events, the roots of a scope end in any order. -/
inductive KindsLike : List EvKind → List EvKind → Prop
  | nil : KindsLike [] []
  | same (k : EvKind) {l l' : List EvKind} (h : KindsLike l l') : KindsLike (k :: l) (k :: l')
  | ends {rs rs' : List Root} (p : rs.Perm rs') {l l' : List EvKind} (h : KindsLike l l') :
      KindsLike (.scopeEnd rs :: l) (.scopeEnd rs' :: l')

theorem KindsLike.refl : ∀ l : List EvKind, KindsLike l l
  | [] => .nil
  | k :: l => .same k (KindsLike.refl l)

theorem KindsLike.append {k k' l l' : List EvKind} (h : KindsLike k k') (g : KindsLike l l') :
    KindsLike (k ++ l) (k' ++ l') := by
  induction h with
  | nil => exact g
  | same k _ ih => exact .same k ih
  | ends p _ ih => exact .ends p ih

theorem KindsLike.shapes {ks ks' : List EvKind} (h : KindsLike ks ks') (x o : StrandId) :
    (ks.map fun k => ({ strand := x, kind := k, origin := o } : Event)).map Event.shape =
      (ks'.map fun k => ({ strand := x, kind := k, origin := o } : Event)).map Event.shape := by
  induction h with
  | nil => rfl
  | same k _ ih => simp only [List.map_cons, ih]
  | ends p _ ih =>
    simp only [List.map_cons, ih]
    exact congrArg (· :: _) (Prod.ext rfl (funext fun r => p.count_eq r))

/-- The bindings ended after a scope end: those before it and the bindings it
names. -/
theorem mem_scopeEnd (r : Root) : ∀ (rs A : List Root), r ∈ Machine.noteBindingEvent A (.scopeEnd rs) ↔
    r ∈ A ∨ (r ∈ rs ∧ ∃ act name, r = .binding act name)
  | [], A => by
    show r ∈ A ↔ _
    simp
  | x :: xs, A => by
    have ih := mem_scopeEnd r xs
    by_cases hx : ∃ act name, x = .binding act name
    · obtain ⟨act, name, rfl⟩ := hx
      have step : r ∈ (if A.contains (Root.binding act name) then A else .binding act name :: A) ↔
          r ∈ A ∨ r = .binding act name := by
        split
        · rename_i hc
          constructor
          · exact .inl
          · rintro (h | rfl)
            · exact h
            · exact List.contains_iff_mem.mp hc
        · rw [List.mem_cons]
          exact Or.comm
      refine (ih (if A.contains (Root.binding act name) then A else .binding act name :: A)).trans
        ((or_congr step Iff.rfl).trans ?_)
      constructor
      · rintro ((h | e) | ⟨h, e⟩)
        · exact .inl h
        · exact .inr ⟨e ▸ List.mem_cons_self, act, name, e⟩
        · exact .inr ⟨List.mem_cons_of_mem _ h, e⟩
      · rintro (h | ⟨h, e⟩)
        · exact .inl (.inl h)
        · rcases List.mem_cons.mp h with h | h
          · exact .inl (.inr h)
          · exact .inr ⟨h, e⟩
    · have same : Machine.noteBindingEvent A (.scopeEnd (x :: xs)) =
          Machine.noteBindingEvent A (.scopeEnd xs) := by
        cases x <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hx
      rw [same, ih]
      refine or_congr Iff.rfl (and_congr_left fun e => ?_)
      rw [List.mem_cons]
      constructor
      · exact .inr
      · rintro (h | h)
        · exact absurd (h ▸ e) hx
        · exact h

theorem mem_note {A B : List Root} (h : ∀ r, r ∈ A ↔ r ∈ B) (k : EvKind) (r : Root) :
    r ∈ Machine.noteBindingEvent A k ↔ r ∈ Machine.noteBindingEvent B k := by
  cases k with
  | scopeEnd rs => rw [mem_scopeEnd, mem_scopeEnd, h]
  | access x =>
    simp only [Machine.noteBindingEvent]
    split
    · rw [List.mem_filter, List.mem_filter, h]
    · exact h r
  | refBind =>
    simp only [Machine.noteBindingEvent]
    rw [List.mem_filter, List.mem_filter, h]
  | _ => exact h r

theorem KindsLike.notes {ks ks' : List EvKind} (g : KindsLike ks ks') :
    ∀ {A B : List Root}, (∀ r, r ∈ A ↔ r ∈ B) →
      ∀ r, r ∈ ks.foldl Machine.noteBindingEvent A ↔ r ∈ ks'.foldl Machine.noteBindingEvent B := by
  induction g with
  | nil => exact fun h => h
  | same k _ ih => exact fun h => ih (mem_note h k)
  | ends p _ ih =>
    refine fun h => ih fun r => ?_
    rw [mem_scopeEnd, mem_scopeEnd, h, p.mem_iff]

/-! ## Machines -/

/-- Two machines a step has built so far from two whose traces were `ta` and
`tb`: they hold the same state whatever the order of their lists, and have
added alike events. -/
structure Like (ta tb : List Event) (a b : Machine P) : Prop where
  store : StoreLike a.store b.store
  bindingEnds : ∀ r, r ∈ a.endedBindings ↔ r ∈ b.endedBindings
  objects : ∀ o, a.obj? o = b.obj? o
  walks : ∀ o, a.walk? o = b.walk? o
  counts : ∀ o, a.counts o = b.counts o
  order : a.strands.Perm b.strands
  strands : ∀ x, a.strand? x = b.strand? x
  members : ∀ x, x ∈ a.members ↔ x ∈ b.members
  record : a.record = b.record
  ended : a.ended = b.ended
  shared : a.shared = b.shared
  hostDone : a.hostDone = b.hostDone
  ends : a.ends = b.ends
  trace : ∃ ea eb, a.trace.toList = ta ++ ea ∧ b.trace.toList = tb ++ eb ∧
    ea.map Event.shape = eb.map Event.shape

theorem strand?_set (m : Machine P) (st : Strand P) (x : StrandId) :
    (m.setStrand st).strand? x = (m.strand? x).map fun y => if y.id == st.id then st else y := by
  have key : ((fun y : Strand P => y.id == x) ∘ fun y => if y.id == st.id then st else y) =
      fun y => y.id == x := by
    funext y
    simp only [Function.comp_apply]
    split
    · rename_i e
      rw [beq_iff_eq.mp e]
    · rfl
  show (m.strands.map _).find? (fun y : Strand P => y.id == x) = _
  rw [List.find?_map, key]
  rfl

theorem obj?_set (m : Machine P) (o i : ObjId) (v : Obj) :
    (m.setObj o v).obj? i = (m.obj? i).map fun x => if i = o then v else x := by
  let update := fun (p : ObjId × Obj) => if p.1 == o then (p.1, v) else p
  have key : ((fun p : ObjId × Obj => p.1 == i) ∘ update) = (fun p => p.1 == i) := by
    funext p
    simp only [Function.comp_apply, update]
    split <;> rfl
  change ((m.objects.map update).find? (·.1 == i)).map (·.2) =
    ((m.objects.find? (·.1 == i)).map (·.2)).map _
  rw [List.find?_map, key]
  cases hf : m.objects.find? (·.1 == i) with
  | none => rfl
  | some p =>
    have hp : p.1 = i := by simpa using List.find?_some hf
    subst hp
    by_cases e : p.1 = o <;> simp [update, e]

theorem Like.origin (h : Like ta tb a b) (x : StrandId) : a.originOf x = b.originOf x := by
  unfold Machine.originOf
  rw [h.strands]

theorem Like.emits (h : Like ta tb a b) (x : StrandId) {ks ks' : List EvKind} (g : KindsLike ks ks') :
    Like ta tb (a.emit x ks) (b.emit x ks') := by
  have hn : Like ta tb (a.noteBindings ks) (b.noteBindings ks') :=
    { h with bindingEnds := g.notes h.bindingEnds }
  by_cases ha : a.record = true
  · have hb : b.record = true := h.record.symm.trans ha
    rw [emit_eq a x ks ha, emit_eq b x ks' hb]
    obtain ⟨ea, eb, ht, hu, he⟩ := h.trace
    refine { hn with trace := ⟨ea ++ emitted a x ks, eb ++ emitted b x ks', ?_, ?_, ?_⟩ }
    · show (a.trace ++ (emitted a x ks).toArray).toList = _
      rw [trace_toList_append, ht, List.append_assoc]
    · show (b.trace ++ (emitted b x ks').toArray).toList = _
      rw [trace_toList_append, hu, List.append_assoc]
    · unfold emitted
      rw [List.map_append, List.map_append, he, h.origin, g.shapes]
  · have hb : ¬ b.record = true := fun e => ha (h.record.trans e)
    have ea : a.emit x ks = a.noteBindings ks := ite_eq_right ha
    have eb : b.emit x ks' = b.noteBindings ks' := ite_eq_right hb
    rw [ea, eb]
    exact hn

theorem Like.leaves (h : Like ta tb a b) (act : ActId) :
    KindsLike (activationEnd a act) (activationEnd b act) := by
  have e : (fun r => !a.endedBindings.contains r) = fun r => !b.endedBindings.contains r := by
    funext r
    congr 1
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact h.bindingEnds r
  have p : ((a.store.activationRoots act).filter fun r => !a.endedBindings.contains r).Perm
      ((b.store.activationRoots act).filter fun r => !b.endedBindings.contains r) := by
    rw [e]
    exact (h.store.roots.filterMap _).filter _
  unfold activationEnd
  generalize (a.store.activationRoots act).filter (fun r => !a.endedBindings.contains r) = l at p ⊢
  generalize (b.store.activationRoots act).filter (fun r => !b.endedBindings.contains r) = l' at p ⊢
  cases l with
  | nil =>
    cases p.nil_eq
    exact .nil
  | cons x xs =>
    cases l' with
    | nil => cases p.symm.nil_eq
    | cons y ys => exact .ends p .nil

theorem Like.drop (h : Like ta tb a b) (act : ActId) :
    Like ta tb (a.dropActivation act) (b.dropActivation act) :=
  { h with
    store := storeLike_drop h.store act
    bindingEnds := fun r => by
      show r ∈ a.endedBindings.filter _ ↔ r ∈ b.endedBindings.filter _
      rw [List.mem_filter, List.mem_filter, h.bindingEnds] }

theorem Like.drops (h : Like ta tb a b) (acts : List ActId) :
    Like ta tb (a.dropActivations acts) (b.dropActivations acts) := by
  induction acts generalizing a b with
  | nil => exact h
  | cons act rest ih => exact ih (h.drop act)

theorem Like.set (h : Like ta tb a b) (st : Strand P) : Like ta tb (a.setStrand st) (b.setStrand st) :=
  { h with
    order := h.order.map _
    strands := fun x => by rw [strand?_set, strand?_set, h.strands] }

theorem Like.commits (h : Like ta tb a b) (es : List Effect) : Like ta tb (commit a es) (commit b es) :=
  { h with
    shared := congrArg (· + es.count .shared) h.shared
    hostDone := congrArg (· + es.count .host) h.hostDone
    ends := congrArg (· + es.count .ending) h.ends }

/-- Every read a step makes agrees in two such machines, and every operation
a step is made of keeps them so. -/
theorem likeCongr (s : StrandId) :
    Congr (P := P) s (Like ta tb) StoreLike (fun j k => j = k) where
  stores := likeStores
  next h := congrArg (· + 1) h
  store h := h.store
  obj h := h.objects
  walk h := h.walks
  counts h := h.counts
  lookup {a b} h x := by
    rw [h.strands x]
    cases b.strand? x with
    | none => exact .absent
    | some st => exact .found st st.steps rfl
  busy h x o := any_of_perm h.order _
  ended h := h.ended
  shared h := h.shared
  hostDone h := h.hostDone
  ends h := h.ends
  withStore h hT := { h with store := hT }
  finish h v := { h with ended := rfl }
  setObj {_ _} h {o _} _ v _ := { h with objects := fun i => by rw [obj?_set, obj?_set, h.objects] }
  newObj h o v w :=
    { h with
      objects := fun i => lookup_append [(o, v)] i (h.objects i)
      walks := fun i => lookup_append [(o, w)] i (h.walks i) }
  setCounts {a b} h x c :=
    { h with
      counts := fun y => by
        by_cases e : y = x
        · rw [e, StepWalk.counts_setCounts, StepWalk.counts_setCounts]
        · rw [StepWalk.counts_setCounts_other _ _ e, StepWalk.counts_setCounts_other _ _ e, h.counts] }
  push {a b} h st :=
    { h with
      order := h.order.append_right _
      strands := fun x => by
        show (a.strands ++ [st]).find? _ = (b.strands ++ [st]).find? _
        rw [List.find?_append, List.find?_append,
          show a.strands.find? (·.id == x) = b.strands.find? (·.id == x) from h.strands x] }
  key h x :=
    { h with
      members := fun y => by
        show y ∈ _ ++ [x] ↔ y ∈ _ ++ [x]
        rw [List.mem_append, List.mem_append, h.members] }
  set {_ _} h {x y} hs _ := by
    obtain ⟨k, rfl, rfl⟩ := hs
    exact h.set y
  emit h ks := h.emits s (.refl ks)
  emitEnds h acts := by
    apply h.emits s
    induction acts with
    | nil => exact .nil
    | cons act rest ih =>
      rw [List.flatMap_cons, List.flatMap_cons]
      exact (h.leaves act).append ih
  drops h := h.drops
  commits h := h.commits

/-! ## The host's steps -/

theorem shape_mark (e : Event) : Event.shape { e with byHost := true } =
    ({ e.shape.1 with byHost := true }, e.shape.2) := by
  obtain ⟨_, k, _, _⟩ := e
  cases k <;> rfl

theorem shapes_mark (l : List Event) : (l.map fun e => { e with byHost := true }).map Event.shape =
    (l.map Event.shape).map fun x => ({ x.1 with byHost := true }, x.2) := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun e _ => shape_mark e

theorem Like.mark (h : Like a.trace.toList b.trace.toList m n) :
    Like a.trace.toList b.trace.toList (m.markHost a.trace.size) (n.markHost b.trace.size) := by
  obtain ⟨ea, eb, ht, hu, he⟩ := h.trace
  exact { h with
    trace := ⟨_, _, Machine.markHost_append ht, Machine.markHost_append hu,
      by rw [shapes_mark, shapes_mark, he]⟩ }

theorem Like.terminate (h : Like ta tb a b) (env : Env) :
    (terminateStep env a = none ∧ terminateStep env b = none) ∨
      ∃ m n, Like ta tb m n ∧ terminateStep env a = some m ∧ terminateStep env b = some n := by
  unfold terminateStep
  rw [h.hostDone]
  split
  · rename_i k status _
    split
    · refine .inr ⟨_, _, ?_, rfl, rfl⟩
      apply Like.commits
      let e : Event := { strand := [], kind := .hostTermination status, origin := [], byHost := true }
      have trace : ∃ ea eb, (if a.record then a.trace.push e else a.trace).toList = ta ++ ea ∧
          (if b.record then b.trace.push e else b.trace).toList = tb ++ eb ∧
          ea.map Event.shape = eb.map Event.shape := by
        obtain ⟨ea, eb, ht, hu, he⟩ := h.trace
        rw [← h.record]
        cases a.record with
        | false => exact ⟨ea, eb, ht, hu, he⟩
        | true =>
          refine ⟨ea ++ [e], eb ++ [e], ?_, ?_, by rw [List.map_append, List.map_append, he]⟩
          · rw [ite_eq_left rfl, Array.toList_push, ht, List.append_assoc]
          · rw [ite_eq_left rfl, Array.toList_push, hu, List.append_assoc]
      exact { h with ended := rfl, hostDone := rfl, trace := trace }
    · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

/-! ## A step of any source -/

theorem Like.step [Code C P] (h : Like a.trace.toList b.trace.toList a b) (c : C) (env : Env)
    (src : StepSource) :
    (stepAt c env a src = none ∧ stepAt c env b src = none) ∨
      ∃ m n, Like a.trace.toList b.trace.toList m n ∧ stepAt c env a src = some m ∧
        stepAt c env b src = some n := by
  have hx : a.exhausted env = b.exhausted env := any_of_perm h.order _
  have hm : a.hostMay env = b.hostMay env := by simp only [Machine.hostMay, h.ended, hx]
  cases src with
  | strand s => exact (likeCongr s).by h c env hx
  | host s =>
    simp only [stepAt, hm]
    split
    · rcases (likeCongr s).production h env with none | ⟨m, n, st, k, md, g, hk, _, pa, pb⟩
      · exact .inl none
      · subst hk
        exact .inr ⟨_, _, (g.mark.set { st with mode := md }).commits _, pa, pb⟩
    · exact .inl ⟨rfl, rfl⟩
  | terminate =>
    simp only [stepAt, hm]
    split
    · exact h.terminate env
    · exact .inl ⟨rfl, rfl⟩

/-- What makes the lists of two alike machines permutations of each other:
no root and no strand is listed twice. -/
def Distinct (m : Machine P) : Prop :=
  (m.store.roots.map (·.1)).Nodup ∧ (m.strands.map (·.id)).Nodup

theorem distinct_of_reaches [Code C P] {c : C} {env : Env} (path : Reaches c env (Machine.start c) m) :
    Distinct m :=
  have h := reachableWellFormed C P c env m path
  ⟨h.2.1, h.1⟩

theorem _root_.Kernel.Machine.Alike.like (h : Machine.Alike m n) (hm : Distinct m) (hn : Distinct n) :
    Like m.trace.toList n.trace.toList m n where
  store :=
    { roots := perm_of_mem (nodup_of_map _ hm.1) (nodup_of_map _ hn.1) fun x => by
        rw [mem_roots hm.1, mem_roots hn.1, h.store]
      root? := h.store
      acts := h.acts }
  bindingEnds := h.bindingEnds
  objects := h.objects
  walks := h.walks
  counts := h.counts
  order := perm_of_mem (nodup_of_map _ hm.2) (nodup_of_map _ hn.2) fun x =>
    ⟨fun hx => List.mem_of_find?_eq_some
        (((h.strands x.id).symm.trans (OwnStep.find?_of_nodup hm.2 hx) : n.strand? x.id = some x)),
      fun hx => List.mem_of_find?_eq_some
        (((h.strands x.id).trans (OwnStep.find?_of_nodup hn.2 hx) : m.strand? x.id = some x))⟩
  strands := h.strands
  members := h.members
  record := h.record
  ended := h.ended
  shared := h.shared
  hostDone := h.hostDone
  ends := h.ends
  trace := ⟨[], [], (List.append_nil _).symm, (List.append_nil _).symm, rfl⟩

/-- What a step from two alike machines leaves: alike machines, with alike
events of the step, and the same external history where it was the same. -/
theorem Like.out (h : Machine.Alike a b) (k : Like a.trace.toList b.trace.toList m n) :
    Machine.Alike m n ∧ EventsAlike (stepEvents a m) (stepEvents b n) ∧
      (history a.trace = history b.trace → history m.trace = history n.trace) := by
  obtain ⟨ea, eb, ht, hu, he⟩ := k.trace
  refine ⟨⟨k.store.root?, k.store.acts, k.bindingEnds, k.objects, k.walks, k.strands, k.counts, k.members,
    k.record, k.ended, k.shared, k.hostDone, k.ends, fun s => eventsAlike_iff.mpr ?_⟩,
    eventsAlike_iff.mpr ?_, fun same => ?_⟩
  · have old := eventsAlike_iff.mp (h.events s)
    have hk : ∀ e : Event, (e.key.source == StepSource.strand s) = (e.source == .strand s) := fun e => by
      rw [Event.source_key]
    unfold strandEvents at old ⊢
    rw [ht, hu, List.filter_append, List.filter_append, List.map_append, List.map_append, old,
      shapes_filter (fun e => e.source == .strand s) hk ea,
      shapes_filter (fun e => e.source == .strand s) hk eb, he]
  · unfold stepEvents
    rw [ht, hu, ← Array.length_toList, ← Array.length_toList, List.drop_left, List.drop_left]
    exact he
  · unfold history at same ⊢
    rw [ht, hu, List.filter_append, List.filter_append, same, host_of_shapes he]

/-- A source's step from one of two alike machines, both reached, is taken
from the other. -/
theorem steps [Code C P] {c : C} {env : Env} (ga : Good c env a) (gb : Good c env b)
    (h : Machine.Alike a b) {env' : Env} {src : StepSource} (step : stepAt c env' a src = some m) :
    ∃ n, stepAt c env' b src = some n ∧ Machine.Alike m n ∧ EventsAlike (stepEvents a m) (stepEvents b n) ∧
      (history a.trace = history b.trace → history m.trace = history n.trace) := by
  have start := h.like (distinct_of_reaches ga.reached) (distinct_of_reaches gb.reached)
  rcases start.step c env' src with ⟨none, _⟩ | ⟨m', n, k, ha, hb⟩
  · rw [none] at step
    cases step
  · rw [ha] at step
    cases step
    exact ⟨n, hb, k.out h⟩

end AlikeProof

theorem sameRespectsSteps : SameRespectsSteps := by
  intro C P _ c env m m' n a g g' h step
  obtain ⟨n', step', alike, _, external⟩ := AlikeProof.steps g g' h.toAlike step
  exact ⟨n', step', alike, external h.external⟩

theorem Machine.Alike.testsGuard {P : Type} {m n : Machine P} (h : Machine.Alike m n) (s : StrandId) :
    m.testsGuard s = n.testsGuard s := by
  unfold Machine.testsGuard
  rw [h.strands]

theorem alikeRespectsSteps : AlikeRespectsSteps := by
  intro C P _ c env m m' n src g g' h step
  obtain ⟨n', step', alike, events, _⟩ := AlikeProof.steps g g' h step
  refine ⟨n', step', ⟨rfl, events.symm, ?_⟩, alike⟩
  cases src with
  | strand s => exact (h.testsGuard s).symm
  | _ => rfl

end Kernel
