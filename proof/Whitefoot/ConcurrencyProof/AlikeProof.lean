module

public import Whitefoot.ConcurrencyProof.CleanupMachines
public import Whitefoot.ConcurrencyProof.FrameReads
public import Whitefoot.Reachability
public import Whitefoot.Unrecorded

/-!
# A step from two alike machines

Two alike machines an execution reaches (`Machine.Alike`) take the same step
of every source, to alike machines, with alike events. The walk over the
step function is `StepCongr.lean`'s; this file shows that the relation `Like`
gives every read a step makes and is kept by every operation a step is made
of (`likeCongr`).

`Like` holds more than `Machine.Alike`: the lists of roots, of activations,
of objects and of strands are permutations of each other, since a step scans
some of them and since none then lists a name twice where the other lists none
(`Like.distinct`); and each trace is the one the step started from followed by
alike events, since the host's production marks the events added since then.
`Machine.Alike.like` gives both from the distinct names of a reached machine,
and `Like.out` goes back. The window records are left out, so rows may record
different things in the two (`StepCongr.looseRows`).

How the two counts of a strand's steps are related is a parameter `ok` of
`Like`: `Eq` between alike machines, and nothing between machines that differ
in which strand did a cleanup (`EquivalentSteps.lean`). A step reads those
counts in the test of exhaustion alone.

`sameRespectsSteps` of part L1 and `alikeRespectsSteps` of part L12 follow.
-/

@[expose] public section


namespace Kernel
namespace AlikeProof

open StepCongr FrameStep
open FrameReads (KindsAlike mem_notes)

variable {C P : Type} {a b m n : Machine P} {ta tb : List Event} {s t : Store} {ok : Nat → Nat → Prop}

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

/-- Two stores with the same contents that list each activation as often. -/
structure SameLists (s t : Store) : Prop extends StoreLike s t where
  listed : s.acts.Perm t.acts

theorem sameLists_set (h : SameLists s t) (r : Root) (v : Option Held) :
    SameLists (s.setRoot r v) (t.setRoot r v) where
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
  listed := by
    rw [setRoot_acts, setRoot_acts]
    exact h.listed

theorem sameLists_drop (h : SameLists s t) (act : ActId) :
    SameLists (s.dropActivation act) (t.dropActivation act) where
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
  listed := h.listed.filter _

theorem likeStores : StoreCongr SameLists where
  like h := h.toStoreLike
  setRoot := sameLists_set
  begins h act := by
    refine ⟨⟨h.roots, h.root?, fun x => ?_⟩, h.listed.cons act⟩
    show x ∈ act :: _ ↔ x ∈ act :: _
    rw [List.mem_cons, List.mem_cons, h.acts]

/-! ## Machines -/

/-- What `ok` relates two counts of steps for a step to keep it. -/
structure Counting (ok : Nat → Nat → Prop) : Prop where
  refl : ∀ k, ok k k
  next : ∀ {j k : Nat}, ok j k → ok (j + 1) (k + 1)

theorem counting_eq : Counting (fun j k => j = k) := ⟨fun _ => rfl, fun h => congrArg (· + 1) h⟩

theorem counting_any : Counting (fun _ _ => True) := ⟨fun _ => trivial, fun _ => trivial⟩

/-- Two machines a step has built so far from two whose traces were `ta` and
`tb`: they hold the same state whatever the order of their lists, but for the
strands' counts of steps, which `ok` relates, and the window records, and have
added alike events. -/
structure Like (ok : Nat → Nat → Prop) (ta tb : List Event) (a b : Machine P) : Prop where
  store : SameLists a.store b.store
  bindingEnds : ∀ r, r ∈ a.endedBindings ↔ r ∈ b.endedBindings
  objects : ∀ o, a.obj? o = b.obj? o
  listed : a.objects.Perm b.objects
  walks : ∀ o, a.walk? o = b.walk? o
  counts : ∀ o, a.counts o = b.counts o
  order : (a.strands.map Strand.untimed).Perm (b.strands.map Strand.untimed)
  strands : ∀ x, StepCongr.Lookup ok (fun _ _ => True) (a.strand? x) (b.strand? x)
  members : ∀ x, x ∈ a.members ↔ x ∈ b.members
  record : a.record = b.record
  ended : a.ended = b.ended
  shared : a.shared = b.shared
  hostDone : a.hostDone = b.hostDone
  ends : a.ends = b.ends
  trace : ∃ ea eb, a.trace.toList = ta ++ ea ∧ b.trace.toList = tb ++ eb ∧ shapes ea = shapes eb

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

/-- Setting records alike but for their counts of steps and the window changes
they carry keeps the lists alike but for those. -/
theorem untimed_set (m : Machine P) {x y : Strand P} (same : x.untimed = y.untimed) :
    (m.setStrand x).strands.map Strand.untimed =
      (m.strands.map Strand.untimed).map fun u => if u.id == y.id then y.untimed else u := by
  show (m.strands.map _).map _ = _
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun z _ => ?_
  have id : x.id = y.id := by
    have h := congrArg Strand.id same
    exact h
  show Strand.untimed (if z.id == x.id then x else z) = if z.id == y.id then y.untimed else z.untimed
  rw [id]
  cases z.id == y.id with
  | true => exact same
  | false => rfl

theorem steps_untimed {x y : Strand P} (h : Steps ok (fun _ _ => True) x y) : x.untimed = y.untimed := by
  obtain ⟨_, _, rfl, _⟩ := h
  rfl

theorem Like.origin (h : Like ok ta tb a b) (x : StrandId) : a.originOf x = b.originOf x := by
  unfold Machine.originOf
  rcases (h.strands x).out with ⟨ha, hb⟩ | ⟨_, _, _, _, ha, hb⟩ <;> rw [ha, hb] <;> rfl

theorem Like.emits (h : Like ok ta tb a b) (x : StrandId) {ks ks' : List EvKind} (g : KindsAlike ks ks') :
    Like ok ta tb (a.emit x ks) (b.emit x ks') := by
  have hn : Like ok ta tb (a.noteBindings ks) (b.noteBindings ks') :=
    { h with bindingEnds := fun r => mem_notes g (h.bindingEnds r) }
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
      rw [shapes_append, shapes_append, he, h.origin, g.shapes]
  · have hb : ¬ b.record = true := fun e => ha (h.record.trans e)
    have ea : a.emit x ks = a.noteBindings ks := ite_eq_right ha
    have eb : b.emit x ks' = b.noteBindings ks' := ite_eq_right hb
    rw [ea, eb]
    exact hn

theorem Like.leaves (h : Like ok ta tb a b) (act : ActId) :
    KindsAlike (activationEnd a act) (activationEnd b act) := by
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
    | cons y ys => exact .scope p .nil

theorem Like.drop (h : Like ok ta tb a b) (act : ActId) :
    Like ok ta tb (a.dropActivation act) (b.dropActivation act) :=
  { h with
    store := sameLists_drop h.store act
    bindingEnds := fun r => by
      show r ∈ a.endedBindings.filter _ ↔ r ∈ b.endedBindings.filter _
      rw [List.mem_filter, List.mem_filter, h.bindingEnds] }

theorem Like.drops (h : Like ok ta tb a b) (acts : List ActId) :
    Like ok ta tb (a.dropActivations acts) (b.dropActivations acts) := by
  induction acts generalizing a b with
  | nil => exact h
  | cons act rest ih => exact ih (h.drop act)

theorem Like.set (h : Like ok ta tb a b) {x y : Strand P} (hs : Steps ok (fun _ _ => True) x y) :
    Like ok ta tb (a.setStrand x) (b.setStrand y) :=
  { h with
    order := by
      rw [untimed_set a (steps_untimed hs), untimed_set b (x := y) (y := y) rfl]
      exact h.order.map _
    strands := fun z => by
      obtain ⟨k, ws, rfl, hk, _⟩ := hs
      rw [strand?_set, strand?_set]
      rcases (h.strands z).out with ⟨ha, hb⟩ | ⟨st, j, vs, ⟨hj, _⟩, ha, hb⟩
      · rw [ha, hb]
        exact .absent
      · rw [ha, hb]
        show StepCongr.Lookup ok (fun _ _ => True)
          (some (if st.id == y.id then ({ y with steps := k, windows := ws } : Strand P)
            else { st with steps := j, windows := vs }))
          (some (if st.id == y.id then y else st))
        cases st.id == y.id with
        | true => exact .found y k ws hk trivial
        | false => exact .found st j vs hj trivial }

theorem Like.commits (h : Like ok ta tb a b) (es : List Effect) :
    Like ok ta tb (commit a es) (commit b es) :=
  { h with
    shared := congrArg (· + es.count .shared) h.shared
    hostDone := congrArg (· + es.count .host) h.hostDone
    ends := congrArg (· + es.count .ending) h.ends }

/-- Every read a step makes agrees in two such machines, and every operation
a step is made of keeps them so. -/
theorem likeCongr (w : Counting ok) (s : StrandId) :
    Congr (P := P) s (Like ok ta tb) SameLists ok (fun _ _ => True) where
  stores := likeStores
  next := w.next
  store h := h.store
  obj h := h.objects
  walk h := h.walks
  counts h := h.counts
  lookup h := h.strands
  privateUses h g := by
    have all := any_of_perm h.order g.usesPrivate
    rw [List.any_map, List.any_map] at all
    exact all
  busy h x o := by
    have all := any_of_perm h.order fun y => y.id != x && y.holding.contains o
    rw [List.any_map, List.any_map] at all
    exact all
  ended h := h.ended
  shared h := h.shared
  hostDone h := h.hostDone
  ends h := h.ends
  withStore h hT := { h with store := hT }
  finish h v := { h with ended := rfl }
  setObj {_ _} h {o _} _ v _ :=
    { h with
      objects := fun i => by rw [obj?_set, obj?_set, h.objects]
      listed := h.listed.map _ }
  newObj h o v w :=
    { h with
      objects := fun i => lookup_append [(o, v)] i (h.objects i)
      listed := h.listed.append_right _
      walks := fun i => lookup_append [(o, w)] i (h.walks i) }
  setCounts {a b} h x c :=
    { h with
      counts := fun y => by
        by_cases e : y = x
        · rw [e, StepWalk.counts_setCounts, StepWalk.counts_setCounts]
        · rw [StepWalk.counts_setCounts_other _ _ e, StepWalk.counts_setCounts_other _ _ e, h.counts] }
  note h _ _ _ := { h with }
  push {a b} h st _ :=
    { h with
      order := by
        show ((a.strands ++ [st]).map _).Perm ((b.strands ++ [st]).map _)
        rw [List.map_append, List.map_append]
        exact h.order.append_right _
      strands := fun x => by
        show StepCongr.Lookup ok (fun _ _ => True) ((a.strands ++ [st]).find? _) ((b.strands ++ [st]).find? _)
        rw [List.find?_append, List.find?_append]
        rcases (h.strands x).out with ⟨ha, hb⟩ | ⟨y, k, ws, ⟨hk, _⟩, ha, hb⟩
        · rw [show a.strands.find? (·.id == x) = none from ha, show b.strands.find? (·.id == x) = none from hb]
          rw [Option.none_or]
          cases [st].find? fun y => y.id == x with
          | none => exact .absent
          | some u => exact .found u u.steps u.windows (w.refl _) trivial
        · rw [show a.strands.find? (·.id == x) = _ from ha, show b.strands.find? (·.id == x) = _ from hb]
          exact .found y k ws hk trivial }
  key h x :=
    { h with
      members := fun y => by
        show y ∈ _ ++ [x] ↔ y ∈ _ ++ [x]
        rw [List.mem_append, List.mem_append, h.members] }
  set {_ _} h {_ _} hs _ := h.set hs
  emit h ks _ := h.emits s (.refl ks)
  emitEnds h acts := by
    apply h.emits s
    induction acts with
    | nil => exact .nil
    | cons act rest ih =>
      rw [List.flatMap_cons, List.flatMap_cons]
      exact (h.leaves act).append ih
  drops h := h.drops
  retryWindows _ {_ _} _ := trivial
  retire {a b} h g :=
    { h with
      counts := fun o => by rw [StepWalk.counts_retire, StepWalk.counts_retire, h.counts]
      strands := fun x => by
        rw [StepWalk.strand_retire, StepWalk.strand_retire]
        split
        · exact .absent
        · exact h.strands x
      order := by
        have perm := h.order.filter (fun st => !g.child st.id)
        simp only [List.filter_map] at perm
        exact perm
      members := fun x => by
        change x ∈ a.members.filter (fun y => !g.child y.1) ↔
          x ∈ b.members.filter (fun y => !g.child y.1)
        rw [List.mem_filter, List.mem_filter, h.members] }
  commits h := h.commits

theorem likeRows [Code C P] (w : Counting ok) (s : StrandId) (c : C) :
    Rows (P := P) s (Like ok ta tb) SameLists ok (fun _ _ => True) c c :=
  looseRows (likeCongr w s) (fun _ _ => trivial) (fun h u v evs => h.emits s (.stamps u v evs)) rfl

/-! ## The host's steps -/

theorem shape_mark (e : Event) : Event.shape { e with byHost := true } =
    ({ e.shape.1 with byHost := true }, e.shape.2) := by
  obtain ⟨_, k, _, _⟩ := e
  cases k <;> rfl

theorem shapes_mark (l : List Event) : shapes (l.map fun e => { e with byHost := true }) =
    (shapes l).map fun x => ({ x.1 with byHost := true }, x.2) := by
  unfold shapes
  rw [unrecorded_mark, List.map_map, List.map_map]
  exact List.map_congr_left fun e _ => shape_mark e

theorem Like.mark (h : Like ok a.trace.toList b.trace.toList m n) :
    Like ok a.trace.toList b.trace.toList (m.markHost a.trace.size) (n.markHost b.trace.size) := by
  obtain ⟨ea, eb, ht, hu, he⟩ := h.trace
  exact { h with
    trace := ⟨_, _, Machine.markHost_append ht, Machine.markHost_append hu,
      by rw [shapes_mark, shapes_mark, he]⟩ }

theorem Like.terminate (h : Like ok ta tb a b) (env : Env) :
    (terminateStep env a = none ∧ terminateStep env b = none) ∨
      ∃ m n, Like ok ta tb m n ∧ terminateStep env a = some m ∧ terminateStep env b = some n := by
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
          shapes ea = shapes eb := by
        obtain ⟨ea, eb, ht, hu, he⟩ := h.trace
        rw [← h.record]
        cases a.record with
        | false => exact ⟨ea, eb, ht, hu, he⟩
        | true =>
          refine ⟨ea ++ [e], eb ++ [e], ?_, ?_, by rw [shapes_append, shapes_append, he]⟩
          · rw [ite_eq_left rfl, Array.toList_push, ht, List.append_assoc]
          · rw [ite_eq_left rfl, Array.toList_push, hu, List.append_assoc]
      exact { h with ended := rfl, hostDone := rfl, trace := trace }
    · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

/-! ## A step of any source -/

theorem Like.step [Code C P] (w : Counting ok) (h : Like ok a.trace.toList b.trace.toList a b) (c : C) (env : Env)
    (hx : a.exhausted env = b.exhausted env) (src : StepSource) :
    (stepAt c env a src = none ∧ stepAt c env b src = none) ∨
      ∃ m n, Like ok a.trace.toList b.trace.toList m n ∧ stepAt c env a src = some m ∧
        stepAt c env b src = some n := by
  have hm : a.hostMay env = b.hostMay env := by simp only [Machine.hostMay, h.ended, hx]
  cases src with
  | strand s => exact (likeCongr w s).by (likeRows w s c) h env hx
  | host s =>
    simp only [stepAt, hm]
    split
    · rcases (likeCongr w s).production h env with none | ⟨m, n, st, k, ws, md, g, ⟨hk, _⟩, _, pa, pb⟩
      · exact .inl none
      · exact .inr ⟨_, _, (g.mark.set (y := { st with mode := md }) ⟨k, ws, rfl, hk, trivial⟩).commits _, pa, pb⟩
    · exact .inl ⟨rfl, rfl⟩
  | terminate =>
    simp only [stepAt, hm]
    split
    · exact h.terminate env
    · exact .inl ⟨rfl, rfl⟩

/-- Neither machine lists a name twice where the other lists none twice. -/
theorem Like.distinct (h : Like ok ta tb a b) (d : b.Distinct) : a.Distinct where
  roots := (h.store.roots.map (·.1)).nodup_iff.mpr d.roots
  acts := h.store.listed.nodup_iff.mpr d.acts
  objects := (h.listed.map (·.1)).nodup_iff.mpr d.objects
  strands := by
    have ids : ∀ k : Machine P, (k.strands.map Strand.untimed).map (·.id) = k.strands.map (·.id) := fun k => by
      rw [List.map_map]
      rfl
    have p := h.order.map (·.id)
    rw [ids, ids] at p
    exact p.nodup_iff.mpr d.strands

theorem mem_objects (nd : (m.objects.map (·.1)).Nodup) (x : ObjId × Obj) :
    x ∈ m.objects ↔ m.obj? x.1 = some x.2 := by
  constructor
  · exact Machine.obj?_of_mem nd
  · intro h
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.mp h
    have e' : y.1 = x.1 := by simpa using List.find?_some hy
    rw [show x = y from Prod.ext e'.symm e.symm]
    exact List.mem_of_find?_eq_some hy

/-- Two machines that hold the same state and list no name twice have their
lists the same but for the order. -/
theorem like_of (hm : m.Distinct) (hn : n.Distinct) (store : SameStore m.store n.store)
    (acts : ∀ x, x ∈ m.store.acts ↔ x ∈ n.store.acts) (objects : ∀ o, m.obj? o = n.obj? o) :
    SameLists m.store n.store ∧ m.objects.Perm n.objects :=
  ⟨{ roots := perm_of_mem (nodup_of_map _ hm.roots) (nodup_of_map _ hn.roots) fun x => by
        rw [mem_roots hm.roots, mem_roots hn.roots, store x.1]
     root? := store
     acts := acts
     listed := perm_of_mem hm.acts hn.acts acts },
    perm_of_mem (nodup_of_map _ hm.objects) (nodup_of_map _ hn.objects) fun x => by
      rw [mem_objects hm.objects, mem_objects hn.objects, objects x.1]⟩

/-- Two lists of strands that no lookup tells apart, neither with a name
twice. -/
theorem perm_strands {l l' : List (Strand P)} (hl : (l.map (·.id)).Nodup) (hl' : (l'.map (·.id)).Nodup)
    (same : ∀ x, l.find? (·.id == x) = l'.find? (·.id == x)) : l.Perm l' :=
  perm_of_mem (nodup_of_map _ hl) (nodup_of_map _ hl') fun x =>
    ⟨fun hx => List.mem_of_find?_eq_some ((same x.id).symm.trans (OwnStep.find?_of_nodup hl hx)),
      fun hx => List.mem_of_find?_eq_some ((same x.id).trans (OwnStep.find?_of_nodup hl' hx))⟩

theorem lookup_same {x y : Option (Strand P)} (h : SameStrand x y) :
    StepCongr.Lookup (fun j k => j = k) (fun _ _ => True) x y := by
  rcases h.out with ⟨rfl, rfl⟩ | ⟨st, ws, rfl, rfl⟩
  · exact .absent
  · exact .found st st.steps ws rfl trivial

theorem lookup_eq {x y : Option (Strand P)} (h : StepCongr.Lookup (fun j k => j = k) (fun _ _ => True) x y) :
    SameStrand x y := by
  rcases h.out with ⟨rfl, rfl⟩ | ⟨st, _, _, ⟨rfl, _⟩, rfl, rfl⟩
  · exact .refl _
  · exact rfl

/-- The strands of two machines no lookup tells apart but for the window
changes they carry are the same in some order but for those. -/
theorem perm_unrecorded (hm : m.Distinct) (hn : n.Distinct) (same : ∀ x, SameStrand (m.strand? x) (n.strand? x)) :
    (m.strands.map Strand.unrecorded).Perm (n.strands.map Strand.unrecorded) := by
  refine perm_strands ?_ ?_ fun x => ?_
  · rw [List.map_map]
    exact hm.strands
  · rw [List.map_map]
    exact hn.strands
  · rw [List.find?_map, List.find?_map]
    exact same x

theorem _root_.Kernel.Machine.Alike.like (h : Machine.Alike m n) (hm : m.Distinct) (hn : n.Distinct) :
    Like (fun j k => j = k) m.trace.toList n.trace.toList m n where
  store := (like_of hm hn h.store h.acts h.objects).1
  bindingEnds := h.bindingEnds
  objects := h.objects
  listed := (like_of hm hn h.store h.acts h.objects).2
  walks := h.walks
  counts := h.counts
  order := by
    have p := (perm_unrecorded hm hn h.strands).map Strand.untimed
    rw [List.map_map, List.map_map] at p
    exact p
  strands := fun x => lookup_same (h.strands x)
  members := h.members
  record := h.record
  ended := h.ended
  shared := h.shared
  hostDone := h.hostDone
  ends := h.ends
  trace := ⟨[], [], (List.append_nil _).symm, (List.append_nil _).symm, rfl⟩

/-- What a step from two alike machines leaves: alike machines, with alike
events of the step, and the same external history where it was the same. -/
theorem Like.out (h : Machine.Alike a b) (k : Like (fun j k => j = k) a.trace.toList b.trace.toList m n) :
    Machine.Alike m n ∧ EventsAlike (stepEvents a m) (stepEvents b n) ∧
      (history a.trace = history b.trace → history m.trace = history n.trace) := by
  obtain ⟨ea, eb, ht, hu, he⟩ := k.trace
  refine ⟨⟨k.store.root?, k.store.acts, k.bindingEnds, k.objects, k.walks,
    fun x => lookup_eq (k.strands x), k.counts, k.members, k.record, k.ended, k.shared, k.hostDone, k.ends, fun s => eventsAlike_iff.mpr ?_⟩,
    eventsAlike_iff.mpr ?_, fun same => ?_⟩
  · have old := eventsAlike_iff.mp (h.events s)
    unfold strandEvents at old ⊢
    rw [ht, hu, List.filter_append, List.filter_append, shapes_append, shapes_append, old]
    exact congrArg _ (eventsAlike_iff.mp ((eventsAlike_iff.mpr he).source (.strand s)))
  · unfold stepEvents
    rw [ht, hu, ← Array.length_toList, ← Array.length_toList, List.drop_left, List.drop_left]
    exact he
  · unfold history at same ⊢
    rw [ht, hu, List.filter_append, List.filter_append, same, host_of_shapes he]

/-- A source's step from one of two alike machines, both reached, is taken
from the other. -/
theorem steps [Code C P] {c : C} {env env' : Env}
    (ra : Reaches c env (Machine.start c) a) (rb : Reaches c env (Machine.start c) b)
    (h : Machine.Alike a b) {src : StepSource} (step : stepAt c env' a src = some m) :
    ∃ n, stepAt c env' b src = some n ∧ Machine.Alike m n ∧ EventsAlike (stepEvents a m) (stepEvents b n) ∧
      (history a.trace = history b.trace → history m.trace = history n.trace) := by
  have da := distinct_of_reaches ra
  have db := distinct_of_reaches rb
  have same : a.exhausted env' = b.exhausted env' := by
    rw [← Unrecorded.exhausted a, ← Unrecorded.exhausted b]
    exact any_of_perm (perm_unrecorded da db h.strands) _
  rcases (h.like da db).step counting_eq c env' same src with ⟨none, _⟩ | ⟨m', n, k, ha, hb⟩
  · rw [none] at step
    cases step
  · rw [ha] at step
    cases step
    exact ⟨n, hb, k.out h⟩

end AlikeProof

theorem sameRespectsSteps : SameRespectsSteps := by
  intro C P _ c env m m' n a g g' h step
  obtain ⟨n', step', alike, _, external⟩ := AlikeProof.steps g.reached g'.reached h.toAlike step
  exact ⟨n', step', alike, external h.external⟩

/-- The test of a guard reads the same in both machines. -/
theorem AlikeProof.Like.guardReads {P : Type} {ok : Nat → Nat → Prop} {ta tb : List Event} {m n : Machine P}
    (h : AlikeProof.Like ok ta tb m n) (s : StrandId) : m.guardReads s = n.guardReads s := by
  unfold Machine.guardReads
  rcases (h.strands s).out with ⟨hm, hn⟩ | ⟨st, _, _, _, hm, hn⟩
  · rw [hm, hn]
  · rw [hm, hn]
    simp only [h.store.test]

/-- A step from two like machines to like machines begins, ends, leaves,
drops or joins the same activations. -/
theorem AlikeProof.Like.stepActs {P : Type} {ok : Nat → Nat → Prop} {ta tb ta' tb' : List Event}
    {m n m' n' : Machine P} (h : AlikeProof.Like ok ta tb m m') (k : AlikeProof.Like ok ta' tb' n n')
    (s : StrandId) (act : ActId) : act ∈ m.stepActs n s ↔ act ∈ m'.stepActs n' s := by
  have before : ∀ x, m.store.acts.contains x = m'.store.acts.contains x := fun x => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact h.store.acts x
  have since : ∀ x, n.store.acts.contains x = n'.store.acts.contains x := fun x => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact k.store.acts x
  unfold Machine.stepActs
  rw [List.mem_append, List.mem_append]
  refine or_congr ?_ ?_
  · rw [List.mem_filter, List.mem_filter, List.mem_append, List.mem_append, before, since, h.store.acts, k.store.acts]
  · rcases (h.strands s).out with ⟨hm, hm'⟩ | ⟨st, _, _, _, hm, hm'⟩
    · rw [hm, hm']
    · rw [hm, hm']
      rcases (k.strands s).out with ⟨hn, hn'⟩ | ⟨_, _, _, _, hn, hn'⟩ <;> simp only [k.ended, since, hn, hn']

theorem alikeRespectsSteps : AlikeRespectsSteps := by
  intro C P _ c env m m' n src g g' h step
  obtain ⟨n', step', alike, events, _⟩ := AlikeProof.steps g g' h step
  have start := h.like (distinct_of_reaches g) (distinct_of_reaches g')
  have after := alike.like (distinct_of_reaches (g.tail step)) (distinct_of_reaches (g'.tail step'))
  refine ⟨n', step', ⟨rfl, events.symm, ?_, fun act => (start.stepActs after src.concerns act).symm⟩, alike⟩
  cases src with
  | strand s => exact (start.guardReads s).symm
  | _ => rfl

end Kernel
