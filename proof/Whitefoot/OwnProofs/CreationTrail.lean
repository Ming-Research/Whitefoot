import Whitefoot.OwnProofs.ObjectWalks
import Whitefoot.OwnProofs.WalkOrder

/-!
# The creations on one path to a machine

`Trail R m H` says that `H` lists the objects a run starts with
(`startCreations`), each with its kind and the type of its value, and those created on one
path from the start to machine `m`, each with the kind and the type its creation
made it at. An
object's identity is its origin and its count there, so paths that part at a
branch can create one identity at two types, and each path has a list of its
own. Each creation on a path to `m` (`CreatedAs`) is in the list of a trail to
`m` (`Trail.of_created`), and a trail lists an object once (`Trail.once`) and
lists those the machine records a walk for (`Trail.walked`, `Trail.listed`).
-/

namespace Kernel
namespace HandleTypes

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {H : List (ObjId × ObjKind × Ty)}

/-- The row strand `s` runs at machine `m` creates object `o`, of the kind and at
the content type `t` gives. -/
def Creates (R : Realized C P Ty) (m : Machine P) (s : StrandId) (o : ObjId) (t : ObjKind × Ty) : Prop :=
  ∃ (st : Strand P) (f : Frame P) (store : Store) (es : List RowEvent) (w : Owned → List ObjId)
    (v : Owned) (d : Place) (n : P) (fn j : Nat) (b : Body Ty) (node : Node Ty) (x : String) (src : Src Ty),
    RunningFrame R.code R.env m s st f ∧
    execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store es (.create t.1 w v d n) ∧
    R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.nodes[j]? = some node ∧
    node.evs.getLast? = some (.share x src t.2) ∧ o = (f.origin, (m.counts f.origin).creations)

omit [DecidableEq Ty] in
/-- A strand's row creates one object, of one kind and at one type. -/
theorem creates_one {o o' : ObjId} {t t' : ObjKind × Ty} (h : Creates R m s o t) (h' : Creates R m s o' t') :
    o = o' ∧ t = t' := by
  obtain ⟨st, f, _, _, _, _, _, _, fn, j, b, node, x, src, run, res, point, body, at_, last, key⟩ := h
  obtain ⟨st', f', _, _, _, _, _, _, fn', j', b', node', x', src', run', res', point', body', at', last', key'⟩ := h'
  have e1 : st = st' := Option.some.inj (run.2.2.1.symm.trans run'.2.2.1)
  obtain ⟨_, top⟩ := run.2.2.2.2.2
  obtain ⟨_, top'⟩ := run'.2.2.2.2.2
  rw [e1] at top
  have e2 : f = f' := (List.cons.inj (top.symm.trans top')).1
  rw [e1, e2] at res
  have kind : t.1 = t'.1 := by
    have same := res.symm.trans res'
    simp only [RowResult.ok.injEq, Control.create.injEq] at same
    exact same.2.2.1
  rw [e2] at point key
  obtain ⟨e3, e4⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans point'))
  rw [e3] at body
  have e5 : b = b' := Option.some.inj (body.symm.trans body')
  rw [e4, e5] at at_
  have e6 : node = node' := Option.some.inj (at_.symm.trans at')
  rw [e6] at last
  exact ⟨key.trans key'.symm, Prod.ext kind (Ev.share.inj (Option.some.inj (last.symm.trans last'))).2.2⟩

/-- The objects that exist before the entry starts, each with the type of its
state. -/
def startCreations (R : Realized C P Ty) : List (ObjId × ObjKind × Ty) :=
  (Code.entryStart (P := P) R.code).objects.zipIdx.filterMap fun x =>
    (R.nodeOf.object x.2).map fun t => (([], x.2), .shared, t)

omit [DecidableEq Ty] in
theorem mem_startCreations {o : ObjId} {t : ObjKind × Ty} : (o, t) ∈ startCreations R ↔
    t.1 = .shared ∧ StartedAs R.code R.nodeOf o t.2 := by
  unfold startCreations
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨x, i⟩, mem, eq⟩
    obtain ⟨u, type, eq⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨rfl, i, x, rfl, List.mk_mem_zipIdx_iff_getElem?.mp mem, type⟩
  · obtain ⟨k, t⟩ := t
    rintro ⟨(rfl : k = .shared), i, x, rfl, get, type⟩
    exact ⟨(x, i), List.mk_mem_zipIdx_iff_getElem?.mpr get, by simp [type]⟩

/-- `H` lists the creations on one path from the start to `m`, the last first,
after them the objects of the start. -/
inductive Trail (R : Realized C P Ty) : Machine P → List (ObjId × ObjKind × Ty) → Prop
  | start : Trail R (Machine.start R.code) (startCreations R)
  | made {m m' : Machine P} {H : List (ObjId × ObjKind × Ty)} {s : StrandId} {o : ObjId} {t : ObjKind × Ty} :
      Trail R m H → Creates R m s o t → stepAt R.code R.env m (.strand s) = some m' → Trail R m' ((o, t) :: H)
  | kept {m m' : Machine P} {H : List (ObjId × ObjKind × Ty)} {src : StepSource} :
      Trail R m H → (∀ s o t, src = .strand s → ¬ Creates R m s o t) → stepAt R.code R.env m src = some m' →
      Trail R m' H

namespace Trail

omit [DecidableEq Ty] in
theorem reaches (h : Trail R m H) : Reaches R.code R.env (Machine.start R.code) m := by
  induction h with
  | start => exact .refl _
  | made _ _ step ih => exact ih.tail step
  | kept _ _ step ih => exact ih.tail step

omit [DecidableEq Ty] in
/-- A trail goes on through a step. -/
theorem next (h : Trail R m H) {src : StepSource} (step : stepAt R.code R.env m src = some m') :
    ∃ H', Trail R m' H' ∧ ∀ p ∈ H, p ∈ H' := by
  by_cases creates : ∃ s o t, src = .strand s ∧ Creates R m s o t
  · obtain ⟨s, o, t, rfl, made⟩ := creates
    exact ⟨_, .made h made step, fun _ mem => List.mem_cons_of_mem _ mem⟩
  · exact ⟨H, .kept h (fun s o t eq made => creates ⟨s, o, t, eq, made⟩) step, fun _ mem => mem⟩

omit [DecidableEq Ty] in
theorem along (path : Reaches R.code R.env m m') : ∀ {H : List (ObjId × ObjKind × Ty)}, Trail R m H →
    ∃ H', Trail R m' H' ∧ ∀ p ∈ H, p ∈ H' := by
  induction path with
  | refl => exact fun {H} h => ⟨H, h, fun _ mem => mem⟩
  | step a b d src first _ ih =>
    intro H h
    obtain ⟨H₁, h₁, sub⟩ := h.next first
    obtain ⟨H₂, h₂, sub'⟩ := ih h₁
    exact ⟨H₂, h₂, fun p mem => sub' p (sub p mem)⟩

omit [DecidableEq Ty] in
/-- Every machine a run reaches has a trail. -/
theorem of_reaches (path : Reaches R.code R.env (Machine.start R.code) m) : ∃ H, Trail R m H := by
  obtain ⟨H, h, _⟩ := along path .start
  exact ⟨H, h⟩

omit [DecidableEq Ty] in
/-- Each creation on a path to a machine a run reaches is listed by a trail to
it. -/
theorem of_created (path : Reaches R.code R.env (Machine.start R.code) m) {o : ObjId} {t : Ty}
    (h : CreatedAs R.code R.env R.prog R.nodeOf m o t) : ∃ H k, Trail R m H ∧ (o, k, t) ∈ H := by
  rcases h with started | ⟨before, next, s, st, f, store, es, k, w, v, d, n, fn, j, b, node, x, src, run, result,
    point, body, at_, last, key, step, tail⟩
  · obtain ⟨H, trail, sub⟩ := along path .start
    exact ⟨H, .shared, trail, sub _ (mem_startCreations.mpr ⟨rfl, started⟩)⟩
  obtain ⟨H, trail⟩ := of_reaches run.1
  have made : Creates R before s o (k, t) :=
    ⟨st, f, store, es, w, v, d, n, fn, j, b, node, x, src, run, result, point, body, at_, last, key⟩
  obtain ⟨H', trail', sub⟩ := along tail (.made trail made step)
  exact ⟨H', k, trail', sub _ List.mem_cons_self⟩

omit [DecidableEq Ty] in
/-- What a trail lists was created on a path to its machine. -/
theorem created (h : Trail R m H) : ∀ o t, (o, t) ∈ H → CreatedAs R.code R.env R.prog R.nodeOf m o t.2 := by
  induction h with
  | start => exact fun _ _ mem => .inl (mem_startCreations.mp mem).2
  | made _ made step ih =>
    intro o t mem
    rcases List.mem_cons.mp mem with eq | mem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      obtain ⟨st, f, store, es, w, v, d, n, fn, j, b, node, x, src, run, result, point, body, at_, last, key⟩ := made
      exact .inr ⟨_, _, _, st, f, store, es, _, w, v, d, n, fn, j, b, node, x, src, run, result, point, body, at_, last, key,
        step, .refl _⟩
    · exact (ih o t mem).later step
  | kept _ _ step ih => exact fun o t mem => (ih o t mem).later step

end Trail

omit [DecidableEq Ty] in
/-- The object a row creates is none the machine has. -/
theorem creates_fresh {o : ObjId} {t : ObjKind × Ty} (h : Creates R m s o t) :
    m.obj? o = none ∧ ∀ w, (o, w) ∉ m.walks := by
  obtain ⟨_, f, _, _, _, _, _, _, _, _, _, _, _, _, run, _, _, _, _, _, key⟩ := h
  have bound := (reachableWellFormed C P R.code R.env m run.1).2.2.2.2.1
  have none_ : ∀ ob, (o, ob) ∉ m.objects := fun ob mem => by
    have less := bound o ob mem
    rw [key] at less
    exact Nat.lt_irrefl _ less
  refine ⟨?_, fun w mem => ?_⟩
  · have absent : m.objects.find? (·.1 == o) = none := by
      refine List.find?_eq_none.mpr fun x hx => ?_
      obtain ⟨q, ob⟩ := x
      simp only [beq_iff_eq]
      intro eq
      rw [eq] at hx
      exact none_ ob hx
    simp [Machine.obj?, absent]
  · have keyed := ObjectWalks.reached run.1
    have mem : o ∈ m.objects.map Prod.fst := by
      rw [keyed]
      exact List.mem_map.mpr ⟨_, mem, rfl⟩
    obtain ⟨⟨q, ob⟩, mem, eq⟩ := List.mem_map.mp mem
    have eq : q = o := eq
    rw [eq] at mem
    exact none_ ob mem

omit [DecidableEq Ty] in
/-- The machines before the last step of a trail are before its end too. -/
private theorem past_back {on : Machine P → Prop} {m m' : Machine P} {src : StepSource}
    (step : stepAt R.code R.env m src = some m') (past : ∀ u, StrictlyBefore R.code R.env m' u → on u) :
    ∀ u, StrictlyBefore R.code R.env m u → on u := by
  rintro u ⟨start, v, src', first, path⟩
  exact past u ⟨start, v, src', first, path.trans (.step _ _ _ src step (.refl _))⟩

section
variable {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
  (real : RealizesOn on over R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
include real

/-- The objects a trail lists are those its machine records a walk for. -/
theorem Trail.walked (h : Trail R m H)
    (past : ∀ u, StrictlyBefore R.code R.env m u → on u := by realized_past) :
    (∀ o t, (o, t) ∈ H → ∃ w, (o, w) ∈ m.walks) ∧ ∀ o w, (o, w) ∈ m.walks → ∃ t, (o, t) ∈ H := by
  have creates : ∀ m, on m → CreationsWalkAt R.code R.env R.tc R.prog R.nodeOf m := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := real
    exact h.1
  induction h with
  | start =>
    refine ⟨fun o t mem => ?_, fun o w mem => ?_⟩
    · obtain ⟨i, x, rfl, get, _⟩ := (mem_startCreations.mp mem).2
      exact ⟨x.walk, EntryStart.mem_of_lookup (Machine.start_walk?_of_get get)⟩
    · obtain ⟨i, x, rfl, get, _⟩ := Machine.start_walk_mem mem
      obtain ⟨_, t, type, _⟩ := (StartState.realized real).objects i x get
      exact ⟨(.shared, t), mem_startCreations.mpr ⟨rfl, i, x, rfl, get, type⟩⟩
  | @made m m' H s o t before made step ih =>
    have ih := ih (past_back step past)
    have here : Reaches R.code R.env (Machine.start R.code) m → on m := fun start =>
      past m ⟨start, m', .strand s, step, .refl _⟩
    obtain ⟨st, f, store, es, w, v, d, n, fn, j, b, node, x, src, run, result, _, _, _, _, key⟩ := made
    rcases WalkOrder.step_walks real before.reaches step with ⟨_, other⟩ |
        ⟨st', f', store', es', k', w', v', d', n', run', _, added⟩
    · exact (other _ _ _ _ _ _ _ _ _ run result).elim
    have e1 : st = st' := Option.some.inj (run.2.2.1.symm.trans run'.2.2.1)
    obtain ⟨_, top⟩ := run.2.2.2.2.2
    obtain ⟨_, top'⟩ := run'.2.2.2.2.2
    rw [e1] at top
    have e2 : f = f' := (List.cons.inj (top.symm.trans top')).1
    rw [← e2, ← key] at added
    rw [added]
    refine ⟨fun o' t' mem => ?_, fun o' u mem => ?_⟩
    · rcases List.mem_cons.mp mem with eq | mem
      · rw [(Prod.mk.inj eq).1]
        exact ⟨w', List.mem_append_right _ List.mem_cons_self⟩
      · obtain ⟨u, mem⟩ := ih.1 o' t' mem
        exact ⟨u, List.mem_append_left _ mem⟩
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨t', mem⟩ := ih.2 o' u mem
        exact ⟨t', List.mem_cons_of_mem _ mem⟩
      · rw [(Prod.mk.inj (List.mem_singleton.mp mem)).1]
        exact ⟨t, List.mem_cons_self⟩
  | @kept m m' H src before none_ step ih =>
    have ih := ih (past_back step past)
    have here : Reaches R.code R.env (Machine.start R.code) m → on m := fun start =>
      past m ⟨start, m', src, step, .refl _⟩
    have same : m'.walks = m.walks := by
      cases src with
      | strand s =>
        rcases WalkOrder.step_walks real before.reaches step with ⟨same, _⟩ |
            ⟨st, f, store, es, k, w, v, d, n, run, result, _⟩
        · exact same
        · obtain ⟨fn, j, b, node, x, src, t, point, body, at_, last, _⟩ :=
            creates m (here before.reaches) s st f store es k w v d n run result
          exact (none_ s _ (k, t) rfl
            ⟨st, f, store, es, w, v, d, n, fn, j, b, node, x, src, run, result, point, body, at_, last, rfl⟩).elim
      | host s =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, given, rfl⟩ := Strands.stepAt_host step
        obtain ⟨_, written, rfl⟩ := HostCalls.produce_step given
        exact (WalkOrder.writes_walks written).trans (WalkOrder.emit_walks m _ _)
      | terminate => exact WalkOrder.terminate_walks step
    rw [same]
    exact ih

/-- An object the machine records a walk for is listed. -/
theorem Trail.listed (h : Trail R m H) {o : ObjId} {w : Owned → List ObjId} (walk : m.walk? o = some w)
    (past : ∀ u, StrictlyBefore R.code R.env m u → on u := by realized_past) :
    ∃ t, (o, t) ∈ H := by
  obtain ⟨⟨q, u⟩, found, _⟩ := Option.map_eq_some_iff.mp walk
  have key : q = o := by simpa using List.find?_some found
  subst key
  exact (h.walked real).2 q u (List.mem_of_find?_eq_some found)

/-- A trail lists an object once. -/
theorem Trail.once (h : Trail R m H) (o : ObjId) (t t' : ObjKind × Ty) (mem : (o, t) ∈ H) (mem' : (o, t') ∈ H)
    (past : ∀ u, StrictlyBefore R.code R.env m u → on u := by realized_past) : t = t' := by
  revert o t t' mem mem'
  induction h with
  | start =>
    intro o t t' mem mem'
    obtain ⟨i, _, rfl, _, type⟩ := (mem_startCreations.mp mem).2
    obtain ⟨j, _, eq, _, type'⟩ := (mem_startCreations.mp mem').2
    obtain rfl := (Prod.mk.inj eq).2
    exact Prod.ext ((mem_startCreations.mp mem).1.trans (mem_startCreations.mp mem').1.symm)
      (Option.some.inj (type.symm.trans type'))
  | @made m m' H s o t before made step ih =>
    have ih := ih (past_back step past)
    have past := past_back step past
    have new : ∀ t', (o, t') ∉ H := fun t' mem => by
      obtain ⟨w, mem⟩ := (before.walked real).1 o t' mem
      exact (creates_fresh made).2 w mem
    intro o' u u' mem mem'
    rcases List.mem_cons.mp mem with eq | mem <;> rcases List.mem_cons.mp mem' with eq' | mem'
    · exact (Prod.mk.inj eq).2.trans (Prod.mk.inj eq').2.symm
    · rw [(Prod.mk.inj eq).1] at mem'
      exact (new _ mem').elim
    · rw [(Prod.mk.inj eq').1] at mem
      exact (new _ mem).elim
    · exact ih o' u u' mem mem'
  | kept _ _ step ih => exact ih (past_back step past)

/-- What the list `H'` of the machine after a step of strand `s` from `m` is
to the list `H` of `m`: it has the creation the step makes and no other new
one. -/
structure Grows (R : Realized C P Ty) (H H' : List (ObjId × ObjKind × Ty)) (m : Machine P) (s : StrandId) : Prop where
  keeps : ∀ p ∈ H, p ∈ H'
  made : ∀ o t, Creates R m s o t → (o, t) ∈ H'
  back : ∀ o t, (o, t) ∈ H' → (o, t) ∈ H ∨ Creates R m s o t
  once : ∀ o t t', (o, t) ∈ H' → (o, t') ∈ H' → t = t'
  listed : ∀ o w, m.walk? o = some w → ∃ t, (o, t) ∈ H
  created : ∀ o t, (o, t) ∈ H → CreatedAs R.code R.env R.prog R.nodeOf m o t.2

/-- A step that creates an object adds it to the list. -/
theorem Trail.grows_made (h : Trail R m H) {o : ObjId} {t : ObjKind × Ty} (made : Creates R m s o t)
    (past : ∀ u, StrictlyBefore R.code R.env m u → on u := by realized_past) :
    Grows R H ((o, t) :: H) m s where
  keeps _ mem := List.mem_cons_of_mem _ mem
  made o' t' made' := by
    obtain ⟨rfl, rfl⟩ := creates_one made made'
    exact List.mem_cons_self
  back o' t' mem := by
    rcases List.mem_cons.mp mem with eq | mem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact .inr made
    · exact .inl mem
  once _ _ _ mem mem' := by
    rcases List.mem_cons.mp mem with eq | mem <;> rcases List.mem_cons.mp mem' with eq' | mem'
    · exact (Prod.mk.inj eq).2.trans (Prod.mk.inj eq').2.symm
    · rw [(Prod.mk.inj eq).1] at mem'
      obtain ⟨w, mem'⟩ := (h.walked real).1 _ _ mem'
      exact ((creates_fresh made).2 w mem').elim
    · rw [(Prod.mk.inj eq').1] at mem
      obtain ⟨w, mem⟩ := (h.walked real).1 _ _ mem
      exact ((creates_fresh made).2 w mem).elim
    · exact h.once real _ _ _ mem mem'
  listed _ _ walk := h.listed real walk
  created := h.created

/-- A step that creates none keeps it. -/
theorem Trail.grows_kept (h : Trail R m H) (none_ : ∀ o t, ¬ Creates R m s o t)
    (past : ∀ u, StrictlyBefore R.code R.env m u → on u := by realized_past) : Grows R H H m s where
  keeps _ mem := mem
  made o t made := (none_ o t made).elim
  back _ _ := .inl
  once _ _ _ mem mem' := h.once real _ _ _ mem mem'
  listed _ _ walk := h.listed real walk
  created := h.created

end

end HandleTypes
end Kernel
