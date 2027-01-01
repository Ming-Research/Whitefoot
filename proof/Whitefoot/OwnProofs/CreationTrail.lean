module

public import Whitefoot.OwnProofs.ObjectWalks
public import Whitefoot.OwnProofs.WalkOrder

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

@[expose] public section


namespace Kernel
namespace HandleTypes

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId}
  {H : List (ObjId × ObjKind × Ty)}

/-- The row strand `s` runs at machine `m` creates object `o`, of the kind and at
the content type `t` gives. -/
def Creates (R : SeqRun C P Ty) (m : Machine P) (s : StrandId) (o : ObjId) (t : ObjKind × Ty) : Prop :=
  ∃ (st : Strand P) (f : Frame P) (store : Store) (es : List RowEvent) (w : Owned → List ObjId)
    (v : Owned) (d : Place) (n : P),
    R.Running m s st f ∧
    execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store es (.create t.1 w v d n) ∧
    R.nodeOf.creationType R.prog f.point t.1 = some t.2 ∧ o = (f.origin, (m.counts f.origin).creations)

/-- A declaration of frozen content has an image under the same map
as ordinary storage. Only actual initial objects and creation events
contribute declarations. -/
def FrozenImages {U : Type} (run : SeqRun C P Ty) (placeTy : U → Option Ty) : Prop :=
  (∀ o t, StartedWith run.code run.nodeOf o (.frozen, t) → ∃ u, placeTy u = some t) ∧
  ∀ m s o t, Creates run m s o (.frozen, t) → ∃ u, placeTy u = some t

omit [DecidableEq Ty] in
/-- A strand's row creates one object, of one kind and at one type. -/
theorem creates_one {o o' : ObjId} {t t' : ObjKind × Ty} (h : Creates R m s o t) (h' : Creates R m s o' t') :
    o = o' ∧ t = t' := by
  obtain ⟨st, f, _, _, _, _, _, _, run, res, origin, key⟩ := h
  obtain ⟨st', f', _, _, _, _, _, _, run', res', origin', key'⟩ := h'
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
  rw [e2] at key
  rw [e2, kind] at origin
  exact ⟨key.trans key'.symm, Prod.ext kind (Option.some.inj (origin.symm.trans origin'))⟩

/-- The objects that exist before the entry starts, each with the type of its
state. -/
def startCreations (R : SeqRun C P Ty) : List (ObjId × ObjKind × Ty) :=
  (Code.entryStart (P := P) R.code).creations R.nodeOf.object

omit [DecidableEq Ty] in
theorem mem_startCreations {o : ObjId} {t : ObjKind × Ty} : (o, t) ∈ startCreations R ↔
    StartedWith R.code R.nodeOf o t := EntryStart.mem_creations

/-- `H` lists the creations on one path from the start to `m`, the last first,
after them the objects of the start. -/
inductive Trail (R : SeqRun C P Ty) : Machine P → List (ObjId × ObjKind × Ty) → Prop
  | start : R.Sound → Trail R (Machine.start R.code) (startCreations R)
  | made {m m' : Machine P} {H : List (ObjId × ObjKind × Ty)} {s : StrandId} {o : ObjId} {t : ObjKind × Ty} :
      Trail R m H → Creates R m s o t → R.Goes m (.strand s) m' → Trail R m' ((o, t) :: H)
  | kept {m m' : Machine P} {H : List (ObjId × ObjKind × Ty)} {src : StepSource} :
      Trail R m H → (∀ s o t, src = .strand s → ¬ Creates R m s o t) → R.Goes m src m' →
      Trail R m' H

namespace Trail

omit [DecidableEq Ty] in
theorem reaches (h : Trail R m H) : R.At m := by
  induction h with
  | start sound => exact ⟨sound, .refl _⟩
  | made _ _ step ih => exact ih.tail step
  | kept _ _ step ih => exact ih.tail step

omit [DecidableEq Ty] in
/-- A trail goes on through a step. -/
theorem next (h : Trail R m H) {src : StepSource} (step : R.Goes m src m') :
    ∃ H', Trail R m' H' ∧ ∀ p ∈ H, p ∈ H' := by
  by_cases creates : ∃ s o t, src = .strand s ∧ Creates R m s o t
  · obtain ⟨s, o, t, rfl, made⟩ := creates
    exact ⟨_, .made h made step, fun _ mem => List.mem_cons_of_mem _ mem⟩
  · exact ⟨H, .kept h (fun s o t eq made => creates ⟨s, o, t, eq, made⟩) step, fun _ mem => mem⟩

omit [DecidableEq Ty] in
theorem along (path : R.Passes m m') : ∀ {H : List (ObjId × ObjKind × Ty)}, Trail R m H →
    ∃ H', Trail R m' H' ∧ ∀ p ∈ H, p ∈ H' := by
  change StepPath R.Goes m m' at path
  induction path with
  | refl => exact fun {H} h => ⟨H, h, fun _ mem => mem⟩
  | step a b d src first _ ih =>
    intro H h
    obtain ⟨H₁, h₁, sub⟩ := h.next first
    obtain ⟨H₂, h₂, sub'⟩ := ih h₁
    exact ⟨H₂, h₂, fun p mem => sub' p (sub p mem)⟩

omit [DecidableEq Ty] in
/-- Every machine a run reaches has a trail. -/
theorem of_reaches (path : R.At m) : ∃ H, Trail R m H := by
  obtain ⟨H, h, _⟩ := along path.2 (.start path.1)
  exact ⟨H, h⟩

omit [DecidableEq Ty] in
/-- Each creation on a path to a machine a run reaches is listed by a trail to
it. -/
theorem of_created (path : R.At m) {o : ObjId} {t : Ty}
    (h : R.CreatedAs m o t) : ∃ H k, Trail R m H ∧ (o, k, t) ∈ H := by
  rcases h with started | ⟨before, next, s, st, f, store, es, k, w, v, d, n, run, result,
    origin, key, step, tail⟩
  · obtain ⟨H, trail, sub⟩ := along path.2 (.start path.1)
    obtain ⟨i, x, rfl, get, type⟩ := started
    exact ⟨H, x.kind, trail, sub _ (mem_startCreations.mpr ⟨i, x, rfl, get, rfl, type⟩)⟩
  obtain ⟨H, trail⟩ := of_reaches run.1.1
  have made : Creates R before s o (k, t) :=
    ⟨st, f, store, es, w, v, d, n, run, result, origin, key⟩
  obtain ⟨H', trail', sub⟩ := along tail (.made trail made step)
  exact ⟨H', k, trail', sub _ List.mem_cons_self⟩

omit [DecidableEq Ty] in
/-- Keep the kind as well as the type when recovering the declaration.
Only frozen declarations supply types for frozen argument roots. -/
theorem declaration (h : Trail R m H) : ∀ o t, (o, t) ∈ H →
    StartedWith R.code R.nodeOf o t ∨
      ∃ before next s, Creates R before s o t ∧ R.Goes before (.strand s) next ∧ R.Passes next m := by
  induction h with
  | start => exact fun _ _ mem => .inl (mem_startCreations.mp mem)
  | made _ made step ih =>
    intro o t mem
    rcases List.mem_cons.mp mem with eq | mem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact .inr ⟨_, _, _, made, step, .refl _⟩
    · refine (ih o t mem).imp_right fun ⟨u, v, s, origin, first, path⟩ =>
        ⟨u, v, s, origin, first, path.trans (.step _ _ _ _ step (.refl _))⟩
  | kept _ _ step ih =>
    intro o t mem
    exact (ih o t mem).imp_right fun ⟨u, v, s, origin, first, path⟩ =>
      ⟨u, v, s, origin, first, path.trans (.step _ _ _ _ step (.refl _))⟩

omit [DecidableEq Ty] in
/-- What a trail lists was created on a path to its machine. -/
theorem created (h : Trail R m H) : ∀ o t, (o, t) ∈ H → R.CreatedAs m o t.2 := by
  intro o t mem
  rcases h.declaration o t mem with started | ⟨before, next, s, made, step, tail⟩
  · obtain ⟨i, x, eq, get, _, type⟩ := started
    exact .inl ⟨i, x, eq, get, type⟩
  · obtain ⟨st, f, store, es, w, v, d, n, run, result, origin, key⟩ := made
    exact .inr ⟨before, next, s, st, f, store, es, t.1, w, v, d, n, run, result, origin, key, step, tail⟩

end Trail

omit [DecidableEq Ty] in
/-- The object a row creates is none the machine has. -/
theorem creates_fresh {o : ObjId} {t : ObjKind × Ty} (h : Creates R m s o t) :
    m.obj? o = none ∧ ∀ w, (o, w) ∉ m.walks := by
  obtain ⟨_, f, _, _, _, _, _, _, run, _, _, key⟩ := h
  have bound := run.1.1.wellFormed.2.2.2.2.1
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
  · have keyed := run.1.1.keyed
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
    (step : R.Goes m src m') (past : ∀ u, R.StrictlyBefore m' u → on u) :
    ∀ u, R.StrictlyBefore m u → on u := by
  rintro u ⟨start, v, src', first, path⟩
  exact past u ⟨start, v, src', first, path.trans (.step _ _ _ src step (.refl _))⟩

section
variable {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
  (real : R.RealizesOn on over)
include real

/-- The objects a trail lists are those its machine records a walk for. -/
theorem Trail.walked (h : Trail R m H)
    (past : ∀ u, R.StrictlyBefore m u → on u := by realized_past) :
    (∀ o t, (o, t) ∈ H → ∃ w, (o, w) ∈ m.walks) ∧ ∀ o w, (o, w) ∈ m.walks → ∃ t, (o, t) ∈ H := by
  have creates : ∀ m, on m → R.creationsWalkAt m := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := real
    exact h.1
  induction h with
  | start _ =>
    refine ⟨fun o t mem => ?_, fun o w mem => ?_⟩
    · obtain ⟨i, x, rfl, get, _, _⟩ := mem_startCreations.mp mem
      exact ⟨x.walk, EntryStart.mem_of_lookup (Machine.start_walk?_of_get get)⟩
    · obtain ⟨i, x, rfl, get, _⟩ := Machine.start_walk_mem mem
      obtain ⟨t, type, _⟩ := (StartState.realized real).objects i x get
      exact ⟨(x.kind, t), mem_startCreations.mpr ⟨i, x, rfl, get, rfl, type⟩⟩
  | @made m m' H s o t before made goes ih =>
    have ih := ih (past_back goes past)
    have here : R.At m → on m := fun start =>
      past m ⟨start, m', .strand s, goes, .refl _⟩
    obtain ⟨st, f, store, es, w, v, d, n, run, result, _, key⟩ := made
    have step := SeqRun.At.ran run goes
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
  | @kept m m' H src before none_ goes ih =>
    have ih := ih (past_back goes past)
    have here : R.At m → on m := fun start =>
      past m ⟨start, m', src, goes, .refl _⟩
    have same : m'.walks = m.walks := by
      cases before.reaches.steps goes with
      | shift sh => exact sh.same.2.1
      | honest step => ?_
      cases src with
      | strand s =>
        rcases WalkOrder.step_walks real before.reaches step with ⟨same, _⟩ |
            ⟨st, f, store, es, k, w, v, d, n, run, result, _⟩
        · exact same
        · obtain ⟨t, origin, _⟩ :=
            creates m (here before.reaches) s st f store es k w v d n run result
          exact (none_ s _ (k, t) rfl
            ⟨st, f, store, es, w, v, d, n, run, result, origin, rfl⟩).elim
      | host s =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, given, rfl⟩ := Strands.stepAt_host step
        obtain ⟨_, written, rfl⟩ := HostCalls.produce_step given
        exact (WalkOrder.writes_walks written).trans (WalkOrder.emit_walks m _ _)
      | terminate => exact WalkOrder.terminate_walks step
    rw [same]
    exact ih

/-- An object the machine records a walk for is listed. -/
theorem Trail.listed (h : Trail R m H) {o : ObjId} {w : Owned → List ObjId} (walk : m.walk? o = some w)
    (past : ∀ u, R.StrictlyBefore m u → on u := by realized_past) :
    ∃ t, (o, t) ∈ H := by
  obtain ⟨⟨q, u⟩, found, _⟩ := Option.map_eq_some_iff.mp walk
  have key : q = o := by simpa using List.find?_some found
  subst key
  exact (h.walked real).2 q u (List.mem_of_find?_eq_some found)

/-- A trail lists an object once. -/
theorem Trail.once (h : Trail R m H) (o : ObjId) (t t' : ObjKind × Ty) (mem : (o, t) ∈ H) (mem' : (o, t') ∈ H)
    (past : ∀ u, R.StrictlyBefore m u → on u := by realized_past) : t = t' := by
  revert o t t' mem mem'
  induction h with
  | start =>
    intro o t t' mem mem'
    obtain ⟨i, x, rfl, get, kind, type⟩ := mem_startCreations.mp mem
    obtain ⟨j, y, eq, read, kind', type'⟩ := mem_startCreations.mp mem'
    obtain rfl := (Prod.mk.inj eq).2
    cases Option.some.inj (get.symm.trans read)
    exact Prod.ext (kind.trans kind'.symm)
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

/-- Extend the stack's root types for all arguments of one call, using
only the frozen declarations in the history at the call. -/
def withFrozen (base : Root → Option Ty) (history : List (ObjId × ObjKind × Ty)) : Root → Option Ty
  | .frozen o =>
    match history.find? (·.1 == o) with
    | some (_, .frozen, t) => some t
    | _ => none
  | r => base r

omit real [Code C P] [DecidableEq Ty] in
theorem withFrozen_iff (base : Root → Option Ty) (o : ObjId) (t : Ty)
    (once : ∀ o u v, (o, u) ∈ H → (o, v) ∈ H → u = v) :
    withFrozen base H (.frozen o) = some t ↔ (o, .frozen, t) ∈ H := by
  rw [withFrozen]
  cases found : H.find? (·.1 == o) with
  | none =>
    constructor
    · intro eq
      cases eq
    · intro mem
      have absent := List.find?_eq_none.mp found _ mem
      simp at absent
  | some entry =>
    obtain ⟨q, k, a⟩ := entry
    have key : q = o := by simpa using List.find?_some found
    subst q
    have mem := List.mem_of_find?_eq_some found
    constructor
    · intro eq
      cases k <;> simp at eq
      subst a
      exact mem
    · intro other
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (once o (k, a) (.frozen, t) mem other)
      rfl

/-- An argument can use any occurrence in this history. The first match
gives exactly the same kind and content type. -/
theorem Trail.frozen_type (h : Trail R m H) (base : Root → Option Ty) (o : ObjId) (t : Ty)
    (past : ∀ u, R.StrictlyBefore m u → on u := by realized_past) :
    withFrozen base H (.frozen o) = some t ↔ (o, .frozen, t) ∈ H :=
  withFrozen_iff base o t fun x u v left right => h.once real x u v left right past

/-- What the list `H'` of the machine after a step of strand `s` from `m` is
to the list `H` of `m`: it has the creation the step makes and no other new
one. -/
structure Grows (R : SeqRun C P Ty) (H H' : List (ObjId × ObjKind × Ty)) (m : Machine P) (s : StrandId) : Prop where
  keeps : ∀ p ∈ H, p ∈ H'
  made : ∀ o t, Creates R m s o t → (o, t) ∈ H'
  back : ∀ o t, (o, t) ∈ H' → (o, t) ∈ H ∨ Creates R m s o t
  once : ∀ o t t', (o, t) ∈ H' → (o, t') ∈ H' → t = t'
  listed : ∀ o w, m.walk? o = some w → ∃ t, (o, t) ∈ H
  created : ∀ o t, (o, t) ∈ H → R.CreatedAs m o t.2

/-- A step that creates an object adds it to the list. -/
theorem Trail.grows_made (h : Trail R m H) {o : ObjId} {t : ObjKind × Ty} (made : Creates R m s o t)
    (past : ∀ u, R.StrictlyBefore m u → on u := by realized_past) :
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
    (past : ∀ u, R.StrictlyBefore m u → on u := by realized_past) : Grows R H H m s where
  keeps _ mem := mem
  made o t made := (none_ o t made).elim
  back _ _ := .inl
  once _ _ _ mem mem' := h.once real _ _ _ mem mem'
  listed _ _ walk := h.listed real walk
  created := h.created

end

end HandleTypes
end Kernel
