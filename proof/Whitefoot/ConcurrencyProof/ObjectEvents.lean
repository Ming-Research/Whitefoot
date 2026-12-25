import Whitefoot.ConcurrencyProof.ObjectRoots

/-! # The events that write and release an object's frozen root (#1640)

What the frozen values after the last child (#1601) read, beside the one-step
law of `MemberObjectPlaces.lean`, for machines an execution reaches and for
paths from them under any inputs:

* `noBirth`: an object has a record exactly when its index is below its
  origin's creation count, so an origin that has created nothing since a
  machine gave no object its record there.
* `launchKeeps`: the step that reaches an overlap site creates no object and
  no creation count.
* `frozenEvents`: while an object is not dead, the only access that is not a
  read at its frozen root is the write of the whole root that creates it.
* `tracePrefixFrom`: a machine's trace is a prefix of the trace of every machine
  reached from it.
-/

namespace Kernel
namespace ObjectPlaces

variable {C P : Type} [Code C P] {c : C} {env env' : Env} {a b m n v : Machine P}
  {o : ObjId} {r : Root}

/-- #1640. An object has a record exactly when its index is below its
origin's creation count. -/
theorem life_iff_index (law : StepLaw c) (reach : Reaches c env (Machine.start c) m)
    (o : ObjId) : Machine.life m o ≠ none ↔ o.2 < (m.counts o.1).creations := by
  have ok := (along law (initial (P := P) c (o := o) (r := .frozen o) (Or.inl rfl)) reach).1
  constructor
  · exact ok.bound
  · intro lt h
    have le := ok.unborn h
    exact absurd lt (Nat.not_lt.mpr le)

/-- #1615. Of two machines the object invariant holds at, an object that has
no record at the first and whose origin's creation count is the same at both
has none at the second. -/
theorem noBirthValid {a b : Machine P} (oka : Valid o r a) (okb : Valid o r b)
    (same : (b.counts o.1).creations = (a.counts o.1).creations)
    (absent : a.obj? o = none) : b.obj? o = none := by
  refine Classical.byContradiction fun h => ?_
  have lt := okb.bound ((life_ne b o).mpr h)
  have le := oka.unborn ((life_none a o).mpr absent)
  rw [same] at lt
  exact absurd lt (Nat.not_lt.mpr le)

/-- #1640. An object that has no record when its origin's creation count is
the same does not exist at the later machine. -/
theorem noBirth (reach : Reaches c env (Machine.start c) a) (path : Reaches c env' a b)
    (o : ObjId) (same : (b.counts o.1).creations = (a.counts o.1).creations)
    (absent : a.obj? o = none) : b.obj? o = none := by
  have law : StepLaw (P := P) c := stepLaw c
  have oka := (along law (initial (P := P) c (o := o) (r := .frozen o) (Or.inl rfl)) reach).1
  exact noBirthValid oka (along law oka path).1 same absent

/-- #1640. The step that reaches an overlap site gives no object its record
and changes no origin's creation count. -/
theorem launchKeeps {b : MemberSite P} {m : Machine P} (launch : b.Occurs c env m) :
    (∀ o : ObjId, b.start.obj? o = none ↔ b.before.obj? o = none) ∧
    ∀ x : StrandId, (b.start.counts x).creations = (b.before.counts x).creations := by
  obtain ⟨reach, present, run, pending, ⟨fs, frames⟩, ⟨evs, row⟩, _, step, _⟩ := launch
  have law : StepLaw (P := P) c := stepLaw c
  constructor
  · intro o
    have ok := (along law (initial (P := P) c (o := o) (r := .frozen o) (Or.inl rfl)) reach).1
    have h := (launchStep ok present run pending frames row step).1
    rw [← life_none, ← life_none, h]
  · intro x
    have ok := (along law (initial (P := P) c (o := (x, 0)) (r := .frozen (x, 0))
      (Or.inl rfl)) reach).1
    exact (launchStep ok present run pending frames row step).2

/-- A step of any source extends the trace. -/
theorem stepPrefix (law : StepLaw c) {src : StepSource} (ok : Valid o r m)
    (step : stepAt c env m src = some n) : m.trace.toList <+: n.trace.toList := by
  rcases stepCases ok step with h | q
  · obtain ⟨es, eq⟩ := (law ok h).extension
    exact ⟨es, eq.symm⟩
  · obtain ⟨es, eq, _⟩ := q.log
    exact ⟨es, eq.symm⟩

/-- The trace along a path from a machine that holds a tracked object's
invariant. -/
theorem tracePrefixFrom (law : StepLaw c) (ok : Valid o r m) (path : Reaches c env' m n) :
    m.trace.toList <+: n.trace.toList := by
  induction path with
  | refl => exact List.prefix_refl _
  | step u w x s step rest ih =>
    exact (stepPrefix law ok step).trans (ih (validStep law ok step))

theorem eventsAppend {m n v : Machine P} (h1 : m.trace.toList <+: n.trace.toList)
    (h2 : n.trace.toList <+: v.trace.toList) :
    stepEvents m v = stepEvents m n ++ stepEvents n v := by
  obtain ⟨xs, ex⟩ := h1
  obtain ⟨ys, ey⟩ := h2
  have e1 : stepEvents m n = xs := by
    unfold stepEvents
    rw [← ex, show m.trace.size = m.trace.toList.length by simp, List.drop_left]
  have e2 : stepEvents n v = ys := by
    unfold stepEvents
    rw [← ey, show n.trace.size = n.trace.toList.length by simp, List.drop_left]
  have e3 : stepEvents m v = xs ++ ys := by
    unfold stepEvents
    rw [← ey, ← ex, show m.trace.size = m.trace.toList.length by simp, List.append_assoc,
      List.drop_left]
  rw [e1, e2, e3]

/-- One step of any source. Each access it makes at an object's frozen root
that is not a read is the write of the whole root that creates the object,
by an origin whose creation count gives the object's index, or a consumption
that is made after the object is dead. -/
theorem stepFrozen (law : StepLaw c) {src : StepSource} (ok : Valid o (.frozen o) m)
    (step : stepAt c env m src = some n) :
    ∀ b : Access, Seen m n b → b.place.root = .frozen o → b.kind ≠ .read →
      (b.kind = .write ∧ b.place.path = [] ∧ ∃ x, o = (x, (m.counts x).creations)) ∨
      (b.kind = .consume ∧ Machine.life n o = some false) := by
  rcases stepCases ok step with h | q
  · have ch := law ok h
    intro b seen root notRead
    rcases ch.frozen rfl b seen root notRead with ⟨w, p, born⟩ | ⟨cs, dead⟩
    · exact .inl ⟨w, p, _, born⟩
    · exact .inr ⟨cs, dead⟩
  · rintro b ⟨ev, mem, kind⟩ root notRead
    obtain ⟨es, eq, safe⟩ := q.log
    rw [stepEvents_append eq] at mem
    obtain ⟨no, cons⟩ := safe ev mem b kind root
    cases hk : b.kind with
    | read => exact (notRead hk).elim
    | write => exact (no hk).elim
    | consume => exact .inr ⟨rfl, q.live.trans (cons hk)⟩

/-- The frozen root's events along a path from a machine that holds the
object's invariant, to a machine at which the object is not dead. -/
theorem frozenFrom (law : StepLaw c) (path : Reaches c env' m b) (ok : Valid o (.frozen o) m)
    (live : Machine.life b o ≠ some false) :
    ∀ e ∈ stepEvents m b, ∀ acc : Access, e.kind = .access acc →
      acc.place.root = .frozen o → acc.kind ≠ .read →
      acc.kind = .write ∧ acc.place.path = [] ∧ m.obj? o = none := by
  induction path with
  | refl w =>
    intro e he
    have h0 : stepEvents w w = [] := List.drop_eq_nil_of_le (by simp)
    rw [h0] at he
    cases he
  | step u w x s step rest ih =>
    intro e he acc kind root notRead
    have okw := validStep law ok step
    have liveW : Machine.life w o ≠ some false := fun d => live ((along law okw rest).2.2.2 d)
    rw [eventsAppend (stepPrefix law ok step) (tracePrefixFrom law okw rest)] at he
    rcases List.mem_append.mp he with first | later
    · rcases stepFrozen law ok step acc ⟨e, first, kind⟩ root notRead with
        ⟨wr, p, y, born⟩ | ⟨_, dead⟩
      · refine ⟨wr, p, Classical.byContradiction fun hne => ?_⟩
        have lt := ok.bound ((life_ne u o).mpr hne)
        have h1 : o.1 = y := by rw [born]
        have h2 : o.2 = (u.counts y).creations := by rw [born]
        rw [h2, h1] at lt
        exact absurd lt (Nat.lt_irrefl _)
      · exact (liveW dead).elim
    · obtain ⟨wr, p, absent⟩ := ih okw live e later acc kind root notRead
      refine ⟨wr, p, Classical.byContradiction fun hne => ?_⟩
      have stays := (along law ok (Reaches.step u w w s step (Reaches.refl w))).2.2.1
        ((life_ne u o).mpr hne)
      exact stays ((life_none w o).mpr absent)

/-- #1640. After a machine an execution reaches, while an object is not dead,
every access at its frozen root that is not a read is the write of the whole
root that creates it, and the object has no record at the start. -/
theorem frozenEvents (reach : Reaches c env (Machine.start c) a) (path : Reaches c env' a b)
    (o : ObjId) (live : (b.obj? o).all Obj.live = true) :
    ∀ e ∈ stepEvents a b, ∀ acc : Access, e.kind = .access acc →
      acc.place.root = .frozen o → acc.kind ≠ .read →
      acc.kind = .write ∧ acc.place.path = [] ∧ a.obj? o = none := by
  have law : StepLaw (P := P) c := stepLaw c
  have ok := (along law (initial (P := P) c (o := o) (r := .frozen o) (Or.inl rfl)) reach).1
  refine frozenFrom law path ok ?_
  intro dead
  have := (dead_iff b o).mpr dead
  rw [this] at live
  cases live

/-- A dead object stays dead along every path. -/
theorem deadAlong (roots : ObjectRootSteps) {env' : Env} {a x y : Machine P} {o : ObjId}
    (reach : Reaches c env (Machine.start c) a) (pa : Reaches c env' a x)
    (q : Reaches c env' x y) (dead : (x.obj? o).all Obj.live = false) :
    (y.obj? o).all Obj.live = false := by
  induction q with
  | refl => exact dead
  | step u u' w src step rest ih =>
    have d := (roots C P c env env' a u u' src o reach pa step).2.1 dead
    exact ih (Reaches.append pa (.step u u' u' src step (.refl u'))) d

/-- An object that is not dead at the end of a path is not dead on it. -/
theorem liveBack (roots : ObjectRootSteps) {env' : Env} {a x y : Machine P} {o : ObjId}
    (reach : Reaches c env (Machine.start c) a) (pa : Reaches c env' a x)
    (q : Reaches c env' x y) (live : (y.obj? o).all Obj.live = true) :
    (x.obj? o).all Obj.live = true := by
  have dead : (x.obj? o).all Obj.live = true := by
    cases hb : (x.obj? o).all Obj.live
    · have := deadAlong roots reach pa q hb
      exact absurd (this.symm.trans live) (by decide)
    · rfl
  exact dead

end ObjectPlaces
end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

namespace Kernel.ObjectPlaces
theorem tracePrefix {C P : Type} [Code C P] {c : C} {env env' : Env} {m n : Machine P}
    (reach : Reaches c env (Machine.start c) m) (path : Reaches c env' m n) :
    m.trace.toList <+: n.trace.toList := by
  have law : StepLaw (P := P) c := stepLaw c
  have ok := (along law (initial (P := P) c (o := ([], 0)) (r := .frozen ([], 0))
    (Or.inl rfl)) reach).1
  exact tracePrefixFrom law ok path
end Kernel.ObjectPlaces
