module

public import Whitefoot.CallProof.AccessBlocks
public import Whitefoot.ConcurrencyProof.ReleasePrefix

/-! # What agrees at the same access on two paths to an endpoint -/

@[expose] public section


namespace Kernel.AccessComparison

variable {C P : Type} [Code C P] {c : C} {env : Env}
  {m u v w z last : Machine P} {a b s : StepSource} {i : Nat} {e : Event} {acc : Access}

/-- Choose the cut on the path that witnesses the endpoint condition.
The marked turn may itself be the incoming edge. -/
theorem Cut.beforeFree (X : Cut c env last i e u v a) (I : Inputs c env)
    (kind : e.kind = .access acc) (reach : Reaches c env (Machine.start c) m)
    (free : ¬ Race m.trace) (step : stepAt c env m s = some last) : ¬ Race u.trace := by
  have seen := (getElem?_of_prefix (prefix_of_reaches (X.reach.tail X.step) X.rest)
    (Array.getElem?_eq_some_iff.mp X.seen).1).trans X.seen
  by_cases old : i < m.trace.size
  · have here := (getElem?_of_prefix (prefix_of_reaches reach (.step _ _ _ _ step (.refl _))) old).symm.trans seen
    have le := (prefix_of_reaches (.refl _) X.reach).length_le
    simp only [Array.length_toList] at le
    obtain ⟨x, y, t, on, low, found⟩ := HandlePlaces.locate reach i e (Nat.le_trans le X.fresh) here
    have prior : ¬ Race x.trace := fun h =>
      free (race_of_prefix h (prefix_of_reaches on.before (.step _ _ _ _ on.step on.after)))
    have ref : Cut c env last i e x y t :=
      ⟨on.before, on.step, on.after.tail step, low, found⟩
    exact sameFree (prefix_of_reaches X.reach (.step _ _ _ _ X.step X.rest))
      (prefix_of_reaches ref.reach (.step _ _ _ _ ref.step ref.rest)) (X.alignWith I ref kind prior).2.1 prior
  · have ref : Cut c env last i e m last s :=
      ⟨reach, step, .refl _, Nat.le_of_not_gt old, seen⟩
    exact sameFree (prefix_of_reaches X.reach (.step _ _ _ _ X.step X.rest))
      (prefix_of_reaches ref.reach (.step _ _ _ _ ref.step ref.rest)) (X.alignWith I ref kind free).2.1 free

/-- The root is the physical root of the access, including a redirected
copy. An absent binding and the end of its activation remain distinct. The
two traces are compared with their window records left out; a trace without
one is unchanged by that (`unrecorded_of_plain`). -/
structure Agreement (c : C) (env : Env) (u v w z : Machine P) (i : Nat) (placeRoot : Root) : Prop where
  source : ∃ s, stepAt c env u s = some v ∧ stepAt c env w s = some z
  before : unrecorded u.trace.toList = unrecorded w.trace.toList
  after : unrecorded v.trace.toList = unrecorded z.trace.toList
  free : ¬ Race u.trace
  root : u.store.root? placeRoot = w.store.root? placeRoot
  active : ∀ act name, placeRoot = .binding act name → (act ∈ u.store.acts ↔ act ∈ w.store.acts)
  objects : ∀ o, u.obj? o = w.obj? o
  release : v.objectReleaseAt i = z.objectReleaseAt i
  compared : Compared c env placeRoot u w
  read : ∀ {α : Type} {f : Machine P → α}, LocalRead c env placeRoot f → f u = f w

theorem compareCuts (I : Inputs c env) (X : Cut c env last i e u v a)
    (Y : Cut c env last i e w z b) (kind : e.kind = .access acc)
    (reach : Reaches c env (Machine.start c) m) (free : ¬ Race m.trace)
    (step : stepAt c env m s = some last) :
    a = b ∧ Agreement c env u v w z i acc.place.root := by
  have prior := Y.beforeFree I kind reach free step
  obtain ⟨rfl, before, after, eq⟩ := X.alignWith I Y kind prior
  have transport : ∀ {α : Type} {f : Machine P → α}, LocalRead c env acc.place.root f → f u = f w :=
    fun law => eq.read (reaches_unordered X.reach) (reaches_unordered Y.reach) law
  have flag := ChildEvents.releaseAt_reaches (X.reach.tail X.step) X.rest
    (Array.getElem?_eq_some_iff.mp X.seen).1
  have flag' := ChildEvents.releaseAt_reaches (Y.reach.tail Y.step) Y.rest
    (Array.getElem?_eq_some_iff.mp Y.seen).1
  exact ⟨rfl, ⟨_, X.step, Y.step⟩, before, after,
    sameFree (prefix_of_reaches X.reach (.step _ _ _ _ X.step X.rest))
      (prefix_of_reaches Y.reach (.step _ _ _ _ Y.step Y.rest)) before prior,
    transport (rootRead c env _), fun _ _ h => Iff.of_eq (transport (actRead c env h)),
    fun o => transport (objectRead c env _ o), flag.trans flag'.symm, eq, transport⟩

end Kernel.AccessComparison

namespace Kernel.CallProof

open AccessComparison

/-- Match the step at a trace index on any two numbered runs. The
race-free predecessor can belong to a third path. -/
theorem compareAccessTurns {C P : Type} [Code C P] {c : C} {env : Env}
    (values : StartArgsAreValues c) (guards : GuardsNameNoWord c)
    (rows : RowsNameTheirPlaces c env.unordered)
    {xs ys : Nat → Machine P} {p q t u i : Nat} {e : Event} {a : Access}
    (x : RunTo c env xs p) (y : RunTo c env ys q) (same : xs p = ys q)
    {m : Machine P} {s : StepSource} (reach : Reaches c env (Machine.start c) m)
    (free : ¬ Race m.trace) (last : stepAt c env m s = some (xs p))
    (tx : t < p) (uy : u < q) (ex : AtTurn xs t i e) (ey : AtTurn ys u i e)
    (kind : e.kind = .access a) :
    Agreement c env (xs t) (xs (t + 1)) (ys u) (ys (u + 1)) i a.place.root := by
  obtain ⟨b, bx⟩ := x.2 t tx
  obtain ⟨d, dy⟩ := y.2 u uy
  have X : Cut c env (xs p) i e (xs t) (xs (t + 1)) b :=
    ⟨x.started (Nat.le_of_lt tx), bx, x.reaches tx (Nat.le_refl _), ex.fresh, ex.seen⟩
  have Y : Cut c env (xs p) i e (ys u) (ys (u + 1)) d :=
    ⟨y.started (Nat.le_of_lt uy), dy, by rw [same]; exact y.reaches uy (Nat.le_refl _), ey.fresh, ey.seen⟩
  exact (compareCuts ⟨values, guards, rows⟩ X Y kind reach free last).2

#print axioms compareAccessTurns
#print axioms ChildEvents.releaseAt_reaches

end Kernel.CallProof
