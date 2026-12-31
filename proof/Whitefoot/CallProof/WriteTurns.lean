module

public import Whitefoot.LiveRootTypes
public import Whitefoot.ConcurrencyProof.MemberRestrict

/-! # Carry a listed write back to the step that was asked about [PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

open AccessComparison

variable {C P Q T : Type} [Code C P] {c : C} {env : Env}
  {views : P → SiteView Q} {den : Machine P → Frame P → PlaceReading Q}
  {tc : TypeCells T} {typeOf : Q → Option T} {outside : T → Prop}
  {rootTy : Machine P → Root → Option T} {declared : Machine P → Root → T → Prop}
  {external : Machine P → Root → Prop} {listed : Machine P → Q → Place → Prop}

/-- Keep a concrete type until the final projection to WritesTyped.
In particular two failed lookups cannot establish this witness. -/
def ConcretePath (tc : TypeCells T) (ty : T) (v : Owned) (path : Path) (want : Option T) : Prop :=
  ∃ u, want = some u ∧
    (typeAtPath tc ty v path = some u ∨ (u = tc.word ∧ DescriptorWordAt tc ty v path))

theorem ConcretePath.project {ty : T} {v : Owned} {path : Path} {want : Option T}
    (h : ConcretePath tc ty v path want) :
    typeAtPath tc ty v path = want ∨ (want = some tc.word ∧ DescriptorWordAt tc ty v path) := by
  obtain ⟨u, rfl, part | ⟨rfl, desc⟩⟩ := h
  · exact .inl part
  · exact .inr ⟨rfl, desc⟩

/-- What remains on the path through the selected launch. The type
walk applies only when the selected root holds an owned value. -/
def WriteAtLaunch (views : P → SiteView Q) (den : Machine P → Frame P → PlaceReading Q)
    (tc : TypeCells T) (typeOf : Q → Option T)
    (start now : Machine P) (g : Frame P) (k : MemberKey) (a : Access) (t : T) : Prop :=
  ∃ u ∈ ((views g.point).member k.index).accesses, u.own = false ∧ u.use.writes = true ∧
    (u.defines = true → now.store.root? a.place.root = none) ∧
    (u.place = none ∨ ∃ q x, u.place = some q ∧ den start g k.index q x ∧ x.covers a.place = true ∧
      (∃ u, typeOf q = some u) ∧ ∀ v, now.store.root? a.place.root = some (.owned v) →
        ConcretePath tc t v x.path (typeOf q))

/-- The incoming race-free edge, the disputed write and the chosen
launch may be on three different paths to one endpoint. -/
theorem memberWrites_of_indexed (I : Inputs c env)
    (live : LiveRootTypes c env rootTy declared)
    (types : MemberDeclarationTypes tc typeOf outside rootTy external listed)
    {H : Machine P → Prop} (ends : AfterRaceFree c env H)
    (indexed : ∀ (ms : Nat → Machine P) p, RunTo c env ms p → H (ms p) →
      ∀ before last, TraceCut (ms p) before last →
      ∀ t i e a, t < p → AtTurn ms t i e → e.kind = .access a → a.writes = true →
      (ms p).objectReleaseAt i = false →
      ∀ j st g xs cs pc y k, MemberLaunch c env ms p j st g xs cs pc y k →
        ¬ Race (ms j).trace → y <+: e.origin → ¬ OwnRoot y a.place.root →
        external (ms t) a.place.root ∧
        ∀ ty, rootTy (ms t) a.place.root = some ty →
          WriteAtLaunch views den tc typeOf (ms j) (ms t) g k a ty) :
    MemberWritesTyped c env views den tc typeOf outside rootTy := by
  intro m end_ src reach free step u v s y k i e a prior took rest mem taken under fresh seen kind write rel far
  have path := Reaches.step _ _ _ s took rest
  have member := members_of_reaches prior path mem
  obtain ⟨_, recorded⟩ := LaunchViews.members_recorded (reach.tail step) (y, k) member
  have h := LaunchViews.launched_exists reach free step recorded
  have selected := h.choose_spec
  have seen' := (getElem?_of_prefix (prefix_of_reaches (prior.tail took) rest)
    (StrandTrace.inside seen)).trans seen
  have flag := (ChildEvents.releaseAt_reaches (prior.tail took) rest (StrandTrace.inside seen)).symm.trans rel
  obtain ⟨st, xs, cs, pc, next, site, first, later⟩ := selected.passed
  obtain ⟨ms, p, j, run, rfl, lt, start, after⟩ := path_through selected.reached first later
  obtain ⟨t, tp, event⟩ := turn_of_access run seen' kind
  obtain ⟨b, st', f, xs', cs', pc', L⟩ := member_launched run member taken
  have site' : AtSite c (ms j) st h.choose.2 xs cs pc := by rw [start]; exact site
  have first' : stepAt c env (ms j) (.strand st.id) = some (ms (j + 1)) := by rw [start, after]; exact first
  obtain ⟨rfl, rfl⟩ := launch_index run lt site' first' L selected.origin (by rw [start]; exact selected.count)
  obtain ⟨source, turn⟩ := run.2 t tp
  have X : Cut c env (ms p) i e (ms t) (ms (t + 1)) source :=
    ⟨run.started (Nat.le_of_lt tp), turn, run.reaches tp (Nat.le_refl _), event.fresh, event.seen⟩
  have Y : Cut c env (ms p) i e u v s := ⟨prior, took, rest, fresh, seen⟩
  have same := (compareCuts I X Y kind reach free step).2
  obtain ⟨ext, get⟩ := indexed ms p run (ends _ _ src reach free step) _ _ (traceCut reach free step)
    t i e a tp event kind write flag _ _ _ _ _ _ y k L (by rw [start]; exact selected.raceFree) under far
  obtain ⟨_, ty, read, actual, out⟩ := live.external_type types same ext
  obtain ⟨entry, inside, own, writes, empty, hit⟩ := get ty read
  refine ⟨ty, actual, out, entry, ?_, own, writes, fun defn => same.root.symm.trans (empty defn), ?_⟩
  · unfold viewsAt
    rw [LaunchViews.launched_point h.choose_spec]
    exact inside
  rcases hit with unknown | ⟨q, x, place, sel, cover, _, typed⟩
  · exact .inl unknown
  · rw [start] at sel
    exact .inr ⟨q, x, place, ⟨h, sel⟩, cover, fun value held => (typed value (same.root.trans held)).project⟩

#print axioms memberWrites_of_indexed

end Kernel.CallProof
