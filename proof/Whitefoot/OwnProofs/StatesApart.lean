import Whitefoot.OwnProofs.RowBinding
import Whitefoot.OwnProofs.RowPrefixReferences

/-!
# What a function is passed beside the states it opens [OWN-7, WAIT-1]

A statement begins only where its strand holds no state. So a reference
parameter names no state that a statement of the function opens, whether or
not the row reaches the parameter. `atomicSources` checks a step for it at
both ends: a step of an activation that was passed a state begins no
statement, and names that state through no binding of its own. Between the
ends, an access of such a step binds no statement binding (`binder_kept`), so
the same is true in the store before each access (`at_access`) and at each
event boundary (`at_boundary`).
-/

namespace Kernel
namespace StatesApart

/-- A place put in a store leaves a reference at its root only as the whole
value written there. -/
private theorem put_ref {s t : Store} {p : Place} {value : Option Held} {q : Place} {ks : List Place}
    (write : s.put p value = some t) (at_ : t.root? p.root = some (.ref q ks)) :
    p.path = [] ∧ value = some (.ref q ks) := by
  obtain ⟨r, path⟩ := p
  cases path with
  | nil =>
    rw [Store.put_root] at write
    cases write
    exact ⟨rfl, (Store.root?_setRoot_self _ _ _).symm.trans at_⟩
  | cons i rest =>
    simp only [Store.put] at write
    split at write <;> try contradiction
    all_goals
      obtain ⟨v, _, hv⟩ := Option.map_eq_some_iff.mp write
      subst t
      have eq := (Store.root?_setRoot_self _ _ _).symm.trans at_
      cases eq

/-- A reference at the root an access works on was there before it, or the
access recorded binding it. -/
private theorem advance_ref {P : Type} {r : StrandReach} {row next : Row P} {s t : Store}
    {access : Access} {records : List RowEvent} {q : Place} {ks : List Place}
    (advance : RowAdvance r row s access records next t)
    (claimOwned : ∀ h, access.claim = true → .access access (some h) ∈ records → h.targets = none)
    (at_ : t.root? access.place.root = some (.ref q ks)) :
    s.root? access.place.root = some (.ref q ks) ∨ .refBind access.place.root [q] ⟨none, ks⟩ ∈ records := by
  cases advance with
  | read => exact .inl at_
  | consume _ _ _ put => exact absurd (put_ref put at_).2 (by simp)
  | @write _ value _ _ _ _ eq _ put =>
    obtain ⟨whole, written⟩ := put_ref put at_
    have same : value = .ref q ks := Option.some.inj written
    subst value
    exact .inr (by simp [RowEvent.ofWrite, whole, Held.targets, Held.support, Held.base, Held.selectors])
  | @claim _ _ _ _ _ _ value _ eq _ _ _ put =>
    cases value with
    | none => cases put; exact .inl at_
    | some h =>
      have same : h = .ref q ks := Option.some.inj (put_ref put at_).2
      subst h
      have none := claimOwned (.ref q ks) (by rw [eq]) (by simp)
      simp [Held.targets] at none

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A statement's binding has a source name. -/
private theorem binder_name (d : RowRun C P Ty) {y : String} (hy : y ∈ d.b.atomicBinders) :
    machineName y = false := by
  obtain ⟨n, hn, inNode⟩ := List.mem_flatMap.mp hy
  obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp inNode
  have inNames : y ∈ e.names := by
    cases e <;> simp_all [Ev.names]
  obtain ⟨_, _, _, _, _, _, _, _, names, _⟩ := d.reached.1
  have body := List.all_eq_true.mp names d.b (List.mem_of_getElem? d.body)
  have h : y ∈ d.b.nodes.flatMap (·.evs.flatMap Ev.names) :=
    List.mem_flatMap.mpr ⟨n, hn, List.mem_flatMap.mpr ⟨e, he, inNames⟩⟩
  simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp body).2 y (List.mem_append.mpr (.inr h))

/-- In a row that begins no statement, an access leaves in a statement's
binding only a reference that was there before it. -/
theorem binder_kept (d : RowContext C P Ty) (noBegin : d.node.beginsAtomic = false)
    (x : RowAccess d.toRowRun) {y : String} (hy : y ∈ d.b.atomicBinders) {q : Place}
    {ks : List Place} (after : x.after.root? (.binding d.f.act y) = some (.ref q ks)) :
    x.before.root? (.binding d.f.act y) = some (.ref q ks) := by
  by_cases same : Root.binding d.f.act y = x.access.place.root
  case neg => exact (RowPrefixReferencesProof.advance_other x.advance same).symm.trans after
  rw [same] at after ⊢
  rcases advance_ref x.advance (RowPrefixReferencesProof.claim_owned x) after with old | record
  · exact old
  exfalso
  rw [← same] at record
  rcases (rowPrefixBindings C P Ty d).1.2 x _ _ _ record with transfer | atomic | source
  · have outside : passedRefsOutside d.m.store d.f.act = true := by
      have agree := d.agrees
      simp only [frameAgrees, Bool.and_eq_true] at agree
      exact (Bool.and_eq_true_iff.mp agree.1.2.2).1
    obtain ⟨i, _, _, root, _⟩ := RowPrefixReferencesProof.tail_record d.toRowRun outside transfer
    have name : y = tempName "arg" i := (Root.binding.inj root).2
    have user := binder_name d.toRowRun hy
    rw [name, Creation.argument_machine] at user
    cases user
  · unfold atomicBindMatches at atomic
    split at atomic
    · rename_i z p guard last
      obtain ⟨pre, events⟩ := List.getLast?_eq_some_iff.mp last
      have mem : Ev.atomicBegin z p guard ∈ d.node.evs := by rw [events]; simp
      have no := List.any_eq_false.mp noBegin _ mem
      exact no rfl
    · cases atomic
  · obtain ⟨pre, e, post, i, name, events, bound, root, _⟩ := source
    have eq : y = name := (Root.binding.inj root).2
    subst name
    exact RowBinding.binder_not_atomic (d := d) (by rw [events]; simp) (List.mem_of_getElem? bound) hy

/-- The states' bindings of the store `now` name a state only where the store
on entry does, or the step begins a statement. -/
private theorem opened_of (d : RowRun C P Ty) (reach : d.R.Reached d.m) {now : Store}
    (kept : d.node.beginsAtomic = false → ∀ y ∈ d.b.atomicBinders, ∀ q ks,
      now.root? (.binding d.f.act y) = some (.ref q ks) → d.m.store.root? (.binding d.f.act y) = some (.ref q ks)) :
    StatesOpened d.context.body d.m.store now d.f.act := by
  intro name t binder o ks v z param hb here saved target root
  cases begins : d.node.beginsAtomic with
  | true => exact atomicSources_param (d.outside_state reach).1 begins param saved target o root
  | false =>
    have before := kept begins binder hb _ _ here
    have apart := (atomicSources_entry (d.outside_state reach).1 param saved target root).1
    unfold Body.stateApart at apart
    have no := List.all_eq_true.mp apart binder hb
    simp [before] at no

/-- In the store a step starts from. -/
theorem at_start (d : RowRun C P Ty) (reach : d.R.Reached d.m) :
    StatesOpened d.context.body d.m.store d.m.store d.f.act :=
  opened_of d reach fun _ _ _ _ _ h => h

/-- In the store a step leaves. -/
theorem at_end (d : RowRun C P Ty) (reach : d.R.Reached d.m) :
    StatesOpened d.context.body d.m.store d.store d.f.act := by
  intro name t binder o ks v z param hb here saved target root
  have apart := (atomicSources_entry (d.outside_state reach).1 param saved target root).2
  unfold Body.stateApart at apart
  have no := List.all_eq_true.mp apart binder hb
  simp [here] at no

/-- Where the step begins no statement, a reference a statement's binding
holds before an access is the one it held when the step started. -/
theorem binder_before (d : RowContext C P Ty) (noBegin : d.node.beginsAtomic = false) (x : RowAccess d.toRowRun) :
    ∀ y ∈ d.b.atomicBinders, ∀ q ks, x.before.root? (.binding d.f.act y) = some (.ref q ks) →
      d.m.store.root? (.binding d.f.act y) = some (.ref q ks) := by
  have count : (RowEvent.accesses x.prior).length ≤ (RowEvent.accesses d.events).length := by
    obtain ⟨pre, e, sa, position⟩ := x.positions.1
    have lt := (List.getElem?_eq_some_iff.mp (x.static_at position)).1
    rw [d.access_count]
    exact Nat.le_of_lt lt
  exact d.toRowRun.prefix_invariant
    (Q := fun s => ∀ y ∈ d.b.atomicBinders, ∀ q ks, s.root? (.binding d.f.act y) = some (.ref q ks) →
      d.m.store.root? (.binding d.f.act y) = some (.ref q ks))
    (fun _ _ _ _ h => h) (fun a before y hy q ks h => before y hy q ks (binder_kept d noBegin a hy h))
    _ count x.path rfl

/-- In the store before each access of a step. -/
theorem at_access (d : RowContext C P Ty) (x : RowAccess d.toRowRun) :
    StatesOpened d.context.body d.m.store x.before d.f.act :=
  opened_of d.toRowRun d.reached fun noBegin => binder_before d noBegin x

/-- At each event boundary of a step. -/
theorem at_boundary (d : RowContext C P Ty) {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (cut : d.boundary pre s prior) : StatesOpened d.context.body d.m.store s d.f.act := by
  apply opened_of _ d.reached
  intro noBegin
  exact d.toRowRun.boundary_invariant
    (Q := fun s => ∀ y ∈ d.b.atomicBinders, ∀ q ks, s.root? (.binding d.f.act y) = some (.ref q ks) →
      d.m.store.root? (.binding d.f.act y) = some (.ref q ks))
    (fun _ _ _ _ h => h) (fun a before y hy q ks h => before y hy q ks (binder_kept d noBegin a hy h)) cut

end

section
variable {Ty : Type} {entry now : Store} {act : ActId}

theorem _root_.Kernel.RootsBeside.swap {p q : SRoot} (h : RootsBeside entry now act p q) :
    RootsBeside entry now act q p :=
  fun u v hu hv a ha b hb => Ne.symm (h v u hv hu b hb a ha)

/-- A reference parameter and the state of a statement of the body select
different storage. -/
theorem rootsBeside [DecidableEq Ty] {b : Body Ty} {name binder : String}
    (opened : StatesOpened b entry now act) (param : b.isRefParam name = true)
    (bound : b.atomicBinders.contains binder = true) :
    RootsBeside entry now act (.refParam name) (.state binder) := by
  obtain ⟨⟨x, t, m⟩, mem, eq⟩ := List.any_eq_true.mp param
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  have hb : binder ∈ b.atomicBinders := by simpa using bound
  intro u v hu hv a ha c hc
  simp only [formationStore, rootSel] at hv
  split at hv
  case h_2 => cases hv
  rename_i o ks here
  obtain rfl := Option.some.inj hv
  have state : c.root = .state o := by
    rcases hc with hc | hc
    · have eq : c = ⟨.state o, []⟩ := by simpa [Sel.places] using hc
      rw [eq]
    · simp [Sel.base?] at hc
  rw [state]
  simp only [formationStore, rootSel, Store.root?_setRoot_self] at hu
  cases saved : entry.root? (.binding act (entryName x)) with
  | none => simp [saved] at hu
  | some w =>
    apply opened x t binder o ks w a mem hb here saved
    cases w with
    | owned => simp [saved] at hu
    | ref z =>
      have eq : u = .one z := by simpa [saved] using hu.symm
      subst u
      exact .inl (by simpa [Sel.places, Sel.base?, Held.targets] using ha)
    | range base es =>
      have eq : u = .elems base es := by simpa [saved] using hu.symm
      subst u
      rcases ha with ha | ha
      · exact .inl (by simpa [Sel.places, Held.targets] using ha)
      · exact .inr (by simpa [Sel.base?, Held.base] using ha)

end

/-- The selection of a path without a referent step lies under what its root
selects. -/
private theorem under_root {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation}
    {s : Store} {act : ActId} {p : RPlace Ty} {x : Sel} (nd : p.hasDeref = false)
    (sel : concretize tc val s act p = some x) :
    ∃ u, rootSel s act p.root = some u ∧ Joins.Encloses (some u) x.places x.base? := by
  have own : Joins.Encloses (concretize tc val s act p) x.places x.base? := by
    rw [sel]
    refine ⟨fun w hw => ⟨w, hw, ov_covers_refl w⟩, ?_⟩
    intro b hb
    cases x with
    | one => cases hb
    | elems base es => cases hb; exact .inr ⟨es, rfl⟩
  rw [ov_conc_fold] at own
  have outer := Joins.enclose_prefix _ _ (fun a ha eq => by
    subst a
    simp [RPlace.hasDeref, ha] at nd) own
  obtain ⟨u, hu⟩ := RowComparison.present outer
  rw [hu] at outer
  exact ⟨u, hu, outer⟩

/-- Two paths are answered apart where whatever they select lies apart. -/
private theorem query_of_beside {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation}
    {s : Store} {act : ActId} {p q : RPlace Ty}
    (h : ∀ x y, concretize tc val s act p = some x → concretize tc val s act q = some y → x.beside y) :
    (Query.apart p q).holds tc val s act = true := by
  cases hp : concretize tc val s act p with
  | none => simp [Query.holds, hp]
  | some x =>
    cases hq : concretize tc val s act q with
    | none => simp [Query.holds, hp, hq]
    | some y => exact RowComparison.apart_of_beside hp hq (h x y hp hq)

end StatesApart

open StatesApart RowComparison in
theorem parameterStateApart : ParameterStateApart := by
  intro C P Ty _ _ d reach name t binder p q param bound hp hq np nq
  have isParam : d.b.isRefParam name = true := by
    unfold Body.isRefParam
    exact List.any_eq_true.mpr ⟨_, param, by simp⟩
  have isBinder : d.b.atomicBinders.contains binder = true := by simpa using bound
  have roots := StatesApart.rootsBeside (at_start d reach) isParam isBinder
  have restored : ∀ r : SRoot, rootSel (formationStore d.m.store d.m.store d.f.act r) d.f.act r =
      rootSel d.m.store d.f.act r := by
    intro r
    cases r with
    | refParam n => simp only [formationStore, rootSel, Store.root?_setRoot_self]
    | _ => rfl
  have beside : ∀ x y, concretize d.R.tc (d.R.val d.m d.f) d.m.store d.f.act p = some x →
      concretize d.R.tc (d.R.val d.m d.f) d.m.store d.f.act q = some y → x.beside y := by
    intro x y hx hy
    obtain ⟨u, hu, ux⟩ := under_root np hx
    obtain ⟨v, hv, vy⟩ := under_root nq hy
    rw [hp] at hu
    rw [hq] at hv
    have ne := roots u v ((restored _).trans hu) ((restored _).trans hv)
    exact beside_under ⟨fun a ha b hb => ov_overlaps_of_root (ne a (.inl ha) b (.inl hb)),
      fun a ha b hb => (ov_no_prefix_of_apart (ov_overlaps_of_root (ne a (.inl ha) b (.inr hb)))).2,
      fun b hb a ha => (ov_no_prefix_of_apart
        (ov_overlaps_of_root (Ne.symm (ne a (.inr ha) b (.inl hb))))).2⟩ ux vy
  exact ⟨query_of_beside beside, query_of_beside fun y x hy hx => RowComparison.swap (beside x y hx hy)⟩

end Kernel
