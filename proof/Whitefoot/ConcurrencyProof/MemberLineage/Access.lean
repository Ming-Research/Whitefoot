module

public import Whitefoot.ConcurrencyProof.MemberLineage.Lifecycle
public import Whitefoot.ConcurrencyProof.MemberLineage.Origins

/-! # The private bindings of an unfinished strand

A return can drop the running activation, and a pending step can drop
the activation a self-tail transfer replaced. A join can also touch
the first activations of the children it joins, all of which have
finished. A launch adds only fresh activations.
-/

@[expose] public section


namespace Kernel.Lineage

variable {P : Type} {m n : Machine P} {o x y s : StrandId} {ids : List StrandId}
  {N : StrandId → Prop} {st : Strand P} {a : ActId} {p : Place}

theorem clear (h : waitingAtJoin m ids = none) : Clear m ids := by
  rintro x hx ⟨t, ht, active⟩
  have bad := List.find?_eq_none.mp h x hx
  simp [ht, active] at bad

theorem Child.outside (h : Child m o x) (live : Active m y) (done : ¬ Active m x)
    (outside : ¬ y <+: o) : ¬ y <+: x := by
  obtain ⟨_, i, rfl⟩ := h
  intro pre
  rcases lastChild pre with shorter | rfl
  · exact outside shorter
  · exact done live

theorem Local.apart (h : Local o p) (pre : y <+: a.1) (outside : ¬ y <+: o) (name : String) :
    p.overlaps (Place.binding a name) = false := by
  have diff : p.root ≠ .binding a name := fun eq => outside (chain pre (h a name eq))
  simp [Place.overlaps, Place.covers, Place.binding, diff, Ne.symm diff]

/-- Every activation that appears or disappears has the origin of the
running frame, a joined child or a newly reserved child number. -/
def Changes (m n : Machine P) (o : StrandId) (ids : List StrandId) : Prop :=
  ∀ a : ActId, (a ∈ m.store.acts ↔ a ∈ n.store.acts) ∨ a.1 = o ∨
    a.1 ∈ ids ∨ ∃ len, Fresh o (m.counts o).started len a.1

theorem protectOutside (trace : Trace N o ids m n) (changes : Changes m n o ids)
    (used : Reserved m y) (outside : ¬ y <+: o) (apart : ∀ x ∈ ids, ¬ y <+: x) :
    Protected m n y := by
  intro a pre
  constructor
  · rcases changes a with same | eq | joined | ⟨len, fresh⟩
    · exact same
    · exact False.elim (outside (eq ▸ pre))
    · exact False.elim (apart _ joined pre)
    · obtain ⟨i, eq⟩ := fresh.child
      rw [eq] at pre
      rcases lastChild pre with sub | rfl
      · exact False.elim (outside sub)
      · exact False.elim (used.excludes fresh (by rw [eq]; exact self _))
  · intro e he acc eq name
    have ok := trace.kind he fun _ _ _ h => by rw [eq] at h; cases h
    rw [eq] at ok
    change Allowed o ids acc.place at ok
    rcases ok with here | ⟨x, hx, there⟩
    · exact here.apart pre outside name
    · exact there.apart pre (apart x hx) name

theorem protect (trace : Trace N o ids m n) (changes : Changes m n o ids)
    (children : ∀ x ∈ ids, Child m o x) (done : Clear m ids)
    (live : Active m y) (used : Reserved m y) (outside : ¬ y <+: o) :
    Protected m n y := by
  have apart : ∀ x ∈ ids, ¬ y <+: x :=
    fun x hx => (children x hx).outside live (done x hx) outside
  exact protectOutside trace changes used outside apart

theorem Changes.same (eq : n.store.acts = m.store.acts) : Changes m n o ids :=
  fun _ => .inl (by rw [eq])

theorem Changes.call {i : Nat} (eq : n.store.acts = (o, i) :: m.store.acts) :
    Changes m n o [] := by
  intro a
  by_cases hit : a = (o, i)
  · exact .inr (.inl (congrArg Prod.fst hit))
  · exact .inl (by simp [eq, hit])

theorem Changes.batch {len : Nat}
    (acts : ∀ a : ActId, a ∈ n.store.acts ↔ a ∈ m.store.acts ∨
      (a.2 = 0 ∧ Fresh o (m.counts o).started len a.1)) :
    Changes m n o [] := by
  intro a
  by_cases h : Fresh o (m.counts o).started len a.1
  · exact .inr (.inr (.inr ⟨len, h⟩))
  · exact .inl (by simp [acts, h])

theorem Changes.pop {act : ActId} (origin : act.1 = o)
    (keep : ∀ a, a ≠ act → (a ∈ m.store.acts ↔ a ∈ n.store.acts)) :
    Changes m n o [] := by
  intro a
  by_cases eq : a = act
  · exact .inr (.inl (eq.symm ▸ origin))
  · exact .inl (keep a eq)

theorem survivesPop {act : ActId} (ok : Owner m s act.1) (hs : Present m s)
    (hy : Present m y) (diff : y ≠ s)
    (keep : ∀ a, a ≠ act → (a ∈ m.store.acts ↔ a ∈ n.store.acts)) :
    Survives m n y := by
  intro a owner live
  have ne : a ≠ act := by
    intro eq
    subst a
    exact diff (owner.unique ok hy hs)
  exact (keep a ne).mp live

theorem survivesJoin (present : ∀ x ∈ ids, Present m x) (done : Clear m ids) (live : Active m y)
    (keep : ∀ a : ActId, a.1 ∉ ids → (a ∈ m.store.acts ↔ a ∈ n.store.acts)) :
    Survives m n y := by
  intro a owner mem
  have ne : a.1 ∉ ids := by
    intro joined
    have found := present a.1 joined
    have eq := equal owner.under (lengthLe (owner.longest _ found (self _)))
    exact done _ joined (eq ▸ live)
  exact (keep _ ne).mp mem

theorem scopeKinds (m : Machine P) (a : ActId) (near : a.1 = o ∨ a.1 ∈ ids) :
    ∀ k ∈ activationEnd m a, Kind N o ids k := by
  intro k hk
  have named : ∀ r ∈ (m.store.activationRoots a).filter (fun r => !m.endedBindings.contains r),
      ∃ name, r = .binding a name := by
    intro r hr
    obtain ⟨⟨root, held⟩, _, eq⟩ := List.mem_filterMap.mp (List.mem_filter.mp hr).1
    cases root <;> simp at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨_, rfl⟩
  unfold activationEnd at hk
  generalize (m.store.activationRoots a).filter (fun r => !m.endedBindings.contains r) = rs at hk named
  cases rs with
  | nil => exact absurd hk List.not_mem_nil
  | cons x xs =>
    obtain rfl := List.mem_singleton.mp hk
    intro r hr
    obtain ⟨name, eq⟩ := named r hr
    exact ⟨a, name, eq, near⟩

theorem dropMany (acts : List ActId) (store : Store) (h : Roots store) :
    Roots (acts.foldl Store.dropActivation store) ∧
    ∀ a ∉ acts, (a ∈ store.acts ↔ a ∈ (acts.foldl Store.dropActivation store).acts) := by
  induction acts generalizing store with
  | nil => exact ⟨h, by simp⟩
  | cons b bs ih =>
    obtain ⟨roots, keep⟩ := ih _ (h.drop b)
    refine ⟨roots, ?_⟩
    intro a ha
    simp only [List.mem_cons, not_or] at ha
    rw [List.foldl_cons, ← keep a ha.2]
    simp [Store.dropActivation, ha.1]

def Joined (N : StrandId → Prop) (m n : Machine P) (o : StrandId) (ids : List StrandId) : Prop :=
  Roots n.store ∧ Trace N o ids m n ∧ n.strands = m.strands ∧ n.origins = m.origins ∧
    n.members = m.members ∧
    ∀ a : ActId, a.1 ∉ ids → (a ∈ m.store.acts ↔ a ∈ n.store.acts)

theorem join {r : StrandReach} {cells : List Cell} {u v : Machine P}
    (roots : Roots m.store) (safe : Redirects o r.redirect)
    (targets : ∀ cl ∈ cells, Local o cl.cell)
    (children : ∀ j ∈ ids, ∀ t, m.strand? j = some t → Result j t)
    (reduce : reduceCells (m.emit s (ids.map EvKind.join)) s r (ids.map fun j => (j, 0))
      0 cells = .ok u) (deliver : joinResults u s r ids = .ok v) :
    let acts := ids.map fun j => ((j, 0) : ActId)
    let w := v.emit s (acts.flatMap (activationEnd v))
    Joined N m (w.dropActivations acts) o ids := by
  let acts := ids.map fun j => ((j, 0) : ActId)
  let w := v.emit s (acts.flatMap (activationEnd v))
  have red : Quiet N o ids m u := by
    refine .trans (.emit _ _ _ ?_) (.reductions
      (fun cl hc _ _ of_ => (Local.part (c := cl.places) (targets cl hc) of_.2.2).redirect safe) reduce)
    intro k hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    exact hj
  have results : Quiet N o ids u v := .results safe (fun _ h => h)
    (fun j hj t ht => children j hj t ((red.lookup j).symm.trans ht)) deliver
  have q : Quiet N o ids m w := by
    refine (red.trans results).trans (.emit _ _ _ ?_)
    intro k hk
    obtain ⟨a, mem, ha⟩ := List.mem_flatMap.mp hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
    exact scopeKinds _ _ (.inr hj) k ha
  obtain ⟨before, same⟩ := q.store roots
  obtain ⟨after, keep⟩ := dropMany acts w.store before
  refine ⟨after, q.trace, q.strands, q.origins, q.members, ?_⟩
  intro a ha
  have absent : a ∉ acts := by
    intro mem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
    exact ha hj
  exact (show a ∈ m.store.acts ↔ a ∈ w.store.acts by rw [same]).trans (keep a absent)

end Kernel.Lineage
