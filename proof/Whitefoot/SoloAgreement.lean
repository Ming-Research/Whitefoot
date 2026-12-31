module

public import Whitefoot.SiteJudges
public import Whitefoot.StateProof.Header.Binder
public import Whitefoot.StateProof.Edges

/-! # One interpretation of the values shared at a launch [PAR-1, PAR-2] -/

@[expose] public section


namespace Kernel.SoloState
open StateProof StateProof.HeaderBinder

variable {σ : StateSetting} {launch s t : State σ} {initial v w : SValuation}
  {privateNames : Option (String × String)}

/-- Compare evaluations in the two actual states. The member can have
more nodes and different choices for joins introduced since launch. -/
structure Agrees (launch : State σ) (privateNames : Option (String × String))
    (initial : SValuation) (s : State σ) (v : SValuation) : Prop where
  values : ∀ x, SitePair.shares (launch, privateNames) x = true →
    contentIn (evalAll σ initial launch) x = contentIn (evalAll σ v s) x
  choices : ∀ j, launch.namesJoin j = true → initial.took j = v.took j

theorem Agrees.compare (a : Agrees launch privateNames initial s v)
    (b : Agrees launch privateNames initial t w) {x : String}
    (common : SitePair.shares (launch, privateNames) x = true) :
    contentIn (evalAll σ v s) x = contentIn (evalAll σ w t) x :=
  (a.values x common).symm.trans (b.values x common)

theorem statement (s : State σ) (v : SValuation) : Agrees s none v s v :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Separate changes of valuation on the old nodes from the growth
of the state. Either equality alone concerns only one of those changes. -/
theorem Agrees.extend (a : Agrees launch privateNames initial s v)
    (wf : s.WellFormed = true) (wf' : t.WellFormed = true)
    (sub : ∀ n ∈ s.nodes, n ∈ t.nodes)
    (present : ∀ x, SitePair.shares (launch, privateNames) x = true → s.has x = true)
    (kept : KeepsInputs s v w)
    (same : ∀ j, launch.namesJoin j = true → v.took j = w.took j) :
    Agrees launch privateNames initial t w := by
  refine ⟨?_, fun j hj => (a.choices j hj).trans (same j hj)⟩
  intro x hx
  obtain ⟨n, mem, rfl⟩ := node_of_has (present x hx)
  exact (a.values _ hx).trans ((kept n mem).trans (content_sub w wf wf' sub n mem).symm)

/-- The updated placement is the member's home. Only the new counter
value and its version can depend on this placement and the chosen index. -/
private theorem earlier {b : Counted} {ty : σ.Ty} {terms : String → Term} {P : Fact → Prop}
    (added : BinderAdded s b ty terms P t)
    (wf : s.WellFormed = true) (wf' : t.WellFormed = true)
    (fresh : s.has b.value = false) (free : ∀ n ∈ s.nodes, b.root ∉ n.placeRoots)
    (v : SValuation) (g : String → Option Place) (off : ∀ r, r ≠ b.root → g r = v.place r)
    (z : Int) {x : String} (common : SitePair.shares (t, some (b.value, b.ver)) x = true) :
    contentIn (evalAll σ (({v with place := g} : SValuation).supply
      [(b.value, some (.owned (.int 64 false z)))]) t) x = contentIn (evalAll σ v s) x := by
  have has : t.has x = true := (Bool.and_eq_true_iff.mp common).1
  obtain ⟨n, mem, rfl⟩ := node_of_has has
  have old : n ∈ s.nodes := by
    rw [added.nodes] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [SitePair.shares] at common
    rcases List.mem_cons.mp tail with rfl | h
    · simp [SitePair.shares] at common
    exact h
  have sub : ∀ u ∈ s.nodes, u ∈ t.nodes := by
    rw [added.nodes]
    exact fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  rw [content_sub _ wf wf' sub n old, evalAll_supply, evalAll_place_fresh v g off s free]
  intro u hu
  have ne : u.name ≠ b.value := by
    intro eq
    rw [← eq, has_of_mem hu] at fresh
    contradiction
  rw [List.lookup_cons, beq_eq_false_iff_ne.mpr ne]
  rfl

/-- Both valuations extend the same preheader interpretation. The common
one uses the lower endpoint and the member uses its installed index. -/
theorem counted {b : Counted} {ty : σ.Ty} {terms : String → Term} {P : Fact → Prop}
    (added : BinderAdded s b ty terms P t)
    (wf : s.WellFormed = true) (wf' : t.WellFormed = true)
    (fresh : s.has b.value = false) (free : ∀ n ∈ s.nodes, b.root ∉ n.placeRoots)
    (v : SValuation) (g : String → Option Place) (off : ∀ r, r ≠ b.root → g r = v.place r)
    (lower : Int) (index : Nat) :
    Agrees t (some (b.value, b.ver))
      (v.supply [(b.value, some (.owned (.int 64 false lower)))]) t
      (({v with place := g} : SValuation).supply
        [(b.value, some (.owned (.int 64 false (lower + index))))]) := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro x hx
  exact (earlier added wf wf' fresh free v v.place (fun _ _ => rfl) lower hx).trans
    (earlier added wf wf' fresh free v g off (lower + index) hx).symm

#print axioms counted

end Kernel.SoloState
