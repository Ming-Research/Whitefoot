module

public import Whitefoot.ReadProgram.Reader

@[expose] public section


namespace Kernel.ReadProgram

private theorem map_success {A B C : Type} {f : A → Option B} {xs : List A} {ys : List B}
    (read : xs.mapM f = some ys) (left : A → C) (right : B → C)
    (same : ∀ x y, f x = some y → left x = right y) :
    xs.map left = ys.map right := by
  induction xs generalizing ys with
  | nil => cases read; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at read
    obtain ⟨y, atHead, tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨zs, rest, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    rw [List.map_cons, List.map_cons, same _ _ atHead, ih rest]

/-- Preserve the distinction between a reference to a run and a reference
to a single value. The result lists use the same order as the parameters. -/
def boundaryType (p : BoundaryParam Ty) : String × MT :=
  (p.name, match p.mode, p.type with
  | .owned, t => .owned t
  | .rangeRef, .run paged elem => .ref (.run paged elem)
  | _, t => .ref (.one t))

theorem boundary_parameters {b : Built} {c : Callable} {d : Boundary Ty RelClause}
    (read : b.boundary? c = some d) :
    c.params = d.params.map boundaryType ∧ c.results.map Prod.snd = d.results.map MT.owned ∧
    d.row = c.row.map (·.entry) ∧ d.waits = c.waits ∧ d.supplied = c.supplied := by
  unfold Built.boundary? Callable.boundary at read
  obtain ⟨ps, hp, tail⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨rs, hr, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp tail
  cases eq
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · rw [← List.map_id c.params]
    refine map_success hp id boundaryType ?_
    rintro ⟨x,t⟩ y read
    cases t with
    | ref k => cases k <;> cases read <;> rfl
    | owned => cases read; rfl
    | unread => cases read
  · refine map_success hr Prod.snd MT.owned ?_
    rintro ⟨x,t⟩ y read
    cases t <;> cases read
    rfl

theorem boundary_modes (ps : List (BoundaryParam Ty)) :
    (ps.map boundaryType).map (fun x => x.2.isRef) = ps.map (·.mode != .owned) := by
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨x,m,t⟩ _
  cases m <;> cases t <;> rfl

theorem boundary_referent (p : BoundaryParam Ty) :
    referentOf (boundaryType p).2 = if p.mode == .owned then none else some p.type := by
  rcases p with ⟨x,m,t⟩
  cases m <;> cases t <;> rfl

theorem boundary_row {b : Built} {o : Outer} {c : Callable} {d : Boundary Ty RelClause}
    {name : String} (found : b.callable? name = some c) (read : b.boundary? c = some d) :
    (rowRegions b o .writes name).map Prod.fst =
      (d.row.filter (·.cat == .writes)).map (·.root) := by
  unfold rowRegions
  rw [found, (boundary_parameters read).2.2.1]
  dsimp only
  induction c.row with
  | nil => rfl
  | cons e es ih =>
    cases h : e.entry.cat == Cat.writes <;> simp [h,ih]

end Kernel.ReadProgram
