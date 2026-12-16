import Whitefoot.TypeProof.Generated
import Whitefoot.TypeProof.PartTypes
import Whitefoot.TypeProof.Typing

/-! # The calls and value types of a reachable instance

A type projection forgets function arguments. Recover the whole nominal
application from the supplying argument before forming its demand.
-/

namespace Kernel.L3.ViewProof
open Modules (Params Program DeclRef Site)

variable {pr : Params} {l3 : L3Params} {p : Program} {r : DeclRef} {i : Instance}
  {s : Site} {a b : Argument} {t x : Ty} {id : DeclId} {ts : List Ty} {cs : List CArg}

private theorem named_part (h : typePart a = some (.named id ts cs)) :
    ∃ xs, a = .nominal id xs ∧ typeParts xs = ts ∧ constants xs = cs := by
  cases a <;> simp [typePart] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨_, rfl, rfl, rfl⟩

/-- Every nominal under a projected type is itself the projection of a
subterm. Descend only through the arguments that contributed types. -/
private theorem nominal_part (ht : typePart a = some t) (mem : Ty.named id ts cs ∈ t.withArgs) :
    ∃ xs, Subterm a (.nominal id xs) ∧ typeParts xs = ts ∧ constants xs = cs := by
  induction t using tyInduction generalizing a with
  | int | float | unit | param => simp [Ty.withArgs] at mem
  | run => cases a <;> simp [typePart] at ht
  | named d us ds ih =>
    obtain ⟨xs, rfl, rfl, rfl⟩ := named_part ht
    rw [Ty.withArgs, withArgsList_eq] at mem
    rcases List.mem_cons.mp mem with self | below
    · cases self
      exact ⟨xs, .self _, rfl, rfl⟩
    · obtain ⟨u, hu, inside⟩ := List.mem_flatMap.mp below
      obtain ⟨y, hy, ey⟩ := PartTypes.mem_typeParts hu
      obtain ⟨ys, part, args⟩ := ih u hu ey inside
      exact ⟨ys, .nominal _ _ y _ hy part, args⟩

private theorem root_iff : x ∈ rootNominals t ↔
    x ∈ t.withArgs ∧ ∃ m n us ds, x = .named (.program m n) us ds := by
  rw [rootNominals, List.mem_filter]
  cases x with
  | named d => cases d <;> simp
  | _ => simp

/-- The fifth clause of ViewOf for one result type. Its supplier may be
a different instance in the same entry's execution closure. -/
def Traced (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) (t : Ty) : Prop :=
  ∀ x ∈ rootNominals t, ∃ key, Needed pr l3 p r key ∧ typePart key = some x

theorem traced_part (reach : Reachable pr l3 p r i)
    (source : ∀ d, Demands pr l3 p a d → d.request = s → Requested pr l3 p i d)
    (part : Subterm a b) (proj : typePart b = some t)
    (ok : Applied (Inventory.ofProgram pr l3 p) t) : Traced pr l3 p r t := by
  intro x hx
  obtain ⟨mem, m, n, us, ds, rfl⟩ := root_iff.mp hx
  obtain ⟨xs, sub, tys, vals⟩ := nominal_part proj mem
  obtain ⟨_, found, _⟩ := ok.2.2 _ _ _ mem
  obtain ⟨f, decl, hd, name⟩ := PartTypes.nominal_of_find found
  let d : NominalDemand := ⟨NameScope.of pr l3 p m f decl, xs, s⟩
  have key : d.term = .nominal (.program m n) xs := by
    change Argument.nominal (.program m decl.name) xs = _
    rw [name]
  have demand : Demands pr l3 p a d := by
    refine ⟨hd, rfl, ?_⟩
    rw [key]
    exact GeneratedProof.trans part sub
  refine ⟨_, ⟨i, d, reach, source d demand rfl, key⟩, ?_⟩
  rw [typePart, tys, vals]

theorem traced_actuals {sc : NameScope} (reach : Reachable pr l3 p r i)
    (boundary : boundaryScope pr l3 p i.fn = some sc)
    (args : ∀ u ∈ typeParts i.args, Applied (Inventory.ofProgram pr l3 p) u)
    (mem : t ∈ typeParts i.args) : Traced pr l3 p r t := by
  obtain ⟨y, hy, ty⟩ := PartTypes.mem_typeParts mem
  exact traced_part reach (fun d hd hs => .argument sc d boundary hd hs)
    (.function _ _ y _ hy (.self _)) ty (args t mem)

theorem traced_written {sc : NameScope} (reach : Reachable pr l3 p r i)
    (body : Defined pr l3 p i.fn sc) (use : Use sc s a) (sub : substitute i.args a = some b)
    {y : Argument} (part : Subterm b y) (proj : typePart y = some t)
    (ok : Applied (Inventory.ofProgram pr l3 p) t) : Traced pr l3 p r t :=
  traced_part reach (fun d hd hs => .written sc s a b d body use sub hd hs) part proj ok

theorem traced_inferred (reach : Reachable pr l3 p r i) (src : Inferred pr l3 p i s a)
    (proj : typePart a = some t) (ok : Applied (Inventory.ofProgram pr l3 p) t) :
    Traced pr l3 p r t :=
  traced_part reach (fun d hd hs => .inferred s a d src hd hs) (.self _) proj ok

theorem traced_field {parent : NominalDemand} (reach : Reachable pr l3 p r i)
    (req : Requested pr l3 p i parent) (use : Use parent.scope s a)
    (sub : substitute parent.args a = some b) (proj : typePart b = some t)
    (ok : Applied (Inventory.ofProgram pr l3 p) t) : Traced pr l3 p r t :=
  traced_part reach (fun d hd hs => .nested parent s a b d req use sub hd hs) (.self _) proj ok

/-- A fixed wrapper contributes exactly its children's program heads.
This also covers a wrapper introduced by an operation result. -/
theorem traced_named (fixed : ∀ m n, id ≠ .program m n)
    (args : ∀ u ∈ ts, Traced pr l3 p r u) : Traced pr l3 p r (.named id ts cs) := by
  intro y hy
  obtain ⟨mem, m, n, us, ds, rfl⟩ := root_iff.mp hy
  rw [Ty.withArgs, withArgsList_eq] at mem
  rcases List.mem_cons.mp mem with head | child
  · exact (fixed m n (Ty.named.inj head).1.symm).elim
  · obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp child
    exact args u hu _ (root_iff.mpr ⟨hx, m, n, us, ds, rfl⟩)

private theorem traced_run {paged : Bool} (h : Traced pr l3 p r t) :
    Traced pr l3 p r (.run paged t) := by
  simpa only [Traced, rootNominals, Ty.withArgs, List.filter_cons, Bool.false_eq_true,
    ↓reduceIte] using h

/-- A template with no program head can acquire one only from an actual.
In particular substitution may insert an entire nested application. -/
theorem traced_subst {σ : List Ty} {ρ : List CArg}
    (fixed : ∀ m n us ds, Ty.named (.program m n) us ds ∉ t.withArgs)
    (args : ∀ u ∈ σ, Traced pr l3 p r u) : Traced pr l3 p r (t.subst σ ρ) := by
  induction t using tyInduction with
  | int | float | unit => simp [Traced, rootNominals, Ty.subst, Ty.withArgs]
  | param k =>
    rw [Ty.subst]
    by_cases h : k < σ.length
    · exact args _ (getD_mem h (.param k))
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h),
        Traced, rootNominals, Ty.withArgs]
  | run b u ih =>
    rw [Ty.subst]
    apply traced_run
    apply ih
    intro m n us ds hx
    apply fixed m n us ds
    rw [Ty.withArgs]
    exact List.mem_cons_of_mem _ hx
  | named d us ds ih =>
    rw [Ty.subst, substList_eq_map]
    apply traced_named
    · rintro m n rfl
      apply fixed m n us ds
      rw [Ty.withArgs]
      exact List.mem_cons_self
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      apply ih u hu
      intro m n vs es hx
      apply fixed m n vs es
      rw [Ty.withArgs, withArgsList_eq]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u, hu, hx⟩)

theorem traced_template {σ : List Ty} {ρ : List CArg}
    (scope : Scoped σ.length ρ.length t)
    (fixed : ∀ m n us ds, Ty.named (.program m n) us ds ∉ t.withArgs)
    (args : ∀ u ∈ σ, Traced pr l3 p r (AtInstance i u)) :
    Traced pr l3 p r (AtInstance i (t.subst σ ρ)) := by
  rw [AtInstance, subst_comp _ _ scope]
  apply traced_subst fixed
  intro u hu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  exact args v hv

end Kernel.L3.ViewProof
