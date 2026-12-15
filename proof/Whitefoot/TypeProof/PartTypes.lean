import Whitefoot.TypeProof.Finite
import Whitefoot.TypeProof.Subst
import Whitefoot.Chapter6Statements

/-! # Finiteness of owned part types

A step from a nominal commutes with substitution. A path can also
reach a type parameter and then continue inside its actual argument.
-/

namespace Kernel.L3

variable {inv : Inventory} {id : DeclId} {ts : List Ty} {cs : List CArg} {t u : Ty}

theorem find_mem {d : Decl} (found : inv.find? id = some d) : (id, d) ∈ inv.decls := by
  unfold Inventory.find? at found
  obtain ⟨⟨i, decl⟩, get, rfl⟩ := Option.map_eq_some_iff.mp found
  have e : i = id := by simpa using List.find?_some get
  subst i
  exact List.mem_of_find?_eq_some get

namespace PartTypes

private def Fields (p : PartsCell) : Prop := p = .fieldsOwned ∨ p = .payloadFieldsOwned

private theorem named_not_fields {r : TypeRow} (h : namedRow id [] = some r) :
    ¬ Fields r.parts := by
  unfold namedRow at h
  split at h <;> (try split at h) <;> cases h <;> unfold Fields <;> decide

/-- Only a runtime capacity can be absent. Such a row selects no fields. -/
private theorem field_domain (decls : Declarations inv) (arity : Arity inv id ts cs)
    (cell : Fields (rowOf inv (.named id ts cs)).parts) :
    ∃ d, inv.find? id = some d ∧ ∀ f ∈ d.allFields,
      Applied inv f.ty ∧ Scoped ts.length cs.length f.ty := by
  obtain ⟨d, hd, types, hc⟩ := arity
  rcases hc with consts | ⟨rfl, r, s, hr, _⟩
  · refine ⟨d, hd, ?_⟩
    rw [types, consts]
    exact decls.2.2.2 id d (find_mem hd)
  · rw [rowOf, hr] at cell
    exact (named_not_fields hr cell).elim

private theorem step_cases (edge : u ∈ ownedStepTys inv (.named id ts cs)) :
    (Fields (rowOf inv (.named id ts cs)).parts ∧
      u ∈ declFieldTys inv (.named id ts cs) ts cs) ∨
    u ∈ ts ∨ ∃ v ∈ ts, u = v.option := by
  rw [ownedStepTys] at edge
  cases e : (rowOf inv (.named id ts cs)).parts <;> rw [e, partsStepTys] at edge
  case fieldsOwned => exact .inl ⟨.inl rfl, edge⟩
  case payloadFieldsOwned => exact .inl ⟨.inr rfl, edge⟩
  case elementsOwned => exact .inr (.inl (List.mem_of_mem_take edge))
  case contentOwned => exact .inr (.inl (List.mem_of_mem_take edge))
  case entriesOwned =>
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp edge
    exact .inr (.inr ⟨v, List.mem_of_mem_take hv, rfl⟩)
  all_goals cases edge

private theorem option_arity (program : ProgramInventory inv) (x : Ty) :
    Arity inv (.prelude "Option") [x] [] := by
  obtain ⟨own, eq⟩ := program
  let d : Decl :=
    { kind := .enum, tparams := [.none],
      variants := [{ name := "None" }, { name := "Some", fields := [{ name := "value", ty := .param 0 }] }] }
  refine ⟨d, ?_, rfl, .inl rfl⟩
  unfold Inventory.find?
  rw [eq]
  rfl

variable {n c : Nat}

private theorem step_applied (decls : Declarations inv)
    (ok : Applied inv t ∧ Scoped n c t) (edge : u ∈ ownedStepTys inv t) :
    Applied inv u ∧ Scoped n c u := by
  cases t with
  | named i us ds =>
    obtain ⟨arity, args⟩ := applied_named.mp ok.1
    obtain ⟨types, consts⟩ := scoped_named.mp ok.2
    rcases step_cases edge with ⟨cell, field⟩ | mem | ⟨v, hv, rfl⟩
    · obtain ⟨d, hd, fields⟩ := field_domain decls arity cell
      simp only [declFieldTys, Inventory.declOf, hd] at field
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp field
      exact ⟨(fields f hf).1.subst args ds, (fields f hf).2.subst types consts⟩
    · exact ⟨args _ mem, types _ mem⟩
    · exact ⟨applied_named.mpr ⟨option_arity decls.1 v, by simpa using args v hv⟩,
        scoped_named.mpr ⟨by simpa using types v hv, by simp⟩⟩
  | _ => cases edge

theorem ownedPart_applied (decls : Declarations inv)
    (ok : Applied inv t ∧ Scoped n c t) (path : OwnedPart inv t u) :
    Applied inv u ∧ Scoped n c u := by
  unfold OwnedPart at path
  induction path with
  | refl => exact ok
  | step _ _ _ edge _ ih => exact ih (step_applied decls ok edge)

private theorem namedRow_map (i : DeclId) (ds : List CArg) (f : CArg → CArg) :
    namedRow i (ds.map f) = namedRow i ds := by
  cases ds with
  | nil => rfl
  | cons a as =>
    rw [List.map_cons]
    unfold namedRow
    split <;> first | rfl | (split <;> first | rfl | contradiction)

/-- Only the fields case needs scope. All other nonempty cells take a
prefix of the type arguments, possibly wrapping its elements in Option. -/
theorem ownedStep_subst (decls : Declarations inv) (ok : Applied inv (.named id ts cs))
    (σ : List Ty) (ρ : List CArg) :
    ownedStepTys inv ((Ty.named id ts cs).subst σ ρ) =
      (ownedStepTys inv (.named id ts cs)).map (Ty.subst σ ρ) := by
  have row : rowOf inv (.named id (ts.map (Ty.subst σ ρ)) (cs.map (CArg.subst ρ))) =
      rowOf inv (.named id ts cs) := by simp only [rowOf, namedRow_map]
  have fields (cell : Fields (rowOf inv (.named id ts cs)).parts) :
      declFieldTys inv (.named id (ts.map (Ty.subst σ ρ)) (cs.map (CArg.subst ρ)))
          (ts.map (Ty.subst σ ρ)) (cs.map (CArg.subst ρ)) =
        (declFieldTys inv (.named id ts cs) ts cs).map (Ty.subst σ ρ) := by
    obtain ⟨d, hd, domain⟩ := field_domain decls (applied_named.mp ok).1 cell
    simp only [declFieldTys, Inventory.declOf, hd, List.map_map]
    exact List.map_congr_left fun f hf => (subst_comp σ ρ (domain f hf).2).symm
  simp only [Ty.subst, substList_eq_map, ownedStepTys, row]
  cases e : (rowOf inv (.named id ts cs)).parts
  case fieldsOwned => exact fields (.inl e)
  case payloadFieldsOwned => exact fields (.inr e)
  all_goals cases ts <;> rfl

theorem ownedPart_subst (decls : Declarations inv) (ok : Applied inv t ∧ Scoped n c t)
    (σ : List Ty) (ρ : List CArg) (path : OwnedPart inv (t.subst σ ρ) u) :
    ∃ v, OwnedPart inv t v ∧ (u = v.subst σ ρ ∨
      ∃ j, v = .param j ∧ OwnedPart inv (σ.getD j (.param j)) u) := by
  unfold OwnedPart at path
  generalize eq : Ty.subst σ ρ t = start at path
  induction path generalizing t with
  | refl => exact ⟨t, Reach.refl _, .inl eq.symm⟩
  | step x y z edge rest ih =>
    subst x
    cases t with
    | param j =>
      exact ⟨_, Reach.refl _, .inr ⟨j, rfl, Reach.step _ _ _ edge rest⟩⟩
    | named i us ds =>
      rw [ownedStep_subst decls ok.1] at edge
      obtain ⟨v, hv, ev⟩ := List.mem_map.mp edge
      obtain ⟨w, hw, choice⟩ := ih (step_applied decls ok hv) ev
      exact ⟨w, Reach.step _ _ _ hv hw, choice⟩
    | _ => simp [Ty.subst, ownedStepTys] at edge

/-! ## Fixed declarations and finite covers -/

private theorem option_step (program : ProgramInventory inv) (t : Ty) :
    ownedStepTys inv t.option = [t] := by
  rcases inv with ⟨ds⟩
  obtain ⟨own, eq⟩ := program
  dsimp only at eq
  subst ds
  rfl

/-- The fixed fields are parameters, integers, or nominal leaves.
A shared handle does not own the state it reaches. -/
private def fixedField : Ty → Bool
  | .param _ | .int .. | .named (.prelude "Bool") .. |
    .named (.prelude "Shared") .. | .named (.prelude "SharedRead") .. => true
  | _ => false

private theorem fixed_step (program : ProgramInventory inv) {d : Decl} {f : Field}
    (hd : (id, d) ∈ Prelude.decls ++ Host.decls) (hf : f ∈ d.allFields) :
    f.ty.subst ts cs ∈ ts ∨ ownedStepTys inv (f.ty.subst ts cs) = [] := by
  have table : (Prelude.decls ++ Host.decls).all
      (fun p => p.2.allFields.all fun a => fixedField a.ty) = true := by rfl
  have shape : fixedField f.ty = true :=
    List.all_eq_true.mp (List.all_eq_true.mp table _ hd) f hf
  rcases inv with ⟨ds⟩
  obtain ⟨own, eq⟩ := program
  dsimp only at eq
  subst ds
  generalize f.ty = x at shape ⊢
  unfold fixedField at shape
  split at shape <;> subst_vars <;> first | contradiction | exact .inr rfl | skip
  rename_i j
  by_cases hj : j < ts.length
  · exact .inl (getD_mem hj (.param j))
  · right
    simp only [Ty.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hj),
      Option.getD_none, ownedStepTys]

/-- A step that can continue outside the arguments comes from a program
field, or from the Option around the entry of a map. -/
private theorem child (program : ProgramInventory inv) (edge : u ∈ ownedStepTys inv (.named id ts cs)) :
    u ∈ ts ∨ (∃ v ∈ ts, u = v.option) ∨ ownedStepTys inv u = [] ∨
      ∃ m name d, id = .program m name ∧ inv.find? id = some d ∧
        ∃ f ∈ d.allFields, u = f.ty.subst ts cs := by
  rcases step_cases edge with ⟨_, field⟩ | mem | entry
  · simp only [declFieldTys, Inventory.declOf] at field
    cases hd : inv.find? id with
    | none => simp [hd] at field
    | some d =>
      rw [hd] at field
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp field
      have mem := find_mem hd
      obtain ⟨own, eq⟩ := program
      rw [eq] at mem
      rcases List.mem_append.mp mem with fixed | source
      · rcases fixed_step (inv := inv) (ts := ts) (cs := cs) ⟨own, eq⟩ fixed hf with arg | leaf
        · exact .inl arg
        · exact .inr (.inr (.inl leaf))
      · obtain ⟨⟨m, name, decl⟩, _, e⟩ := List.mem_map.mp source
        exact .inr (.inr (.inr ⟨m, name, d, (congrArg Prod.fst e).symm, hd, f, hf, rfl⟩))
  · exact .inl mem
  · exact .inr (.inl entry)

private theorem leaf_eq (leaf : ownedStepTys inv t = []) (path : OwnedPart inv t u) : u = t := by
  cases path with
  | refl => rfl
  | step _ _ _ edge _ => simp [leaf] at edge

private theorem leaf_cover (leaf : ownedStepTys inv t = []) : Cover (OwnedPart inv t) :=
  ⟨[t], fun _ path => List.mem_singleton.mpr (leaf_eq leaf path)⟩

private theorem mem_cover {xs : List Ty} : Cover (fun x => x ∈ xs) :=
  ⟨xs, fun _ h => h⟩

/-- Close a family of projected terms under the table. Entry wrappers
add one layer. A terminal field need only be counted among the immediate
children, so its type need not have an argument representation. -/
private theorem projected_cover (program : ProgramInventory inv) {P : Ty → Prop}
    (finite : Cover P)
    (args : ∀ i us ds, P (.named i us ds) → ∀ x ∈ us, P x)
    (fields : ∀ m name us ds d, P (.named (.program m name) us ds) →
      inv.find? (.program m name) = some d → ∀ f ∈ d.allFields,
        P (f.ty.subst us ds) ∨ ownedStepTys inv (f.ty.subst us ds) = [])
    (root : P t) : Cover (OwnedPart inv t) := by
  let Q := fun x => P x ∨ ∃ v, P v ∧ v.option = x
  have finiteQ : Cover Q := finite.union (finite.map Ty.option)
  have step (x y : Ty) (hx : Q x) (edge : y ∈ ownedStepTys inv x) :
      Q y ∨ ownedStepTys inv y = [] := by
    rcases hx with hp | ⟨v, hv, rfl⟩
    · cases x with
      | named i us ds =>
        rcases child program edge with mem | ⟨v, hv, rfl⟩ | leaf | ⟨m, name, d, rfl, hd, f, hf, rfl⟩
        · exact .inl (.inl (args i us ds hp y mem))
        · exact .inl (.inr ⟨v, args i us ds hp v hv, rfl⟩)
        · exact .inr leaf
        · exact (fields m name us ds d hp hd f hf).imp Or.inl (fun leaf => leaf)
      | _ => cases edge
    · rw [option_step program] at edge
      exact .inl (.inl ((List.mem_singleton.mp edge).symm ▸ hv))
  have children := finiteQ.flatMap (R := fun x y => y ∈ ownedStepTys inv x)
    (fun _ _ => mem_cover)
  apply (finiteQ.union children).mono
  intro u path
  have ht : Q t := .inl root
  clear root
  unfold OwnedPart at path
  induction path with
  | refl => exact .inl ht
  | step x y z edge rest ih =>
    rcases step x y ht edge with hy | leaf
    · exact ih hy
    · exact .inr ⟨x, ht, (leaf_eq leaf rest).symm ▸ edge⟩

private theorem lift_cover (decls : Declarations inv) (ok : Applied inv t ∧ Scoped ts.length cs.length t)
    (finite : Cover (OwnedPart inv t)) (args : ∀ x ∈ ts, Cover (OwnedPart inv x)) :
    Cover (OwnedPart inv (t.subst ts cs)) := by
  have below := (mem_cover (xs := ts)).flatMap (R := OwnedPart inv) args
  apply ((finite.map (Ty.subst ts cs)).union below).mono
  intro x path
  obtain ⟨v, hv, exactPart | ⟨j, rfl, rest⟩⟩ := ownedPart_subst decls ok ts cs path
  · exact .inl ⟨v, hv, exactPart.symm⟩
  · have bound := (ownedPart_applied decls ok hv).2.1 j (by simp [Ty.paramsIn])
    exact .inr ⟨_, getD_mem bound (.param j), rest⟩

private theorem from_children (above : ∀ x ∈ ownedStepTys inv t, Cover (OwnedPart inv x)) :
    Cover (OwnedPart inv t) := by
  have below := (mem_cover (xs := ownedStepTys inv t)).flatMap (R := OwnedPart inv) above
  have self : Cover (fun x => x = t) := ⟨[t], fun _ e => List.mem_singleton.mpr e⟩
  apply (self.union below).mono
  intro x path
  cases path with
  | refl => exact .inl rfl
  | step _ y _ edge rest => exact .inr ⟨y, edge, rest⟩

/-- Only program nominals need a formal root. A fixed declaration goes
directly to smaller arguments, their entry wrappers, or leaves. -/
private theorem all_parts (decls : Declarations inv)
    (formal : ∀ m name us ds, Arity inv (.program m name) us ds →
      ∃ root : Ty, (Applied inv root ∧ Scoped us.length ds.length root) ∧
        Cover (OwnedPart inv root) ∧ root.subst us ds = .named (.program m name) us ds)
    (ok : Applied inv t) : Cover (OwnedPart inv t) := by
  induction t using tyInduction with
  | named i us ds ih =>
    obtain ⟨arity, args⟩ := applied_named.mp ok
    have smaller (x : Ty) (hx : x ∈ us) := ih x hx (args x hx)
    by_cases own : ∃ m name, i = .program m name
    · obtain ⟨m, name, rfl⟩ := own
      obtain ⟨root, domain, finite, eq⟩ := formal m name us ds arity
      rw [← eq]
      exact lift_cover decls domain finite smaller
    · apply from_children
      intro x edge
      rcases child decls.1 edge with mem | ⟨v, hv, rfl⟩ | leaf | ⟨m, name, _, e, _⟩
      · exact smaller x mem
      · apply from_children
        rw [option_step decls.1]
        simpa using smaller v hv
      · exact leaf_cover leaf
      · exact (own ⟨m, name, e⟩).elim
  | _ => exact leaf_cover rfl

end PartTypes
end Kernel.L3
