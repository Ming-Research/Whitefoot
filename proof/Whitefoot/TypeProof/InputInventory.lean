import Whitefoot.TypeProof.Subst
import Whitefoot.Typing

/-! # Inventory reads on known types (#1560)

Two inventories may differ in declarations that no type of a declaration's
typing names. Where they agree on the identities a type names, and on the
summary rows of those identities, every inventory read typing makes of that
type agrees. The identities are a parameter here. -/

namespace Kernel.L3.InputInventory

variable {key : DeclId → Prop}

/-- A type whose nominals, at any depth, all have identities in `key`. -/
def Known (key : DeclId → Prop) (t : Ty) : Prop := ∀ id ∈ t.namedIn.map Prod.fst, key id

theorem namedInList_mem {x : DeclId × Nat × Nat} {ts : List Ty} :
    x ∈ Ty.namedInList ts ↔ ∃ t ∈ ts, x ∈ t.namedIn := by
  induction ts with
  | nil => simp [Ty.namedInList]
  | cons t ts ih => simp [Ty.namedInList, ih]

theorem known_named {d : DeclId} {ts : List Ty} {cs : List CArg} :
    Known key (.named d ts cs) ↔ key d ∧ ∀ t ∈ ts, Known key t := by
  simp only [Known, Ty.namedIn, List.map_cons, List.forall_mem_cons]
  apply and_congr Iff.rfl
  constructor
  · intro h t ht id hid
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hid
    exact h _ (List.mem_map.mpr ⟨x, namedInList_mem.mpr ⟨t, ht, hx⟩, rfl⟩)
  · intro h id hid
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hid
    obtain ⟨t, ht, hxt⟩ := namedInList_mem.mp hx
    exact h t ht _ (List.mem_map.mpr ⟨x, hxt, rfl⟩)

theorem known_run {b : Bool} {e : Ty} : Known key (.run b e) ↔ Known key e := by
  simp only [Known, Ty.namedIn]

theorem known_int {b : Nat} {s : Bool} : Known key (.int b s) := by simp [Known, Ty.namedIn]
theorem known_float {b : Nat} : Known key (.float b) := by simp [Known, Ty.namedIn]
theorem known_unit : Known key .unit := by simp [Known, Ty.namedIn]
theorem known_param {j : Nat} : Known key (.param j) := by simp [Known, Ty.namedIn]
theorem known_u64 : Known key Ty.u64 := known_int

theorem Known.subst {t : Ty} {σ : List Ty} {ρ : List CArg} (h : Known key t)
    (args : ∀ u ∈ σ, Known key u) : Known key (t.subst σ ρ) := by
  induction t using tyInduction with
  | int | float | unit => exact h
  | param j =>
    by_cases hj : j < σ.length
    · exact args _ (getD_mem hj (.param j))
    · simpa only [Ty.subst, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hj),
        Option.getD_none] using h
  | run b t ih => exact known_run.mpr (ih (known_run.mp h))
  | named d us ds ih =>
    obtain ⟨hd, sub⟩ := known_named.mp h
    rw [Ty.subst, substList_eq_map, known_named]
    refine ⟨hd, fun u hu => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact ih v hv (sub v hv)

/-- The summary columns whose tables the two inventories must agree on. -/
def follows : List Follow := [copyFollow, dropFollow, eqFollow, releaseFollow, constFollow]

/-- What the two inventories agree on: the declarations of the identities in
`key`, the rows and element types of known types, the summary tables at
those identities, and that a declaration's fields read at known arguments
are known. Prelude and host identities are in `key`. -/
structure Agree (key : DeclId → Prop) (ia ib : Inventory) : Prop where
  find : ∀ id, key id → ia.find? id = ib.find? id
  row : ∀ t, Known key t → rowOf ia t = rowOf ib t
  declOf : ∀ t, Known key t → ia.declOf t = ib.declOf t
  element : ∀ t, Known key t → elementType ia t = elementType ib t
  tables : ∀ id, key id → ∀ cap, ∀ P ∈ follows,
    Table.get (summaries P ia) (id, cap) = Table.get (summaries P ib) (id, cap)
  places : ∀ id, key id → ∀ cap,
    PlaceTable.get (placeSummaries ia) (id, cap) = PlaceTable.get (placeSummaries ib) (id, cap)
  prelude : ∀ n, key (.prelude n)
  fields : ∀ id ts cs, Known key (.named id ts cs) → ∀ d, ib.find? id = some d →
    ∀ f ∈ d.allFields, Known key (f.ty.subst ts cs)
  elements : ∀ t, Known key t → ∀ e, elementType ib t = some e → Known key e

variable {ia ib : Inventory} (A : Agree key ia ib)
include A

theorem known_option {t : Ty} (h : Known key t) : Known key (Ty.option t) :=
  known_named.mpr ⟨A.prelude "Option", fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    exact hu ▸ h⟩

theorem known_bool : Known key Ty.bool :=
  known_named.mpr ⟨A.prelude "Bool", fun u hu => by simp at hu⟩

theorem element_known {t : Ty} (h : Known key t) : Known key ((elementType ib t).getD .unit) := by
  cases e : elementType ib t with
  | none => exact known_unit
  | some u => exact A.elements t h u e

theorem modifierOf_eq {t : Ty} (h : Known key t) : ia.modifierOf t = ib.modifierOf t := by
  simp only [Inventory.modifierOf, A.declOf t h]

theorem measuresOf_eq {t : Ty} (h : Known key t) : measuresOf ia t = measuresOf ib t := by
  simp only [measuresOf, A.row t h]

theorem isWindow_eq {t : Ty} (h : Known key t) : isWindow ia t = isWindow ib t := by
  simp only [isWindow, measuresOf_eq A h]

theorem fieldOf_eq {t : Ty} (h : Known key t) (name : String) (v : Option String) :
    fieldOf ia t name v = fieldOf ib t name v := by
  cases t with
  | named d ts cs => simp only [fieldOf, A.find d (known_named.mp h).1]
  | _ => rfl

theorem fieldOf_known {t : Ty} (h : Known key t) {name : String} {v : Option String}
    {ft : Ty} {ro : Bool} {owner : DeclId} (hf : fieldOf ib t name v = some (ft, ro, owner)) :
    Known key ft := by
  cases t with
  | named d ts cs =>
    simp only [fieldOf] at hf
    cases hd : ib.find? d with
    | none => rw [hd] at hf; simp at hf
    | some decl =>
      rw [hd] at hf
      simp only [Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq] at hf
      obtain ⟨f, hfind, rfl, -, -⟩ := hf
      have hm := List.mem_of_find?_eq_some hfind
      have mem : f ∈ decl.allFields := by
        unfold Decl.allFields
        cases v with
        | none => exact List.mem_append_left _ hm
        | some v =>
          apply List.mem_append_right
          try simp only at hm
          cases hvar : decl.variants.find? (fun (x : Variant) => x.name == v) with
          | none => rw [hvar] at hm; simp at hm
          | some var =>
            rw [hvar] at hm
            exact List.mem_flatMap.mpr ⟨var, List.mem_of_find?_eq_some hvar, hm⟩
      exact A.fields d ts cs h decl hd f mem
  | _ => simp [fieldOf] at hf

theorem judgeMsr1Borrow_eq {t : Ty} (h : Known key t) (name : String) :
    judgeMsr1Borrow ia t name = judgeMsr1Borrow ib t name := by
  simp only [judgeMsr1Borrow, measureNamed, measuresOf_eq A h]

theorem copyLocal_eq {t : Ty} (h : Known key t) (ctx : List Bound) :
    copyLocal ia ctx t = copyLocal ib ctx t := by
  simp only [copyLocal, A.row t h, modifierOf_eq A h]

theorem dropLocal_eq {t : Ty} (h : Known key t) (ctx : List Bound) :
    dropLocal ia ctx t = dropLocal ib ctx t := by
  simp only [dropLocal, A.row t h, modifierOf_eq A h]

theorem eqLocal_eq {t : Ty} (h : Known key t) (ctx : List Bound) :
    eqLocal ia ctx t = eqLocal ib ctx t := by
  simp only [eqLocal, A.row t h, modifierOf_eq A h]

theorem releaseAction_eq {t : Ty} (h : Known key t) (ctx : List Bound) :
    releaseAction ia ctx t = releaseAction ib ctx t := by
  simp only [releaseAction, A.row t h]

theorem hitAt_eq {P : Follow} (hP : P ∈ follows) {t : Ty} (h : Known key t) :
    P.hitAt ia t = P.hitAt ib t := by
  simp only [follows, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · simp only [copyFollow, copyLocal_eq A h]
  · simp only [dropFollow, dropLocal_eq A h]
  · simp only [eqFollow, eqLocal_eq A h]
  · simp only [releaseFollow, releaseAction_eq A h]
  · simp only [constFollow, excludesConst, A.row t h]

omit A in
theorem sumList_eq_map (P : Follow) (inv : Inventory) (S : Table) (ts : List Ty) :
    sumList P inv S ts = ts.map (sumTy P inv S) := by
  induction ts <;> simp [sumList, *]

theorem sumTy_eq {P : Follow} (hP : P ∈ follows) {t : Ty} (h : Known key t) :
    sumTy P ia (summaries P ia) t = sumTy P ib (summaries P ib) t := by
  induction t using tyInduction with
  | int b s => simp only [sumTy, hitAt_eq A hP h]
  | float b => simp only [sumTy, hitAt_eq A hP h]
  | unit => simp only [sumTy, hitAt_eq A hP h]
  | param j => rfl
  | run b e _ => simp only [sumTy, hitAt_eq A hP h]
  | named d ts cs ih =>
    obtain ⟨hd, args⟩ := known_named.mp h
    simp only [sumTy, sumList_eq_map, A.tables d hd (capOf cs) P hP]
    congr 1
    exact List.map_congr_left fun u hu => ih u hu (args u hu)

theorem reaches_eq {P : Follow} (hP : P ∈ follows) {t : Ty} (h : Known key t) (ctx : List Bound) :
    reaches P ia ctx t = reaches P ib ctx t := by
  simp only [reaches, sumTy_eq A hP h]

theorem decideCopy_eq {t : Ty} (h : Known key t) (ctx : List Bound) :
    decideCopy ia ctx t = decideCopy ib ctx t := by
  simp only [decideCopy, reaches_eq A (P := copyFollow) (by simp [follows]) h]

theorem decideDrop_eq {t : Ty} (h : Known key t) (ctx : List Bound) :
    decideDrop ia ctx t = decideDrop ib ctx t := by
  simp only [decideDrop, reaches_eq A (P := dropFollow) (by simp [follows]) h]

theorem decideEq_eq {t : Ty} (h : Known key t) (ctx : List Bound) :
    decideEq ia ctx t = decideEq ib ctx t := by
  simp only [decideEq, reaches_eq A (P := eqFollow) (by simp [follows]) h]

theorem admits_eq {t : Ty} (h : Known key t) (ctx : List Bound) (b : Bound) :
    b.admits ia ctx t = b.admits ib ctx t := by
  cases b <;> first
    | rfl
    | simp only [Bound.admits, decideDrop_eq A h, decideCopy_eq A h, decideEq_eq A h]

theorem ownedStepTys_eq {t : Ty} (h : Known key t) : ownedStepTys ia t = ownedStepTys ib t := by
  cases t with
  | named d ts cs =>
    simp only [ownedStepTys, A.row _ h]
    generalize (rowOf ib (.named d ts cs)).parts = parts
    cases parts <;> simp only [partsStepTys, declFieldTys, A.declOf _ h]
  | _ => rfl

theorem declField_known {d : DeclId} {ts : List Ty} {cs : List CArg} {u : Ty}
    (h : Known key (.named d ts cs)) (hu : u ∈ declFieldTys ib (.named d ts cs) ts cs) :
    Known key u := by
  simp only [declFieldTys, Inventory.declOf] at hu
  cases hd : ib.find? d with
  | none => rw [hd] at hu; simp at hu
  | some decl =>
    rw [hd] at hu
    simp only [List.mem_map] at hu
    obtain ⟨f, hf, rfl⟩ := hu
    exact A.fields d ts cs h decl hd f hf

theorem ownedStep_known {t u : Ty} (h : Known key t) (hu : u ∈ ownedStepTys ib t) : Known key u := by
  cases t with
  | named d ts cs =>
    have args := (known_named.mp h).2
    simp only [ownedStepTys] at hu
    generalize (rowOf ib (.named d ts cs)).parts = parts at hu
    cases parts with
    | fieldsOwned | payloadFieldsOwned => exact declField_known A h hu
    | elementsOwned | contentOwned => exact args u (List.mem_of_mem_take hu)
    | entriesOwned =>
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact known_option A (args v (List.mem_of_mem_take hv))
    | _ => simp [partsStepTys] at hu
  | _ => simp [ownedStepTys] at hu

omit A in
theorem find?_congr' {α : Type} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem eqRepairPart_eq {t : Ty} (h : Known key t) (ctx : List Bound) :
    eqRepairPart ia ctx t = eqRepairPart ib ctx t := by
  have hfind : (ownedStepTys ia t).find? (fun u => !decideEq ia ctx u) =
      (ownedStepTys ib t).find? (fun u => !decideEq ib ctx u) := by
    rw [ownedStepTys_eq A h]
    exact find?_congr' fun u hu => by rw [decideEq_eq A (ownedStep_known A h hu)]
  unfold eqRepairPart
  rw [decideEq_eq A h, hfind]

theorem eqVerdict_eq {t : Ty} (h : Known key t) (ctx : List Bound) :
    eqVerdict ia ctx t = eqVerdict ib ctx t := by
  simp only [eqVerdict, decideEq_eq A h, eqRepairPart_eq A h]

omit A in
theorem placeSumsList_eq_map (inv : Inventory) (S : PlaceTable) (ts : List Ty) :
    placeSumsList inv S ts = ts.map (placeSums inv S) := by
  induction ts <;> simp [placeSumsList, *]

theorem ownPlaceSum_eq {t : Ty} (h : Known key t) : ownPlaceSum ia t = ownPlaceSum ib t := by
  funext s
  simp only [ownPlaceSum, A.row t h]

theorem placeSums_eq {t : Ty} (h : Known key t) :
    placeSums ia (placeSummaries ia) t = placeSums ib (placeSummaries ib) t := by
  induction t using tyInduction with
  | int b s => simp only [placeSums, ownPlaceSum_eq A h]
  | float b => simp only [placeSums, ownPlaceSum_eq A h]
  | unit => simp only [placeSums, ownPlaceSum_eq A h]
  | param j => rfl
  | run b e _ => simp only [placeSums, ownPlaceSum_eq A h]
  | named d ts cs ih =>
    obtain ⟨hd, args⟩ := known_named.mp h
    have hl : placeSumsList ia (placeSummaries ia) ts = placeSumsList ib (placeSummaries ib) ts := by
      rw [placeSumsList_eq_map, placeSumsList_eq_map]
      exact List.map_congr_left fun u hu => ih u hu (args u hu)
    simp only [placeSums, hl, A.places d hd (capOf cs), ownPlaceSum_eq A h]

theorem placeSumAt_eq {t : Ty} (h : Known key t) (s : ValuePlace) :
    placeSumAt ia t s = placeSumAt ib t s := by
  simp only [placeSumAt, placeSums_eq A h]

omit A in
theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

omit A in
theorem noPlaceFormsList_eq (inv : Inventory) (ts : List Ty) :
    noPlaceFormsList inv ts = ts.flatMap (noPlaceForms inv) := by
  induction ts <;> simp [noPlaceFormsList, *]

theorem noPlaceForms_eq {t : Ty} (h : Known key t) : noPlaceForms ia t = noPlaceForms ib t := by
  induction t using tyInduction with
  | int | float | unit | param => rfl
  | run b e ih => simp only [noPlaceForms, ih (known_run.mp h)]
  | named d ts cs ih =>
    obtain ⟨_, args⟩ := known_named.mp h
    simp only [noPlaceForms, noPlaceFormsList_eq, A.row _ h]
    congr 1
    exact flatMap_congr' fun u hu => ih u hu (args u hu)

theorem argumentForms_eq {t : Ty} (h : Known key t) : argumentForms ia t = argumentForms ib t := by
  cases t with
  | named d ts cs =>
    obtain ⟨_, args⟩ := known_named.mp h
    simp only [argumentForms, noPlaceFormsList_eq]
    exact flatMap_congr' fun u hu => noPlaceForms_eq A (args u hu)
  | run b e => simp only [argumentForms, noPlaceForms_eq A (known_run.mp h)]
  | _ => rfl

theorem type8Fault_eq {t : Ty} (h : Known key t) (position : String) (site : Modules.Site) :
    type8Fault ia position site t = type8Fault ib position site t := by
  simp only [type8Fault, A.row _ h]

theorem type8Faults_eq {t : Ty} (h : Known key t) (position : Option String) (site : Modules.Site) :
    type8Faults ia position site t = type8Faults ib position site t := by
  simp only [type8Faults, type8Fault_eq A h, argumentForms_eq A h]

end Kernel.L3.InputInventory
