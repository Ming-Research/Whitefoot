module

public import Whitefoot.TypeProof.Subst
public import Whitefoot.TypeProof.ModuleTables
public import Whitefoot.Typing

/-! # Inventory reads on known types (#1560)

Two inventories may differ in declarations that no type of a declaration's
typing names. Where they agree on the identities a type names, and on the
summary rows of those identities, every inventory read typing makes of that
type agrees. The identities are a parameter here, and a type naming only
them is `ModuleTables.Known` of #1558. The reads at a type's head come
from `ModuleTables`' own lemmas over `Head`. -/

@[expose] public section


namespace Kernel.L3.InputInventory

open ModuleTables (Known Head known_named known_run known_leaf known_option known_entries known_element)

variable {key : DeclId → Prop}

theorem namedInList_mem {x : DeclId × Nat × Nat} {ts : List Ty} :
    x ∈ Ty.namedInList ts ↔ ∃ t ∈ ts, x ∈ t.namedIn := by
  induction ts with
  | nil => simp [Ty.namedInList]
  | cons t ts ih => simp [Ty.namedInList, ih]

theorem known_int {b : Nat} {s : Bool} : Known key (.int b s) := known_leaf (by simp [Ty.namedIn])
theorem known_float {b : Nat} : Known key (.float b) := known_leaf (by simp [Ty.namedIn])
theorem known_unit : Known key .unit := known_leaf (by simp [Ty.namedIn])
theorem known_u64 : Known key Ty.u64 := known_int

/-- The summary columns whose tables the two inventories must agree on. -/
def follows : List Follow := [copyFollow, dropFollow, eqFollow, constFollow]

/-- What the two inventories agree on: the declarations of the identities in
`key`, the summary tables at those identities, and that a declaration's
fields read at known arguments are known. Prelude and host identities are
in `key`. The rows, declarations and element types of known types follow
(`Agree.row`, `Agree.declOf`, `Agree.element`). -/
structure Agree (key : DeclId → Prop) (ia ib : Inventory) : Prop where
  find : ∀ id, key id → ia.find? id = ib.find? id
  tables : ∀ id, key id → ∀ cap, ∀ P ∈ follows,
    Table.get (summaries P ia) (id, cap) = Table.get (summaries P ib) (id, cap)
  places : ∀ id, key id → ∀ cap,
    PlaceTable.get (placeSummaries ia) (id, cap) = PlaceTable.get (placeSummaries ib) (id, cap)
  prelude : ∀ n, key (.prelude n)
  host : ∀ n, key (.host n)
  fields : ∀ id ts cs fs, Known key (.named id ts cs fs) → ∀ d, ib.find? id = some d →
    ∀ f ∈ d.allFields, Known key (f.ty.subst ts cs fs)

theorem element_known {ib : Inventory} {t : Ty} (h : Known key t) :
    Known key ((elementType ib t).getD .unit) := by
  cases e : elementType ib t with
  | none => exact known_unit
  | some u => exact known_element h e

variable {ia ib : Inventory} (A : Agree key ia ib)
include A

theorem Agree.head {t : Ty} (h : Known key t) : Head ia ib t := by
  rintro d ts cs fs rfl
  exact A.find d (known_named.mp h).1

theorem Agree.row (t : Ty) (h : Known key t) : rowOf ia t = rowOf ib t :=
  ModuleTables.rowOf_eq (A.head h)

theorem Agree.declOf (t : Ty) (h : Known key t) : ia.declOf t = ib.declOf t :=
  ModuleTables.declOf_eq (A.head h)

theorem Agree.element (t : Ty) (h : Known key t) : elementType ia t = elementType ib t :=
  ModuleTables.elementType_eq (A.head h)

theorem known_bool : Known key Ty.bool :=
  known_named.mpr ⟨A.prelude "Bool", fun u hu => by simp at hu⟩

theorem modifierOf_eq {t : Ty} (h : Known key t) : ia.modifierOf t = ib.modifierOf t :=
  ModuleTables.modifierOf_eq (A.head h)

theorem measuresOf_eq {t : Ty} (h : Known key t) : measuresOf ia t = measuresOf ib t := by
  simp only [measuresOf, A.row t h]

theorem isWindow_eq {t : Ty} (h : Known key t) : isWindow ia t = isWindow ib t := by
  simp only [isWindow, measuresOf_eq A h]

theorem fieldOf_eq {t : Ty} (h : Known key t) (name : String) (v : Option String) :
    fieldOf ia t name v = fieldOf ib t name v := by
  cases t with
  | named d ts cs fs => simp only [fieldOf, A.find d (known_named.mp h).1]
  | _ => rfl

theorem fieldMode_eq {t : Ty} (h : Known key t) (name : String) (v : Option String) (ft : Ty) :
    fieldMode ia t name v ft = fieldMode ib t name v ft := by
  cases t with
  | named d ts cs fs =>
    simp only [fieldMode, fieldReads, A.find d (known_named.mp h).1]
    all_goals rfl
  | _ => rfl

theorem fieldOf_known {t : Ty} (h : Known key t) {name : String} {v : Option String}
    {ft : Ty} {ro : Bool} {owner : DeclId} (hf : fieldOf ib t name v = some (ft, ro, owner)) :
    Known key ft := by
  cases t with
  | named d ts cs fs =>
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
      exact A.fields d ts cs fs h decl hd f mem
  | _ => simp [fieldOf] at hf

theorem offsetTypes_eq {t : Ty} (h : Known key t) : offsetTypes ia t = offsetTypes ib t := by
  simp only [offsetTypes, A.row t h]

theorem subscriptSelectsRun_eq {t : Ty} (h : Known key t) (page : Bool) :
    subscriptSelectsRun ia page t = subscriptSelectsRun ib page t := by
  simp only [subscriptSelectsRun, A.row t h]

theorem subscriptFault_eq {t : Ty} (h : Known key t) (page : Bool) (use : SubscriptUse)
    (i : Modules.AtomW) (offset : Option MT) :
    subscriptFault ia page t use i offset = subscriptFault ib page t use i offset := by
  simp only [subscriptFault, offsetTypes_eq A h, subscriptSelectsRun_eq A h]

theorem hasPages_eq {t : Ty} (h : Known key t) : hasPages ia t = hasPages ib t := by
  simp only [hasPages, A.row t h]

theorem hasSegments_eq {t : Ty} (h : Known key t) : hasSegments ia t = hasSegments ib t := by
  simp only [hasSegments, A.row t h]

theorem subscriptType_eq {t : Ty} (h : Known key t) (page keySet : Bool) :
    subscriptType ia page keySet t = subscriptType ib page keySet t := by
  simp only [subscriptType, subscriptSelectsRun_eq A h, A.row t h, A.element t h]

theorem subscriptType_known {t : Ty} (h : Known key t) {page keySet : Bool} :
    Known key (subscriptType ib page keySet t) := by
  unfold subscriptType
  dsimp only
  split
  · exact known_run.mpr (element_known h)
  split
  · split
    · have value := (known_named.mp h).2 _ List.mem_cons_self
      split
      · exact known_entries (A.prelude "Entries") value
      · exact known_option (A.prelude "Option") value
    · exact known_unit
  · exact element_known h

theorem rangeReference_eq {t : Ty} (h : Known key t) : rangeReference ia t = rangeReference ib t := by
  simp only [rangeReference, A.row t h]

omit A in
theorem rangeReference_known {t r : Ty} (h : Known key t) (get : rangeReference ib t = some r) :
    Known key r := by
  unfold rangeReference at get
  split at get
  · cases get
    exact known_run.mpr ((known_named.mp h).2 _ List.mem_cons_self)
  · cases get
    exact known_run.mpr (known_run.mp h)
  · cases get
    exact known_run.mpr ((known_named.mp h).2 _ List.mem_cons_self)
  · cases get
    exact known_run.mpr (known_run.mp h)
  · cases get

theorem judgeMsr1Borrow_eq {t : Ty} (h : Known key t) (name : String) :
    judgeMsr1Borrow ia t name = judgeMsr1Borrow ib t name := by
  simp only [judgeMsr1Borrow, measureNamed, measuresOf_eq A h]

theorem copyLocal_eq {t : Ty} (h : Known key t) (ctx : List Bound) :
    copyLocal ia ctx t = copyLocal ib ctx t :=
  ModuleTables.copyLocal_eq (A.head h) ctx

theorem dropLocal_eq {t : Ty} (h : Known key t) (ctx : List Bound) :
    dropLocal ia ctx t = dropLocal ib ctx t :=
  ModuleTables.dropLocal_eq (A.head h) ctx

theorem eqLocal_eq {t : Ty} (h : Known key t) (ctx : List Bound) :
    eqLocal ia ctx t = eqLocal ib ctx t :=
  ModuleTables.eqLocal_eq (A.head h) ctx

theorem releaseAction_eq {t : Ty} (h : Known key t) (ctx : List Bound) :
    releaseAction ia ctx t = releaseAction ib ctx t := by
  simp only [releaseAction, A.row t h]

theorem sumTy_eq {P : Follow} (hP : P ∈ follows) {t : Ty} (h : Known key t) :
    sumTy P ia (summaries P ia) t = sumTy P ib (summaries P ib) t :=
  ModuleTables.sumTy_eq P (fun _ hd => ModuleTables.hitAt_eq hd P hP)
    (fun i c hi => A.tables i hi c P hP) t h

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

theorem ownedStepTys_eq {t : Ty} (h : Known key t) : ownedStepTys ia t = ownedStepTys ib t :=
  ModuleTables.ownedStepTys_eq (A.head h)

theorem declField_known {d : DeclId} {ts : List Ty} {cs : List CArg} {fs : List FnTy} {u : Ty}
    (h : Known key (.named d ts cs fs)) (hu : u ∈ declFieldTys ib (.named d ts cs fs) ts cs fs) :
    Known key u := by
  simp only [declFieldTys, Inventory.declOf] at hu
  cases hd : ib.find? d with
  | none => rw [hd] at hu; simp at hu
  | some decl =>
    rw [hd] at hu
    simp only [List.mem_map] at hu
    obtain ⟨f, hf, rfl⟩ := hu
    exact A.fields d ts cs fs h decl hd f hf

theorem ownedStep_known {t u : Ty} (h : Known key t) (hu : u ∈ ownedStepTys ib t) : Known key u := by
  cases t with
  | named d ts cs fs =>
    have args := (known_named.mp h).2
    simp only [ownedStepTys] at hu
    generalize (rowOf ib (.named d ts cs fs)).parts = parts at hu
    cases parts with
    | fieldsOwned | payloadFieldsOwned => exact declField_known A h hu
    | elementsOwned | contentOwned => exact args u (List.mem_of_mem_take hu)
    | entriesOwned =>
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact known_option (A.prelude "Option") (args v (List.mem_of_mem_take hv))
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

theorem ownPlaceSum_eq {t : Ty} (h : Known key t) : ownPlaceSum ia t = ownPlaceSum ib t :=
  funext (ModuleTables.ownPlaceSum_eq (A.head h))

theorem placeSums_eq {t : Ty} (h : Known key t) :
    placeSums ia (placeSummaries ia) t = placeSums ib (placeSummaries ib) t := by
  induction t using tyInduction with
  | int b s => simp only [placeSums, ownPlaceSum_eq A h]
  | float b => simp only [placeSums, ownPlaceSum_eq A h]
  | unit => simp only [placeSums, ownPlaceSum_eq A h]
  | param j => rw [placeSums, placeSums]
  | run b e _ => simp only [placeSums, ownPlaceSum_eq A h]
  | named d ts cs fs ih =>
    obtain ⟨hd, args⟩ := known_named.mp h
    have hl : placeSumsList ia (placeSummaries ia) ts = placeSumsList ib (placeSummaries ib) ts := by
      rw [placeSumsList_eq_map, placeSumsList_eq_map]
      exact List.map_congr_left fun u hu => ih u hu (args u hu)
    simp only [placeSums, hl, A.places d hd (capOf cs), ownPlaceSum_eq A h]

theorem placeSumIn_eq {t : Ty} (h : Known key t) (s : ValuePlace) :
    placeSumIn ia (placeSummaries ia) t s = placeSumIn ib (placeSummaries ib) t s := by
  simp only [placeSumIn, placeSums_eq A h]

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
  | named d ts cs fs ih =>
    obtain ⟨_, args⟩ := known_named.mp h
    simp only [noPlaceForms, noPlaceFormsList_eq, A.row _ h]
    congr 1
    exact flatMap_congr' fun u hu => ih u hu (args u hu)

theorem argumentForms_eq {t : Ty} (h : Known key t) : argumentForms ia t = argumentForms ib t := by
  cases t with
  | named d ts cs fs =>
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

/-! ## Operation rows -/

omit A in
theorem findSome?_congr' {α : Type _} {β : Type _} {l : List α} {f g : α → Option β} (h : ∀ x ∈ l, f x = g x) :
    l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- A row's Operand types cell admits known operand types alike. Only the
equality row reads the inventory, at the operands' type. -/
theorem rowAdmits_eq (ctx : List Bound) (op : Op) (ts us : List Ty) (known : ∀ u ∈ us, Known key u) :
    ∀ row ∈ scalarRows, row.admits ia ctx op ts us = row.admits ib ctx op ts us := by
  have equality : rowEq.admits ia ctx op ts us = rowEq.admits ib ctx op ts us :=
    match us, known with
    | [], _ => rfl
    | [_], _ => rfl
    | [t, u], known => by
      show (if selfArg ts t && decideEq ia ctx t && t == u then some Ty.bool else none) =
        (if selfArg ts t && decideEq ib ctx t && t == u then some Ty.bool else none)
      rw [decideEq_eq A (known t List.mem_cons_self)]
    | _ :: _ :: _ :: _, _ => rfl
  simp only [scalarRows, List.forall_mem_cons]
  -- The equality row is the 38th in table order.
  iterate 37 refine ⟨rfl, ?_⟩
  refine ⟨equality, ?_⟩
  repeat refine ⟨rfl, ?_⟩
  exact fun _ h => nomatch h

/-- An operation's row and its result agree at known operand types. -/
theorem opRowType_eq (ctx : List Bound) (op : String) (ts us : List Ty) (known : ∀ u ∈ us, Known key u) :
    opRowType ia ctx op ts us = opRowType ib ctx op ts us := by
  unfold opRowType
  split
  · rename_i o _
    refine congrArg (Option.map Prod.snd) ?_
    unfold Op.select?
    refine findSome?_congr' fun row mem => ?_
    rw [rowAdmits_eq A ctx o ts us known row (List.mem_filter.mp mem).1]
  · rfl

end Kernel.L3.InputInventory
