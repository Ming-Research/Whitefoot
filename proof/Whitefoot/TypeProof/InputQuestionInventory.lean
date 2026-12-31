module

public import Whitefoot.TypeProof.InputInventory

/-! # The inventory reads of TYPE-9's questions on a module's input (#1662)

`type9Questions` reads an inventory through `placeStepTys`, `placeSumIn`,
`misplacedIn`, `bindingTemplates`, `supplyingArgument` and `resultSite`. Two inventories
that `Agree` on the identities a type names give the same answer for each
type that names only them (`Known`), so the question lists of the restricted
and the original typing differ in no read of the inventory. The placement
verdict of the restricted inventory carries to the original one on the types
its questions place. -/

@[expose] public section


namespace Kernel.L3.InputInventory

open ModuleTables (Known known_named known_option)
open Modules (Site)

variable {key : DeclId → Prop} {ia ib : Inventory} (A : Agree key ia ib)
include A

/-! ## The steps below a place -/

theorem placeStepTys_eq {t : Ty} (h : Known key t) : placeStepTys ia t = placeStepTys ib t := by
  cases t with
  | named d ts cs fs => simp only [placeStepTys, declFieldTys, A.row _ h, A.declOf _ h]
  | _ => rfl

theorem placeStep_known {t u : Ty} {s : ValuePlace} (h : Known key t)
    (hu : (u, s) ∈ placeStepTys ib t) : Known key u := by
  cases t with
  | named d ts cs fs =>
    have args := (known_named.mp h).2
    simp only [placeStepTys] at hu
    generalize (rowOf ib (.named d ts cs fs)).parts = parts at hu
    cases parts with
    | fieldsOwned =>
      have hu' : (u, s) ∈ (declFieldTys ib (.named d ts cs fs) ts cs fs).map (·, ValuePlace.field) := hu
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hu'
      have e1 : v = u := congrArg Prod.fst e
      subst e1
      exact declField_known A h hv
    | payloadFieldsOwned =>
      have hu' : (u, s) ∈
          (declFieldTys ib (.named d ts cs fs) ts cs fs).map (·, ValuePlace.payloadField) := hu
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hu'
      have e1 : v = u := congrArg Prod.fst e
      subst e1
      exact declField_known A h hv
    | elementsOwned =>
      have hu' : (u, s) ∈ (ts.take 1).map (·, ValuePlace.element) := hu
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hu'
      have e1 : v = u := congrArg Prod.fst e
      subst e1
      exact args v (List.mem_of_mem_take hv)
    | contentOwned =>
      have hu' : (u, s) ∈ (ts.take 1).map (·, ValuePlace.cellContent) := hu
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hu'
      have e1 : v = u := congrArg Prod.fst e
      subst e1
      exact args v (List.mem_of_mem_take hv)
    | entriesOwned =>
      have hu' : (u, s) ∈ (ts.take 1).map fun v => (Ty.option v, ValuePlace.entry) := hu
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hu'
      have e1 : Ty.option v = u := congrArg Prod.fst e
      subst e1
      exact known_option (A.prelude "Option") (args v (List.mem_of_mem_take hv))
    | entriesReached =>
      have hu' : (u, s) ∈ (ts.take 1).map fun v => (Ty.option v, ValuePlace.entry) := hu
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hu'
      have e1 : Ty.option v = u := congrArg Prod.fst e
      subst e1
      exact known_option (A.prelude "Option") (args v (List.mem_of_mem_take hv))
    | stateReached =>
      have hu' : (u, s) ∈ (ts.take 1).map (·, ValuePlace.sharedState) := hu
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hu'
      have e1 : v = u := congrArg Prod.fst e
      subst e1
      exact args v (List.mem_of_mem_take hv)
    | valueReached =>
      have hu' : (u, s) ∈ (ts.take 1).map (·, ValuePlace.frozenValue) := hu
      obtain ⟨v, hv, e⟩ := List.mem_map.mp hu'
      have e1 : v = u := congrArg Prod.fst e
      subst e1
      exact args v (List.mem_of_mem_take hv)
    | noStep => cases hu
    | elementsReached => cases hu
    | byArgument => cases hu
  | _ => cases hu

/-- The walk for the first refused part reads each inventory at types that
name only the identities both agree on. -/
theorem firstRefusedPart_eq (n : Nat) {q : List (Ty × ValuePlace)} {seen : List Ty}
    (hq : ∀ x ∈ q, Known key x.1) : firstRefusedPart ia n q seen = firstRefusedPart ib n q seen := by
  induction n generalizing q seen with
  | zero => simp only [firstRefusedPart]
  | succ n ih =>
    cases q with
    | nil => simp only [firstRefusedPart]
    | cons x rest =>
      obtain ⟨t, s⟩ := x
      have ht : Known key t := hq (t, s) List.mem_cons_self
      have hr : ∀ x ∈ rest, Known key x.1 := fun x hx => hq x (List.mem_cons_of_mem _ hx)
      have next : ∀ x ∈ placeStepTys ib t ++ rest, Known key x.1 := fun x hx => by
        rcases List.mem_append.mp hx with hm | hm
        · exact placeStep_known A ht (s := x.2) hm
        · exact hr x hm
      simp only [firstRefusedPart, A.row t ht, placeStepTys_eq A ht, ih hr, ih next]

theorem misplacedIn_eq {t : Ty} (h : Known key t) (s : ValuePlace) :
    misplacedIn ia (placeSummaries ia) t s = misplacedIn ib (placeSummaries ib) t s := by
  have walk := firstRefusedPart_eq A (2 ^ 24) (q := [(t, s)]) (seen := []) fun x hx => by
    cases List.mem_singleton.mp hx
    exact h
  simp only [misplacedIn, placeSumIn_eq A h, walk]

theorem partQuestions_eq {t : Ty} (h : Known key t)
    (locate : Nat → Ty → ValuePlace → Type9At × Site) :
    partQuestions ia t locate = partQuestions ib t locate := by
  simp only [partQuestions, placeStepTys_eq A h]

/-! ## The argument that supplies a refused part -/

theorem needsSearch_eq {args : List (Ty × Site)} (hargs : ∀ x ∈ args, Known key x.1)
    (needs : List Nat) (fault : Ty × ValuePlace) :
    needs.findSome? (fun n => do
      let (actual, atSite) ← args[n / siteCount]?
      let dest ← ValuePlace.all[n % siteCount]?
      guard (misplacedIn ia (placeSummaries ia) actual dest == some fault)
      return atSite) =
    needs.findSome? (fun n => do
      let (actual, atSite) ← args[n / siteCount]?
      let dest ← ValuePlace.all[n % siteCount]?
      guard (misplacedIn ib (placeSummaries ib) actual dest == some fault)
      return atSite) := by
  apply findSome?_congr'
  intro n _
  cases hn : args[n / siteCount]? with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some x =>
    obtain ⟨actual, atSite⟩ := x
    have ka : Known key actual := hargs _ (List.mem_of_getElem? hn)
    simp only [Option.bind_eq_bind, Option.bind_some, misplacedIn_eq A ka]

omit A in
/-- Stated of any summaries, so that the check of the cases cannot unfold
`placeSummaries`. -/
private theorem supplyingArgument_congr {inv inv' : Inventory} {S S' : PlaceTable}
    {args : List (Ty × Site)} {part u : Ty} {s : ValuePlace}
    (hp : placeSumIn inv S part s = placeSumIn inv' S' part s)
    (hu : misplacedIn inv S u s = misplacedIn inv' S' u s)
    (search : ∀ (needs : List Nat) (fault : Ty × ValuePlace),
      needs.findSome? (fun n => do
        let (actual, atSite) ← args[n / siteCount]?
        let dest ← ValuePlace.all[n % siteCount]?
        guard (misplacedIn inv S actual dest == some fault)
        return atSite) =
      needs.findSome? (fun n => do
        let (actual, atSite) ← args[n / siteCount]?
        let dest ← ValuePlace.all[n % siteCount]?
        guard (misplacedIn inv' S' actual dest == some fault)
        return atSite)) :
    supplyingArgument inv S args part u s = supplyingArgument inv' S' args part u s := by
  cases part with
  | param k => rfl
  | _ =>
    unfold supplyingArgument
    simp only [hp, hu, search]

theorem supplyingArgument_eq {args : List (Ty × Site)} (hargs : ∀ x ∈ args, Known key x.1)
    {part u : Ty} (hp : Known key part) (hu : Known key u) (s : ValuePlace) :
    supplyingArgument ia (placeSummaries ia) args part u s =
      supplyingArgument ib (placeSummaries ib) args part u s :=
  supplyingArgument_congr (placeSumIn_eq A hp s) (misplacedIn_eq A hu s) (needsSearch_eq A hargs)

theorem partSupply_eq {args : List (Ty × Site)} (hargs : ∀ x ∈ args, Known key x.1)
    {t u : Ty} (kt : Known key t) (hu : Known key u) (j : Nat) (s : ValuePlace) :
    ((placeStepTys ia t)[j]?.bind fun x => supplyingArgument ia (placeSummaries ia) args x.1 u s) =
      (placeStepTys ib t)[j]?.bind fun x => supplyingArgument ib (placeSummaries ib) args x.1 u s := by
  rw [placeStepTys_eq A kt]
  cases hj : (placeStepTys ib t)[j]? with
  | none => simp only [Option.bind_none]
  | some x =>
    have kp : Known key x.1 := placeStep_known A kt (s := x.2) (List.mem_of_getElem? hj)
    simp only [Option.bind_some, supplyingArgument_eq A hargs kp hu s]

theorem resultSite_eq {args : List (Ty × Site)} (hargs : ∀ x ∈ args, Known key x.1)
    (site : Site) {template : Option Ty} (ht : ∀ t, template = some t → Known key t)
    (j : Nat) {u : Ty} (hu : Known key u) (s : ValuePlace) :
    resultSite ia (placeSummaries ia) site args template j u s =
      resultSite ib (placeSummaries ib) site args template j u s := by
  cases template with
  | none => simp only [resultSite, Option.bind_eq_bind, Option.bind_none]
  | some t =>
    have kt := ht t rfl
    cases t with
    | param k => simp only [resultSite, Option.bind_eq_bind, Option.bind_some]
    | _ =>
      simp only [resultSite, Option.bind_eq_bind, Option.bind_some, partSupply_eq A hargs kt hu j s]

/-! ## The templates of a binding -/

theorem bindingTemplates_eq (kind : Modules.StmtKind) {results : List Ty}
    (hr : ∀ t ∈ results, Known key t) (count : Nat) :
    bindingTemplates ia kind results count = bindingTemplates ib kind results count := by
  cases kind with
  | matchS e arms =>
    rcases results with _ | ⟨r, _ | ⟨r2, rs⟩⟩
    · rfl
    · cases r with
      | named d ts cs fs =>
        have hk : Known key (.named d ts cs fs) := hr _ List.mem_cons_self
        have hd := A.find d (known_named.mp hk).1
        simp only [bindingTemplates, hd, fieldOf_eq A hk, fieldMode_eq A hk]
      | _ => rfl
    · cases r <;> rfl
  | letProp x e =>
    rcases results with _ | ⟨r, _ | ⟨r2, rs⟩⟩
    · rfl
    · cases r with
      | named d ts cs fs => cases ts <;> rfl
      | _ => rfl
    · cases r with
      | named d ts cs fs => cases ts <;> rfl
      | _ => rfl
  | _ => rfl

/-! ## Placement -/

omit A in
theorem toRejection_none_iff (v : Verdict) (site : Site) : v.toRejection site = none ↔ v = .accept := by
  cases v <;> simp [Verdict.toRejection]

omit A in
theorem placementReportsIn_nil_iff {inv : Inventory} {S : PlaceTable} {qs : List LocatedQuestion} :
    placementReportsIn inv S qs = [] ↔ ∀ x ∈ qs, judgeType9In inv S [x.1] = .accept := by
  unfold placementReportsIn
  cases e : qs.findSome? (fun (q, site) => (judgeType9In inv S [q]).toRejection site) with
  | none =>
    have all := List.findSome?_eq_none_iff.mp e
    refine ⟨fun _ x hx => ?_, fun _ => rfl⟩
    obtain ⟨q, site⟩ := x
    exact (toRejection_none_iff _ _).mp (all (q, site) hx)
  | some r =>
    refine ⟨fun h => by simp at h, fun h => ?_⟩
    have n : qs.findSome? (fun (q, site) => (judgeType9In inv S [q]).toRejection site) = none :=
      List.findSome?_eq_none_iff.mpr fun x hx => by
        obtain ⟨q, site⟩ := x
        exact (toRejection_none_iff _ _).mpr (h (q, site) hx)
    rw [n] at e
    cases e

omit A in
theorem judgeType9In_accept_iff (inv : Inventory) (S : PlaceTable) (q : PlaceQuestion) :
    judgeType9In inv S [q] = .accept ↔
      ∀ t, q.placed = .value t → (placeSumIn inv S t q.site).refused = none := by
  unfold judgeType9In
  cases hp : q.placed with
  | reference r => simp [firstReject, hp]
  | value t =>
    cases e : (placeSumIn inv S t q.site).refused with
    | none => simp [firstReject, hp, misplacedIn, e]
    | some w => simp [firstReject, hp, misplacedIn, e]

/-- The restricted inventory's placement verdict carries to the original
one on the questions whose placed types name only the identities both
inventories agree on. -/
theorem placementReports_carry {qs : List LocatedQuestion}
    (hk : ∀ x ∈ qs, ∀ u, x.1.placed = .value u → Known key u)
    (h : placementReports ia qs = []) : placementReports ib qs = [] := by
  have h := placementReportsIn_nil_iff.mp h
  refine placementReportsIn_nil_iff.mpr ?_
  intro x hx
  have hj := (judgeType9In_accept_iff ia _ x.1).mp (h x hx)
  refine (judgeType9In_accept_iff ib _ x.1).mpr fun t eq => ?_
  rw [← placeSumIn_eq A (hk x hx t eq)]
  exact hj t eq

end Kernel.L3.InputInventory
