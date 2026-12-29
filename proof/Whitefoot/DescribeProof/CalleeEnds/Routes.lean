import Whitefoot.DescribeProof.CalleeEnds.OwedUses
import Whitefoot.DescribeProof.ExitReads

/-!
# The fields an exit binds (part L8, #2189)

A call checks the route in a context with just one result. Its check
separates the binders from the parameters and the result. The reading
separates them from constants outside that context as well.
-/

namespace Kernel.DescribeProof.CalleeEnds

open StateProof FormsProof

variable {σ : StateSetting} {info : CallInfo σ}

private theorem absent {τ : RelSetting} {ctx : PlaceCtx τ} {x : String}
    (free : (ctx.rootTy .postcondition [] x).isSome ≠ true)
    {k : RootKind} (hk : k ∈ PlaceKind.postcondition.row.roots) {ty : τ.Ty}
    (mem : (x, ty) ∈ ctx.ofKind k) : False := by
  have here : (x, ty) ∈ PlaceKind.postcondition.row.roots.flatMap ctx.ofKind := List.mem_flatMap.2 ⟨k, hk, mem⟩
  cases found : (PlaceKind.postcondition.row.roots.flatMap ctx.ofKind).find? (·.1 == x) with
  | none => simpa using List.find?_eq_none.1 found (x, ty) here
  | some p => exact free (by simp [PlaceCtx.rootTy, found])

private theorem target_mem {α : Type} {xs : List (String × α)} {p : String × α} (name : Option String)
    (target : (match name with
      | some x => xs.find? (·.1 == x)
      | none => if xs.length == 1 then xs.head? else none) = some p) : p ∈ xs := by
  cases name with
  | some x => exact List.mem_of_find?_eq_some target
  | none =>
    dsimp only at target
    split at target
    · exact List.mem_of_head? target
    · cases target

theorem route_formed (formed : info.clausesFormed = true) {e : Ensures} (he : e ∈ info.contract.ensures)
    {rt : Route} (route : e.route = some rt) : routeFailure σ.toRelSetting info.returnCtx rt = none := by
  simp only [CallInfo.clausesFormed, Bool.and_eq_true, List.all_eq_true] at formed
  have h := formed.1 e he
  simp only [Ensures.formedForMap, route, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.1

theorem route_fits (formed : info.clausesFormed = true) (apart : RouteNamesApart σ info.contract)
    (params : info.contract.params = info.ctx.params.map (·.1))
    {e : Ensures} (he : e ∈ info.contract.ensures) {rt : Route} (route : e.route = some rt) :
    RouteFits σ info.contract info.resultTy rt := by
  have h := route_formed formed he route
  have distinct := (ExitProof.route_distinct h).1
  unfold routeFailure at h
  dsimp only at h
  split at h
  · cases h
  next x ty target =>
    have mem := target_mem rt.result target
    obtain ⟨here, has⟩ := List.mem_filter.1 mem
    have eq : (x, ty) = (info.contract.result, info.resultTy) := List.mem_singleton.1 here
    have same : ty = info.resultTy := congrArg Prod.snd eq
    subst ty
    split at h
    · cases h
    split at h
    · cases h
    next fields =>
      split at h
      · cases h
      next fresh =>
        refine ⟨?_, fun b hb => ?_, distinct, fun b hb => ?_⟩
        · cases vs : σ.variants info.resultTy with
          | none => rw [vs] at has; cases has
          | some names =>
            rw [vs] at has
            obtain ⟨n, index⟩ := indexIn_of_mem names rt.variant (by simpa using has)
            exact ⟨names, n, vs, index⟩
        · have valid := List.any_eq_false.1 (Bool.eq_false_iff.2 fields) b hb
          cases hf : σ.payloadField info.resultTy rt.variant b.field with
          | none => exact False.elim (valid (by simp [hf]))
          | some _ => rfl
        · have free : (info.returnCtx.rootTy .postcondition [] b.bound).isSome ≠ true := by
            intro used
            apply fresh
            rw [Bool.or_eq_true]
            exact .inl (List.any_eq_true.2 ⟨b, hb, by simp [used]⟩)
          refine ⟨fun eq => ?_, fun inParams => ?_, apart e he rt route b hb⟩
          · exact absent free (k := .result) (by decide) (ty := info.resultTy)
              (by rw [eq]; exact List.mem_cons_self)
          · rw [params] at inParams
            obtain ⟨⟨y, t⟩, mem, eq⟩ := List.mem_map.1 inParams
            change y = b.bound at eq
            subst y
            exact absent free (k := .parameter) (by decide) (ty := t) mem

theorem route_fresh (formed : info.clausesFormed = true) (apart : RouteNamesApart σ info.contract)
    (params : info.contract.params = info.ctx.params.map (·.1))
    (e : Ensures) (he : e ∈ info.contract.ensures) (rt : Route) (route : e.route = some rt)
    (b : FieldBind) (hb : b ∈ rt.binds) (ty : σ.Ty) (mem : (b.bound, ty) ∈ info.ctx.params) : False := by
  apply ((route_fits formed apart params he route).fresh b hb).2.1
  rw [params]
  exact List.mem_map.2 ⟨_, mem, rfl⟩

theorem exit_route_fits (formed : info.clausesFormed = true) (apart : RouteNamesApart σ info.contract)
    (params : info.contract.params = info.ctx.params.map (·.1)) {o : Obligation} {i : Nat} {rt : Route}
    (routed : exitRoute info.contract o = some (i, rt)) : RouteFits σ info.contract info.resultTy rt := by
  unfold exitRoute at routed
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at routed
  obtain ⟨_, _, e, at_, r, route, eq⟩ := routed
  cases eq
  exact route_fits formed apart params (List.mem_of_getElem? at_) route

end Kernel.DescribeProof.CalleeEnds
