module

public import Whitefoot.DescribeProof.CalleeEnds.OwedUses
public import Whitefoot.DescribeProof.ExitReads
public import Whitefoot.StateProof.Header.SummaryInputs

/-!
# The fields an exit binds (part L8, #2189)

A call checks the route in a context with just one result. Its check
separates the binders from the parameters and the result. The reading
separates them from constants outside that context as well.
-/

@[expose] public section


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
            exact ⟨names, n, rfl, index⟩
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

theorem route_of_exit {c : Contract} {o : Obligation} {i : Nat} {rt : Route}
    (routed : exitRoute c o = some (i, rt)) : ∃ e ∈ c.ensures, e.route = some rt := by
  unfold exitRoute at routed
  split at routed <;> simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none,
    Option.bind_eq_some_iff] at routed
  all_goals first
    | (cases routed; done)
    | (obtain ⟨e, at_, r, route, eq⟩ := routed
       cases eq
       exact ⟨e, List.mem_of_getElem? at_, route⟩)

theorem exit_route_fits (formed : info.clausesFormed = true) (apart : RouteNamesApart σ info.contract)
    (params : info.contract.params = info.ctx.params.map (·.1)) {o : Obligation} {i : Nat} {rt : Route}
    (routed : exitRoute info.contract o = some (i, rt)) : RouteFits σ info.contract info.resultTy rt := by
  obtain ⟨e, he, route⟩ := route_of_exit routed
  exact route_fits formed apart params he route

/-- The names read by an owed clause have entries of their declared
types. A read through a reference cannot start at an owned value. -/
theorem OwedReads.exit_named (laws : StateLaws σ) {o : Obligation} (owed : OwedReads info o)
    {params : List (RootEntry σ.toRelSetting)} {entry now : Store}
    (names : info.contract.params = info.ctx.params.map (·.1)) (unique : info.contract.params.Nodup)
    (types : params.map (fun e => (e.name, e.ty)) = info.ctx.params)
    (typed : ∀ e ∈ params, typedHeld σ e.held e.ty = true)
    (stand : ∀ x, (σ.constant x).isSome = true →
      (entry.get? ⟨.constant x, []⟩).isSome = true ∧ (now.get? ⟨.constant x, []⟩).isSome = true) :
    ExitNamed σ info.contract params entry now o := by
  have param : ∀ x ty, (x, ty) ∈ info.ctx.params → x ∈ info.contract.params := by
    intro x ty mem
    rw [names]
    exact List.mem_map.2 ⟨_, mem, rfl⟩
  refine ⟨fun t ht => ?_, fun t ht x flag through => ?_⟩
  · obtain ⟨x, root, kind⟩ := owed.roots t ht
    refine ⟨x, root, ?_⟩
    rcases kind with route | result | ⟨ty, mem⟩ | constant
    · exact .inr (.inr (.inl route))
    · exact .inl result
    · exact .inr (.inl (param x ty mem))
    obtain ⟨atEntry, atExit⟩ := stand x constant
    rcases HeaderInvariants.rootName_cases root with rfl | rfl | rfl | rfl
    · obtain ⟨⟨ty, k⟩, h⟩ := Option.isSome_iff_exists.1 constant
      exact .inr (.inr (.inr (.inl ⟨rfl, ty, k, h, .inr atExit⟩)))
    · exact .inr (.inr (.inr (.inr ⟨rfl, constant, atEntry⟩)))
    · obtain ⟨ty, mem, _⟩ := (owed.through _ ht x false rfl).1
      exact .inr (.inl (param x ty mem))
    · obtain ⟨ty, mem, _⟩ := (owed.through _ ht x true rfl).1
      exact .inr (.inl (param x ty mem))
  · obtain ⟨ty, mem, ref⟩ := (owed.through t ht x flag through).1
    refine ⟨param x ty mem, fun e he eq => ?_⟩
    have here : (e.name, e.ty) ∈ info.ctx.params := by
      rw [← types]
      exact List.mem_map.2 ⟨e, he, rfl⟩
    rw [names] at unique
    have same := eq_of_name Prod.fst unique here mem eq
    have refers : (σ.referent e.ty).isSome = true := by rw [(Prod.mk.inj same).2]; exact ref
    refine ⟨refers, fun w held => ?_⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 refers
    exact HeaderArrived.reference_not_owned laws hu (held ▸ typed e he)

end Kernel.DescribeProof.CalleeEnds
