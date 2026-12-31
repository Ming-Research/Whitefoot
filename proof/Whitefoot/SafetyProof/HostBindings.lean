module

public import Whitefoot.DescribeProof.PassedEntry
public import Whitefoot.SuppliedConditions

@[expose] public section


namespace Kernel.MemberEntry

variable {σ : StateSetting}

/-- The extra entry bindings come after the actual parameters. Keep the
lookup valid for any such suffix, even when the selected range is empty. -/
def BoundRefs (ps : List (String × PassMode)) (xs : List (String × Held))
    (params : List (RootEntry σ.toRelSetting)) : Prop :=
  ∀ x ∈ referencesOf ps, ∃ e ∈ params, e.name = x ∧ e.held.targets.isSome = true ∧
    params.find? (·.name == x) = some e ∧ ∀ rest, (xs ++ rest).lookup x = some e.held

private theorem makeParams (act : ActId) (sig : EntrySig σ)
    (ps : List (String × PassMode)) (tys : List (String × σ.Ty × Bool))
    (hs : List Held) (xs : List (String × Held))
    (pass : passArgs ps hs = .ok xs)
    (names : tys.map Prod.fst = ps.map Prod.fst)
    (modes : tys.map (·.2.2) = ps.map (·.2 != .owned))
    (ranges : ∀ p ∈ ps, (sig.ranges.lookup p.1).isSome = (p.2 == .rangeRef))
    (unique : (ps.map Prod.fst).Nodup) :
    ∃ params : List (RootEntry σ.toRelSetting),
      params.map (fun e => (e.name, e.ty, e.held.targets.isSome)) = tys ∧
      (∀ e ∈ params, e.held.base.isSome = (sig.ranges.lookup e.name).isSome) ∧
      params.map (·.held) = hs ∧ BoundRefs (σ := σ) ps xs params := by
  induction ps generalizing tys hs xs with
  | nil =>
    cases tys with
    | cons => cases names
    | nil =>
      cases hs with
      | cons => cases pass
      | nil =>
        exact ⟨[], rfl, by simp, rfl, by simp [BoundRefs, referencesOf]⟩
  | cons p ps ih =>
    obtain ⟨x, mode⟩ := p
    cases tys with
    | nil => cases names
    | cons a tys =>
      obtain ⟨y, ty, flag⟩ := a
      simp only [List.map_cons, List.cons.injEq] at names modes
      obtain ⟨nameEq, names⟩ := names
      subst x
      obtain ⟨modeEq, modes⟩ := modes
      subst flag
      cases hs with
      | nil => cases pass
      | cons v hs =>
        simp only [passArgs] at pass
        cases tail : passArgs ps hs with
        | error why => simp [tail] at pass
        | ok ys =>
          have head : xs = (y,v) :: ys ∧ v.targets.isSome = (mode != .owned) ∧
              v.base.isSome = (mode == .rangeRef) := by
            rw [tail] at pass
            cases mode <;> cases v <;> simp at pass <;> subst xs <;> exact ⟨rfl,rfl,rfl⟩
          obtain ⟨bound, ref, range⟩ := head
          subst xs
          obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp unique
          obtain ⟨params, typed, bases, values, refs⟩ := ih tys hs ys tail names modes
            (fun z hz => ranges z (List.mem_cons_of_mem _ hz)) distinct
          let first : RootEntry σ.toRelSetting := ⟨y, .binding act y, v, ty⟩
          refine ⟨first :: params, ?_, ?_, ?_, ?_⟩
          · simp only [List.map_cons, first, ref, typed]
          · intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact range.trans (ranges _ List.mem_cons_self).symm
            · exact bases e he
          · simp only [List.map_cons, first, values]
          · intro z hz
            have entry : ∃ m, (z,m) ∈ (y,mode) :: ps ∧ (m != .owned) = true := by
              obtain ⟨⟨u,m⟩, ok, rfl⟩ := List.mem_map.mp hz
              exact ⟨m, List.mem_filter.mp ok⟩
            obtain ⟨m, mem, isRef⟩ := entry
            rcases List.mem_cons.mp mem with eq | mem
            · cases eq
              exact ⟨first, List.mem_cons_self, rfl, ref.trans isRef, by simp [first],
                fun rest => by simp [first]⟩
            · have ne : y ≠ z := by
                intro eq
                apply fresh
                exact List.mem_map.mpr ⟨(z,m), mem, eq.symm⟩
              obtain ⟨e, here, name, held, found, lookup⟩ :=
                refs z (List.mem_map.mpr ⟨(z,m), List.mem_filter.mpr ⟨mem, isRef⟩, rfl⟩)
              refine ⟨e, List.mem_cons_of_mem _ here, name, held, ?_, fun rest => ?_⟩
              · rw [List.find?_cons_of_neg (by simp [first, ne])]
                exact found
              · rw [List.cons_append, List.lookup_cons, beq_eq_false_iff_ne.mpr ne.symm]
                exact lookup rest

private theorem collect {T : Type} (group : String → Option (List (Place × T)))
    (places : String → List Place) (names : List String)
    (each : ∀ x ∈ names, ∃ ts, group x = some ts ∧ ts.map Prod.fst = places x) :
    ∃ targets, (do
      let groups ← names.mapM group
      pure groups.flatten : Option (List (Place × T))) = some targets ∧
      targets.map Prod.fst = names.flatMap places := by
  suffices ∃ gs, names.mapM group = some gs ∧ gs.flatten.map Prod.fst = names.flatMap places by
    obtain ⟨gs, made, eq⟩ := this
    exact ⟨gs.flatten, by rw [made]; rfl, eq⟩
  induction names with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨ts, made, front⟩ := each x List.mem_cons_self
    obtain ⟨gs, more, back⟩ := ih fun z hz => each z (List.mem_cons_of_mem _ hz)
    exact ⟨ts :: gs, by simp [List.mapM_cons, made, more],
      by simp only [List.flatten_cons, List.map_append, List.flatMap_cons, front, back]⟩

/-- The order and multiplicity come from the actual call. No reads from
the store after a consuming argument are needed to recover its value. -/
theorem hostPassedOfBindings {R : Reader} {src : SourceProgram} {target : CallTarget}
    {sig : EntrySig (R.setting src)} {ty written d fn writes}
    (ag : DeclarationAgrees R src target sig ty written d)
    (kind : target.kind = .host fn writes false) (act : ActId)
    {hs : List Held} {xs : List (String × Held)} (pass : passArgs target.params hs = .ok xs) :
    ∃ params targets, HostPassed (R.setting src) sig
      (hs.filterMap fun | .owned v => some v | _ => none)
      (writes.flatMap fun x => (((boundArgs (referencesOf target.params) xs).lookup x).bind
        (·.targets)).getD []) params targets ∧ params.map (·.held) = hs := by
  have unique : (target.params.map Prod.fst).Nodup := by
    rw [← ag.params.1]
    exact List.pairwise_map.mpr (StateProof.params_apart ag.formed).1
  obtain ⟨params, typed, bases, values, refs⟩ :=
    makeParams act sig target.params sig.params hs xs pass ag.params.1 ag.modes ag.ranges unique
  have owned : HostValuesAgree params (hs.filterMap fun | .owned v => some v | _ => none) := by
    unfold HostValuesAgree
    rw [← values, List.filterMap_map]
    rfl
  obtain ⟨_, _, order, _⟩ := ag.host fn writes false kind
  rw [order]
  suffices ∃ targets,
      hostTargets? (R.setting src) params (((R.setting src).rowWrites target.name).map Prod.fst) = some targets ∧
      targets.map Prod.fst = (((R.setting src).rowWrites target.name).map Prod.fst).flatMap
        (fun x => (((boundArgs (referencesOf target.params) xs).lookup x).bind (·.targets)).getD []) by
    obtain ⟨targets, made, eq⟩ := this
    exact ⟨params, targets, ⟨typed, bases, owned, by rw [ag.name]; exact made, eq⟩, values⟩
  unfold hostTargets?
  apply collect
  intro x hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  obtain ⟨e, he, _, ref, found, lookup⟩ := refs _ (ag.rows w hw)
  have param : (e.name, e.ty, true) ∈ sig.params := by
    rw [← typed]
    exact List.mem_map.mpr ⟨e, he, by rw [ref]⟩
  obtain ⟨rt, refer⟩ := Option.isSome_iff_exists.mp (ag.referents _ param)
  unfold boundArgs
  rw [lookup, found]
  simp only [Option.bind_some]
  cases held : e.held with
  | owned => simp [held, Held.targets] at ref
  | ref p _ => exact ⟨[(p, rt)], by simp [refer, held], rfl⟩
  | range b es _ =>
    have range : (sig.ranges.lookup e.name).isSome = true := by
      rw [← bases e he, held]
      rfl
    obtain ⟨el, element⟩ := Option.isSome_iff_exists.mp
      (DescribeProof.EntryRows.written_element ag.formed param refer range)
    refine ⟨es.map (·, el), by simp [refer, held, element], ?_⟩
    simp [List.map_map, Function.comp_def, Held.targets]

private theorem flattenedAt {α β : Type} {f : α → Option (List β)}
    {xs : List α} {gs : List (List β)} {i : Nat} {v : β}
    (made : xs.mapM f = some gs) (atIndex : gs.flatten[i]? = some v) :
    ∃ (row : Nat) (x : α) (group : List β) (j : Nat) (prior : List (List β)), xs[row]? = some x ∧ f x = some group ∧
      group[j]? = some v ∧ (xs.take row).mapM f = some prior ∧ i = prior.flatten.length + j := by
  induction xs generalizing gs i with
  | nil =>
    cases made
    cases atIndex
  | cons a xs ih =>
    rw [List.mapM_cons] at made
    obtain ⟨front, head, tail⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨rest, more, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    rw [List.flatten_cons] at atIndex
    by_cases small : i < front.length
    · rw [List.getElem?_append_left small] at atIndex
      exact ⟨0, a, front, i, [], rfl, head, atIndex, rfl, by simp⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt small)] at atIndex
      obtain ⟨r, x, group, j, prior, hx, hg, hj, hp, hi⟩ := ih more atIndex
      refine ⟨r+1, x, group, j, front :: prior, ?_, hg, hj, ?_, ?_⟩
      · exact hx
      · rw [List.take_succ_cons, List.mapM_cons, head, hp]
        rfl
      · rw [List.flatten_cons, List.length_append]
        omega

/-- Recover the occurrence of a write, its parameter, and the position
within that parameter's captured selection. The offset counts all earlier
groups, including empty groups and repeated names. -/
theorem hostTargetTypedAt {params : List (RootEntry σ.toRelSetting)} {names : List String}
    {targets : List (Place × σ.Ty)} {i : Nat} {p : Place} {ty : σ.Ty}
    (made : hostTargets? σ params names = some targets) (atIndex : targets[i]? = some (p, ty)) :
    ∃ (row : Nat) (x : String) (arg : Nat) (e : RootEntry σ.toRelSetting)
      (selected : List Place) (j : Nat) (prior : List (Place × σ.Ty)),
      names[row]? = some x ∧ params[arg]? = some e ∧ params.find? (·.name == x) = some e ∧
      e.held.targets = some selected ∧ selected[j]? = some p ∧
      hostTargets? σ params (names.take row) = some prior ∧ i = prior.length + j ∧
      ∃ rt, σ.referent e.ty = some rt ∧
        (if e.held.base.isSome then σ.element rt else some rt) = some ty := by
  unfold hostTargets? at made
  obtain ⟨groups, built, eq⟩ := Option.bind_eq_some_iff.mp made
  cases eq
  obtain ⟨row, x, group, j, prior, hx, hg, hj, earlier, offset⟩ := flattenedAt built atIndex
  obtain ⟨e, found, rest⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨arg, argAt⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some found)
  obtain ⟨rt, refer, shape⟩ := Option.bind_eq_some_iff.mp rest
  have places : e.held.targets = some (group.map Prod.fst) := by
    cases h : e.held with
    | owned => rw [h] at shape; cases shape
    | ref =>
      rw [h] at shape
      cases shape
      rfl
    | range =>
      rw [h] at shape
      obtain ⟨el, _, eq⟩ := Option.bind_eq_some_iff.mp shape
      cases eq
      simp [Held.targets, List.map_map, Function.comp_def]
  refine ⟨row, x, arg, e, _, j, prior.flatten, hx, argAt, found, places, ?_, ?_, offset, rt, refer, ?_⟩
  · rw [List.getElem?_map, hj]
    rfl
  · unfold hostTargets?
    rw [earlier]
    rfl
  · have item := List.mem_iff_getElem?.mpr ⟨j, hj⟩
    cases h : e.held with
    | owned => rw [h] at shape; cases shape
    | ref =>
      rw [h] at shape
      cases shape
      cases List.mem_singleton.mp item
      rfl
    | range =>
      rw [h] at shape
      obtain ⟨el, element, eq⟩ := Option.bind_eq_some_iff.mp shape
      cases eq
      obtain ⟨_, _, eq⟩ := List.mem_map.mp item
      cases eq
      exact element

theorem hostTargetAt {params : List (RootEntry σ.toRelSetting)} {names : List String}
    {targets : List (Place × σ.Ty)} {i : Nat} {p : Place} {ty : σ.Ty}
    (made : hostTargets? σ params names = some targets) (atIndex : targets[i]? = some (p, ty)) :
    ∃ (row : Nat) (x : String) (arg : Nat) (e : RootEntry σ.toRelSetting)
      (selected : List Place) (j : Nat) (prior : List (Place × σ.Ty)),
      names[row]? = some x ∧ params[arg]? = some e ∧ params.find? (·.name == x) = some e ∧
      e.held.targets = some selected ∧ selected[j]? = some p ∧
      hostTargets? σ params (names.take row) = some prior ∧ i = prior.length + j := by
  obtain ⟨row, x, arg, e, selected, j, prior, hx, he, found, held, elem, before, offset, _⟩ :=
    hostTargetTypedAt made atIndex
  exact ⟨row, x, arg, e, selected, j, prior, hx, he, found, held, elem, before, offset⟩

#print axioms hostTargetTypedAt
#print axioms hostTargetAt

#print axioms hostPassedOfBindings

end Kernel.MemberEntry
