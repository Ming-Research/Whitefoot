module

public import Whitefoot.DescribeProof.Expressions.InstanceStarts

/-!
# What a supplied or host call retains of its operands (#2154)

The check of the modes leaves the operands in declaration order. A supplied
entry gets the bindings and their entry copies. A host gets the owned values
in order, and a returning host also gets the places its writes select.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallTaken

open Arguments

def hostValues (args : List (String × Held)) : List Owned :=
  (args.map (·.2)).filterMap fun h => match h with
    | .owned v => some v
    | _ => none

def hostPlaces (t : CallTarget) (args : List (String × Held)) (writes : List String) : List Place :=
  writes.flatMap fun x => (((boundArgs t.referenceParams args).lookup x).bind (·.targets)).getD []

inductive TargetEnd (t : CallTarget) (args : List (String × Held)) : Control SourcePt → Prop
  | supplied {entry dest next} (kind : t.kind = .supplied entry) :
      TargetEnd t args (.call entry (boundArgs t.referenceParams args) [dest] next)
  | host {fn writes dest next} (kind : t.kind = .host fn writes false) :
      TargetEnd t args (.host fn (hostValues args) t.waits dest (hostPlaces t args writes) next)
  | ends {fn writes dest status} (kind : t.kind = .host fn writes true)
      (one : hostValues args = [status]) :
      TargetEnd t args (.endExecution fn (hostValues args) (.owned status) (some dest))

def TargetPassed (t : CallTarget) (args : List (String × Held)) (c : Control SourcePt) : Prop :=
  passArgs t.params (args.map (·.2)) = .ok args ∧ TargetEnd t args c

private theorem zip_parts (args : List (String × Held)) :
    (args.map (·.1)).zip (args.map (·.2)) = args := by
  induction args with
  | nil => rfl
  | cons a as ih => cases a; simp only [List.map_cons, List.zip_cons_cons, ih]

/-- Choose the continuation only on the lists the walk actually produces. -/
def finishTarget (t : CallTarget) (dest : Place) (resume : Option SourcePt)
    (args : List (String × Held)) : Row SourcePt :=
  if args.map (·.1) = t.params.map (·.1) then
    enterTarget (fun q _ => q) t (args.map (·.2)) dest resume
  else .outside whyNormalExit

theorem finish_target {R : Reader} {src : SourceProgram} {r : StrandReach}
    (t : CallTarget) (dest : Place) (resume : Option SourcePt) (args : List (String × Held))
    (u : Store) (acc : List RowEvent) :
    FormsProof.Does r (fun v events c => v = u ∧ events = acc ∧ TargetPassed t args c)
      (R.SiteReached src) (finishTarget t dest resume args) u acc := by
  unfold finishTarget
  split
  · rename_i names
    unfold enterTarget withPassed
    have pairs := passed_pairs t.params (args.map (·.2))
    cases passed : passArgs t.params (args.map (·.2)) with
    | error why =>
      rw [passed] at pairs
      exact FormsProof.does_outside fun owner => absurd owner pairs
    | ok bindings =>
      rw [passed] at pairs
      change bindings = (t.params.map (·.1)).zip (args.map (·.2)) at pairs
      rw [← names, zip_parts] at pairs
      subst bindings
      cases resume with
      | none => exact FormsProof.does_outside fun owner => absurd owner FormsProof.normalExit_apart
      | some next =>
        cases kind : t.kind with
        | supplied entry => exact FormsProof.does_finish ⟨rfl, rfl, passed, .supplied kind⟩
        | host fn writes ends =>
          cases ends with
          | false => exact FormsProof.does_finish ⟨rfl, rfl, passed, .host kind⟩
          | true =>
            simp only [↓reduceIte]
            split
            · rename_i status one
              exact FormsProof.does_finish ⟨rfl, rfl, passed, .ends kind one⟩
            · exact FormsProof.does_outside fun owner => absurd owner (by decide +kernel)
  · exact FormsProof.does_outside fun owner => absurd owner FormsProof.normalExit_apart

/-- With one operand for each parameter, the pairs carry the entire walk. -/
theorem target_walk {prm : RowParams} {source : Source} {act : ActId} {names : List (String × String)}
    {fuel : Nat} {t : CallTarget} {ts : List Tree} {dest : Place} {resume : Option SourcePt}
    (count : ts.length = t.params.length) :
    targetRow (fun q _ => q) prm source act names fuel t ts dest resume =
      withArgs prm source act names fuel ((t.params.map (·.1)).zip ts) (finishTarget t dest resume) := by
  unfold targetRow withArgs
  rw [List.map_snd_zip (by simp [count]), List.map_fst_zip (by simp [count])]
  apply atoms_continue
  intro hs len
  simp only [finishTarget, List.map_fst_zip (by simp [len, count] : (t.params.map (·.1)).length ≤ hs.length),
    List.map_snd_zip (by simp [len, count] : hs.length ≤ (t.params.map (·.1)).length), ↓reduceIte]

/-- The copies added for entry never shadow the binding for a write. -/
private theorem selected_binding {ρ : RelSetting} {params : List (RootEntry ρ)}
    {args : List (String × Held)} (extra : List (String × Held)) (x : String)
    (names : params.map (·.name) = args.map (·.1)) (held : params.map (·.held) = args.map (·.2))
    (mem : x ∈ args.map (·.1)) :
    (((args ++ extra).lookup x).bind (·.targets)).getD [] = selectedBy params x := by
  induction params generalizing args with
  | nil => cases args with
    | nil => cases mem
    | cons => cases names
  | cons e es ih =>
    cases args with
    | nil => cases names
    | cons a rest =>
      obtain ⟨key, h⟩ := a
      obtain ⟨head, tail⟩ := List.cons.inj names
      obtain ⟨value, more⟩ := List.cons.inj held
      change e.name = key at head
      change e.held = h at value
      by_cases same : key = x
      · rw [List.cons_append, List.lookup_cons]
        simp [selectedBy, head, same, value]
      · have there : x ∈ rest.map (·.1) := (List.mem_cons.1 mem).resolve_left (Ne.symm same)
        rw [List.cons_append, List.lookup_cons]
        have miss : (x == key) = false := by simpa using Ne.symm same
        rw [miss]
        simpa [selectedBy, head, same] using ih tail more there

/-- Parameter names change at a binding. The storage, type and value
identified by each position stay the same. -/
def targetParams {ρ : RelSetting} (params : List (RootEntry ρ)) (names : List String) : List (RootEntry ρ) :=
  (params.zip names).map fun (p, n) => { p with name := n }

theorem targetParams_same {ρ : RelSetting} (params : List (RootEntry ρ)) :
    targetParams params (params.map (·.name)) = params := by
  induction params with
  | nil => rfl
  | cons p ps ih => exact congrArg (p :: ·) ih

theorem targetParams_order {ρ : RelSetting} {params : List (RootEntry ρ)} {names : List String}
    (size : params.length = names.length) :
    (targetParams params names).map (·.name) = names ∧
    (targetParams params names).map (fun e => (e.root, e.ty, e.held)) =
      params.map (fun e => (e.root, e.ty, e.held)) := by
  induction params generalizing names with
  | nil => cases names <;> first | exact ⟨rfl, rfl⟩ | cases size
  | cons p ps ih =>
    cases names with
    | nil => cases size
    | cons n ns =>
      obtain ⟨keys, values⟩ := ih (names := ns) (Nat.succ.inj size)
      exact ⟨congrArg (n :: ·) keys, congrArg ((p.root, p.ty, p.held) :: ·) values⟩

/-- The host receives the owned subsequence of the formal's arguments.
Only the actual's row selects places, by its own names [FN-4, FN-5].
A range contributes its targets in capture order. -/
theorem host_delivery_by_position {ρ : RelSetting} {params : List (RootEntry ρ)}
    {args : List (String × Held)} {t : CallTarget}
    (held : params.map (·.held) = args.map (·.2))
    (order : args.map (·.1) = t.params.map (·.1))
    (writes : List (String × RowRegion)) (rows : ∀ w ∈ writes, w.1 ∈ t.referenceParams) :
    HostValuesAgree params (hostValues args) ∧
      hostPlaces t args (writes.map (·.1)) =
        writes.flatMap (fun w => selectedBy (targetParams params (t.params.map (·.1))) w.1) := by
  have size : params.length = (t.params.map (·.1)).length := by
    rw [← order, List.length_map]
    simpa only [List.length_map] using congrArg List.length held
  obtain ⟨names, entries⟩ := targetParams_order size
  have same : (targetParams params (t.params.map (·.1))).map (·.held) = args.map (·.2) := by
    have values := congrArg (List.map (fun p : Root × ρ.Ty × Held => p.2.2)) entries
    simp only [List.map_map, Function.comp_def] at values
    exact values.trans held
  constructor
  · unfold HostValuesAgree hostValues
    rw [← held, List.filterMap_map]
    rfl
  · induction writes with
    | nil => rfl
    | cons w ws ih =>
      have mem : w.1 ∈ args.map (·.1) := by
        rw [order]
        obtain ⟨p, hp, eq⟩ := List.mem_map.1 (rows w List.mem_cons_self)
        exact List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, eq⟩
      unfold hostPlaces boundArgs
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons,
        selected_binding _ _ (names.trans order.symm) same mem]
      exact congrArg (_ ++ ·) (ih fun y hy => rows y (List.mem_cons_of_mem _ hy))

/-- Replacing the names after a complete argument walk preserves the
operands and gives every target parameter a binding. -/
theorem delivered_args {ρ : RelSetting} {params : List (RootEntry ρ)}
    {args : List (String × Held)} {target : List String}
    (names : params.map (·.name) = args.map (·.1)) (once : (params.map (·.name)).Nodup)
    (passed : ∀ e ∈ params, (e.name, e.held) ∈ args) (size : target.length = params.length) :
    let actual := target.zip (args.map Prod.snd)
    params.map (·.held) = actual.map Prod.snd ∧ actual.map Prod.fst = target ∧
      ∀ e ∈ targetParams params target, (e.name, e.held) ∈ actual := by
  have held := ordered_values names once passed
  dsimp only
  rw [← held]
  have count : target.length = (params.map (·.held)).length := by rw [List.length_map, size]
  refine ⟨(List.map_snd_zip (Nat.le_of_eq count.symm)).symm, List.map_fst_zip (Nat.le_of_eq count), ?_⟩
  intro e member
  obtain ⟨⟨p, n⟩, pair, rfl⟩ := List.mem_map.1 member
  obtain ⟨i, atPair⟩ := List.mem_iff_getElem?.1 pair
  obtain ⟨hp, hn⟩ := List.getElem?_zip_eq_some.1 atPair
  change (n, p.held) ∈ target.zip (params.map (·.held))
  have value : (params.map (·.held))[i]? = some p.held := by rw [List.getElem?_map, hp]; rfl
  exact List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hn, value⟩)

theorem host_delivery_at {ρ : RelSetting} {params : List (RootEntry ρ)}
    {args : List (String × Held)} {t : CallTarget}
    (names : params.map (·.name) = args.map (·.1)) (once : (params.map (·.name)).Nodup)
    (passed : ∀ e ∈ params, (e.name, e.held) ∈ args)
    (arity : t.params.length = params.length)
    (writes : List (String × RowRegion)) (rows : ∀ w ∈ writes, w.1 ∈ t.referenceParams) :
    let keys := t.params.map Prod.fst
    let actual := keys.zip (args.map Prod.snd)
    HostValuesAgree params (hostValues actual) ∧
      hostPlaces t actual (writes.map (·.1)) =
        writes.flatMap (fun w => selectedBy (targetParams params keys) w.1) := by
  obtain ⟨held, keys, _⟩ := delivered_args names once passed (target := t.params.map (·.1))
    (by rw [List.length_map, arity])
  exact host_delivery_by_position (t := t) held keys writes rows

/-- For a direct call the parameter list already has the target's names. -/
theorem host_delivery {ρ : RelSetting} {params : List (RootEntry ρ)}
    {args : List (String × Held)} {t : CallTarget}
    (names : params.map (·.name) = args.map (·.1)) (once : (params.map (·.name)).Nodup)
    (passed : ∀ e ∈ params, (e.name, e.held) ∈ args)
    (order : args.map (·.1) = t.params.map (·.1))
    (writes : List (String × RowRegion)) (rows : ∀ w ∈ writes, w.1 ∈ t.referenceParams) :
    HostValuesAgree params (hostValues args) ∧
      hostPlaces t args (writes.map (·.1)) = writes.flatMap (fun w => selectedBy params w.1) := by
  have arity : t.params.length = params.length := by
    simpa only [List.length_map] using congrArg List.length (names.trans order).symm
  have delivery := host_delivery_at (t := t) names once passed arity writes rows
  dsimp only at delivery
  rw [← order, zip_parts, ← names, targetParams_same] at delivery
  exact delivery

end Kernel.DescribeProof.CallTaken
