module

public import Whitefoot.DescribeProof.EntryFrame
public import Whitefoot.DescribeProof.ExitReads
public import Whitefoot.DescribeProof.PassedEntry
public import Whitefoot.SuppliedConditions

/-!
# What a caller passes the host is what the declaration says (part L8, #2192)

The host's declaration and the caller's symbolic call name the same
parameters, of the same types. So the values a call passes stand at the
declaration's parameters (`HostPassed`), and the places the host writes are the
ones its written parameters select, in the order of the row: a reference gives
its place, and a range each of its elements (`targets_selected`).

A shorter answer of the host changes nothing here. The places are those the
call passed, and `hostWritesFit` pairs a prefix of them with the values.
-/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

section Targets

variable {σ : StateSetting} {params : List (RootEntry σ.toRelSetting)}

/-- The places one written parameter selects, with the type of each write: one
group of `hostTargets?`. -/
def group? (σ : StateSetting) (params : List (RootEntry σ.toRelSetting)) (x : String) :
    Option (List (Place × σ.Ty)) := do
  let e ← params.find? (·.name == x)
  let ty ← σ.referent e.ty
  match e.held with
  | .ref p _ => return [(p, ty)]
  | .range _ es _ =>
    let el ← σ.element ty
    return es.map (·, el)
  | .owned _ => none

theorem targets_groups (names : List String) :
    hostTargets? σ params names = (names.mapM (group? σ params)).bind fun groups => some groups.flatten := rfl

/-- What the parameter `x` holds, where the host may write through it: a
reference, or a range whose type has elements. -/
def Writable (params : List (RootEntry σ.toRelSetting)) (x : String) : Prop :=
  ∃ e rty, params.find? (·.name == x) = some e ∧ σ.referent e.ty = some rty ∧
    ((∃ p ks, e.held = .ref p ks) ∨ ((∃ b es ks, e.held = .range b es ks) ∧ (σ.element rty).isSome = true))

private theorem group_selected {x : String} (writable : Writable params x) :
    ∃ group, group? σ params x = some group ∧ group.map (·.1) = selectedBy params x := by
  obtain ⟨e, rty, find, refers, shape⟩ := writable
  have selected : selectedBy params x = e.held.targets.getD [] := by
    unfold selectedBy
    rw [find]
    rfl
  rw [selected]
  rcases shape with ⟨p, ks, held⟩ | ⟨⟨b, es, ks, held⟩, element⟩
  · refine ⟨[(p, rty)], ?_, by rw [held]; rfl⟩
    simp [group?, find, refers, held]
  · obtain ⟨el, element⟩ := Option.isSome_iff_exists.1 element
    refine ⟨es.map (·, el), ?_, ?_⟩
    · simp [group?, find, refers, held, element]
    · rw [held, List.map_map]
      exact List.map_id es

/-- The targets of a host call are there, and their places are the ones the
written parameters select, in the order of the row's entries. -/
theorem targets_selected {β : Type} (writes : List (String × β)) (each : ∀ w ∈ writes, Writable params w.1) :
    ∃ targets, hostTargets? σ params (writes.map (·.1)) = some targets ∧
      targets.map (·.1) = writes.flatMap fun w => selectedBy params w.1 := by
  suffices ∃ groups, (writes.map (·.1)).mapM (group? σ params) = some groups ∧
      groups.flatten.map (·.1) = writes.flatMap fun w => selectedBy params w.1 by
    obtain ⟨groups, all, places⟩ := this
    exact ⟨groups.flatten, by rw [targets_groups, all]; rfl, places⟩
  induction writes with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons w ws ih =>
    obtain ⟨groups, all, rest⟩ := ih fun y hy => each y (List.mem_cons_of_mem _ hy)
    obtain ⟨group, here, places⟩ := group_selected (each w List.mem_cons_self)
    refine ⟨group :: groups, ?_, ?_⟩
    · rw [List.map_cons, List.mapM_cons, here, all]
      rfl
    · rw [List.flatten_cons, List.map_append, places, rest, List.flatMap_cons]

end Targets

section Passed

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
  {params : List (RootEntry σ.toRelSetting)}

theorem parameter_modes {sig : EntrySig σ} (formed : sig.formed = true)
    (types : info.ctx.params = sig.params.map fun p => (p.1, p.2.1))
    (good : info.argumentsFormed st = true) (ret : ReturnArgs σ st info v params) :
    params.map (fun e => (e.name, e.ty, e.held.targets.isSome)) = sig.params := by
  have kinds := (EntryFrame.given good ret).2
  have flags : ∀ e ∈ params, e.held.targets.isSome = (σ.referent e.ty).isSome := by
    intro e he
    obtain ⟨_, one⟩ := kinds e he
    rcases one.kind with ⟨none_, _, held⟩ | ⟨some_, _, ⟨_, _, held⟩ | ⟨_, _, _, held⟩⟩
    · rw [held, none_]
      rfl
    all_goals
      rw [held, some_]
      rfl
  have base : params.map (fun e => (e.name, e.ty)) = sig.params.map fun p => (p.1, p.2.1) := ret.1.trans types
  have left : params.map (fun e => (e.name, e.ty, e.held.targets.isSome)) =
      (params.map fun e => (e.name, e.ty)).map fun y => (y.1, y.2, (σ.referent y.2).isSome) := by
    rw [List.map_map]
    refine List.map_congr_left fun e he => ?_
    show (e.name, e.ty, e.held.targets.isSome) = (e.name, e.ty, (σ.referent e.ty).isSome)
    rw [flags e he]
  have right : (sig.params.map fun p => (p.1, p.2.1)).map (fun y => (y.1, y.2, (σ.referent y.2).isSome)) =
      sig.params := by
    rw [List.map_map]
    refine (List.map_congr_left fun p hp => ?_).trans (List.map_id sig.params)
    show (p.1, p.2.1, (σ.referent p.2.1).isSome) = p
    rw [EntrySig.formed_refs formed p hp]
  rw [left, base, right]

/-- Recover the ordered destinations without using the control's write list. -/
theorem targets_of_arguments {sig : EntrySig σ} (formed : sig.formed = true)
    (name : sig.fn = info.callee) (types : info.ctx.params = sig.params.map fun p => (p.1, p.2.1))
    (rows : ∀ w ∈ σ.rowWrites info.callee, ∃ p ∈ sig.params, p.1 = w.1 ∧ p.2.2 = true)
    (good : info.argumentsFormed st = true) (ret : ReturnArgs σ st info v params)
    (ranges : ∀ e ∈ params, e.held.base.isSome = (sig.ranges.lookup e.name).isSome) :
    ∃ targets, hostTargets? σ params ((σ.rowWrites sig.fn).map (·.1)) = some targets ∧
      targets.map (·.1) = (σ.rowWrites info.callee).flatMap fun w => selectedBy params w.1 := by
  have kinds := (EntryFrame.given good ret).2
  have listed := parameter_modes formed types good ret
  obtain ⟨targets, found, selected⟩ := targets_selected (σ.rowWrites info.callee) (params := params) fun w hw => by
    obtain ⟨p, hp, at_, refers⟩ := rows w hw
    have mem := hp
    rw [← listed] at mem
    obtain ⟨e, he, eq⟩ := List.mem_map.1 mem
    have named : e.name = w.1 := (congrArg Prod.fst eq).trans at_
    have type : e.ty = p.2.1 := congrArg (fun q : String × σ.Ty × Bool => q.2.1) eq
    have some_ : (σ.referent e.ty).isSome = true := by
      rw [type, EntrySig.formed_refs formed p hp]
      exact refers
    obtain ⟨rty, referent⟩ := Option.isSome_iff_exists.1 some_
    refine ⟨e, rty, by rw [← named]; exact FormsProof.lookup_named (List.nodup_cons.1 ret.2.1).2 he, referent, ?_⟩
    obtain ⟨_, one⟩ := kinds e he
    rcases one.kind with ⟨none_, _⟩ | ⟨_, _, ref | ⟨b, es, ks, held⟩⟩
    · rw [none_] at some_
      cases some_
    · exact .inl ref
    · refine .inr ⟨⟨b, es, ks, held⟩, ?_⟩
      have inSig : (e.name, e.ty, true) ∈ sig.params := by
        have same : p = (e.name, e.ty, true) := by
          show (p.1, p.2.1, p.2.2) = (e.name, e.ty, true)
          rw [named, type, at_, refers]
        rw [← same]
        exact hp
      refine EntryRows.written_element formed inSig referent ?_
      rw [← ranges e he, held]
      rfl
  exact ⟨targets, by rw [name]; exact found, selected⟩

/-- What a call passes meets the host's declaration `sig` where the caller's
context has its parameters and the row writes through its reference parameters.
`ranges` compares a parameter's value with its declared kind, which its type
does not tell: the row compares the two before it calls (`passArgs`). -/
theorem passed_of {sig : EntrySig σ} {args : List Owned} {writes : List Place} (formed : sig.formed = true)
    (name : sig.fn = info.callee) (types : info.ctx.params = sig.params.map fun p => (p.1, p.2.1))
    (rows : ∀ w ∈ σ.rowWrites info.callee, ∃ p ∈ sig.params, p.1 = w.1 ∧ p.2.2 = true)
    (good : info.argumentsFormed st = true) (ret : ReturnArgs σ st info v params)
    (ranges : ∀ e ∈ params, e.held.base.isSome = (sig.ranges.lookup e.name).isSome)
    (values : HostValuesAgree params args)
    (places : writes = (σ.rowWrites info.callee).flatMap fun w => selectedBy params w.1) :
    ∃ targets, HostPassed σ sig args writes params targets := by
  obtain ⟨targets, found, selected⟩ := targets_of_arguments formed name types rows good ret ranges
  exact ⟨targets, parameter_modes formed types good ret, ranges, values, found, selected.trans places.symm⟩

end Passed

section Declared

variable {R : Reader} {src : SourceProgram}

/-- The row of an instance writes through parameters the signature marks as
references. -/
theorem written_parameters {t : CallTarget} {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty}
    {written : List (R.setting src).Ty} {d : DeclaredFn (R.setting src)}
    (agrees : DeclarationAgrees R src t sig ty written d) :
    ∀ w ∈ (R.setting src).rowWrites t.name, ∃ p ∈ sig.params, p.1 = w.1 ∧ p.2.2 = true := by
  intro w hw
  obtain ⟨q, hq, named⟩ := List.mem_map.1 (agrees.rows w hw)
  obtain ⟨mem, mode⟩ := List.mem_filter.1 hq
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.1 mem
  have names := congrArg (fun l : List String => l[k]?) agrees.params.1
  have modes := congrArg (fun l : List Bool => l[k]?) agrees.modes
  simp only [List.getElem?_map, at_, Option.map_some] at names modes
  obtain ⟨p, there, first⟩ := Option.map_eq_some_iff.1 names
  rw [there] at modes
  exact ⟨p, List.mem_of_getElem? there, first.trans named, (Option.some.inj modes).trans mode⟩

/-- What a call of a host function passes meets its declaration, `info` being
the caller's call and `d` the declaration it was read from. -/
theorem host_passed {t : CallTarget} {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty}
    {written : List (R.setting src).Ty} {d : DeclaredFn (R.setting src)}
    (agrees : DeclarationAgrees R src t sig ty written d) (formed : sig.formed = true)
    {st : State (R.setting src)} {info : CallInfo (R.setting src)} {v : SValuation}
    {params : List (RootEntry (R.setting src).toRelSetting)} {args : List Owned} {writes : List Place}
    (callee : info.callee = t.name) (ctx : info.ctx = d.ctx) (good : info.argumentsFormed st = true)
    (ret : ReturnArgs (R.setting src) st info v params)
    (ranges : ∀ e ∈ params, e.held.base.isSome = (sig.ranges.lookup e.name).isSome)
    (values : HostValuesAgree params args)
    (places : writes = ((R.setting src).rowWrites info.callee).flatMap fun w => selectedBy params w.1) :
    ∃ targets, HostPassed (R.setting src) sig args writes params targets := by
  refine passed_of formed (agrees.name.trans callee.symm) ?_ ?_ good ret ranges values places
  · rw [ctx]
    exact agrees.types
  · rw [callee]
    exact written_parameters agrees

end Declared

end Kernel.DescribeProof.HostCalls
