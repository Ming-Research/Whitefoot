module

public import Whitefoot.RowActsStatements.HostReferences
public import Whitefoot.DescribeProof.PassedBase
public import Whitefoot.OwnProofs.EntryKeySets
public import Whitefoot.OwnProofs.HostPlaces

/-!
# A host call spares the references it passes (part L8, #2136)

The control of a host call names the owned arguments and the places the host
writes. It names neither a reference the host only reads through, nor the base
or the key sets of one it writes through. Chapter 7 checks the values the call
passes, `HostCall.hs`, as it checks those bound at the entry of a body, so what
holds of the bindings there holds of these: a binding the row left empty holds
no place, no range's base and no key set of one of them (`host_spares`)
[PRE-1, EFF-5].
-/

@[expose] public section


namespace Kernel.DescribeProof

open CallAccess (callActuals)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The full argument index counts the owned operand of an update. -/
def HostReferencesAt {σ : RelSetting} (params : List (RootEntry σ)) (hs : List Held) : Prop :=
  ∀ (i : Nat) u, (params.map (·.held))[i]? = some u → u.targets.isSome = true → hs[i]? = some u

theorem HostReferencesAt.mem {σ : RelSetting} {params : List (RootEntry σ)} {hs : List Held}
    (order : HostReferencesAt params hs) : HostReferencesIn params hs := by
  intro e he ref
  obtain ⟨i, at_⟩ := List.getElem?_of_mem he
  exact List.mem_of_getElem? (order i e.held (by rw [List.getElem?_map, at_, Option.map_some]) ref)

/-- Membership fixes the value of a reference slot unless the final
event supplies two different references. Compare full captures here,
including the bases and key sets of empty ranges. -/
def DifferentHostReferences (hs : List Held) : Prop :=
  ∃ u ∈ hs, u.targets.isSome = true ∧ ∃ v ∈ hs, v.targets.isSome = true ∧ u ≠ v

theorem host_reference_order {σ : RelSetting} {params : List (RootEntry σ)}
    {physical checked : List Held}
    (modes : (params.map (·.held)).map (·.targets.isSome) = physical.map (·.targets.isSome))
    (slots : ∀ (i : Nat) u, physical[i]? = some u → u.targets.isSome = true → checked[i]? = some u)
    (members : HostReferencesIn params checked)
    (distinct : DifferentHostReferences checked → HostReferencesAt params checked) :
    HostReferencesAt params checked := by
  intro i u found ref
  have flag := congrArg (fun xs : List Bool => xs[i]?) modes.symm
  rw [List.getElem?_map, List.getElem?_map, found, Option.map_some, ref] at flag
  obtain ⟨v, pos, kind⟩ := Option.map_eq_some_iff.mp flag
  have slot := slots i v pos kind
  by_cases eq : u = v
  · exact eq.symm ▸ slot
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? found)
  exact distinct ⟨_, members e he ref, ref, v, List.mem_of_getElem? slot, kind, eq⟩ i _ found ref

/-- Resolve the operand at the same index as its checked parameter.
Only the event's explicit actuals omit an update's leading value. -/
theorem host_reference_at {σ : RelSetting} {params : List (RootEntry σ)}
    (d : RowDone C P Ty) {dest : Place} {writes : List Place} (call : HostPlaces.HostCall d dest writes)
    {fn : HostFn} {args : List Owned} {waits : Bool} {next : P}
    (ctl : d.ctl = .host fn args waits dest writes next)
    (order : ∀ last hs, d.node.evs.getLast? = some last →
      hostPassed d.context (d.R.val d.m d.f) d.store d.f.act last args = some hs → HostReferencesAt params hs)
    {k : Nat} {x : String} {t : Ty} {u : Held}
    (param : call.cb.params[k]? = some (x, t, .ref))
    (at_ : (params.map (·.held))[k]? = some u) (ref : u.targets.isSome = true) :
    ∃ i p, k = i + callOffset call.e ∧ (callActuals call.e)[i]? = some (.ref p) ∧
      TypedArgument d.context t p ∧ SelectedArgument d.context (d.R.val d.m d.f) d.store d.f.act
        (stateBeforeLast d.context d.input d.node.evs) p u ∧
      (u.base.isNone || (d.context.tc.rangeElem? t).isSome) = true := by
  have held := order call.e call.hs call.last (call.passed fn args waits next ctl) k u at_ ref
  have value : (((call.hs.map fun h => (("" : String), h)).take call.cb.params.length).map Prod.snd)[k]? = some u := by
    rw [List.take_of_length_le (by rw [List.length_map, call.length]; exact Nat.le_refl _), List.map_map]
    exact (congrArg (·[k]?) (List.map_id call.hs)).trans held
  exact call.check.atIndex param value fun _ => ref

/-- An empty binding spares the reference. If the row emptied a field
or slot for an update, that destination also lies off its targets. -/
theorem host_spares_and_off (d : RowDone C P Ty) {dest : Place} {writes : List Place}
    (h : HostPlaces.HostCall d dest writes) {u : Held} (passed : u ∈ h.hs) :
    (∀ y, d.store.root? (.binding d.f.act y) = none → u.endedBy (.consume (Place.binding d.f.act y)) = false) ∧
    ∀ p ∈ heldPlaces u, d.store.get? dest = none → dest.overlaps p = false := by
  obtain ⟨e, f, ws, cb, hs, last, callee, body, _, check, length, ⟨_, _, _, _, ctl⟩, _, _, _, _, kind, _⟩ := h
  have passed : u ∈ hs := passed
  cases isRef : u.targets with
  | none =>
    cases u with
    | owned => exact ⟨fun _ _ => rfl, fun _ mem => by cases mem⟩
    | ref | range => cases isRef
  | some ts =>
    obtain ⟨k, hk⟩ := List.getElem?_of_mem passed
    have lt : k < cb.params.length := by
      rw [← length]
      exact (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨⟨x, t, mode⟩, param⟩ : ∃ z, cb.params[k]? = some z := ⟨_, List.getElem?_eq_getElem lt⟩
    have value : (((hs.map fun h => (("" : String), h)).take cb.params.length).map Prod.snd)[k]? = some u := by
      rw [List.take_of_length_le (by rw [List.length_map, length]; exact Nat.le_refl _), List.map_map]
      exact (congrArg (·[k]?) (List.map_id hs)).trans hk
    cases mode with
    | own =>
      obtain ⟨_, eq, _⟩ := check.atIndex param value fun no => by cases no
      rw [eq] at isRef
      cases isRef
    | ref =>
      obtain ⟨i, a, eq, actual, typed, arg, _⟩ := check.atIndex param value fun _ => by rw [isRef]; rfl
      subst eq
      constructor
      · intro y none_
        obtain ⟨_, before, prior, _, cut, good, _⟩ := d.sharedBeforeLast last
        have selectors : selectorRootsLive d.store u = true :=
          check.argumentKeysLive (d := d) last callee body cut (fun g hg hv => by
            obtain ⟨w, sel, _, _, live⟩ := (rowBoundarySelected C P Ty d _ _ _ cut).2 g hg hv
            exact ⟨w, sel, live⟩) good actual typed arg
        refine unrooted_spares (fun q within root => ?_) selectors none_
        refine argument_present d last callee check actual typed arg within root (fun _ _ _ _ is => ?_) none_
        have alone : d.ctl.pendingDest = [dest] := by
          rw [ctl]
          rfl
        refine ⟨dest, alone, fun gone => ?_⟩
        rcases kind with ⟨_, _, same, _⟩ | ⟨p', eargs, old, same, selected, matched, _⟩
        · cases same.symm.trans is
        · subst same
          have clear := CallWrites.argument_target_apart d last body check param actual typed arg isRef alone selected
            matched gone
          rcases within with mem | ⟨b, hb, rfl⟩
          · rw [isRef] at mem
            exact (Bool.or_eq_false_iff.mp (clear.1 q mem)).1
          · exact clear.2 b hb

      · intro p mem empty
        have within : p ∈ u.targets.getD [] := by cases u <;> exact mem
        rcases kind with ⟨_, y, same, rfl⟩ | ⟨place, actuals, old, same, selected, matched, _⟩
        · apply ov_overlaps_of_root
          intro root
          exact argument_present d last callee check actual typed arg (q := p) (y := y)
            (.inl within) root.symm (fun _ _ _ _ is => by cases same.symm.trans is) empty
        · subst same
          have alone : d.ctl.pendingDest = [dest] := by rw [ctl]; rfl
          rw [isRef] at within
          exact (CallWrites.argument_target_apart d last body check param actual typed arg isRef alone selected
            matched empty).1 p within

/-- A binding of the caller that is empty in the store the row of a host call
leaves ends, consumed, no reference the call passes. -/
theorem host_spares (d : RowDone C P Ty) {dest : Place} {writes : List Place}
    (h : HostPlaces.HostCall d dest writes) {u : Held} (passed : u ∈ h.hs) {y : String}
    (none_ : d.store.root? (.binding d.f.act y) = none) :
    u.endedBy (.consume (Place.binding d.f.act y)) = false :=
  (host_spares_and_off d h passed).1 y none_

#print axioms host_spares

end Kernel.DescribeProof
