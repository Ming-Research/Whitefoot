import Whitefoot.DescribeProof.PassedBase
import Whitefoot.OwnProofs.EntryKeySets
import Whitefoot.OwnProofs.HostPlaces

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

namespace Kernel.DescribeProof

open CallAccess (callActuals)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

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
