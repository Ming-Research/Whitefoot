import Fixtures.NestedBirth

namespace NestedSelection
open Kernel Kernel.ReferenceSelection

#guard (formation code (machine 2) (machine 3) (turn 2) (ledger 2) parent r).isNone

def nestedFrame (m : M) : Option (Frame SourcePt) := do
  let st ← m.strand? [0]
  match st.pending, st.mode, st.frames with
  | [], .run, f :: _ =>
    match execRow st.reach (Code.rowAt subject f.point f.act) m.store [] with
    | .ok _ _ (.overlap ..) => some f
    | _ => none
  | _, _, _ => none

theorem siteOf {m : M} {f : Frame SourcePt} (found : nestedFrame m = some f) :
    ∃ st members cells next, AtSite subject m st f members cells next := by
  unfold nestedFrame at found
  obtain ⟨st, lookup, rest⟩ := Option.bind_eq_some_iff.mp found
  have id : st.id = [0] := by
    unfold Machine.strand? at lookup
    simpa using List.find?_some lookup
  split at rest
  · rename_i g gs pending mode frames
    split at rest
    · rename_i store events members cells next ran
      cases rest
      exact ⟨st, members, cells, next, by rw [id]; exact lookup, pending, mode, ⟨gs, frames⟩,
        store, events, ran⟩
    · cases rest
  · cases rest

def here (f : Frame SourcePt) := (ledger 6).atLaunch code.base.params source f

def actual (f : Frame SourcePt) : Option TargetPlace := do
  let w ← flowOf code.base.params source f.point
  ((here f).now w.reads f.act r).target.place

def observed (f : Frame SourcePt) : Bool :=
  f.act == child && owner f a == parent && owner f r == child && code.siteAt f.point == some inner &&
    refValid (machine 6).trace (.binding child r) &&
    (machine 6).members.any (fun x => x.1 == [0] && x.2.taken) &&
    (code.outerReferences inner).any fun x => x.1 == r && x.2.any fun q => q.any fun q =>
      actual f == some q.toTargetPlace && capture (here f) f.act q.toTargetPlace == some path

private theorem some_of_any {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) :
    ∃ x, o = some x ∧ p x = true := by
  cases o with
  | none => cases h
  | some x => exact ⟨_, rfl, h⟩

def launchHomes (i : Nat) (f : Frame SourcePt) : Homes :=
  homesOf code.base.source ((ledger i).atLaunch code.base.params code.base.source f) f

theorem arrive {i : Nat} {f : Frame SourcePt} (old : PrefixAt i)
    (ok : (stepAt subject env (machine i) (turn i)).isSome = true)
    (before : matchesAt i child = true)
    (quiet : rebound (machine i) (machine (i+1)) (.binding child r) = false)
    (read : (machine (i+1)).store.root? (.binding child r) = (machine i).store.root? (.binding child r))
    (kept : descriptor (machine (i+1)).store base = descriptor (machine i).store base)
    (same : owner (focus i) a = parent) (array : owner f a = parent)
    (decoded : Name.request ⟨f, r, true, [base]⟩ code (ledger (i+1)) =
      some ⟨.binding child r, launchHomes (i+1) f, path, [base]⟩) :
    Checked subject env (machine (i+1)) (ledger (i+1))
      (needsOf code (single f true) (machine (i+1)) (ledger (i+1))) := by
  refine old.step (runs ok) (single f true) ?_
  intro nm eqn
  change nm = (⟨f, r, true, [base]⟩ : Kernel.ReferenceSelection.Name) at eqn
  subst nm
  constructor
  · exact ⟨_, decoded, .kept (req i child) (launchHomes (i+1) f) (prior before) quiet read (same.trans array.symm)⟩
  · intro p hp
    change p ∈ [base] at hp
    rw [List.mem_singleton.mp hp]
    exact .kept (word i) kept

/-- An explicit, nonempty launch selection. The activation that holds the
array is the parent, while the read of r uses the member's private copy. -/
theorem nested :
    ∃ f qs q h, Followed subject env (machine 6) (ledger 6) ∧
      LaunchingAt subject env (machine 6) f ∧ code.siteAt f.point = some inner ∧
      f.act = child ∧ owner f a = parent ∧ owner f r = child ∧
      (∃ k, ([0], k) ∈ (machine 6).members ∧ k.taken = true) ∧
      refValid (machine 6).trace (.binding child r) = true ∧
      (r, qs) ∈ code.outerReferences inner ∧ some q ∈ qs ∧ actual f = some q.toTargetPlace ∧
      Selected (here f) (storeAt code (ledger 6) (machine 6) f) f.act r q h
        [(Place.binding child a).below (Layout.slotPath 1)] := by
  have checked : (nestedFrame (machine 6)).any observed = true := by decide +kernel
  obtain ⟨f, found, data⟩ := some_of_any checked
  simp only [observed, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at data
  obtain ⟨⟨⟨⟨⟨⟨act, array⟩, holder⟩, site⟩, valid⟩, ⟨⟨s, k⟩, member, id, taken⟩⟩, ⟨⟨name, qs⟩, mem, eq, choice⟩⟩ := data
  change s = [0] at id
  change name = r at eq
  subst s name
  obtain ⟨candidate, listed, ok⟩ := choice
  obtain ⟨q, rfl, both⟩ := some_of_any ok
  simp only [Bool.and_eq_true, beq_iff_eq] at both
  have record := both.1
  unfold actual at record
  obtain ⟨w, flow, target⟩ := Option.bind_eq_some_iff.mp record
  let watch := single f true
  have seen : watch (machine 6) (ledger 6) ⟨f, r, true, [base]⟩ := rfl
  have decoded : Name.request ⟨f, r, true, [base]⟩ code (ledger 6) =
      some ⟨.binding child r, launchHomes 6 f, path, [base]⟩ := by
    change flowOf code.base.params code.base.source f.point = some w at flow
    change (((ledger 6).atLaunch code.base.params code.base.source f).now w.reads f.act r).target.place =
      some q.toTargetPlace at target
    have got := both.2
    change capture ((ledger 6).atLaunch code.base.params code.base.source f) f.act q.toTargetPlace =
      some path at got
    simp only [Name.request, Name.path, Name.view, flow, Option.bind_eq_bind, Option.bind_some,
      ↓reduceIte, target, got, Option.map_some, Name.atPath, holder]
    all_goals rfl
  have there := arrive (i := 5) inMember (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) array decoded
  obtain ⟨history, available, _⟩ := there.facts
  have launch : LaunchingAt subject env (machine 6) f :=
    ⟨history.reached, by unfold Race; decide +kernel, siteOf found⟩
  have renamed : names f (.binding parent a) = .binding child a := by
    have sw : names f (.binding child a) = .binding parent a := by
      rw [← act, ← array]
      simp [names, swapOwner, owner]
    rw [← sw]
    exact swapOwner_twice _ _ _
  have name : openingKey f.act (.binding f.act r) = false := by
    rw [act]
    decide +kernel
  have ordinary : Ordinary f [base] := by
    intro p hp
    rw [List.mem_singleton.mp hp]
    change openingKey f.act (names f (.binding parent a)) = false
    rw [renamed, act]
    decide +kernel
  have use := required_of_request seen decoded flow target name ordinary
  obtain ⟨h, ps, selected⟩ := available.select (q := q) use
  have stored : (machine 6).store.root? (.binding child r) = some (.ref slot) := by decide +kernel
  rw [← holder] at stored
  have hEq := Option.some.inj (selected.binding.symm.trans (siteLookup (f := f) name stored))
  subst h
  have slots := selected.targets
  simp [Held.renamed, Held.targets, Place.renamed, slot, base, Place.binding, Place.below] at slots
  refine ⟨f, qs, q, (Held.ref slot).renamed (names f), history, launch, site, act, array, holder, ⟨k, member, taken⟩, valid,
    mem, listed, both.1, ?_⟩
  rw [← slots] at selected
  unfold parent at renamed
  rw [renamed] at selected
  exact selected

#print axioms nested

end NestedSelection
