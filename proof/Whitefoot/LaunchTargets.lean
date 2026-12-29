import Whitefoot.LaunchFrames
import Whitefoot.MemberSteps
import Whitefoot.OwnProofs.TargetIdentities

/-! # Saved selections in the names of a launching frame [REF-1] -/

namespace Kernel.LaunchTarget

/-- The order used by the site's numbered offsets agrees with the
path-based names of the header. A field consumes no number, a range two. -/
theorem headerNumbers {T : Type} {w old : Valuation} {j : Nat} {g : String} {r : SRoot}
    {pre : List StepTag} {ss : List (StepR T)} (agree : Joins.HeaderAgree w old j g r pre ss) :
    ((headerSteps j g r pre ss).flatMap StepR.syms).map w = (ss.flatMap StepR.syms).map old := by
  induction ss generalizing pre with
  | nil => rfl
  | cons s ss ih =>
    rw [Joins.HeaderAgree] at agree
    rw [headerSteps, List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append, ih agree.2]
    have one := agree.1
    have pair {a b x y : Nat} (ha : a = x) (hb : b = y) : [a, b] = [x, y] := by rw [ha, hb]
    apply congrArg (· ++ (ss.flatMap StepR.syms).map old)
    cases s <;> first
      | rfl
      | exact congrArg (fun n => [n]) (one 0 _ rfl)
      | exact pair (one 0 _ rfl) (one 1 _ rfl)

/-- Only the offsets of the retained prefix come from the header.
The incoming numbers are evidence about the chosen path before renewal. -/
theorem headerOffset {T : Type} {L : Ledger} {act : ActId} {loop : SPos} {g : String}
    {e : LastBound} {r : SRoot} {j i : Nat} {ss : List (StepR T)} {w old : Valuation} {sym : Sym}
    (entry : L.headers act (targetName loop g) = some e)
    (root : e.target.place.map (·.place.root) = some r)
    (numbers : ((ss.flatMap StepR.syms).map old).map some <+: e.values)
    (agree : Joins.HeaderAgree w old j g r [] ss)
    (pos : ((headerSteps j g r [] ss).flatMap StepR.syms)[i]? = some sym) :
    launchOffset L act (.header loop g r i) = some (w sym) := by
  rw [← headerNumbers agree] at numbers
  obtain ⟨tail, eq⟩ := numbers
  have lt := (List.getElem?_eq_some_iff.mp pos).1
  simp only [launchOffset, entry, Option.bind_some, root, ite_true, ← eq]
  rw [List.getElem?_append_left (by simpa only [List.length_map] using lt),
    List.getElem?_map, List.getElem?_map, pos]
  rfl

/-- The length of the retained path counts steps, not selector values. -/
theorem retainedOffset {T : Type} {L : Ledger} {act : ActId} {loop : SPos} {g : String}
    {e : LastBound} {p : RPlace T} {j i n : Nat} {w old : Valuation} {sym : Sym}
    (entry : L.headers act (targetName loop g) = some e)
    (root : e.target.place.map (·.place.root) = some p.root)
    (numbers : ((p.steps.flatMap StepR.syms).map old).map some <+: e.values)
    (agree : Joins.HeaderAgree w old j g p.root [] p.steps)
    (pos : (((p.atHeader j g).take n).steps.flatMap StepR.syms)[i]? = some sym) :
    launchOffset L act (.header loop g p.root i) = some (w sym) := by
  rw [Joins.take_atHeader] at pos
  refine headerOffset entry root ?_ (Joins.HeaderAgree.take [] p.steps n agree) pos
  apply List.IsPrefix.trans _ numbers
  refine ⟨(((p.steps.drop n).flatMap StepR.syms).map old).map some, ?_⟩
  rw [← List.map_append, ← List.map_append, ← List.flatMap_append, List.take_append_drop]

/-- Keep the witness of selection and typing when attaching the numbers.
In particular, a different alternative at the same root cannot supply the
position of a selector. -/
theorem retained {T : Type} [DecidableEq T] {L : Ledger} {act : ActId} {loop : SPos}
    {e : LastBound} {j : Nat} {w old : Valuation} {x : Holder T} {l : Loc T}
    {tc : TypeCells T} {s : Store} {ts : List Place} {held : Held} {rt : Root → Option T}
    (entry : L.headers act (targetName loop x.name) = some e)
    (root : e.target.place.map (·.place.root) = some l.known.root)
    (numbers : ((l.known.steps.flatMap StepR.syms).map old).map some <+: e.values)
    (agree : Joins.HeaderAgree w old j x.name l.known.root [] l.known.steps)
    (candidate : ∃ u ∈ x.targets, Joins.Resolved u ∧ u.known.root = l.known.root ∧
      u.known.steps <+: (l.known.atHeader j x.name).steps ∧
      locHolds tc w s act u ts held.base = true ∧ u.knownTyped tc w s rt act = true ∧
      holderSelected tc w s act x = true ∧ holderLocated tc w s rt act x = true) :
    ∃ u ∈ x.targets, Joins.Resolved u ∧ u.known.root = l.known.root ∧
      u.known.steps <+: (l.known.atHeader j x.name).steps ∧
      locHolds tc w s act u ts held.base = true ∧ u.knownTyped tc w s rt act = true ∧
      ∀ i sym, (u.known.steps.flatMap StepR.syms)[i]? = some sym →
        launchOffset L act (.header loop x.name u.known.root i) = some (w sym) := by
  obtain ⟨u, mem, resolved, same, pre, selected, typed, _⟩ := candidate
  refine ⟨u, mem, resolved, same, pre, selected, typed, ?_⟩
  intro i sym atPos
  rw [same]
  apply retainedOffset (p := l.known) (n := u.known.steps.length) entry root numbers agree
  change (((l.known.atHeader j x.name).steps.take u.known.steps.length).flatMap StepR.syms)[i]? = some sym
  rwa [← List.prefix_iff_eq_take.mp pre]

/-- Put a selection saved in machine names into the launching frame's names. -/
def named (g : Root → Root) : Sel → Sel
  | .one p => .one (p.renamed g)
  | .elems b es => .elems ⟨b.toPlace.renamed g, b.keyed⟩ (es.map (·.renamed g))

/-- Reading the actual owner's binding and renaming the selection commutes
with renewal in the renamed store, even when the reference has no elements. -/
theorem arrival (m : Machine SourcePt) (f : Frame SourcePt) (r : String) (k : Nat) (G : TargetMap) :
    ((m.store.root? (.binding (homeIn f.point.inside f.act r) r)).bind Held.sel?).map
      (named (LaunchFrame.rename f)) =
    TargetIdentities.renew k (launchStore m f) f.act G (k, r) := by
  let g := LaunchFrame.rename f
  have key : g (.binding (homeIn f.point.inside f.act r) r) = .binding f.act r := by
    have flip : g (.binding f.act r) = .binding (homeIn f.point.inside f.act r) r := by
      simp [g, LaunchFrame.rename, swapOwner]
    exact (congrArg g flip.symm).trans (LaunchFrame.inverse f _)
  have h := Store.root?_renamed (g := g) (fun _ _ => swapOwner_injective _ _) m.store
    (.binding (homeIn f.point.inside f.act r) r)
  rw [key] at h
  simp only [TargetIdentities.renew, ite_true]
  change _ = ((m.store.renamed g).root? (.binding f.act r)).bind Held.sel?
  rw [h]
  cases m.store.root? (.binding (homeIn f.point.inside f.act r) r) with
  | none => rfl
  | some x => cases x <;> rfl

theorem back (f : Frame SourcePt) (x : Sel) :
    named (LaunchFrame.rename f) (named (LaunchFrame.rename f) x) = x := by
  cases x with
  | one p => exact congrArg Sel.one (LaunchFrame.twice f p)
  | elems b es =>
    cases b
    simp only [named, LaunchFrame.twice, List.map_map, Function.comp_def, List.map_id']

private theorem step {v : Valuation} {before after : Store} {x y : Sel} {a : StepR String}
    (kept : isKept a = true) (shape : x.stepShaped siteCells v after a = true)
    (first : selStep siteCells v before x a = some y) :
    selStep siteCells v after x a = some y := by
  cases x with
  | elems =>
    cases a <;> first | exact first | exact absurd kept (by simp [isKept, isPlain])
  | one p =>
    cases a with
    | field => exact first
    | index | range =>
      cases old : descriptor before p with
      | none => simp [selStep, old] at first
      | some d =>
        cases now : descriptor after p with
        | none => simp [Sel.stepShaped, Sel.lenShaped, now] at shape
        | some d' =>
          rw [selStep, old] at first
          rw [selStep, now]
          exact first
    | _ => exact absurd kept (by simp [isKept, isPlain])

theorem replay {v : Valuation} {before after : Store} {act : ActId} {p : RPlace String}
    (kept : p.steps.all isKept = true)
    (roots : rootSel before act p.root = rootSel after act p.root)
    (shape : shapedAlong siteCells v after act p = true) {x : Sel}
    (first : concretize siteCells v before act p = some x) :
    concretize siteCells v after act p = some x := by
  have walk : ∀ n ≤ p.steps.length, ∀ z,
      concretize siteCells v before act (p.take n) = some z →
      concretize siteCells v after act (p.take n) = some z := by
    intro n
    induction n with
    | zero => simp [concretize, RPlace.take, roots]
    | succ n ih =>
      intro le z endAt
      have lt : n < p.steps.length := le
      have at_ := List.getElem?_eq_getElem lt
      have next (s : Store) : concretize siteCells v s act (p.take (n + 1)) =
          (concretize siteCells v s act (p.take n)).bind fun u => selStep siteCells v s u p.steps[n] := by
        simp only [concretize, RPlace.take, List.take_add_one, at_, Option.toList_some, List.foldl_append]
        rfl
      rw [next] at endAt ⊢
      obtain ⟨u, prev, got⟩ := Option.bind_eq_some_iff.mp endAt
      have there := ih (Nat.le_of_lt lt) u prev
      have ok := List.all_eq_true.mp shape n (List.mem_range.mpr lt)
      rw [at_] at ok
      simp only [there, Option.all_some] at ok
      rw [there, Option.bind_some]
      exact step (List.all_eq_true.mp kept _ (List.getElem_mem lt)) ok got
  have full : p.take p.steps.length = p := by simp [RPlace.take]
  rw [← full] at first ⊢
  exact walk _ (Nat.le_refl _) _ first

theorem reread {L : Ledger} {act : ActId} {loop : SPos} {r : String} {e : LastBound}
    {q : TargetPlace} {v : Valuation} {before after : Store} {base x : Sel}
    (entry : L.headers act (targetName loop r) = some e) (path : e.whole = some q)
    (numbers : offsetValues (q.offsets.map (launchOffset L act)) = some v)
    (kept : q.place.steps.all isKept = true)
    (root : rootSel before act q.place.root = some base)
    (root' : rootSel after act q.place.root = some base)
    (held : (before.root? (.binding act r)).bind Held.sel? = some x)
    (first : concretize siteCells v before act q.place = some x)
    (shape : shapedAlong siteCells v after act q.place = true)
    (k : Nat) (G : TargetMap) :
    headerTarget L after act (targetName loop r) =
      TargetIdentities.renew k before act G (k, r) := by
  have last := replay kept (root.trans root'.symm) shape first
  simp only [headerTarget, entry, Option.bind_some, path, numbers, last,
    TargetIdentities.renew, ite_true, held]

end Kernel.LaunchTarget
