module

public import Whitefoot.DescribeProof.ReferentVersions.WordsKept
public import Whitefoot.DescribeProof.ReferentVersions.ReturnStores

/-! # A measure the row names alone, across a call (#2263)

A region the callee writes can end at a measure, and the row then lists the word that
stores it. Where the row names no value above that word, no write of the activation
covers the window, so the word holds what it held at the function's entry on both
sides of the call (`Physical`). The entry the comparison is asked at has the raw
positions of the region the call wrote, but not always its variants. So the way is
read from the entry the function's own row has for that region, and the store of the
call gives the tags on it (`measure_steps`).
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Writes StateProof.PlacesAgree StateProof.CallWrites DescribeProof
open DescribeProof.FormalsApart

section Routes

variable {T : Type} {tc : TypeCells T} {σ : StateSetting} {ty : σ.Ty} {o : ObservationPath}
  {s now : Store} {p : Place}

/-- No row entry of an observation goes past a measure in it, so one that has as many
steps as an entry with a measure ends at that measure too. -/
theorem CutAt.against {xs ys : List RowStep} (cut : CutAt σ ty o xs) (other : CutAt σ ty o ys)
    (measured : ∃ i, RowStep.measure i ∈ xs) :
    ys.length ≤ xs.length ∧ (ys.length = xs.length → ∃ lead i, ys = lead ++ [RowStep.measure i]) := by
  induction cut generalizing ys with
  | stop =>
    obtain ⟨_, impossible⟩ := measured
    cases impossible
  | @field t f i el o steps atField _ ih =>
    have more : ∃ j, RowStep.measure j ∈ steps := by
      obtain ⟨j, mem⟩ := measured
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq
      · exact ⟨j, mem⟩
    cases other with
    | stop => exact ⟨Nat.zero_le _, fun eq => by simp at eq⟩
    | field again rest =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (atField.symm.trans again))
      obtain ⟨le, full⟩ := ih rest more
      refine ⟨Nat.succ_le_succ le, fun eq => ?_⟩
      obtain ⟨lead, j, rfl⟩ := full (Nat.succ.inj eq)
      exact ⟨_ :: lead, j, rfl⟩
  | @payload t v f tag i el o steps atField _ ih =>
    have more : ∃ j, RowStep.measure j ∈ steps := by
      obtain ⟨j, mem⟩ := measured
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq
      · exact ⟨j, mem⟩
    cases other with
    | stop => exact ⟨Nat.zero_le _, fun eq => by simp at eq⟩
    | payload again rest =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (atField.symm.trans again))
      obtain ⟨le, full⟩ := ih rest more
      refine ⟨Nat.succ_le_succ le, fun eq => ?_⟩
      obtain ⟨lead, j, rfl⟩ := full (Nat.succ.inj eq)
      exact ⟨_ :: lead, j, rfl⟩
  | measure =>
    cases other with
    | stop => exact ⟨Nat.zero_le _, fun eq => by simp at eq⟩
    | measure => exact ⟨Nat.le_refl _, fun _ => ⟨[], _, rfl⟩⟩

private theorem before_group {xs rest : ObservationPath} {g : SRowSelection}
    (clean : ∀ m, ObservationStep.measure m ∉ xs) :
    ∀ {ty : σ.Ty} {steps : List RowStep}, CutAt σ ty (xs ++ [.group g] ++ rest) steps →
      ∀ i, RowStep.measure i ∉ steps := by
  induction xs with
  | nil =>
    intro ty steps cut i mem
    change CutAt σ ty (.group g :: rest) steps at cut
    cases cut
    cases mem
  | cons x xs ih =>
    intro ty steps cut i mem
    have more : ∀ m, ObservationStep.measure m ∉ xs := fun m h => clean m (List.mem_cons_of_mem _ h)
    change CutAt σ ty (x :: (xs ++ [.group g] ++ rest)) steps at cut
    cases cut with
    | stop => cases mem
    | field _ tail =>
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq
      · exact ih more tail i mem
    | payload _ tail =>
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq
      · exact ih more tail i mem
    | measure => exact clean _ List.mem_cons_self

/-- A region whose entry ends at a measure is not widened for a body. -/
theorem CutAt.reached_same {region : RowRegion} {eval : Term → Option Int} {steps : List RowStep}
    (cut : CutAt σ ty (region.reached.region eval) steps) (measured : ∃ i, RowStep.measure i ∈ steps) :
    region.reached = region := by
  obtain ⟨i, mem⟩ := measured
  cases sel : region.selection with
  | window part =>
    exfalso
    have eq : region.reached = { region with selection := .window (reachedPart part) } := by
      unfold RowRegion.reached
      rw [sel]
    rw [eq] at cut
    have path : ∃ xs rest g, (∀ m, ObservationStep.measure m ∉ xs) ∧
        ({ region with selection := .window (reachedPart part) } : RowRegion).region eval =
          xs ++ [ObservationStep.group g] ++ rest := by
      refine ⟨_, _, _, ?_, rfl⟩
      intro m listed
      obtain ⟨step, _, same⟩ := List.mem_map.mp listed
      cases step with
      | field => simp at same
      | payload => simp at same
      | index x => cases found : eval (.name x) <;> simp [found] at same
    obtain ⟨xs, rest, g, clean, path⟩ := path
    rw [path] at cut
    exact before_group clean cut i mem
  | _ =>
    unfold RowRegion.reached
    rw [sel]

private theorem word_beside {idx : String → Option Int} {m : String} {i : Nat} {base : Path} {w : Option Owned}
    {part : ObservedPart} (word : ∀ a path, σ.measurePath ty a m = some path → path = [i])
    (beside : RegionReads.WordsBesideSlots σ ty)
    (mem : part ∈ observePath σ idx (.measure m :: o) base ty w false) (terminal : part.support = false) :
    i ≠ Layout.slots := by
  cases w with
  | none =>
    rw [step_measure] at mem
    simp only [layoutWords, List.nil_append, List.mem_singleton] at mem
    subst part
    cases terminal
  | some a =>
    rw [observe_measure, List.mem_append, List.mem_singleton] at mem
    rcases mem with dep | eq
    · exact absurd (layoutWords_marks _ _ _ _ part dep).2 (by simp [terminal])
    subst part
    cases found : σ.measurePath ty a m with
    | none => simp [found] at terminal
    | some path =>
      have same := word a path found
      subst path
      obtain ⟨j, rest, eq, ne, _⟩ := beside a (.measure m) [i] (List.mem_append_left _ (by
        show [i] ∈ (σ.measurePath ty a m).toList
        rw [found]
        exact List.mem_singleton_self _))
      cases eq
      exact ne

/-- The tags met by an observation that ends at a measure are those of its entry. -/
theorem measure_steps {idx key : String → Option Int} {val : Valuation} {part : ObservedPart} {base : Path}
    {lead : List RowStep} {i : Nat}
    (seen : RegionReads.Seen σ tc (RegionReads.Shaped tc) key val ty o
      ((lead ++ [RowStep.measure i]).map (RowStep.toStepR (Ty := T))))
    (mem : part ∈ observePath σ idx o base ty (ownedAt now p) false)
    (terminal : part.support = false) : ActiveSteps now p lead ∧ i ≠ Layout.slots := by
  induction lead generalizing ty o base p with
  | nil =>
    change RegionReads.Seen _ _ _ _ _ _ _ [.measure i] at seen
    cases seen with
    | measure word beside => exact ⟨.stop, word_beside word beside mem terminal⟩
  | cons step lead ih =>
    cases step with
    | measure j =>
      change RegionReads.Seen _ _ _ _ _ _ _
        (.measure j :: (lead ++ [RowStep.measure i]).map (RowStep.toStepR (Ty := T))) at seen
      generalize ht : (lead ++ [RowStep.measure i]).map (RowStep.toStepR (Ty := T)) = ts at seen
      cases seen
      simp at ht
    | field j =>
      change RegionReads.Seen _ _ _ _ _ _ _
        (.field j :: (lead ++ [RowStep.measure i]).map (RowStep.toStepR (Ty := T))) at seen
      cases seen with
      | field atField tail =>
        rw [step_field idx _ _ _ _ _ _ _ _ atField] at mem
        split at mem
        · rename_i present
          obtain ⟨active, beside⟩ := ih (p := p.below [j]) (base := base ++ [j]) tail (by
            rw [show ownedAt now (p.below [j]) = _ from ownedAt_suffix now p [j]]
            exact mem)
          exact ⟨.field present active, beside⟩
        · rw [List.mem_singleton] at mem
          subst part
          cases terminal
    | payload tag j =>
      change RegionReads.Seen _ _ _ _ _ _ _
        (.payload tag j :: (lead ++ [RowStep.measure i]).map (RowStep.toStepR (Ty := T))) at seen
      cases seen with
      | payload variants index atField tail =>
        rw [step_payload, List.mem_cons] at mem
        rcases mem with eq | mem
        · subst part
          cases terminal
        simp only [variants, atField, index] at mem
        split at mem
        · rename_i shown
          obtain ⟨active, beside⟩ := ih (p := p.below [j]) (base := base ++ [j]) tail (by
            rw [show ownedAt now (p.below [j]) = _ from ownedAt_suffix now p [j]]
            exact mem)
          exact ⟨.payload (beq_iff_eq.mp (Bool.and_eq_true_iff.mp shown).2).symm active, beside⟩
        · cases mem

/-- Equal shapes on the way carry the steps to another store. -/
theorem ActiveSteps.moved {steps : List RowStep} (active : ActiveSteps now p steps)
    (same : ∀ q : Place, p.covers q = true → q.covers (p.below (steps.map RowStep.part)) = true →
      (ownedAt now q).map Owned.shape = (ownedAt s q).map Owned.shape) : ActiveSteps s p steps := by
  induction active with
  | stop => exact .stop
  | @field p i tail present _ ih =>
    have here := same p (ov_covers_refl p) (ov_covers_below p _)
    refine .field ?_ (ih fun q over under => same q (ov_covers_trans (ov_covers_below p _) over) ?_)
    · obtain ⟨x, eq⟩ := Option.isSome_iff_exists.mp present
      rw [eq] at here
      obtain ⟨v, held, _⟩ := Option.map_eq_some_iff.mp here.symm
      simp [held]
    · simp only [List.map_cons, RowStep.part]
      rw [← List.singleton_append, ← below_twice]
      exact under
  | @payload p tag i tail present _ ih =>
    have here := same p (ov_covers_refl p) (ov_covers_below p _)
    refine .payload ?_ (ih fun q over under => same q (ov_covers_trans (ov_covers_below p _) over) ?_)
    · obtain ⟨x, eq, hx⟩ := Option.bind_eq_some_iff.mp present
      rw [eq] at here
      obtain ⟨v, held, parts⟩ := Option.map_eq_some_iff.mp here.symm
      rw [held]
      exact (shape_parts parts).1.trans hx
    · simp only [List.map_cons, RowStep.part]
      rw [← List.singleton_append, ← below_twice]
      exact under

end Routes

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {g : SourceFn} {body : Body R.BodyTy} {id : ActId} {p : SPt}
  {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)} {v : SValuation}

/-- **A measure the row names alone holds the same after a call as before it.** Both
sides hold the entry's word. -/
theorem RowStart.measures_kept (h : StaticPremises w permits src env start received) (row : FnRow R w src g body)
    (hg : g ∈ (R.source src).fns) {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) (name : p.fn = g.name)
    (S : RowStart (knownOf R src g) body id (st.applyAll pre) a) (types : EntryTypes (R.cells src) a.entry body id)
    {info : CallInfo (R.setting src)} (call : info.formedIn (st.applyAll pre) = true)
    (cover : CoversUnder (R.setting src) (st.applyAll pre) a v) (entry : b.entry = a.entry)
    (before : Physical R src g body id a) (after : Physical R src g body id b) :
    MeasuresKeptAtReturn body.row (st.applyAll pre) info v a b.store := by
  intro r d z keys formal cap e mem _ _ measured written isolated y _ below
  obtain ⟨old, ty, root, type, region, inRow, part, cut, observed, terminal⟩ := written
  have rooted := StateProof.mem_of_lookup _ root
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 (r, old) rooted
  dsimp only at agree
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨c, ty', F⟩ := Iterations.formalParts_of h.laws agree
  obtain rfl := Option.some.inj (cap.symm.trans (formal_frame cover (call_rooted call) rooted formal F).1)
  obtain rfl := Option.some.inj (type.symm.trans F.verTy)
  have mode : d.mode = none := by
    have range := capture_mode F.held
    cases eq : d.mode with
    | none => rfl
    | some => rw [eq] at range; cases range
  obtain ⟨t, param, f, hf, cat, named, _, reached, route⟩ :=
    row.written_routes h hg listed name formal root type inRow F.held (frozenIndex (st.applyAll pre) a.entry (a.inputs d) d)
  obtain ⟨seen, ts, typed, suffix, rfl⟩ := route mode
  have reached : CutAt (R.setting src) ty
    (region.reached.region (frozenIndex (st.applyAll pre) a.entry (a.inputs d) d)) f.path.steps := reached
  obtain ⟨short, full⟩ := cut.against reached measured
  have pre : f.path.below <+: e.path.below :=
    List.prefix_of_prefix_length_le (reached.under observed terminal) (cut.under observed terminal) (by
      simpa [RowPath.below] using short)
  have same := isolated f hf cat named pre
  obtain ⟨lead, i, steps⟩ := full (by simpa [RowPath.below] using congrArg List.length same)
  rw [cut.reached_same measured] at observed
  rw [steps] at seen typed
  obtain ⟨active, beside⟩ := measure_steps seen observed terminal
  have word : f.path.below = lead.map RowStep.part ++ [i] := by
    simp [RowPath.below, steps, RowStep.part]
  have known := S.formal formal
  have saved : a.entry.root? (.binding id (entryName d.parameter)) = some (.ref z keys) := (S.saved r d known).trans cap
  have safe : ParentSafe a.entry id body (z.below (lead.map RowStep.part)) := by
    rintro x hx writes u ⟨q, selected, over⟩
    refine isolated_parent (e := f) (z := z) (keys := keys) (j := i) S.apart (by rw [named]; exact saved) hf ?_ ?_
      ⟨q, WriteSource.entry_place hx writes selected, over⟩
    · rw [word, below_twice]
    · intro x hx writes name' pre
      exact (isolated x hx writes (name'.trans named) (by rw [← same]; exact pre)).trans same.symm
  have fixed : ∀ x, z.root ≠ .constant x := by
    have write : z.below f.path.below ∈ writeEntryPlaces a.entry body id := by
      apply WriteSource.entry_place hf cat
      rw [named, saved, heldRowPlaces_ref]
      exact List.mem_cons_self
    exact types.mutableRoot (z.below f.path.below) write
  obtain ⟨parents, words⟩ := before r d known z keys saved _ (ov_covers_below z _) safe
  have atEntry : ActiveSteps a.entry z lead :=
    active.moved fun q over under => shape_of_node_map (parents r d known z keys saved q over under)
  rw [List.map_append, List.append_assoc] at typed
  have site : SupportSite (R.cells src) a.entry id body z (z.below (lead.map RowStep.part)) i :=
    ⟨d.parameter, t, ⟨keys, saved⟩, param, ⟨f, hf, named, cat⟩, fixed, ov_covers_below z _,
      fun _ addr fit => atEntry.window typed addr fit, safe, beside⟩
  have one := words i site
  have two : ownedAt b.store ((z.below (lead.map RowStep.part)).below [i]) =
      ownedAt a.entry ((z.below (lead.map RowStep.part)).below [i]) := by
    unfold Physical at after
    rw [entry] at after
    exact (after r d known z keys saved _ (ov_covers_below z _) safe).2 i site
  rw [← same, word, ← below_twice] at below
  obtain ⟨tail, rfl⟩ := covers_split below
  rw [ownedAt_suffix a.store _ tail, ownedAt_suffix b.store _ tail, one, two]

end Kernel.ReferentVersions
