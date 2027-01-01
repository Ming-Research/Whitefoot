module

public import Whitefoot.DescribeProof.ReferentVersions.WindowOperands
public import Whitefoot.DescribeProof.Returns.ObservationRestored

/-!
# Agreement at the returned observation

Use the auxiliary path only as an index into the comparison. It does
not add an entry to the caller's effect row. The typed window is needed
only when another parameter can write across that path.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns.ObservationCall

open StateProof StateProof.CallWrites StateProof.PlacesAgree ReferentVersions RootsMade

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)} (b : ObservationCall R src m prior)

theorem shown_of_targets (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (frames : FramesAgree) (reach : ParametersReachStorage)
    (targets : ∀ g ∈ (R.source src).fns, (SPt.of b.g.point).fn = g.name → ∀ body, FnRow R w src g body →
      EarlierTargets R src g body)
    {v : SValuation} (given : b.args v) (cover : CoversUnder (R.setting src) b.state b.a1 v)
    {a2 : ArrivalAt (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)}
    {atEnd : Machine SourcePt}
    (taken : TakenAfter R src (m :: prior) b.s b.made b.earlier b.g b.store b.events b.control
      (callPlaces (R.setting src) b.state b.info v b.a1.store) b.a1 a2 params atEnd) :
    PartialObservations b.state v b.a1 a2 (callPlaces (R.setting src) b.state b.info v b.a1.store) := by
  refine b.partial_of_support h covered free so frames reach given cover ?_ ?_
  · intro g hg name body row u hu raw
    have past := traced_auxiliary h covered free (soFar_before so b.row.before) row hg (targets g hg name body row)
      b.at_.traced (List.suffix_refl _) name _ b.at_.state u hu raw
    exact auxiliary_standard past.2
  rintro g hg name body row S selected r ver mem d formal ⟨z, listed⟩ p base ks ty parts o e
    ⟨member, param, t, decl, _, typed⟩ part support _ _ _ pre i j rest path partPath slot len _
  obtain ⟨types, physical, history⟩ := b.auxiliary_at_arguments h covered free so hg name row
    (targets g hg name body row) given cover
  obtain ⟨one, rooted⟩ := b.observation_roots h
  obtain ⟨writer, hw, cat, named, _⟩ :=
    b.observation_writer h covered free so frames reach given cover (g := g) S selected listed formal
  obtain ⟨ver', _, held, root, _, captured, agree⟩ := history r d formal
  have same := Option.some.inj (root.symm.trans (one.listed_ver mem))
  have eq := Option.some.inj (captured.symm.trans parts.capture)
  subst ver' held
  let aux : RowEntry := ⟨.reads, ⟨d.parameter, (pre ++ [j]).map RowStep.field⟩⟩
  have auxPath : aux.path.below = pre ++ [j] := by
    simp [aux, RowPath.below, List.map_map, Function.comp_def, RowStep.part]
  have use : auxiliaryCuts (R.cells src) body b.g.readAct b.a1.entry (.ref base ks) aux := by
    let c := base.below pre
    by_cases foreign : ∃ f ∈ body.row, f.cat = .writes ∧ d.parameter ≠ f.path.param ∧
        ∃ y, UnderEntry b.a1.entry b.g.readAct f y ∧ y.overlaps (c.below [j]) = true
    case neg =>
      refine .inr (.inl ?_)
      intro q u atCut f hf writes ne y under
      obtain ⟨rfl, rfl⟩ := atCut
      rw [auxPath, ← below_twice]
      exact Bool.eq_false_iff.mpr fun hit => foreign ⟨f, hf, writes, ne, y, under, hit⟩
    obtain ⟨f, hf, _, ne, y, under, hit⟩ := foreign
    have saved := (S.saved _ _ (S.formal formal)).trans (formal_frame cover rooted mem formal parts).1
    have measured : UnderEntry b.a1.entry b.g.readAct e (c.below [i]) := by
      have cut : CutPath e (.ref base ks) (pre ++ [i]) (c.below [i]) :=
        ⟨path.symm, below_twice base pre [i]⟩
      exact cut.under (by rw [param]; exact saved)
    have different : e.path.param ≠ f.path.param := by rw [param]; exact ne
    have safe : ParentSafe b.a1.entry b.g.readAct body c := fun _ he writes _ below =>
      parent_spared S.apart member measured hf different under hit he writes below
    have below := ov_covers_below base pre
    have parents := (physical r d (S.formal formal) base ks saved c below safe).1
    obtain ⟨q, _, _, loc, _⟩ := listed_takes h.laws one rooted cover mem formal parts listed
    have sameRoot : z.root = base.root := by
      have place : base.below q = z := Option.some.inj loc
      rw [← place]
      rfl
    have atEnd := b.restored_parents h covered free so frames reach taken given cover (g := g)
      S selected formal listed sameRoot below safe parents
    have fixed : ∀ x, base.root ≠ .constant x := by
      have write : base.below writer.path.below ∈ writeEntryPlaces b.a1.entry body b.g.readAct := by
        apply WriteSource.entry_place hw cat
        rw [named, saved, heldRowPlaces_ref]
        exact List.mem_cons_self
      exact types.mutableRoot (base.below writer.path.below) write
    refine .inr (.inr ⟨base, ks, pre, j, rfl, auxPath, ⟨⟨d.parameter, t, ⟨ks, saved⟩, decl,
      ⟨writer, hw, named, cat⟩, fixed, below, ?_, safe, slot⟩⟩⟩)
    refine support_address (R := R) (src := src) (e := e) typed support path ?_
    intro u before
    unfold shapeAt
    rw [← ownedAt_suffix]
    exact shape_of_node_map (atEnd r d (S.formal formal) base ks saved _ (ov_covers_below base u)
      (ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj _).mpr before⟩))
  obtain ⟨value, shapes⟩ := agree ⟨writer, hw, cat, named⟩ aux use rfl
  have cut : CutPath aux (.ref base ks) aux.path.below (base.below aux.path.below) := ⟨rfl, rfl⟩
  rw [← auxPath]
  have same := value.below cut (List.prefix_refl _)
  refine ⟨⟨same, value.shapes cut (fun q pre ne => shape_of_nodes (shapes base ks rfl q pre ne))
    (List.prefix_refl _)⟩, unmapped_below (cut := aux.path.below) same ?_ ?_⟩
  · exact fun q pre ne => ordinary_of_nodes (shapes base ks rfl q pre ne)
  · rw [auxPath, partPath]
    exact ⟨rest, by simp⟩

theorem observations (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (frames : FramesAgree) (reach : ParametersReachStorage)
    {v : SValuation} (given : b.args v) (cover : CoversUnder (R.setting src) b.state b.a1 v)
    {a2 : ArrivalAt (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)}
    {atEnd : Machine SourcePt}
    (taken : TakenAfter R src (m :: prior) b.s b.made b.earlier b.g b.store b.events b.control
      (callPlaces (R.setting src) b.state b.info v b.a1.store) b.a1 a2 params atEnd) :
    PartialObservations b.state v b.a1 a2 (callPlaces (R.setting src) b.state b.info v b.a1.store) := by
  exact b.shown_of_targets h covered free so frames reach
    (fun _ hg _ _ row _ _ _ run name _ _ _ _ _ _ _ into state taken =>
      row.run_windowCuts h.static hg run name into state taken) given cover taken

end Kernel.DescribeProof.Returns.ObservationCall

namespace Kernel.DescribeProof.Returns.BodyReturn

open StateProof ReferentVersions

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)} (b : BodyReturn R src m prior)

theorem shown_of_targets (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (frames : FramesAgree) (reach : ParametersReachStorage)
    (targets : ∀ g ∈ (R.source src).fns, (SPt.of b.g.point).fn = g.name → ∀ body, FnRow R w src g body →
      EarlierTargets R src g body) : b.ShownAlike := by
  intro D a2 restored v given cover
  let call : ObservationCall R src m prior :=
    ⟨b.s, b.f, b.made, b.earlier, b.g, b.strand, b.store, b.events, b.control, b.q, b.before,
      b.info, b.after, b.st, b.inputs, b.a1, b.args, b.row, b.at_⟩
  exact call.shown_of_targets h covered free so frames reach targets given cover (restored.taken v given cover)

#print axioms shown_of_targets

end Kernel.DescribeProof.Returns.BodyReturn

namespace Kernel.DescribeProof.Returns

open StateProof ReferentVersions

/-- The operand comparison uses only the symbolic run up to the call
and its actual argument evaluation. The earlier return and the current
restoration are both outside the scope of the cut proof. -/
theorem shown_of_window_cuts
    (cuts : ∀ {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
      {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn} {body : Body R.BodyTy},
      StaticPremises w permits src env start received → g ∈ (R.source src).fns → FnRow R w src g body →
      EarlierTargets R src g body) : ShownPartsAlike := by
  intro frames reach _ _ _ _ _ covered _ _ _ _ _ _ R w permits src env start received h free m prior so b
  apply b.shown_of_targets h covered free so frames reach
  exact fun _ hg _ _ row => cuts h.static hg row

/-- Every earlier table call uses the operands selected by its own
argument valuation, including windows under projected references. -/
theorem shownPartsAlike : ShownPartsAlike :=
  shown_of_window_cuts fun h hg row _ _ _ run name _ _ _ _ _ _ _ into state taken =>
    row.run_windowCuts h hg run name into state taken

#print axioms shownPartsAlike

end Kernel.DescribeProof.Returns
