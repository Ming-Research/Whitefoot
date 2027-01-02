module

public import Whitefoot.DescribeProof.LedStatements
public import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# The reading at each reached statement (#2191)

Only a second row that evaluates the rewritten statement at phase zero
needs the types of the held operands. Obtain its part moves from the
incoming edge. The function entry cannot be this second row.
-/

@[expose] public section


namespace Kernel.LedAlike

open DescribeProof DescribeProof.RootTypes DescribeProof.Formed

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {pt : SourcePt}

theorem reached_parts (live : pt ∈ reachable (entryOf f) (fnEdges prm sp src f).2)
    (leaves : leavingSlots prm src f pt.pos pt.phase = true) :
    ∀ m ∈ heldMoves prm src f pt.pos pt.phase, MovesParts σ prm src f pt.pos m := by
  rcases reachable_from _ _ _ pt live with h | ⟨y, hy, mem⟩
  · cases List.mem_singleton.1 h
    rw [entry_phase, leaving_first] at leaves
    cases leaves
  · obtain ⟨e, he, eq⟩ := List.mem_map.1 mem
    cases eq
    have incoming : e ∈ liveEdges prm sp src f := List.mem_filter.2 ⟨he, List.contains_iff_mem.2 hy⟩
    obtain ⟨mem, none_⟩ := live_edge incoming
    exact ((symEdges_land prm sp src e (edge_at prm sp src f mem).1 none_).second leaves).2

theorem sym_sources (reads : StateReading src prm sp consts) (laws : StateLaws σ)
    (hf : f ∈ src.fns) (here : pt.pos ∈ fnPositions f)
    (live : pt ∈ reachable (entryOf f) (fnEdges prm sp src f).2) :
    EdgesSources f (symEdgesOf prm sp src f pt) := by
  obtain ⟨rootTy, _, map⟩ := RootTypes.map_read reads hf
  have parts := reached_parts live
  unfold symEdgesOf
  split
  · exact EdgesSources.nil
  · next s0 hs =>
    dsimp only
    split
    · next es i second stage => exact list_sources reads hf hs stage _
    · next staged =>
      have stage : listStage? prm src f.name s0.stmt pt.phase = none :=
        Option.eq_none_iff_forall_ne_some.2 fun ⟨es, i, second⟩ h => staged es i second h
      split
      · have base : RowReads prm sp src f pt.pos noMove True (scopeReads prm sp src f pt.pos) :=
          have walks : WalkReads prm sp src f pt.pos noMove (scopeReads prm sp src f pt.pos) := scope_walks
          ⟨walks.exprs, walks.atoms, fun _ => walks⟩
        exact statement_sources (pt := pt) reads laws hf hs (KnownReferents.row_plain reads hf hs)
          (scope_sources reads hf (pt := pt) hs) (fun _ => ⟨nameTy sp f pt.pos noMove rootTy, types_plain reads laws hf map here hs base rfl⟩) _
      · next m moves =>
        have mem : m ∈ heldMoves prm src f pt.pos pt.phase := by
          rw [RootTypes.unstaged_held hs stage, moves]
          exact List.mem_cons_self
        have moves := statementMove_some moves
        have source := KnownReferents.row_second reads hf hs moves mem
        have inputs := held_sources reads hf (pt := pt) hs mem
        rw [save_index hs stage] at inputs
        split
        · split
          · next made =>
            intro e he
            cases List.mem_singleton.1 he
            exact ⟨move_sources (scope_sources reads hf (pt := pt) hs) made, (fun _ h => nomatch h), fun _ h => nomatch h⟩
          · exact EdgesSources.nil
        · next other =>
          split
          · next second =>
            have out := (unstaged_leaving hs stage).trans second
            have H := held_read reads hf map here mem (parts out m mem)
            intro e he
            obtain ⟨edge, member, rfl⟩ := List.mem_map.1 he
            have w := statement_sources (pt := { pt with phase := 0 }) reads laws hf hs source inputs
              (fun _ => ⟨nameTy sp f pt.pos m rootTy, types_second reads laws hf map here hs
                ⟨fun _ => rfl, H.atoms, fun _ => second_walks H⟩ moves⟩) _ edge member
            cases called : edge.call with
            | none => exact ⟨w.acts.append (leaves_sources _ Prod.snd), (fun _ h => nomatch h), w.start⟩
            | some c =>
              refine ⟨w.acts, fun call h => ?_, w.start⟩
              cases h
              exact (w.after c called).append (leaves_sources _ Prod.snd)
          · exact statement_sources (pt := pt) reads laws hf hs source inputs
              (fun zero => False.elim (other (by rw [zero]; rfl))) _

end Kernel.LedAlike
