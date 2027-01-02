module

public import Whitefoot.DescribeProof.KnownReferents.Row
public import Whitefoot.DescribeProof.KnownReferents.Lists
public import Whitefoot.DescribeProof.ClauseReads.RootsToward

/-!
# From the walks of statements to the walks of a function (part L8, #2193)

For a part move the first edge ends the owners and saves operands. The
second uses those operands and drops them after the statement, on the
continuation if that statement called a function.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {pt : SourcePt}

def StatementWalks (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) : Prop :=
  ∀ (pt : SourcePt) {s0 s m rd}, pt.fn = f.name → stmtAt f.body pt.pos = some s0 →
    RowSource prm sp src f pt.pos m rd s0 s → ∀ fuel,
      EdgeList (sourceFixes sp f) (stmtEdges prm sp src f pt s rd fuel)

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns) (formal : FormalRoots sp f)
  (rows : StatementWalks prm sp src f)
include reads hf formal rows

theorem sym_walks (fn : pt.fn = f.name) :
    EdgeList (sourceFixes sp f) (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  split
  · exact edges_nil
  · next s0 hs =>
    dsimp only
    split
    · next es i second stage => exact list_walks reads hf formal hs stage _
    · next staged =>
      have stage : listStage? prm src f.name s0.stmt pt.phase = none :=
        Option.eq_none_iff_forall_ne_some.2 fun ⟨es, i, second⟩ h => staged es i second h
      split
      · exact rows pt fn hs (row_plain reads hf hs) _
      · next m moves =>
        have mem : m ∈ heldMoves prm src f pt.pos pt.phase := by
          rw [RootTypes.unstaged_held hs stage, moves]
          exact List.mem_cons_self
        have source := row_second reads hf hs (statementMove_some moves) mem
        split
        · split
          · next made =>
            intro e he
            cases List.mem_singleton.1 he
            exact ⟨partMove_walks reads hf none hs mem made, (fun _ h => nomatch h), fun _ h => nomatch h⟩
          · exact edges_nil
        · split
          · intro e he
            obtain ⟨edge, member, rfl⟩ := List.mem_map.1 he
            have w := rows { pt with phase := 0 } fn hs source _ edge member
            have done := held_leaves reads hf formal m pt.pos
            cases called : edge.call with
            | none =>
              refine ⟨w.acts.append ?_, (fun _ h => nomatch h), w.start⟩
              split
              · exact walks_all fun _ h => absurd h List.not_mem_nil
              · exact done
            | some c =>
              refine ⟨w.acts, fun call h => ?_, w.start⟩
              cases h
              exact (w.after c called).append done
          · exact rows pt fn hs source _

theorem fn_walks : FnWalks (sourceFixes sp f) prm sp src f := by
  have all : EdgeList (sourceFixes sp f) ((Formed.fnPoints f).flatMap (symEdgesOf prm sp src f)) := by
    intro e he
    obtain ⟨member, fn, _⟩ := Formed.edge_at prm sp src f he
    exact sym_walks reads hf formal rows fn e member
  refine ⟨fun e he => all e (Formed.live_edge he).1, fun e he => all e (Formed.exit_edge he).1,
    fun _ entry => source_entry reads hf entry, ?_, ?_, ?_⟩
  · rintro _ ⟨_, point⟩
    exact Points.known point
  · rintro q ⟨r, root⟩ mem
    obtain ⟨rfl, _⟩ := static_from mem
    exact no_referent reads hf _
  · intro q s0 x hs is one
    refine no_counted reads hf hs is ?_
    rw [← one]
    unfold bindsIn
    dsimp only
    rw [RootTypes.stmt_same (s := s0.stmt) (by rw [is]; decide)]

end Kernel.DescribeProof.KnownReferents
