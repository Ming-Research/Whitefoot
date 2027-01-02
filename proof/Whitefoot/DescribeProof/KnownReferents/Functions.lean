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

/-- The statement's match, if it has one, is on the result of a declared call. -/
def ResultMatched (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (s : Tree) : Prop :=
  (testKind? s).getD s.prod = "match_stmt" → ∃ c dc,
    (RootTypes.matched s).kids.find? (·.prod == "expr") = some c ∧ declaredCall? prm sp src f.name c = some dc

def StatementWalks (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) : Prop :=
  ∀ (pt : SourcePt) {s0 s m rd}, pt.fn = f.name → stmtAt f.body pt.pos = some s0 →
    RowSource prm sp src f pt.pos m rd s0 s → (pt.phase = 1 → ResultMatched prm sp src f s) → ∀ fuel,
      EdgeList (sourceFixes prm src sp f) (stmtEdges prm sp src f pt s rd fuel)

open _root_.Kernel.DescribeProof.Formed in
/-- A match that a function reaches at phase 1 is there from the call whose result it
matches on. -/
theorem result_matched (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
    (live : pt ∈ reachable (entryOf f) (fnEdges prm sp src f).2) (one : pt.phase = 1) {s0 : Tree}
    (hs : stmtAt f.body pt.pos = some s0) : ResultMatched prm sp src f (RootTypes.rowStmt f pt.pos s0) := by
  intro kind
  rcases reachable_from _ _ _ pt live with h | ⟨y, hy, mem⟩
  · cases List.mem_singleton.1 h
    rw [entry_phase] at one
    cases one
  · obtain ⟨e, he, eq⟩ := List.mem_map.1 mem
    cases eq
    have incoming : e ∈ liveEdges prm sp src f := List.mem_filter.2 ⟨he, List.contains_iff_mem.2 hy⟩
    obtain ⟨mem, none_⟩ := live_edge incoming
    obtain ⟨_, _, c, _, _, gives⟩ :=
      RootTypes.takes_back reads hf (edge_at prm sp src f mem).1 none_ one hs (.inr kind)
    let t : State σ := { nodes := [⟨RootTypes.takenName e.dst.pos, .val (.ref []), c.info.resultTy⟩] }
    have typed : RootTypes.valueTy t (RootTypes.takenName e.dst.pos) = some c.info.resultTy := by
      simp [t, RootTypes.valueTy, State.tyOf, State.node?, State.canon]
    obtain ⟨scrutinee, dc, expr, called, _⟩ := (gives t typed).scrutinee kind
    exact ⟨scrutinee, dc, expr, called⟩

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns) (formal : FormalRoots sp f)
  (rows : StatementWalks prm sp src f)
include reads hf formal rows

theorem sym_walks (fn : pt.fn = f.name) (live : pt ∈ reachable (entryOf f) (fnEdges prm sp src f).2) :
    EdgeList (sourceFixes prm src sp f) (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  split
  · exact edges_nil
  · next s0 hs =>
    have result := fun one => result_matched reads hf live one hs
    dsimp only
    split
    · next es i second stage => exact list_walks reads hf formal hs stage _
    · next staged =>
      have stage : listStage? prm src f.name s0.stmt pt.phase = none :=
        Option.eq_none_iff_forall_ne_some.2 fun ⟨es, i, second⟩ h => staged es i second h
      split
      · next moves =>
        have plain : pt.phase = 1 → ResultMatched prm sp src f s0.stmt := by
          unfold statementMove? at moves
          split at moves
          · next listed =>
            -- A list returned in stages is no match.
            have is : s0.stmt.prod = "return_stmt" :=
              Decidable.byContradiction fun no => by simp [stagedList?, no] at listed
            have test : testKind? s0.stmt = none := by simp [testKind?, valueForm?, is]
            intro _ kind
            rw [test, Option.getD_none, is] at kind
            exact absurd kind (by decide)
          · rw [RootTypes.rowStmt_none moves] at result
            exact result
        exact rows pt fn hs (row_plain reads hf hs) plain _
      · next m moves =>
        rw [RootTypes.rowStmt_some (statementMove_some moves)] at result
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
            have w := rows { pt with phase := 0 } fn hs source (fun one => by cases one) _ edge member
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
          · exact rows pt fn hs source result _

theorem fn_walks : FnWalks (sourceFixes prm src sp f) prm sp src f := by
  have all : ∀ e ∈ (Formed.fnPoints f).flatMap (symEdgesOf prm sp src f),
      e.src ∈ reachable (entryOf f) (fnEdges prm sp src f).2 →
        EdgeWalks (sourceFixes prm src sp f) e := by
    intro e he live
    obtain ⟨member, fn, _⟩ := Formed.edge_at prm sp src f he
    exact sym_walks reads hf formal rows fn live e member
  refine ⟨fun e he => all e (Formed.live_edge he).1 (List.contains_iff_mem.1 (List.mem_filter.1 he).2),
    fun e he => all e (Formed.exit_edge he).1 (List.contains_iff_mem.1 (List.mem_filter.1 he).2),
    fun _ entry => source_entry reads hf entry, ?_, ?_, ?_⟩
  · exact fun _ whole => whole_known whole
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
