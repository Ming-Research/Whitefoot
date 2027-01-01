module

public import Whitefoot.DescribeProof.Forms.CallStops
public import Whitefoot.DescribeProof.Forms.Returning.Suffix
public import Whitefoot.DescribeProof.InPlaceCalls

/-!
# A typed result before a stopped continuation (#2124)

Propagation examines the result even when the row has no successor.
Use the covered valuation after the argument acts to type the concrete
operands of the operation before interpreting that result.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallTaken

open Arguments CallPoints CallShape

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
  {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {st : State (R.setting src)}
  {inputs : SValuation → Prop} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
  {dc : DeclaredCall (R.setting src)} {why : String}

theorem typed_operation_stops (borrows : ArgumentBorrowsPresent) (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (found : m.strand? s = some strand) (mem : fn ∈ (R.source src).fns)
    (fn_ : (R.source src).fn? f.point.fn = some fn)
    (reading : (tree, rd, fuel, f.point.pos, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {stmt e : Tree} {fuel' : Nat} {k : Held → Row SourcePt}
    (stmtRead : statementRead (R.params src) (R.source src) fn f.point = some (stmt, rd.names, fuel'))
    (first : (rowExprs stmt).head? = some e) (inside : (f.point.pos, written e) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd f.point.pos written e)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) f.point.fn e = some dc)
    (runs : dc.endsRow = false) {ck : List Tree} (kids : e.kids = [.node "call" ck])
    (resolved : resolveCall (R.params src) (R.source src) (.node "call" ck) = .operation dc.callee)
    {nm : String → String} {result site : String} (read : callInfoOf rd fuel dc nm result site = some (before, info))
    (phase : ArgumentPhase R src fn f.point stmt m.store ((callArgs ck).map (·.2)) m.store [])
    (full : Code.rowAt (R.code src) f.point f.act =
      withExpr (R.params src) (R.source src) f.readAct rd.names fuel' e k)
    (well : st.WellFormed = true)
    (formed : st.actsFormed before = true)
    (rest : ∀ r u own, (R.setting src).typed r dc.decl.resultTy = true →
      FormsProof.ReturnSuffix.Quiet strand.reach (k (.owned r)) u own)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  have ordinary : (R.code src).preparationNames f.point = none := by
    cases role : (R.code src).preparationNames f.point with
    | none => rfl
    | some names =>
      rw [DescribeProof.preparation_row role] at ran
      exact ((FormsProof.prepares_refs f.point _ names strand.reach m.store).2 why ran owner).elim
  obtain ⟨_, _, operands, resultTyped⟩ := H.base.reads.rows.inPlace fn mem f.point stmt rd.names fuel' e dc ck
    stmtRead first declared runs kids
  have argRow := full.trans (operation_arguments kids resolved operands _ _ _ k)
  have typed := call_typed H.base.reads mem reading kids inside
  have origins := call_origins origin kids
  rw [← operands.operands] at typed origins phase
  let fin := fun args : List (String × Held) =>
    operated (R.params src) dc.callee (callTargs ck) (args.map (·.2)) k
  have argumentSite : ArgumentSite R src m s f strand rd.names fuel' (dc.args.map (·.2))
      (fun hs => fin ((dc.args.map (·.1)).zip hs)) m.store [] :=
    ⟨ready, found, ⟨fn, stmt, fn_, stmtRead, phase⟩, by rw [argRow]; exact .entry, why,
      by rw [argRow] at ran; exact ran, owner⟩
  have present := site_present borrows H described argumentSite (.inl rfl) True
  have ctx : info.ctx = dc.decl.ctx := by
    unfold callInfoOf callInfoBy at read
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 read
    cases eq
    rfl
  obtain ⟨ps, made, rfl, values, refs⟩ := info_made read
  have edge : FormsProof.OnEdge R src f st (ps.flatMap (·.2.1)) :=
    ⟨[], by simpa using EntryRows.listed_transfer H.base.reads listed state⟩
  have given := H.for_reading (s := s) fn_ reading
    (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes True)
    ready (fun e => e) (fun stands => RowAt.valid stands) (fun no => absurd trivial no)
  refine (arguments_done (Post := fun _ _ _ => True) ordinary rfl given
    (fun n => (operands_taken H.places H.forms H.entries H.selections given n).2) (made.parts fun _ _ _ h => h) typed origins
    (H.begin_walk state stands) edge argRow present fun b out own args done =>
      ⟨fun _ _ _ _ => trivial, fun reason stop belongs => ?_⟩).2 why ran owner
  · unfold operated at stop
    split at stop
    case h_2 =>
      have same := RowResult.stuck.inj stop
      rw [← same] at belongs
      exact absurd belongs (by decide +kernel)
    rename_i ws owned
    unfold fromResult at stop
    split at stop
    case h_2 =>
      rename_i why' failed
      have same : why' = reason := RowResult.stuck.inj stop
      obtain ⟨path, at_⟩ := operation_path resolved
      rw [← same] at belongs
      exact absurd belongs (H.base.reads.total path dc.callee at_
        (by rw [CallEdges.declared_of declared]; rfl) _ _ _ failed)
    rename_i r resultEq
    obtain ⟨_, v, holds, covers⟩ := FormsProof.acts_covered H.base.laws done.along.taken well formed done.along.admits
    obtain ⟨params, passed, helds⟩ := done.operands H.base.laws made values refs
      (EntryRows.listed_formed H.base.accepts listed state) ctx operands owned v holds covers
    have tys : params.map (·.ty) = dc.decl.ctx.params.map (·.2) := by
      have same := congrArg (List.map Prod.snd) (passed.1.trans (by rw [ctx]))
      rw [List.map_map] at same
      exact same
    refine ((rest r b.store own (resultTyped ws r ?_ resultEq)).2 reason stop belongs).elim
    rw [← tys]
    exact InPlaceCalls.operands_typed helds fun e he => (passed.2.2 e he).1

end Kernel.DescribeProof.CallTaken
