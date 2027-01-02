module

public import Whitefoot.DescribeProof.InstanceArguments
public import Whitefoot.DescribeProof.Expressions.Operations
public import Whitefoot.DescribeProof.Forms.ArgumentUpdate
public import Whitefoot.RowActsStatements.ArgumentBorrows

/-!
# Presence for the argument walk of a stopped row (#2122)

Each caller supplies the direct borrows on the actual prefix.
For an update that took its target, use the same cuts in the store
where the acts have only read it.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {permits : HostPermits}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {strand : Strand SourcePt} {names : List (String × String)}
  {fuel : Nat} {args : List Tree} {k : List Held → Row SourcePt}
  {t u : Store} {acc : List RowEvent}

/-- Construct the site from the expression selected by the list row.
This includes the rewritten call after the owner release. -/
theorem listed_argument_site {fn : SourceFn} {pi : PosInfo} {es : List Tree}
    {i : Nat} {second : Bool} {e tree : Tree}
    (ready : Ready m s f) (found : m.strand? s = some strand)
    (function : (R.source src).fn? f.point.fn = some fn)
    (position : posInfo fn f.point.pos = some pi)
    (stage : listStage? (R.params src) (R.source src) f.point.fn pi.stmt f.point.phase = some (es, i, second))
    (item : listedExpr pi.scope es i second = some e)
    (called : ArgumentCall (R.params src) (R.stateParams src) (R.source src) f.point.fn e args)
    (source : statementRead (R.params src) (R.source src) fn f.point = some (tree, names, fuel))
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withAtoms (R.params src) (R.source src) f.readAct names fuel args k) m.store [])
    {why : String} (ran : execRow strand.reach
      (withAtoms (R.params src) (R.source src) f.readAct names fuel args k) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) :
    Kernel.ArgumentSite R src m s f strand names fuel args k m.store [] := by
  refine ⟨ready, found, ⟨fn, tree, function, source, pi, position, ?_⟩, path, why, ran, owner⟩
  rw [stage]
  exact ⟨rfl, rfl, e, item, called⟩

/-- A supplied instance runs the operands in source order, including
the held operands of a rewritten stage. Keep the actual continuation. -/
theorem listed_instance_operands {fn : SourceFn} {pi : PosInfo} {es : List Tree}
    {i : Nat} {second : Bool} {e tree : Tree} {target : CallTarget} {dc : DeclaredCall (R.setting src)}
    (reads : R.Reads src)
    (ready : Ready m s f) (found : m.strand? s = some strand)
    (function : (R.source src).fn? f.point.fn = some fn)
    (position : posInfo fn f.point.pos = some pi)
    (stage : listStage? (R.params src) (R.source src) f.point.fn pi.stmt f.point.phase = some (es, i, second))
    (item : listedExpr pi.scope es i second = some e)
    (inst : instanceOf? (R.params src) (R.source src) f.point.fn none e = some (target, args))
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) f.point.fn e = some dc)
    (source : statementRead (R.params src) (R.source src) fn f.point = some (tree, names, fuel))
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withAtoms (R.params src) (R.source src) f.readAct names fuel args k) m.store [])
    {why : String} (ran : execRow strand.reach
      (withAtoms (R.params src) (R.source src) f.readAct names fuel args k) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) :
    dc.args.map (·.2) = args ∧
    dc.args = (R.stateParams src).judgedArgs f.point.fn e ((target.params.map (·.1)).zip args) ∧
    Kernel.ArgumentSite R src m s f strand names fuel (dc.args.map (·.2)) k m.store [] := by
  have selected : InstanceExpression (R.params src) (R.source src) f.point pi none e := by
    unfold InstanceExpression
    rw [stage]
    exact ⟨rfl, item⟩
  obtain ⟨operands, order⟩ := CallTaken.instance_operands_of_reading reads.instanceArguments
    function position selected inst declared
  have ordinary : callOf (R.params src) (R.source src) e = none := by
    cases call : callOf (R.params src) (R.source src) e with
    | none => rfl
    | some pair =>
      rw [callOf_instance (caller := f.point.fn) call] at inst
      cases inst
  refine ⟨operands, order, ?_⟩
  rw [operands]
  exact listed_argument_site ready found function position stage item (.target ordinary inst) source path ran owner

/-- The operation evaluates all written arguments, before any comparison
with the declaration's parameter count. Keep its result continuation. -/
theorem operation_arguments {Q : Type} {prm : RowParams} {source : Source} {e : Tree}
    {ck : List Tree} {row : String} (kids : e.kids = [.node "call" ck])
    (resolved : resolveCall prm source (.node "call" ck) = .operation row)
    (act : ActId) (scope : List (String × String)) (n : Nat) (next : Held → Row Q) :
    withExpr prm source act scope n e next =
      withAtoms prm source act scope n ((callArgs ck).map (·.2))
        (fun hs => operated prm row (callTargs ck) hs next) := by
  simp only [withExpr, kids, resolved] <;> rfl

/-- A declaration applied by the expression itself can occur at any
selected stage, including the first item and a rewritten second row. -/
theorem listed_operation_site {fn : SourceFn} {pi : PosInfo} {es : List Tree}
    {i : Nat} {second : Bool} {e tree : Tree} {ck : List Tree} {row : String}
    {dc : DeclaredCall (R.setting src)} {next : Held → Row SourcePt}
    (ready : Ready m s f) (found : m.strand? s = some strand)
    (function : (R.source src).fn? f.point.fn = some fn)
    (position : posInfo fn f.point.pos = some pi)
    (stage : listStage? (R.params src) (R.source src) f.point.fn pi.stmt f.point.phase = some (es, i, second))
    (item : listedExpr pi.scope es i second = some e)
    (kids : e.kids = [.node "call" ck])
    (resolved : resolveCall (R.params src) (R.source src) (.node "call" ck) = .operation row)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) f.point.fn e = some dc)
    (applies : dc.applies = some (rowKeyOf row (callTargs ck)))
    (source : statementRead (R.params src) (R.source src) fn f.point = some (tree, names, fuel))
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withExpr (R.params src) (R.source src) f.readAct names fuel e next) m.store [])
    {why : String} (ran : execRow strand.reach
      (withExpr (R.params src) (R.source src) f.readAct names fuel e next) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) :
    Kernel.ArgumentSite R src m s f strand names fuel ((callArgs ck).map (·.2))
      (fun hs => operated (R.params src) row (callTargs ck) hs next) m.store [] := by
  rw [operation_arguments kids resolved] at path ran
  exact listed_argument_site ready found function position stage item
    (.operation kids resolved declared applies) source path ran owner

/-- The declared operands are exactly the ones walked at this site.
The reading also gives their parameter order before any argument returns. -/
theorem listed_operation_operands {fn : SourceFn} {pi : PosInfo} {es : List Tree}
    {i : Nat} {second : Bool} {e tree : Tree} {ck : List Tree} {row : String}
    {dc : DeclaredCall (R.setting src)} {next : Held → Row SourcePt}
    (reads : R.Reads src) (first : (rowExprs tree).head? = some e)
    (ready : Ready m s f) (found : m.strand? s = some strand)
    (function : (R.source src).fn? f.point.fn = some fn)
    (position : posInfo fn f.point.pos = some pi)
    (stage : listStage? (R.params src) (R.source src) f.point.fn pi.stmt f.point.phase = some (es, i, second))
    (item : listedExpr pi.scope es i second = some e)
    (kids : e.kids = [.node "call" ck])
    (resolved : resolveCall (R.params src) (R.source src) (.node "call" ck) = .operation row)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) f.point.fn e = some dc)
    (applies : dc.applies = some (rowKeyOf row (callTargs ck)))
    (source : statementRead (R.params src) (R.source src) fn f.point = some (tree, names, fuel))
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withExpr (R.params src) (R.source src) f.readAct names fuel e next) m.store [])
    {why : String} (ran : execRow strand.reach
      (withExpr (R.params src) (R.source src) f.readAct names fuel e next) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) :
    InPlaceOperands dc ck ∧
    Kernel.ArgumentSite R src m s f strand names fuel (dc.args.map (·.2))
      (fun hs => operated (R.params src) row (callTargs ck) hs next) m.store [] := by
  have mem : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some function
  have runs : dc.endsRow = false := by simp [DeclaredCall.endsRow, applies]
  obtain ⟨_, _, operands, _⟩ :=
    reads.rows.inPlace fn mem f.point tree names fuel e dc ck source first declared runs kids
  refine ⟨operands, ?_⟩
  rw [operands.operands]
  exact listed_operation_site ready found function position stage item kids resolved declared applies
    source path ran owner

/-- Ordinary calls, starts and updates use the same list induction. Only
a moved target needs replay, and only up to the operation that stopped. -/
theorem operands_present (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand)
    (plain : strand.reach.redirect = []) (writes : WritesTake R src env start m prior)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withAtoms (R.params src) (R.source src) f.readAct names fuel args k) u acc)
    (present : PrefixBorrows strand.reach (R.params src) (R.source src) f.readAct names fuel args k u acc)
    (stores : t = u ∨ ∃ q, DescribeProof.Took q acc ∧ SameOff q t u)
    {why : String} (ran : execRow strand.reach
      (withAtoms (R.params src) (R.source src) f.readAct names fuel args k) u acc = .stuck why)
    (owner : stuckOwner why = some .operations) :
    OperandsPresent (rowWalking (h.runsAt free reach) (h.tries free) ready found plain writes False)
      (R.params src) (R.source src) names fuel args t := by
  have atWalk : PrefixBorrows strand.reach (R.params src) (R.source src) f.readAct names fuel args k t acc := by
    rcases stores with rfl | ⟨q, took, off⟩
    · exact present
    · exact present.update path (takes_apart (h.runsAt free reach) (h.tries free) ready found q) took off ran owner
  refine prefix_present atWalk (OperandsPresent (rowWalking (h.runsAt free reach) (h.tries free) ready found plain writes False)
    (R.params src) (R.source src) names fuel) ?_ ?_
  · intro store
    rw [OperandsPresent]
    trivial
  · intro a rest store borrow later
    rw [OperandsPresent]
    exact ⟨borrow, later⟩

/-- The common input to the three groups at a stopped call. The source
and the actual prefix are enough for the caller. The ownership proof
of the earlier borrows is shared. -/
theorem site_operands_present (borrows : ArgumentBorrowsPresent)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (soFar : DescribedSoFar (R := R) src env start received m prior)
    (described : R.Described src env start (m :: prior))
    (site : Kernel.ArgumentSite R src m s f strand names fuel args k u acc)
    (plain : strand.reach.redirect = []) (writes : WritesTake R src env start m prior)
    (stores : t = u ∨ ∃ q, DescribeProof.Took q acc ∧ SameOff q t u) :
    OperandsPresent (rowWalking (h.runsAt free (newest_reached soFar.execution)) (h.tries free) site.ready site.found
      plain writes False)
      (R.params src) (R.source src) names fuel args t := by
  obtain ⟨why, ran, owner⟩ := site.stop
  exact operands_present h free (newest_reached soFar.execution) site.ready site.found plain writes site.path
    ((borrows R w permits src env start received h free m prior soFar described).1 s f strand names fuel args k u acc site)
    stores ran owner

end Kernel.FormsProof
