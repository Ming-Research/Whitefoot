import Whitefoot.DescribeProof.Expressions.UpdateArguments
import Whitefoot.DescribeProof.Expressions.UpdateTrees

/-!
# The arguments passed by an update of a place (part L8, #2154)
-/

namespace Kernel.DescribeProof.CallTaken

open CallPoints

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
  {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {st : State (R.setting src)}
  {inputs : SValuation → Prop} {u : UpdateCall} {store : Store} {events : List RowEvent} {c : Control SourcePt}

/-- The first row of an update gives the callee its arguments. This covers
copies and moves, including a selection below a binding. -/
theorem updated_given (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {e : Tree} (call : RowCall tree e) {dc : DeclaredCall (R.setting src)}
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    (kind : tree.prod = "set_stmt") (update : updateOf (R.params src) (R.source src) tree = some u)
    {nm : String → String} {result site ver : String} {put : Act (R.setting src)}
    (read : updateActs rd fuel dc u.param u.place nm result site ver = some (before, info, put))
    (names : ∀ x y : String, nm s!"argument {x}" = nm s!"argument {y}" → x = y)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (evaluates : c.evaluatesArguments = true) :
    ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  obtain ⟨e', a, expr, is, updated⟩ := updateOf_call update
  obtain rfl := EntryCalls.rowCall_same at_.one call (.assigned kind expr)
  obtain ⟨hg, ck, kids, sub⟩ := callOf_args is
  have origins := Arguments.call_origins ((at_.origin _ ck call kids).origin (f := f) at_.listed) kids
  have typed := Arguments.call_typed H.base.reads at_.mem at_.listed kids (at_.inside _ ck call kids)
  obtain ⟨_, _, _, placed, _⟩ := update_read read
  obtain ⟨place, source⟩ := target_typed H.base.reads at_ kind update expr kids is updated
    (typed a (sub a List.mem_cons_self)) placed
  have first : u.place ∈ a.kids := by
    unfold updatedPlace? at updated
    split at updated
    · next eq => rw [eq, ← (Prod.mk.inj (Option.some.inj updated)).1]; simp
    · next eq => rw [eq, ← (Prod.mk.inj (Option.some.inj updated)).1]; simp
    · cases updated
  have same : dc.callee = u.fn.name ∧ dc.args = (u.param, a) :: u.rest := by
    unfold declaredCall? at declared
    rw [is] at declared
    obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.1 declared
    exact ⟨rfl, rfl⟩
  have made := CallEdges.given_update (CallEdges.rowReads_measure at_.listed) (CallEdges.declared_of declared)
    ⟨(u.param, a), by rw [same.2]; exact List.mem_cons_self, _, updated⟩ read
  obtain ⟨pi, stEq, sc, _, row⟩ := row_stmt H ready found at_ (siteless ran evaluates)
  subst tree
  obtain ⟨resume, eq⟩ := CallShape.stmtRow_updates (mk := fun q _ => q) (info := posInfo)
    (name := fn.name) (pos := f.point.pos) (caller := none) (act := f.readAct) (f := fn) kind update
  rw [eq, sc] at row
  have ends := update_evaluated (Q := Entered u.fn) H ready found at_ state stands listed same.2 read names place source
    ((origins a (sub a List.mem_cons_self)).kid first)
    (fun n hn => typed n (sub n (List.mem_cons_of_mem _ hn)))
    (fun n hn => origins n (sub n (List.mem_cons_of_mem _ hn))) (row.trans updateRow_enters) ran
    (fun q y args t acc v ended => by
      obtain ⟨eq, next, is⟩ := entered_update ended
      exact ⟨eq, _, _, _, is⟩)
    (fun q y args t acc v ended off _ => by
      obtain ⟨_, next, is⟩ := entered_update ended
      rw [is]
      exact agrees_of_take off)
    (fun q y initial t acc _ _ v replay same => update_present H ready found ran replay same)
  exact entered_arguments H ready found state listed hg ⟨_, _, _, _, dc, made⟩ (made.callee.trans same.1) ran ends

end Kernel.DescribeProof.CallTaken
