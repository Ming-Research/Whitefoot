import Whitefoot.DescribeProof.InPlaceAssignment

/-!
# Operation results followed by an ordinary edge (#2192)

The concrete row and the symbolic edge apply the same block completion.
This identifies the destination before choosing any valuation of the arguments.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof Arrivals

def FollowsAt (dst : SourcePt) (ctl : Control SourcePt) : Prop :=
  ctl = .goto dst ∨ ∃ names rel, ctl = .scopeExit names rel dst

theorem following_finishes {σ : StateSetting} {prm : RowParams} {fn : SourceFn} {pt : SourcePt}
    {names : List String} {k : Nat} {acts : List (Act σ)} {call : Option (SymCall σ)}
    {owns : List (String × String)} {ed : SymEdge σ} (named : pt.fn = fn.name)
    (phase : pt.phase = 0)
    (mem : ed ∈ mkEdge fn pt names k (followingWith fn.body pt.pos) acts call owns)
    (act : ActId) (rel : List (Place × (Owned → List ObjId))) :
    RowFinishes (FollowsAt ed.dst)
      (edge (fun q _ => q) prm posInfo fn act pt.pos 0 names (followingWith fn.body pt.pos) rel) := by
  unfold mkEdge at mem
  rw [phase] at mem
  unfold edge
  cases h : (followingWith fn.body pt.pos).map (throughCompletion fn.body pt.pos 0) with
  | none => exact .outside _
  | some q =>
    obtain ⟨⟨pos, ph⟩, passed⟩ := q
    rw [h] at mem
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at mem
    subst ed
    cases call <;> dsimp only <;> rw [named] <;> split
    all_goals first | exact .finish _ (.inl rfl) | exact .finish _ (.inr ⟨_, _, rfl⟩)

theorem assignment_finishes {σ : StateSetting} {prm : RowParams} {src : Source} {fn : SourceFn}
    {pt : SourcePt} {act : ActId} {p e : Tree} {fuel : Nat} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {ed : SymEdge σ} (named : pt.fn = fn.name) (phase : pt.phase = 0)
    (mem : ed ∈ mkEdge fn pt [] 0 (followingWith fn.body pt.pos) acts call []) :
    RowFinishes (FollowsAt ed.dst)
      (withExpr prm src act (scopeAt fn pt.pos) fuel e fun h =>
        withPlace prm src act (scopeAt fn pt.pos) fuel p fun q =>
          assignmentRow (prm.displaced src pt act) act q.place h (assignmentEdge prm fn pt act)) := by
  refine RowFinishes.of_withExpr fun h => RowFinishes.of_withPlace fun q => ?_
  have next : ∀ rel, RowFinishes (FollowsAt ed.dst) (assignmentEdge prm fn pt act rel) :=
    following_finishes named phase mem act
  unfold assignmentRow
  split
  · exact .outside _
  · exact .write _ _ _ (next [])
  · exact .read _ _ fun _ => .write _ _ _ (.write _ _ _ (next _))

variable {R : Reader} {src : SourceProgram} {m made : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g : Frame SourcePt}
  {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {ctl : Control SourcePt}

theorem following_point {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    {dst : SourcePt} (caller : dst.caller = g.point.caller) (next : FollowsAt dst ctl) :
    dst = f.point := by
  rcases next with rfl | ⟨names, rel, rfl⟩
  · rw [(ListCalls.goto_arrival h free ex ready arrives row caller).1]
  · exact (ListCalls.exit_point h free ex ready arrives row).symm

end Kernel.DescribeProof.InPlaceCalls
