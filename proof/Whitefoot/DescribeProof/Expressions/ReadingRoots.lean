module

public import Whitefoot.DescribeProof.Expressions.HolderReads
public import Whitefoot.DescribeProof.Forms.Walks
public import Whitefoot.OwnProofs.EventCut
public import Whitefoot.OwnProofs.StrandLocal

/-!
# Populated roots at an actual read (part L8, #2122)

A successful lookup does not by itself exhibit a live activation. Use the
prefix of the running row. This includes its call in place, whose walk ends
at the continuation's store. No claim about arbitrary symbolic acts is needed.
-/

@[expose] public section


namespace Kernel

open FormsProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {row : Row SourcePt}
  {u : Store} {acc : List RowEvent}

/-- Use the same prefix that locates the access in the ownership proof. -/
theorem DescribeProof.prefix_roots_exist (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row u acc) :
    ∀ r, (u.root? r).isSome = true → u.rootExists r = true := by
  obtain ⟨good, run⟩ := DescribeProof.row_runs (h.runsAt free reach) ready found
  obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ := RowPart.node_of good run
  have live : RootsExist u := EventCut.roots_exist
    (RowPart.ofPrefix good (h.tries free).attempts run point body atNode state path)
  intro r some_
  obtain ⟨v, get⟩ := Option.isSome_iff_exists.1 some_
  exact live r v (StrandLocal.mem_of_root? get)

/-- Recover the prefix for the actual continuation, even if it later stops. -/
theorem CalledInPlace.prefix {callee : String} {targs : List String} {v : Owned}
    (called : CalledInPlace R src m s f callee targs u acc v) :
    ∃ strand row, m.strand? s = some strand ∧
      RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row u acc := by
  obtain ⟨st, _, _, scope, fuel, e, k, found, _, _, _, _, eq, walk⟩ := called
  refine ⟨st, k (.owned v), found, ?_⟩
  rw [eq]
  obtain ⟨fin, ran, passes⟩ := ends_expr (P := SourcePt) (r := st.reach) (R.params src) (R.source src)
    f.readAct scope fuel e m.store
  cases fin with
  | stops why =>
    have stop := ran (fun h => .finish (heldMark h)) []
    rw [walk (fun h => .finish (heldMark h)) []] at stop
    simp [execRow] at stop
  | gives t events x =>
    obtain ⟨rfl, rfl, rfl⟩ := Walks.gives_same heldMark_names ran walk
    exact passes k

/-- Both possible starting arrivals are actual row stores. The call changes
the history in the arrival, but keeps the store reached by its walk. -/
theorem EdgeFrom.prefix {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (from_ : EdgeFrom R src m prior s f st a inputs) (ready : Ready m s f) :
    ∃ strand row acc, m.strand? s = some strand ∧
      RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row a.store acc := by
  cases from_ with
  | point =>
    obtain ⟨_, strand, found, _⟩ := ready
    exact ⟨strand, _, [], found, .entry⟩
  | called _ _ _ _ _ _ _ _ _ own _ _ _ _ _ called _ =>
    obtain ⟨strand, row, found, path⟩ := called.prefix
    exact ⟨strand, row, own, found, path⟩

theorem EdgeFrom.roots_exist {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (from_ : EdgeFrom R src m prior s f st a inputs) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) : ∀ r, (a.store.root? r).isSome = true → a.store.rootExists r = true := by
  obtain ⟨_, _, _, found, path⟩ := from_.prefix ready
  exact DescribeProof.prefix_roots_exist h free reach ready found path

end Kernel
