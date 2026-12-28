import Whitefoot.DescribeProof.Expressions.BorrowStores
import Whitefoot.DescribeProof.Expressions.HolderReads
import Whitefoot.DescribeProof.Forms.Edges
import Whitefoot.OwnProofs.SharesKept
import Whitefoot.OwnProofs.RowLastBinding

/-!
# A direct borrow written to a binding (#2182)

The write of a let or delivery immediately follows the walk. Its record
therefore gives addressability in exactly the store the walk left.
-/

namespace Kernel.FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {f : Frame SourcePt}
  {strand : Strand SourcePt} {s : StrandId}

/-- What follows an ordinary binding on its way out of the row. -/
def BindingEnd (next : Row SourcePt) : Prop :=
  next = .outside whyNormalExit ∨ ∃ ctl, next = .finish ctl ∧
    ∀ {Ty : Type} (n : Node Ty), ctl.waitingBinder n = []

theorem binding_edge {prm : RowParams} {fn : SourceFn} {act : ActId} {pos : SPos} {phase : Nat}
    {target : Option Arrival} {first : List (Place × (Owned → List ObjId))} {own : List String} :
    BindingEnd (edge (fun q _ => q) prm posInfo fn act pos phase [] target first own) := by
  unfold edge
  split
  · exact .inl rfl
  · dsimp only
    split <;> exact .inr ⟨_, rfl, fun _ => rfl⟩

/-- Where the binding goes on, its recorded reference belongs to a
source event. At normal exit there need be no completed row. -/
structure BindingRows (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (f : Frame SourcePt)
    (strand : Strand SourcePt) : Prop where
  goes : ∀ {row u acc}, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row u acc →
    row.StartsDefined strand.reach u
  written : ∀ (name : String) (p : Place) (keys : List Place) (next : Row SourcePt) (u : Store) (acc : List RowEvent),
    BindingEnd next →
    RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (.write (Place.binding f.readAct name) (.ref p keys) next) u acc →
    DescribeProof.BoundBorrow u p keys ∨ ∀ Post Site, Does strand.reach Post Site
      (.write (Place.binding f.readAct name) (.ref p keys) next) u acc

/-- A write of a reference in a row that completes. Chapter 7 checks the
places of a binding in the store before its write, so the record gives the
place there, however many writes follow. -/
theorem bound_in_completed {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
    {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = [])
    {name : String} {p : Place} {keys : List Place} {next : Row SourcePt} {u store : Store}
    {acc events : List RowEvent} {ctl : Control SourcePt}
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (.write (Place.binding f.readAct name) (.ref p keys) next) u acc)
    (ran : execRow strand.reach (.write (Place.binding f.readAct name) (.ref p keys) next) u acc = .ok store events ctl)
    (ordinary : ∀ {Ty : Type} (n : Node Ty), ctl.waitingBinder n = []) :
    DescribeProof.BoundBorrow u p keys := by
  rw [Others.read_ready h free reach ready] at path ran
  let dst := Place.binding f.act name
  let value := Held.ref p keys
  let a : Access := { kind := .write, place := dst }
  obtain ⟨added, after, t, step⟩ : ∃ added after t, RowAdvance strand.reach (.write dst value next) u
      { kind := .write, place := dst.redirectBy strand.reach.redirect } added after t :=
    row_goes h free reach ready found path
  have change : RowAdvance strand.reach (.write dst value next) u a (RowEvent.ofWrite a dst value) next t := by
    cases step with
    | write _ hd hp =>
      rw [plain] at hd hp
      exact .write (by rw [plain]; rfl) hd hp
  letI := R.bodyTypes src
  obtain ⟨owned, run⟩ := row_runs h free reach ready found
  obtain ⟨callers, stack⟩ := run.2.2.2.2.2
  have result : (w.realized src env start received).result m strand f = .ok store events ctl :=
    (CutRow.path_runs path).trans ran
  obtain ⟨fn, j, b, node, input, out, at_⟩ := SharesKept.at_of owned run result
  let d := SharesKept.contextOf owned (Others.owned_reached h free reach).2 run stack result at_
  let x : RowAccess d.toRowRun := ⟨_, u, acc, a, _, _, t, path, change, (change.runs acc).symm.trans ran⟩
  have record : RowEvent.refBind (.binding d.f.act name) [p] value.support ∈ x.added :=
    List.mem_cons_of_mem _ List.mem_cons_self
  refine .atWrite d.toRowContext (RowShape.endShaped d) x name rfl ?_ record
  rcases d.toRowRun.source_records.2 x _ _ _ record with atomic | ⟨pre, e, post, i, z, split, slot, eq, _⟩
  · obtain ⟨y, _, last, begun, _⟩ := atomicBindMatches_root atomic
    obtain ⟨_, _, _, _, rfl, _⟩ := Ev.begin_of_begun begun
    have only := d.toRowRun.atomic_only (Ev.mem_of_getLast? last)
    obtain ⟨_, waits, _⟩ := (RowBegins.control_waits (node := node) at_.control only).2 y begun
    rw [ordinary] at waits
    exact False.elim (List.not_mem_nil waits)
  · obtain rfl := (Root.binding.inj eq).2
    exact List.mem_flatMap.mpr ⟨e, by rw [split]; simp, List.mem_of_getElem? slot⟩

theorem binding_rows {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
    {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (ready : Ready m s f) (found : m.strand? s = some strand) (plain : strand.reach.redirect = []) :
    BindingRows R src m f strand := by
  refine ⟨fun path => row_goes h free reach ready found path, ?_⟩
  intro name p keys next u acc ending path
  let dst := Place.binding f.readAct name
  let value := Held.ref p keys
  let a : Access := { kind := .write, place := dst }
  obtain ⟨added, after, t, step⟩ : ∃ added after t, RowAdvance strand.reach (.write dst value next) u
      { kind := .write, place := dst.redirectBy strand.reach.redirect } added after t :=
    row_goes h free reach ready found path
  have change : RowAdvance strand.reach (.write dst value next) u a (RowEvent.ofWrite a dst value) next t := by
    cases step with
    | write _ hd hp =>
      rw [plain] at hd hp
      exact .write (by rw [plain]; rfl) hd hp
  rcases ending with rfl | ⟨ctl, rfl, ordinary⟩
  · right
    intro Post Site
    unfold Does
    rw [change.runs acc]
    exact does_outside (fun owner => (normalExit_apart owner).elim)
  left
  have ran : execRow strand.reach (.write dst value (.finish ctl)) u acc =
      .ok t (acc ++ RowEvent.ofWrite a dst value) ctl := (change.runs acc).trans rfl
  exact bound_in_completed h free reach ready found plain path ran ordinary

/-- A successful direct borrow needs its target only if the rest of
the row can contribute to the result. This includes normal exit, for
which there may be no binding record. -/
theorem does_borrow {rd : ActReads (R.setting src)} {fuel : Nat} {e : Tree}
    {u : Store} {acc : List RowEvent} {k : Held → Row SourcePt}
    {Post : Store → List RowEvent → Control SourcePt → Prop} {Site : Prop}
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k) u acc)
    (finish : borrowedOutright e ≠ none → ∀ t es p keys,
      RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (k (.ref p keys)) t es →
      t.borrowedThere p = true ∨ Does strand.reach Post Site (k (.ref p keys)) t es)
    (use : RowBorrowPresent R src strand f rd fuel e u →
      Does strand.reach Post Site (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k) u acc) :
    Does strand.reach Post Site (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e k) u acc := by
  by_cases present : RowBorrowPresent R src strand f rd fuel e u
  · exact use present
  apply Classical.byContradiction
  intro fails
  apply present
  intro borrow t events p keys walk
  obtain ⟨fin, other, passes⟩ := ends_expr (P := SourcePt) (r := strand.reach)
    (R.params src) (R.source src) f.readAct rd.names fuel e u
  obtain rfl := other.unique walk
  refine (finish borrow _ _ p keys (prefix_after path (passes k))).resolve_right fun done => fails ?_
  refine does_walk walk ?_ (fun _ eq => nomatch eq)
  intro _ _ _ eq
  cases eq
  exact done

/-- Applying the expression lemma needs the target only when its
continuation can affect the conclusion. -/
theorem does_binding {rd : ActReads (R.setting src)} {fuel : Nat} {e : Tree}
    {u : Store} {acc : List RowEvent} {name : String} {next : Row SourcePt}
    {Post : Store → List RowEvent → Control SourcePt → Prop} {Site : Prop}
    (bindings : BindingRows R src m f strand) (ending : BindingEnd next)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e
        (fun h => .write (Place.binding f.readAct name) h next)) u acc)
    (use : RowBorrowPresent R src strand f rd fuel e u →
      Does strand.reach Post Site (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e
        (fun h => .write (Place.binding f.readAct name) h next)) u acc) :
    Does strand.reach Post Site (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e
      (fun h => .write (Place.binding f.readAct name) h next)) u acc := by
  refine does_borrow (rd := rd) path ?_ use
  intro _ t es p keys cut
  exact (bindings.written name p keys next t es ending cut).imp
    DescribeProof.BoundBorrow.present (fun done => done Post Site)

end Kernel.FormsProof
